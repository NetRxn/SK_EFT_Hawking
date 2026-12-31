"""Coalesced upstream freshness and conservative idle-boundary refresh."""
from __future__ import annotations

from contextlib import ExitStack
from datetime import datetime, timezone
from fnmatch import fnmatchcase
import os
import plistlib
import subprocess
import unicodedata
from pathlib import Path
from typing import Any

from .controller import Controller, _git, _run
from .state import DirectoryLockBusy, Inventory, SlotError, atomic_json, heavy_lock, now_iso, read_json
from .supervisor import Supervisor, _port_open

MAX_AGE_SECONDS = 60
NON_BUILD_DIRS = {"docs", "papers", "experiments"}
NON_BUILD_FILES = {"README.md"}
class FreshnessDeferred(SlotError):
    """A known live condition prevents idle-boundary maintenance."""


OPERATOR_PATHS = ("scripts/lean_slots/", "scripts/slotctl.py", "config/lean-slots.", "lean/lean-toolchain")


def _registry(controller: Controller) -> Path | None:
    return next((p / ".lean-coordinators" for p in controller.repo.parents
                 if os.path.lexists(p / ".lean-coordinators")), None)


def managed(controller: Controller) -> bool:
    """Managed-workspace roots have an explicit coordinator selection."""
    return _registry(controller) is not None


def _validate_selection(controllers: list[Controller]) -> None:
    registry = _registry(controllers[0])
    if registry is None:
        return
    roles = {c.inventory.repo_role for c in controllers}
    marker_roles = {p.name.removesuffix("-primary.json")
                    for p in registry.glob("*-primary.json")}
    if roles != marker_roles:
        raise SlotError("selected coordinator markers do not match paired inventories")
    pins = set()
    pair = controllers[0].repo.parent
    # The public entry point already fixes its canonical basename. Bind the
    # downstream sibling using the existing operator's live-checkout registry,
    # the same machine-local registration consumed by lean_version_check.py.
    # Only direct selected-pair patterns with a static basename establish
    # repository identity; a broad wildcard cannot authorize a guessed backup.
    if controllers[0].repo.name != "SK_EFT_Hawking":
        raise SlotError("public selected coordinator root is not canonical")
    registration = registry / "live-checkouts.json"
    if registration.is_file() or len(controllers) > 1:
        names = set()
        patterns = read_json(registration).get("checkouts")
        if not isinstance(patterns, list):
            raise SlotError("invalid live-checkout primary registration")
        for pattern in patterns:
            if not isinstance(pattern, str):
                raise SlotError("invalid live-checkout primary registration")
            parts = Path(pattern).parts
            if (len(parts) == 3 and parts[0] == ".lean-coordinators"
                    and fnmatchcase(pair.name, parts[1])
                    and not any(char in parts[2] for char in "*?[]")
                    and parts[2] not in {".", ".."}):
                names.add(parts[2])
        if names != {c.repo.name for c in controllers}:
            raise SlotError("discovered coordinator roots do not match registered canonical primaries")
    for c in controllers:
        marker = registry / f"{c.inventory.repo_role}-primary.json"
        data = read_json(marker)
        name, pin = data.get("coordinator"), data.get("toolchain")
        if (not isinstance(name, str) or name in {"", ".", ".."}
                or Path(name).name != name or not isinstance(pin, str)
                or not pin.startswith("leanprover/lean4:v")):
            raise SlotError("invalid selected coordinator marker")
        if (registry / name).resolve() != pair or c.repo.parent != pair:
            raise SlotError("paired selected coordinator roots disagree")
        if (c.repo / "lean/lean-toolchain").read_text().strip() != pin:
            raise SlotError("selected coordinator toolchain mismatch")
        if c.inventory.state_root != (pair / ".lean-slots").resolve():
            raise SlotError("selected coordinator runtime state root mismatch")
        pins.add(pin)
    if len(pins) != 1:
        raise SlotError("paired selected coordinator toolchains disagree")


def _controllers(controller: Controller, *, create_state: bool = True) -> list[Controller]:
    # Resolve the one optional downstream overlay from its product-neutral paired
    # inventory, not from private repository names or hard-coded host paths.
    inv = controller.inventory
    upstream = inv.paired_inventory() or inv
    if not upstream.is_public_primary() or (inv != upstream and not inv.is_paired_downstream()):
        raise SlotError("invalid public or downstream coordinator role")
    results = [Controller(upstream, create_state=create_state)]
    candidates = []
    for path in sorted(upstream.workspace_root.glob("*/config/lean-slots.*.json")):
        if path.resolve() == upstream.source:
            continue
        raw = read_json(path)
        pair = raw.get("paired_dependency")
        if not pair:
            continue
        if (path.parent / str(pair.get("inventory", ""))).resolve() != upstream.source:
            continue
        candidate = Inventory.load(path)
        if (not candidate.is_paired_downstream()
                or candidate.repo_root.parent != upstream.workspace_root
                or candidate.state_root != upstream.state_root
                or candidate.paired_inventory() != upstream):
            raise SlotError("invalid downstream sibling coordinator inventory")
        candidates.append(candidate)
    if inv.paired_inventory() is not None and inv not in candidates:
        raise SlotError("configured downstream inventory is not a discoverable sibling")
    if len(candidates) > 1:
        raise SlotError("ambiguous downstream sibling coordinator inventories")
    controllers = results + [Controller(c, create_state=create_state) for c in candidates]
    _validate_selection(controllers)
    return controllers


def _epoch(controller: Controller, head: str | None = None) -> tuple[bool, str | None, str | None]:
    try:
        head = head or _git(controller.repo, "rev-parse", "HEAD")
        epoch = controller._matching_epoch(head)
        return True, epoch.get("epoch_id"), epoch["fingerprint"].get("public_dependency_sha")
    except (SlotError, OSError, ValueError):
        return False, None, None


def _ref(controller: Controller) -> str:
    # Require the configured main tracking branch, not an inferred remote URL or
    # another local branch; do not write a new tracking configuration.
    ref = _git(controller.repo, "rev-parse", "--symbolic-full-name", "main@{upstream}",
               check=False)
    if ref != "refs/remotes/origin/main":
        raise SlotError("main must track origin/main for upstream freshness")
    return ref


def _cached(previous: dict[str, Any], role: str, source: str,
            ref_sha: str) -> dict[str, Any] | None:
    for item in previous.get("repositories", []):
        checked = item.get("checked_at")
        if (item.get("repo_role") != role or item.get("inventory_source") != source
                or item.get("tracking_sha") != ref_sha or not checked):
            continue
        try:
            age = (datetime.now(timezone.utc) -
                   datetime.fromisoformat(checked.replace("Z", "+00:00"))).total_seconds()
        except (ValueError, TypeError):
            continue
        if 0 <= age < MAX_AGE_SECONDS:
            return item
    return None


def _observe(c: Controller, previous: dict[str, Any], force: bool = False) -> dict[str, Any]:
    head = _git(c.repo, "rev-parse", "HEAD")
    branch = _git(c.repo, "branch", "--show-current")
    epoch_ok, epoch_id, dependency = _epoch(c, head)
    report: dict[str, Any] = {
        "repo_role": c.inventory.repo_role, "inventory_source": str(c.inventory.source),
        "primary_sha": head,
        "primary_branch": branch, "dirty": c._dirty(c.repo),
        "epoch_matches": epoch_ok, "epoch_id": epoch_id,
        "public_dependency_sha": dependency, "observation_consistent": True,
        "upstream_status": "unknown", "upstream_sha": None, "tracking_sha": None,
        "checked_at": now_iso(), "ahead": None, "behind": None,
        "changed_paths": [], "source_equivalent": False,
    }
    try:
        ref = _ref(c)
        cached_sha = _git(c.repo, "rev-parse", ref, check=False)
        report["tracking_sha"] = cached_sha
        cached = None if force else _cached(previous, c.inventory.repo_role, str(c.inventory.source), cached_sha)
        if cached and cached["upstream_status"] == "unknown":
            report.update(checked_at=cached["checked_at"],
                          reason="recent upstream failure; no current-upstream claim")
            return report
        checked = cached["checked_at"] if cached else None
        if checked is None:
            result = _run(["git", "fetch", "--no-tags", "origin",
                           "refs/heads/main:refs/remotes/origin/main"], cwd=c.repo, check=False,
                          timeout=30, env={**os.environ, "GIT_TERMINAL_PROMPT": "0"})
            if result.returncode:
                report["reason"] = "upstream fetch failed; no current-upstream claim"
                return report
            checked = now_iso()
        upstream = _git(c.repo, "rev-parse", ref)
        ahead, behind = map(int, _git(c.repo, "rev-list", "--left-right", "--count",
                                      f"{head}...{upstream}").split())
        # NUL-separated names prevent unusual filenames from hiding build inputs.
        changed = _run(["git", "diff", "--name-only", "--no-renames", "-z", head, upstream], cwd=c.repo).stdout
        paths = sorted(set(changed.rstrip("\0").split("\0"))) if changed else []
        report.update(upstream_status="known", upstream_sha=upstream, tracking_sha=upstream, checked_at=checked,
                      ahead=ahead, behind=behind, changed_paths=paths,
                      source_equivalent=not ahead and all(
                          p in NON_BUILD_FILES or p.split("/", 1)[0] in NON_BUILD_DIRS
                          for p in paths))
    except (SlotError, OSError, ValueError, subprocess.TimeoutExpired):
        report["reason"] = "upstream observation unavailable; no current-upstream claim"
    if (_git(c.repo, "rev-parse", "HEAD") != head
            or _git(c.repo, "branch", "--show-current") != branch
            or c._dirty(c.repo) != report["dirty"]):
        report.update(observation_consistent=False, epoch_matches=False, epoch_id=None,
                      reason="local primary changed during observation")
    return report


def _reason(reports: list[dict[str, Any]]) -> str | None:
    for r in reports:
        role = r["repo_role"]
        if not r["observation_consistent"]:
            return f"{role} local primary changed during observation"
        if r["primary_branch"] != "main" or r["dirty"]:
            return f"{role} primary is not clean main"
        if r["upstream_status"] != "known":
            return f"{role} upstream freshness unknown"
        if r["ahead"] and r["behind"]:
            return f"{role} primary is diverged; preserve unpublished work"
        if r["ahead"]:
            return f"{role} ahead local results await authorized publication"
        if any(p.startswith(OPERATOR_PATHS) for p in r["changed_paths"]):
            return f"{role} controller/inventory/toolchain change needs operator transition"
    return None


def _needs_refresh(reports: list[dict[str, Any]]) -> bool:
    return any(not r["epoch_matches"] or (r["behind"] and not r["source_equivalent"])
               for r in reports)


def _host_idle(controllers: list[Controller]) -> None:
    # Only a managed live refresh inspects host activity; never scan the host
    # on a heartbeat or cached no-change observation. Standalone gate clones
    # and test fixtures have no shared live workspace to inspect.
    if managed(controllers[0]):
        try:
            processes = subprocess.check_output(
                ["ps", "-ax", "-o", "comm="], text=True, timeout=10)
        except (OSError, subprocess.SubprocessError) as exc:
            raise FreshnessDeferred("host build/copy activity cannot be established") from exc
        if any(Path(line.strip()).name in {"lake", "lean", "rsync", "ditto", "cp"}
               for line in processes.splitlines()):
            raise FreshnessDeferred("host Lean build or cache-copy process active")


def _idle(controllers: list[Controller]) -> None:
    _validate_selection(controllers)
    _host_idle(controllers)
    for c in controllers:
        inv = c.inventory
        for n in (1, 2, 3):
            if inv.lease(n, required=False) is not None:
                raise FreshnessDeferred(f"live lease wt{n}; preserve its pin")
            wt, _ = c._assert_worktree_identity(n)
            if c._dirty(wt):
                raise SlotError(f"{inv.repo_role} wt{n} dirty; preserve work")
            if _run(["git", "merge-base", "--is-ancestor", "HEAD", "main"],
                    cwd=wt, check=False).returncode:
                # main in a linked worktree resolves the same integration ref.
                raise SlotError(f"{inv.repo_role} wt{n} not integrated")
        host = str(inv.raw["server"]["host"])
        if (Supervisor(inv).global_backend_count() or any(
                _port_open(host, int(inv.slot(n)["backend_port"])) for n in (1, 2, 3))):
            raise FreshnessDeferred("heavy backend active or unaccounted listener; defer refresh")


def check(controller: Controller, *, refresh: bool = False,
          force_fetch: bool = False, align_published: bool = False) -> dict[str, Any]:
    from .upgrade_gate import Gate
    with Gate(controller.inventory).authorize("refresh" if refresh else "observe"):
        if align_published and not (refresh and force_fetch):
            raise SlotError("exact alignment requires --refresh --force-fetch")
        return _check(controller, refresh=refresh, force_fetch=force_fetch,
                      align_published=align_published)


def _check(controller: Controller, *, refresh: bool = False,
           force_fetch: bool = False, align_published: bool = False) -> dict[str, Any]:
    """Return a local receipt; never claim a fresh remote on an offline probe."""
    inv = controller.inventory
    receipt = inv.state_root / "freshness.json"
    try:
        with controller._freshness_lock():
            try:
                previous = read_json(receipt)
            except (SlotError, OSError, ValueError):
                previous = {}
            controllers = _controllers(controller)
            reports = [_observe(c, previous, force_fetch) for c in controllers]
            result: dict[str, Any] = {"schema_version": 1, "observed_at": now_iso(),
                                      "repositories": reports, "builds": [],
                                      "disposition": "observed"}
            blocked = _reason(reports)
            def needs_alignment(rows):
                return _needs_refresh(rows) or (align_published and any(r["behind"] for r in rows))

            needed = needs_alignment(reports)
            if blocked:
                result.update(disposition="blocked", reason=blocked)
            elif not needed:
                result["disposition"] = ("source-equivalent-pinned"
                    if any(r["behind"] for r in reports) else "current")
            elif not refresh:
                result["disposition"] = "refresh-needed"
            else:
                try:
                    # Existing nonblocking lock order may differ across legacy
                    # verbs. Contention unwinds without mutation; never wait
                    # while holding a subset. Hold ALL locks through both builds.
                    with ExitStack() as stack:
                        stack.enter_context(controller._integration_lock())
                        for n in (1, 2, 3):
                            stack.enter_context(controller._slot_lock(n))
                        stack.enter_context(Supervisor(inv).lifecycle())
                        stack.enter_context(controller._authoritative_build_lock())
                        stack.enter_context(heavy_lock())
                        _idle(controllers)
                        # Read the exact frozen upstream and primary state again
                        # under all guards, without a duplicate network fetch.
                        reports = [_observe(c, result) for c in controllers]
                        result["repositories"] = reports
                        blocked = _reason(reports)
                        if blocked:
                            raise SlotError(blocked)
                        if not needs_alignment(reports):
                            result["disposition"] = "current"
                        else:
                            # Together, advance clean behind-only primaries if at
                            # least one actually needs refreshed build inputs.
                            # In a paired source refresh, leaving a documentary
                            # sibling behind would disable exact peer preparation.
                            # Pure document bursts still coalesce by default.
                            align_pair = align_published or any(
                                r["behind"] and not r["source_equivalent"] for r in reports)
                            from .upgrade_gate import admission_mutation_started, admission_refresh_completed
                            admission_mutation_started()
                            for c, r in zip(controllers, reports):
                                if r["behind"] and align_pair:
                                    _git(c.repo, "merge", "--ff-only", "--no-overwrite-ignore", r["upstream_sha"])
                            # Public before downstream. Reuse any exact matching
                            # epoch; a changed dependency invalidates downstream.
                            for c in controllers:
                                ok, _, _ = _epoch(c)
                                if not ok:
                                    epoch = c._build_locked()
                                    result["builds"].append({"repo_role": c.inventory.repo_role,
                                                              "epoch_id": epoch["epoch_id"]})
                            # One post-build observation detects an upstream
                            # burst that arrived while the frozen inputs built.
                            # Do not chase it inside the same maintenance window.
                            result["repositories"] = [_observe(c, result, True) for c in controllers]
                            latest = result["repositories"]
                            if not all(r["epoch_matches"] for r in latest):
                                raise SlotError("successful current local epoch missing")
                            blocked = _reason(latest)
                            if blocked:
                                result.update(disposition="blocked", reason=blocked)
                            elif needs_alignment(latest):
                                result["disposition"] = "refresh-needed"
                            elif any(r["behind"] for r in latest):
                                result["disposition"] = "source-equivalent-pinned"
                            else:
                                result["disposition"] = "refreshed"
                            if not blocked:
                                admission_refresh_completed()
                except DirectoryLockBusy as exc:
                    result.update(disposition="deferred", reason=str(exc),
                                  deferred_kind="lock-contention")
                except FreshnessDeferred as exc:
                    result.update(disposition="deferred", reason=str(exc))
                except (SlotError, OSError, ValueError) as exc:
                    # A failed build may have advanced a primary. Reobserve
                    # actual HEAD/epoch; do not expose a previous green snapshot.
                    result["repositories"] = [_observe(c, result) for c in controllers]
                    result.update(disposition="blocked", reason=str(exc))
            atomic_json(receipt, result)
            return result
    except DirectoryLockBusy:
        # The owner will publish its receipt. Don't write over it or present
        # earlier data as a new current check.
        return {"schema_version": 1, "observed_at": now_iso(),
                "disposition": "deferred", "reason": "another freshness caller holds the lock",
                "deferred_kind": "lock-contention",
                "repositories": [], "builds": []}


def admission_snapshot(controller: Controller, *, allow_pinned: bool) -> dict[str, Any]:
    """Freeze exact observed source/epoch; Controller.acquire rechecks under locks."""
    result = check(controller, refresh=True)
    disposition = result["disposition"]
    role = controller.inventory.repo_role
    report = next((r for r in result["repositories"] if r["repo_role"] == role), None)
    if disposition in {"current", "source-equivalent-pinned", "refreshed"}:
        if (not report or not report["observation_consistent"]
                or not report["epoch_matches"] or not report["epoch_id"]):
            raise SlotError("freshness receipt has no exact matching local epoch")
        return {"base_sha": report["primary_sha"], "epoch_id": report["epoch_id"],
                "public_dependency_sha": report["public_dependency_sha"],
                "upstream_sha": report["upstream_sha"], "disposition": disposition,
                "checked_at": report["checked_at"],
                "observed_repositories": [
                    {k: r[k] for k in ("repo_role", "primary_sha", "epoch_id",
                                       "public_dependency_sha", "upstream_sha")}
                    for r in result["repositories"]]}
    reason = result.get("reason", disposition)
    ahead_only = (bool(result["repositories"])
                  and all(r["observation_consistent"] and not r["dirty"]
                          and r["primary_branch"] == "main" and r["upstream_status"] == "known"
                          and not r["behind"] for r in result["repositories"])
                  and any(r["ahead"] for r in result["repositories"]))
    if allow_pinned and (disposition in {"deferred", "refresh-needed"} or ahead_only
                         or "upstream freshness unknown" in reason):
        # A concurrent refresh can yield no receipt at all. Capture a distinct
        # explicit local snapshot, not a fictitious current-upstream observation.
        _controllers(controller)
        head = _git(controller.repo, "rev-parse", "HEAD")
        if controller._branch(controller.repo) != "main" or controller._dirty(controller.repo):
            raise SlotError("explicit pinned admission requires a clean main primary")
        epoch = controller._matching_epoch(head)
        return {"base_sha": head, "epoch_id": epoch["epoch_id"],
                "public_dependency_sha": epoch["fingerprint"].get("public_dependency_sha"),
                "upstream_sha": None, "disposition": "explicit-pinned",
                "checked_at": now_iso(), "observed_repositories": []}
    message = f"freshness {reason}; retry or explicitly select --allow-pinned"
    if disposition == "deferred" and result.get("deferred_kind") == "lock-contention":
        # Preserve actual lock contention for the bounded queued-acquire retry.
        # Never infer transience from prose, blocked receipts, or unknown state.
        raise DirectoryLockBusy(message)
    raise SlotError(message)


def verify_admission(controller: Controller, snapshot: dict[str, Any], *,
                     base_sha: str, public_dependency_sha: str | None) -> None:
    """Verify an observation without creating runtime state.

    Real admission calls under integration, slot and build locks; the status
    advisory can use the same read-only checks without granting anything.
    """
    controllers = _controllers(controller, create_state=False)
    observed = {r["repo_role"]: r for r in snapshot["observed_repositories"]}
    if snapshot["disposition"] != "explicit-pinned":
        if (len(snapshot["observed_repositories"]) != len(controllers)
                or set(observed) != {c.inventory.repo_role for c in controllers}):
            raise SlotError("paired freshness observation changed; retry")
        for c in controllers:
            pin = observed[c.inventory.repo_role]
            head = _git(c.repo, "rev-parse", "HEAD")
            ok, epoch_id, dependency = _epoch(c, head)
            if (head != pin["primary_sha"] or not ok or epoch_id != pin["epoch_id"]
                    or dependency != pin["public_dependency_sha"]
                    or c._branch(c.repo) != "main" or c._dirty(c.repo)
                    or _git(c.repo, "rev-parse", _ref(c)) != pin["upstream_sha"]):
                raise SlotError("paired primary/epoch/upstream changed after freshness admission; retry")
    if (base_sha != snapshot["base_sha"]
            or public_dependency_sha != snapshot["public_dependency_sha"]
            or controller._branch(controller.repo) != "main"
            or controller._dirty(controller.repo)
            or (snapshot["upstream_sha"] is not None and
                _git(controller.repo, "rev-parse", _ref(controller)) != snapshot["upstream_sha"])):
        raise SlotError("primary/dependency/upstream changed after freshness admission; retry")
    epoch = controller._matching_epoch(base_sha, public_dependency_sha=public_dependency_sha)
    if epoch["epoch_id"] != snapshot["epoch_id"]:
        raise SlotError("build epoch changed after freshness admission; retry")


def exact_equivalent_parent(controller: Controller, base: str, upstream: str) -> bool:
    """An exact tree, not the ordinary looser documentation-only source equivalence."""
    return (base != upstream and
            _run(["git", "merge-base", "--is-ancestor", base, upstream],
                 cwd=controller.repo, check=False).returncode == 0 and
            _git(controller.repo, "rev-parse", f"{base}^{{tree}}") ==
            _git(controller.repo, "rev-parse", f"{upstream}^{{tree}}"))


def _tree_delta(repo: Path, before: str, after: str) -> dict[bytes, bytes]:
    """Exact path, old/new object and mode delta, without rename inference."""
    # Bytes preserve unusual Git path names (text mode translates CRLF).
    result = subprocess.run(["git", "diff-tree", "-r", "--no-commit-id", "--raw",
                             "--no-renames", "--abbrev=64", "-z", before, after],
                            cwd=repo, capture_output=True, check=False)
    if result.returncode:
        raise SlotError("READY reconciliation cannot enumerate exact tree delta")
    fields = result.stdout.split(b"\0")
    if fields.pop() != b"" or len(fields) % 2:
        raise SlotError("READY reconciliation invalid tree delta")
    delta = {}
    for metadata, path in zip(fields[::2], fields[1::2]):
        if not metadata.startswith(b":") or not path or path in delta:
            raise SlotError("READY reconciliation invalid tree delta entry")
        delta[path] = metadata
    return delta


def _portable_archive_parts(path: bytes) -> tuple[str, ...]:
    """Conservative comparison keys for case/Unicode-normalizing filesystems."""
    try:
        parts = path.decode("utf-8", errors="strict").split("/")
    except UnicodeDecodeError as exc:
        raise SlotError("READY archive reconciliation requires UTF-8 paths") from exc
    return tuple(unicodedata.normalize("NFD", unicodedata.normalize("NFD", part).casefold())
                 for part in parts)


def _verify_portable_archive_tree(repo: Path, tree: str) -> None:
    # Include directories (even empty Git tree entries) and unchanged base
    # paths: cross-parent aliases can be conflict-free to Git on case-sensitive
    # hosts but cannot both be materialized on a normalizing filesystem.
    result = subprocess.run(["git", "ls-tree", "-r", "-t", "--name-only", "-z", tree],
                            cwd=repo, capture_output=True, check=False)
    fields = result.stdout.split(b"\0")
    if result.returncode or fields.pop() != b"":
        raise SlotError("READY archive reconciliation cannot enumerate merged tree paths")
    seen = {}
    for path in fields:
        key = _portable_archive_parts(path)
        if not path or key in seen:
            raise SlotError("READY archive reconciliation has a portable path collision")
        seen[key] = path


def experiment_reconciliation_tree(controller: Controller, base: str, upstream: str,
                                   ready: str) -> str:
    """Private-only append/update archive exception; exact tree proof, not a rebase."""
    repo = controller.repo
    if (not controller.inventory.is_paired_downstream() or
            _git(repo, "merge-base", "--all", upstream, ready) != base):
        raise SlotError("READY archive reconciliation requires the exact private merge base")
    incoming = _tree_delta(repo, base, upstream)
    proof = _tree_delta(repo, base, ready)
    # Deliberately narrow: ordinary existing/archive file additions and
    # modifications only. Deletions, renames, gitlinks and symlinks are not
    # the archive-publication operation this exception is intended to cover.
    regular = {b"100644", b"100755"}
    for path, metadata in incoming.items():
        old, new, _, _, status = metadata[1:].split()
        if (not path.startswith(b"experiments/") or status not in {b"A", b"M"}
                or old not in regular | {b"000000"} or new not in regular
                or any(part in {".git", ".gitattributes", ".gitignore", ".gitmodules"}
                       for part in _portable_archive_parts(path))
                or any(unicodedata.category(char) == "Cf" for char in path.decode("utf-8"))):
            raise SlotError("READY archive reconciliation requires experiment-only regular file additions/updates")
    if not incoming or not proof:
        raise SlotError("READY archive reconciliation requires two nonempty deltas")
    def overlaps(paths: dict[bytes, bytes], other: dict[bytes, bytes]) -> bool:
        for path in paths:
            parts = path.split(b"/")
            if any(b"/".join(parts[:i]) in other for i in range(1, len(parts) + 1)):
                return True
        return False
    if overlaps(incoming, proof) or overlaps(proof, incoming):
        raise SlotError("READY archive reconciliation has overlapping paths or prefixes")
    result = _run(["git", "merge-tree", "--write-tree", upstream, ready],
                  cwd=repo, check=False)
    if result.returncode or len(result.stdout.split()) != 1:
        raise SlotError("READY archive reconciliation merge-tree is not conflict-free")
    tree = result.stdout.strip()
    if (_git(repo, "cat-file", "-t", tree) != "tree"
            or _tree_delta(repo, ready, tree) != incoming
            or _tree_delta(repo, upstream, tree) != proof):
        raise SlotError("READY archive reconciliation merged tree does not preserve both exact deltas")
    _verify_portable_archive_tree(repo, tree)
    return tree


def _verify_remote_main(controller: Controller, upstream: str) -> None:
    try:
        result = _run(["git", "ls-remote", "--exit-code", "origin", "refs/heads/main"],
                      cwd=controller.repo, check=False, timeout=30,
                      env={**os.environ, "GIT_TERMINAL_PROMPT": "0"})
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise SlotError("READY reconciliation remote cannot be verified") from exc
    if (result.returncode or result.stdout.split() !=
            [upstream, "refs/heads/main"]):
        raise SlotError("READY reconciliation actual remote moved or cannot be verified")


def verify_equivalent_upstream(controller: Controller, snapshot: dict[str, Any]) -> None:
    """Rare exceptional handback checks the actual advertised remote under locks."""
    if not (controller.inventory.is_public_primary() or controller.inventory.is_paired_downstream()):
        raise SlotError("READY reconciliation requires a qualified inventory role")
    verify_absorption(controller, snapshot)
    _verify_remote_main(controller, snapshot["upstream_sha"])
    if controller.inventory.is_paired_downstream():
        # Private archive reconciliation never changes the public dependency.
        # Require the clean selected public main/epoch and advertised remote
        # all equal the exact dependency bound into the durable plan.
        paired = controller.inventory.paired_inventory()
        if paired is None:
            raise SlotError("READY archive reconciliation requires configured public dependency")
        peer = Controller(paired)
        pin = snapshot["public_dependency_sha"]
        peer_snapshot = {"base_sha": pin, "upstream_sha": pin}
        verify_absorption(peer, peer_snapshot)
        peer._matching_epoch(pin)
        _verify_remote_main(peer, pin)
        verify_absorption(peer, peer_snapshot)
    verify_absorption(controller, snapshot)


def absorption_snapshot(controller: Controller, *, resume: dict[str, Any] | None = None) -> dict[str, Any]:
    """Do not integrate onto a known stale or divergent upstream parent.

    The exceptional READY handback preserves both exact parents; the
    caller authenticates and revalidates the durable lease under all locks.
    """
    value = check(controller, refresh=False, force_fetch=True)
    role = controller.inventory.repo_role
    report = next((r for r in value["repositories"] if r["repo_role"] == role), None)
    private = controller.inventory.is_paired_downstream()
    if (report and (controller.inventory.is_public_primary() or private)
            and report["upstream_status"] == "known"
            and report["observation_consistent"] and not report["dirty"]
            and report["primary_branch"] == "main"):
        local, upstream = report["primary_sha"], report["upstream_sha"]
        extra = {}
        if private:
            peer = next((r for r in value["repositories"] if r["repo_role"] == "public"), None)
            if (peer and peer["upstream_status"] == "known" and peer["observation_consistent"]
                    and not peer["dirty"] and peer["primary_branch"] == "main"
                    and peer["epoch_matches"] and peer["primary_sha"] == peer["upstream_sha"]):
                extra = {"public_dependency_sha": peer["primary_sha"]}
        if resume is not None:
            if (upstream == resume.get("upstream") and
                    local in {resume.get("base"), resume.get("target")} and
                    (local != resume.get("base") or report["epoch_matches"])
                    and (role == "public" or (extra and
                         extra["public_dependency_sha"] == resume.get("public_dependency_sha")))):
                return {"base_sha": local, "upstream_sha": upstream,
                        "equivalent_parent": True, **extra}
            raise SlotError("READY reconciliation interrupted; exact primary/upstream changed")
        if (report["epoch_matches"] and report["behind"] and not report["ahead"]
                and ((role == "public" and exact_equivalent_parent(controller, local, upstream))
                     or (private and extra and report["source_equivalent"]
                         and report["changed_paths"] and
                         all(p.startswith("experiments/") for p in report["changed_paths"])))):
            return {"base_sha": local, "upstream_sha": upstream,
                    "equivalent_parent": True, **extra}
    if (resume is not None or not report or report["upstream_status"] != "known"
            or not report["observation_consistent"] or report["dirty"]
            or report["primary_branch"] != "main" or not report["epoch_matches"]
            or report["behind"]):
        local = report.get("primary_sha") if report else None
        upstream = report.get("upstream_sha") if report else None
        action = ("source-equivalent proof pin remains valid; preserve READY_TO_ABSORB "
                  "and arrange owner-reviewed remote integration/rebase handoff"
                  if report and report["source_equivalent"] and report["behind"]
                  else "preserve READY_TO_ABSORB and arrange owner-reviewed remote integration/rebase handoff")
        raise SlotError("absorb deferred: upstream main differs or is unknown "
                        f"(local={local}, fetched={upstream}); {action}")
    return {"base_sha": report["primary_sha"], "upstream_sha": report["upstream_sha"]}


def verify_absorption(controller: Controller, snapshot: dict[str, Any]) -> None:
    _controllers(controller)
    if (_git(controller.repo, "rev-parse", "HEAD") != snapshot["base_sha"]
            or _git(controller.repo, "rev-parse", _ref(controller)) != snapshot["upstream_sha"]
            or controller._branch(controller.repo) != "main" or controller._dirty(controller.repo)):
        raise SlotError("absorb deferred: primary/upstream moved after observation; "
                        "preserve READY_TO_ABSORB and retry")


def launch_agent(controller: Controller, *, interval_seconds: int = 600) -> bytes:
    """Generate the one-shot periodic operator job; never install or start it."""
    if not managed(controller) or controller.inventory.repo_role != "public":
        raise SlotError("periodic freshness job must be generated by the selected managed public primary")
    _controllers(controller)
    if not 60 <= interval_seconds <= 3600:
        raise SlotError("freshness interval must be between 60 and 3600 seconds")
    root = controller.repo
    log = controller.inventory.state_root / "logs" / "freshness.log"
    return plistlib.dumps({
        "Label": "local.leanslots.freshness",
        "ProgramArguments": [str(root / ".venv/bin/python"),
                             str(root / "scripts/slotctl.py"), "freshness", "--refresh", "--quiet"],
        "WorkingDirectory": str(root),
        "RunAtLoad": True, "StartInterval": interval_seconds,
        "EnvironmentVariables": {"PATH": str(Path.home() / ".elan/bin")
                                 + ":/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"},
        "StandardOutPath": str(log), "StandardErrorPath": str(log),
    })
