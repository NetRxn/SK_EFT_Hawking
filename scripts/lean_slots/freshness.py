"""Coalesced upstream freshness and conservative idle-boundary refresh."""
from __future__ import annotations

from contextlib import ExitStack
from datetime import datetime, timezone
import os
import subprocess
from pathlib import Path
from typing import Any

from .controller import Controller, _git, _run
from .state import DirectoryLockBusy, Inventory, SlotError, atomic_json, directory_lock, now_iso, read_json
from .supervisor import Supervisor, _port_open

MAX_AGE_SECONDS = 60
NON_BUILD_DIRS = {"docs", "papers", "experiments"}
NON_BUILD_FILES = {"README.md"}
class FreshnessDeferred(SlotError):
    """A known live condition prevents idle-boundary maintenance."""


OPERATOR_PATHS = ("scripts/lean_slots/", "scripts/slotctl.py", "config/lean-slots.", "lean/lean-toolchain")


def managed(controller: Controller) -> bool:
    """Managed-workspace roots have an explicit coordinator selection."""
    return any((p / ".lean-coordinators").exists() for p in controller.repo.parents)


def _controllers(controller: Controller) -> list[Controller]:
    # Resolve the one optional downstream overlay from its product-neutral paired
    # inventory, not from private repository names or hard-coded host paths.
    inv = controller.inventory
    upstream = inv.paired_inventory() or inv
    results = [Controller(upstream)]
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
        if (candidate.repo_root.parent != upstream.workspace_root
                or candidate.state_root != upstream.state_root
                or candidate.paired_inventory() != upstream):
            raise SlotError("invalid downstream sibling coordinator inventory")
        candidates.append(candidate)
    if inv.paired_inventory() is not None and inv not in candidates:
        raise SlotError("configured downstream inventory is not a discoverable sibling")
    if len(candidates) > 1:
        raise SlotError("ambiguous downstream sibling coordinator inventories")
    return results + [Controller(c) for c in candidates]


def _epoch(controller: Controller) -> tuple[bool, str | None]:
    try:
        head = _git(controller.repo, "rev-parse", "HEAD")
        epoch = controller._matching_epoch(head)
        return True, epoch.get("epoch_id")
    except (SlotError, OSError, ValueError):
        return False, None


def _ref(controller: Controller) -> str:
    # Require the configured main tracking branch, not an inferred remote URL or
    # another local branch; do not write a new tracking configuration.
    ref = _git(controller.repo, "rev-parse", "--symbolic-full-name", "main@{upstream}",
               check=False)
    if ref != "refs/remotes/origin/main":
        raise SlotError("main must track origin/main for upstream freshness")
    return ref


def _cached(previous: dict[str, Any], role: str, source: str, ref_sha: str) -> str | None:
    for item in previous.get("repositories", []):
        checked = item.get("checked_at")
        if (item.get("repo_role") != role or item.get("inventory_source") != source
                or item.get("upstream_sha") != ref_sha
                or item.get("upstream_status") != "known" or not checked):
            continue
        try:
            age = (datetime.now(timezone.utc) -
                   datetime.fromisoformat(checked.replace("Z", "+00:00"))).total_seconds()
        except (ValueError, TypeError):
            continue
        if 0 <= age < MAX_AGE_SECONDS:
            return checked
    return None


def _observe(c: Controller, previous: dict[str, Any], force: bool = False) -> dict[str, Any]:
    head = _git(c.repo, "rev-parse", "HEAD")
    branch = _git(c.repo, "branch", "--show-current")
    epoch_ok, epoch_id = _epoch(c)
    report: dict[str, Any] = {
        "repo_role": c.inventory.repo_role, "inventory_source": str(c.inventory.source),
        "primary_sha": head,
        "primary_branch": branch, "dirty": c._dirty(c.repo),
        "epoch_matches": epoch_ok, "epoch_id": epoch_id,
        "upstream_status": "unknown", "upstream_sha": None,
        "checked_at": now_iso(), "ahead": None, "behind": None,
        "changed_paths": [], "source_equivalent": False,
    }
    try:
        ref = _ref(c)
        cached_sha = _git(c.repo, "rev-parse", ref, check=False)
        checked = None if force else _cached(previous, c.inventory.repo_role, str(c.inventory.source), cached_sha)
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
        report.update(upstream_status="known", upstream_sha=upstream, checked_at=checked,
                      ahead=ahead, behind=behind, changed_paths=paths,
                      source_equivalent=not ahead and all(
                          p in NON_BUILD_FILES or p.split("/", 1)[0] in NON_BUILD_DIRS
                          for p in paths))
    except (SlotError, OSError, ValueError, subprocess.TimeoutExpired):
        report["reason"] = "upstream observation unavailable; no current-upstream claim"
    return report


def _reason(reports: list[dict[str, Any]]) -> str | None:
    for r in reports:
        role = r["repo_role"]
        if r["primary_branch"] != "main" or r["dirty"]:
            return f"{role} primary is not clean main"
        if r["upstream_status"] != "known":
            return f"{role} upstream freshness unknown"
        if r["ahead"]:
            return f"{role} primary contains ahead/divergent work"
        if any(p.startswith(OPERATOR_PATHS) for p in r["changed_paths"]):
            return f"{role} controller/inventory/toolchain change needs operator transition"
    return None


def _needs_refresh(reports: list[dict[str, Any]]) -> bool:
    return any(not r["epoch_matches"] or (r["behind"] and not r["source_equivalent"])
               for r in reports)


def _idle(controllers: list[Controller]) -> None:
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
          force_fetch: bool = False) -> dict[str, Any]:
    """Return a local receipt; never claim a fresh remote on an offline probe."""
    inv = controller.inventory
    receipt = inv.state_root / "freshness.json"
    try:
        with directory_lock(inv.state_root / "locks" / "freshness.lock",
                            purpose="paired upstream freshness"):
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
            needed = _needs_refresh(reports)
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
                        _idle(controllers)
                        # Read the exact frozen upstream and primary state again
                        # under all guards, without a duplicate network fetch.
                        reports = [_observe(c, result) for c in controllers]
                        result["repositories"] = reports
                        blocked = _reason(reports)
                        if blocked:
                            raise SlotError(blocked)
                        if not _needs_refresh(reports):
                            result["disposition"] = "current"
                        else:
                            # Together, advance clean behind-only primaries if at
                            # least one actually needs refreshed build inputs.
                            # Do not advance a purely documentary sibling unless
                            # its own build or dependency is now invalid.
                            for c, r in zip(controllers, reports):
                                if r["behind"] and not r["source_equivalent"]:
                                    _git(c.repo, "merge", "--ff-only", r["upstream_sha"])
                            # Public before downstream. Reuse any exact matching
                            # epoch; a changed dependency invalidates downstream.
                            for c in controllers:
                                ok, _ = _epoch(c)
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
                            elif _needs_refresh(latest):
                                result["disposition"] = "refresh-needed"
                            elif any(r["behind"] for r in latest):
                                result["disposition"] = "source-equivalent-pinned"
                            else:
                                result["disposition"] = "refreshed"
                except (DirectoryLockBusy, FreshnessDeferred) as exc:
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
                "repositories": [], "builds": []}
