"""Fail-closed lease, build-epoch, and integration controller for ADR-008."""

from __future__ import annotations

import hashlib
from contextlib import ExitStack
import os
import random
import time
import shlex
import shutil
import subprocess
import sys
import tempfile
import tomllib
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterable

from .upgrade_gate import Gate, controller_authorized, admission_mutation_started
from .admission import NumberIneligible

from .state import (
    SCHEMA_VERSION,
    Inventory,
    DirectoryLockBusy,
    SlotError,
    atomic_json,
    atomic_write,
    canonical_digest,
    directory_lock,
    exclusive_json,
    heavy_lock,
    HeavyChildInterrupted,
    now_iso,
    process_matches,
    process_start_signature,
    read_json,
    run_heavy,
    token_hash,
)


def _run(
    command: list[str],
    *,
    cwd: Path,
    check: bool = True,
    capture: bool = True,
    timeout: float | None = None,
    env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    result = subprocess.run(
        command,
        cwd=cwd,
        check=False,
        text=True,
        capture_output=capture,
        **({"timeout": timeout} if timeout is not None else {}),
        **({"env": env} if env is not None else {}),
    )
    if check and result.returncode:
        detail = (result.stderr or result.stdout or "command failed").strip()
        raise SlotError(f"{' '.join(command)} failed in {cwd}: {detail}")
    return result


def _git(cwd: Path, *args: str, check: bool = True) -> str:
    return _run(["git", *args], cwd=cwd, check=check).stdout.strip()


class Controller:
    def __init__(self, inventory: Inventory | None = None, *, create_state: bool = True):
        self.inventory = inventory or Inventory.load()
        if create_state:
            self.inventory.state_root.mkdir(parents=True, exist_ok=True)

    @property
    def repo(self) -> Path:
        return self.inventory.repo_root

    def _slot_lock(self, number: int):
        return directory_lock(
            self.inventory.state_root / "locks" / f"wt{number}.lock",
            purpose=f"slot wt{number} operation",
        )

    def _primary_sha(self, ref: str) -> str:
        return _git(self.repo, "rev-parse", "--verify", f"{ref}^{{commit}}")

    def _dependency_primary_sha(self) -> str | None:
        paired = self.inventory.paired_inventory()
        if paired is None:
            return None
        configured = self.inventory.raw["paired_dependency"]
        dependency_ref = str(configured.get("base_ref", "main"))
        expected_root = paired.repo_root / "lean"
        actual_root = self.inventory.primary_dependency_lean_root()
        if actual_root != expected_root.resolve():
            raise SlotError(
                "primary downstream dependency path mismatch: "
                f"{actual_root} != {expected_root.resolve()}"
            )
        self._assert_lake_dependency_path(self.repo / "lean", "path_from_primary_lean")
        dependency_sha = _git(
            paired.repo_root, "rev-parse", "--verify", f"{dependency_ref}^{{commit}}"
        )
        actual_head = _git(paired.repo_root, "rev-parse", "HEAD")
        if actual_head != dependency_sha:
            raise SlotError(
                "downstream dependency primary checkout is not on its configured base: "
                f"{actual_head} != {dependency_sha}"
            )
        dirty = self._dirty(paired.repo_root)
        if dirty:
            raise SlotError(
                "downstream dependency primary checkout is dirty: "
                + ", ".join(dirty[:8])
            )
        return dependency_sha

    def _assert_lake_dependency_path(self, lean_root: Path, path_key: str) -> None:
        configured = self.inventory.raw.get("paired_dependency")
        if configured is None:
            return
        dependency_name = str(configured.get("lake_dependency_name", ""))
        if not dependency_name:
            raise SlotError("paired_dependency.lake_dependency_name is required")
        lakefile = lean_root / "lakefile.toml"
        try:
            parsed = tomllib.loads(lakefile.read_text(encoding="utf-8"))
        except (OSError, tomllib.TOMLDecodeError) as exc:
            raise SlotError(
                f"could not inspect paired Lake dependency in {lakefile}: {exc}"
            ) from exc
        requirements = parsed.get("require", [])
        if not isinstance(requirements, list):
            raise SlotError(f"invalid Lake requirements in {lakefile}")
        matches = [
            item
            for item in requirements
            if isinstance(item, dict) and str(item.get("name", "")) == dependency_name
        ]
        if len(matches) != 1 or "path" not in matches[0]:
            raise SlotError(
                f"expected exactly one path dependency {dependency_name!r} in {lakefile}"
            )
        declared = Path(os.path.normpath(str(matches[0]["path"])))
        expected = Path(os.path.normpath(str(configured.get(path_key, ""))))
        if not str(expected) or declared != expected:
            raise SlotError(
                f"Lake dependency path mismatch in {lakefile}: {declared} != {expected}"
            )

    def _paired_dependency_heads(
        self,
        number: int,
        expected_sha: str | None = None,
        *,
        require_primary_match: bool = True,
        skip_dirty: bool = False,
    ) -> tuple[str | None, str | None]:
        paired = self.inventory.paired_inventory()
        if paired is None:
            return None, None
        paired_controller = Controller(paired, create_state=False)
        worktree, _ = paired_controller._assert_worktree_identity(number)
        actual_root = self.inventory.paired_dependency_lean_root(number)
        expected_root = paired.lean_root(number).resolve()
        if actual_root != expected_root:
            raise SlotError(
                f"paired dependency path mismatch for wt{number}: "
                f"{actual_root} != {expected_root}"
            )
        self._assert_lake_dependency_path(
            self.inventory.lean_root(number), "path_from_slot_lean"
        )
        dirty = paired_controller._dirty(worktree)
        if dirty:
            error = NumberIneligible if skip_dirty else SlotError
            raise error(
                f"paired dependency wt{number} is dirty: {', '.join(dirty[:8])}"
            )
        current_primary_sha = (
            self._dependency_primary_sha()
            if require_primary_match or expected_sha is None
            else None
        )
        dependency_sha = expected_sha or current_primary_sha
        assert dependency_sha is not None
        if expected_sha is not None and current_primary_sha not in {None, expected_sha}:
            raise SlotError(
                f"paired dependency base advanced for wt{number}: "
                f"{current_primary_sha} != {expected_sha}"
            )
        head = _git(worktree, "rev-parse", "HEAD")
        return dependency_sha, head

    def _assert_paired_dependency(
        self, number: int, expected_sha: str | None = None, *,
        require_primary_match: bool = True,
    ) -> str | None:
        dependency_sha, head = self._paired_dependency_heads(
            number, expected_sha, require_primary_match=require_primary_match
        )
        if head != dependency_sha:
            raise SlotError(
                f"paired dependency wt{number} is not pinned: {head} != {dependency_sha}"
            )
        return dependency_sha

    def _peer_prepare_plan(self, number: int, base_sha: str,
                           snapshot: dict[str, Any] | None, *,
                           expected_plan: dict[str, Any] | None = None,
                           advanced: bool = False, remote: bool = False
                           ) -> dict[str, Any]:
        """Qualify only a clean registered stale public peer of the exact published pair."""
        from .freshness import managed, verify_admission, _verify_remote_main
        paired = self.inventory.paired_inventory()
        if (not self.inventory.is_paired_downstream() or paired is None
                or not managed(self)
                or paired.idle_backend_expected()
                or not snapshot or snapshot.get("disposition") not in {"current", "refreshed"}):
            raise SlotError(f"paired dependency wt{number} is not pinned; no qualified peer preparation")
        pin, head = self._paired_dependency_heads(number, snapshot.get("public_dependency_sha"))
        peer = Controller(paired, create_state=False)
        observed = {r["repo_role"]: r for r in snapshot["observed_repositories"]}
        if (len(snapshot["observed_repositories"]) != 2 or
                set(observed) != {paired.repo_role, self.inventory.repo_role} or
                any(r["primary_sha"] != r["upstream_sha"] for r in observed.values()) or
                observed["public"]["primary_sha"] != pin):
            raise SlotError("peer preparation requires exact published paired primaries")
        verify_admission(self, snapshot, base_sha=base_sha, public_dependency_sha=pin)
        epoch = peer._matching_epoch(pin)
        wt, _ = peer._assert_worktree_identity(number)
        if (_git(wt, "rev-parse", "--path-format=absolute", "--git-common-dir") !=
                _git(peer.repo, "rev-parse", "--path-format=absolute", "--git-common-dir")
                or _run(["git", "merge-base", "--is-ancestor", head, pin],
                        cwd=wt, check=False).returncode):
            raise SlotError("peer preparation requires a registered clean public ancestor")
        # The configured branch/root must also occur in Git's actual worktree registry.
        registry = subprocess.run(["git", "worktree", "list", "--porcelain", "-z"],
                                  cwd=peer.repo, capture_output=True, check=True).stdout
        if b"worktree " + os.fsencode(wt) not in registry.split(b"\0"):
            raise SlotError("peer preparation requires a registered public worktree")
        cache = peer.repo / peer.inventory.raw["build"]["cwd"] / ".lake"
        if not cache.is_dir() or not (cache / "build").exists():
            raise SlotError("peer preparation requires qualified authoritative public cache")
        plan = {"old_head": head, "public_epoch": epoch["epoch_id"]}
        if expected_plan is not None:
            if (set(expected_plan) != {"old_head", "public_epoch"}
                    or expected_plan["public_epoch"] != epoch["epoch_id"]
                    or head != (pin if advanced else expected_plan["old_head"])):
                raise SlotError("public peer or epoch changed after acquisition")
            plan = expected_plan
        if not os.environ.get("LEAN_SLOT_SKIP_SUPERVISOR"):
            from .supervisor import Supervisor
            supervisor = Supervisor(paired)
            supervisor._assert_backend_owned_or_stopped(number)
            if supervisor.process_state("backend", number) != "down":
                raise SlotError("public peer backend must already be idle")
        if remote:
            _verify_remote_main(peer, pin)
            _verify_remote_main(self, base_sha)
            verify_admission(self, snapshot, base_sha=base_sha, public_dependency_sha=pin)
        return plan

    def _branch(self, path: Path) -> str:
        branch = _git(path, "branch", "--show-current")
        if not branch:
            raise SlotError(f"detached HEAD is not permitted: {path}")
        return branch

    def _dirty(self, path: Path) -> list[str]:
        return [
            line for line in _git(path, "status", "--porcelain=v1").splitlines() if line
        ]

    def _assert_worktree_identity(self, number: int) -> tuple[Path, dict[str, Any]]:
        slot = self.inventory.slot(number)
        worktree = self.inventory.worktree(number)
        if not worktree.is_dir():
            raise SlotError(f"configured worktree is missing: {worktree}")
        top = Path(_git(worktree, "rev-parse", "--show-toplevel")).resolve()
        if top != worktree:
            raise SlotError(
                f"worktree root mismatch for wt{number}: {top} != {worktree}"
            )
        if self._branch(worktree) != slot["branch"]:
            raise SlotError(
                f"branch mismatch for wt{number}: expected {slot['branch']!r}, "
                f"found {self._branch(worktree)!r}"
            )
        return worktree, slot

    def _owner(self) -> dict[str, Any]:
        raw = os.environ.get("LEAN_SLOT_OWNER_PID")
        if raw:
            pid = int(raw)
            return {
                "owner_kind": "process",
                "owner_pid": pid,
                "owner_signature": process_start_signature(pid),
            }
        # A slot lease outlives any one CLI invocation, so the owner must be the driving
        # session, not the shell that happened to run `acquire`. `LEAN_SLOT_OWNER_SESSION`
        # is the product-neutral override (S-J); the client variables follow it so neither
        # product needs an explicit export.
        for variable in (
            "LEAN_SLOT_OWNER_SESSION",
            "CODEX_THREAD_ID",
            "CLAUDE_CODE_SESSION_ID",
        ):
            session_id = os.environ.get(variable)
            if session_id:
                return {
                    "owner_kind": "session",
                    "owner_session_hash": hashlib.sha256(
                        session_id.encode()
                    ).hexdigest(),
                }
        pid = os.getppid()
        return {
            "owner_kind": "process",
            "owner_pid": pid,
            "owner_signature": process_start_signature(pid),
        }

    def _lease_for_command(
        self, number: int, *, states: Iterable[str] | None = None
    ) -> dict[str, Any]:
        lease = self.inventory.lease(number)
        assert lease is not None
        expected_path = str(self.inventory.worktree(number))
        if lease.get("repo_role") != self.inventory.repo_role:
            raise SlotError(f"repository-role mismatch for wt{number}")
        if lease.get("worktree") != expected_path:
            raise SlotError(f"worktree mismatch for wt{number}")
        if self.inventory.paired_inventory() is not None and not lease.get(
            "public_dependency_sha"
        ):
            raise SlotError(
                f"downstream lease for wt{number} lacks a public dependency SHA"
            )
        auth_mode = self.inventory.client_auth_mode
        if lease.get("client_auth") != auth_mode:
            raise SlotError(f"client-auth mode mismatch for wt{number}")
        if auth_mode == "bearer":
            client = str(lease.get("client", ""))
            current_hash = token_hash(self.inventory.token(client, create=False))
            if lease.get("token_hash") != current_hash:
                raise SlotError(f"session token mismatch for wt{number}")
        current_owner = self._owner()
        if lease.get("owner_kind") != current_owner.get("owner_kind"):
            raise SlotError(f"owner identity kind mismatch for wt{number}")
        if lease.get("owner_kind") == "session" and lease.get(
            "owner_session_hash"
        ) != current_owner.get("owner_session_hash"):
            raise SlotError(f"Codex session owner mismatch for wt{number}")
        if lease.get("owner_kind") == "process" and (
            lease.get("owner_pid") != current_owner.get("owner_pid")
            or lease.get("owner_signature") != current_owner.get("owner_signature")
        ):
            raise SlotError(f"process owner mismatch for wt{number}")
        if states is not None and lease.get("state") not in set(states):
            raise SlotError(
                f"wt{number} is {lease.get('state')}, expected one of {sorted(set(states))}"
            )
        return lease

    def _quarantine(
        self,
        number: int,
        lease: dict[str, Any],
        reason: str,
        *,
        create: bool = False,
    ) -> None:
        lease["state"] = "QUARANTINED"
        lease["quarantine_reason"] = reason
        lease["quarantined_at"] = now_iso()
        if create:
            admission_mutation_started()
            exclusive_json(self.inventory.lease_path(number), lease)
        else:
            # Quarantining is the CONTROLLER acting, not the owner reporting in. Refreshing
            # the heartbeat here would reset the staleness clock `reclaim` reads, so a failed
            # reclaim would make the next one fail too — forever.
            self.inventory.save_lease(number, lease, touch_heartbeat=False)

    def publication_pending_path(self) -> Path:
        """Optional managed publisher intent, serialized with acquisition.

        The publisher records an opaque identity before an upstream write
        and clears it only after a verified outcome and tracking refresh.
        """
        return self.inventory.state_root / "publication-pending.json"

    @staticmethod
    def publication_pending(path: Path) -> bool:
        try:
            path.lstat()
        except FileNotFoundError:
            return False
        except OSError as exc:
            raise SlotError("cannot establish upstream publication status") from exc
        return True

    @controller_authorized("admission", slot=True)
    def acquire(self, number: int, *, client: str, base_ref: str,
                allow_pinned: bool = False, team: str | None = None,
                _ticket: dict[str, Any] | None = None,
                _flexible: bool = False) -> dict[str, Any]:
        from .freshness import admission_snapshot, managed, verify_admission
        from .admission import Admission, AdmissionDeferred, label

        admission = Admission(self.inventory)
        team = label(team or os.environ.get("LEAN_SLOT_TEAM") or client, "team")

        snapshot = None
        if managed(self):
            if base_ref != "main":
                raise SlotError("managed freshness admission requires canonical --base-ref main")
            snapshot = admission_snapshot(self, allow_pinned=allow_pinned)
        with ExitStack() as stack:
            if snapshot is not None:
                if snapshot["disposition"] != "explicit-pinned":
                    # Keep other controlled upstream observations from changing
                    # paired fetched refs before current-snapshot publication.
                    stack.enter_context(self._freshness_lock())
                # Exclude concurrent absorb/build between observation and lease
                # publication. Nonblocking conflicts never create a lease.
                stack.enter_context(self._integration_lock())
                # The sender can time out before the upstream write completes.
                # Recheck under lock even for preexisting or pinned observations.
                if self.publication_pending(self.publication_pending_path()):
                    raise SlotError("upstream publication unresolved; reconcile before new admission")
            stack.enter_context(self._slot_lock(number))
            if snapshot is not None:
                stack.enter_context(self._authoritative_build_lock())
            if self.inventory.lease(number, required=False) is not None:
                if _ticket is not None:
                    raise AdmissionDeferred(f"wt{number} became leased")
                existing = self.inventory.lease(number)
                raise SlotError(
                    f"wt{number} is already leased by {existing.get('client')} "
                    f"in state {existing.get('state')}"
                )
            worktree, slot = self._assert_worktree_identity(number)
            base_sha = self._primary_sha(base_ref)
            # Only initial, number-specific eligibility failures can rematch.
            # Never infer eligibility from an exception in peer preparation.
            flexible = _flexible and _ticket is not None
            try:
                public_dependency_sha, peer_head = self._paired_dependency_heads(
                    number, skip_dirty=flexible)
            except NumberIneligible:
                if snapshot is not None:
                    verify_admission(self, snapshot, base_sha=base_sha,
                                     public_dependency_sha=self._dependency_primary_sha())
                raise
            peer_plan = None
            if peer_head != public_dependency_sha:
                if (flexible and snapshot is not None
                        and snapshot["disposition"] in {"source-equivalent-pinned", "explicit-pinned"}):
                    verify_admission(self, snapshot, base_sha=base_sha,
                                     public_dependency_sha=public_dependency_sha)
                    raise NumberIneligible(
                        f"paired dependency wt{number} is not pinned; no qualified peer preparation")
                peer_plan = self._peer_prepare_plan(number, base_sha, snapshot, remote=True)
            if snapshot is not None:
                verify_admission(self, snapshot, base_sha=base_sha,
                                 public_dependency_sha=public_dependency_sha)
                # A known exact-parent handback needs the already leased batch
                # to finish, rather than replenishing it with new active peers.
                # Do not change ordinary doc-equivalent or current admissions.
                from .freshness import exact_equivalent_parent
                if (self.inventory.repo_role == "public"
                        and snapshot["disposition"] == "source-equivalent-pinned"
                        and snapshot["upstream_sha"]
                        and exact_equivalent_parent(self, base_sha, snapshot["upstream_sha"])
                        and any((peer := self.inventory.lease(n, required=False))
                                and peer["state"] == "READY_TO_ABSORB"
                                for n in (1, 2, 3) if n != number)):
                    raise AdmissionDeferred("exact READY parent handback pending; retry admission after current batch")
            dirty = self._dirty(worktree)
            if flexible and dirty:
                raise NumberIneligible(f"wt{number} worktree is dirty: {', '.join(dirty[:8])}")
            owner = self._owner()
            lease: dict[str, Any] = {
                "schema_version": SCHEMA_VERSION,
                "slot": number,
                "repo_role": self.inventory.repo_role,
                "client": client,
                "client_auth": self.inventory.client_auth_mode,
                "base_ref": base_ref,
                "base_sha": base_sha,
                "worktree": str(worktree),
                "branch": slot["branch"],
                "endpoint": slot["endpoint_name"],
                "state": "ACQUIRED",
                "acquired_at": now_iso(),
                "heartbeat_at": now_iso(),
                **owner,
            }
            if snapshot is not None:
                lease["freshness_admission"] = snapshot
            if self.inventory.client_auth_mode == "bearer":
                lease["token_hash"] = token_hash(self.inventory.token(client))
            if public_dependency_sha is not None:
                lease["public_dependency_sha"] = public_dependency_sha
            if peer_plan is not None:
                lease["peer_prepare"] = peer_plan
            reason = None
            if dirty:
                reason = f"worktree is dirty: {', '.join(dirty[:8])}"
            else:
                ahead = int(_git(worktree, "rev-list", "--count", f"{base_sha}..HEAD"))
                ancestor = (
                    _run(
                        ["git", "merge-base", "--is-ancestor", "HEAD", base_sha],
                        cwd=worktree,
                        check=False,
                    ).returncode
                    == 0
                )
                if ahead or not ancestor:
                    reason = (
                        f"worktree has {ahead} unabsorbed commit(s) or divergent ancestry "
                        f"relative to {base_ref}"
                    )
            # Existing slot/freshness authority still protects the observations.
            # Do not hold the admission flock over Git or freshness work.
            # Authorize immediately before the *first* actual lease publication,
            # including quarantine: ineligible callers cannot create a lease.
            admission_state = stack.enter_context(admission.locked())
            stamp = admission.authorize(admission_state, number, team=team,
                                        client=client, owner=owner, ticket=_ticket)
            if reason is not None:
                admission.check_ticket_live(_ticket)
                admission_mutation_started()
                self._quarantine(number, lease, reason, create=True)
                raise SlotError(f"wt{number} quarantined; {reason}")
            lease["admission"] = stamp
            admission.check_ticket_live(_ticket)
            admission_mutation_started()
            exclusive_json(self.inventory.lease_path(number), lease)
            admission.granted(admission_state, stamp, _ticket)
            return lease

    def acquire_wait(self, *, client: str, base_ref: str, team: str,
                     slots: tuple[int, ...] = (1, 2, 3),
                     wait_seconds: float = 300.0, request_id: str | None = None,
                     allow_pinned: bool = False) -> dict[str, Any]:
        """Wait for one compatible slot; never reserve or preempt an active lease."""
        from .admission import Admission, AdmissionDeferred
        from .freshness import managed

        # Reject invalid role/base/slot claims before they enter shared demand.
        if managed(self) and base_ref != "main":
            raise SlotError("managed freshness admission requires canonical --base-ref main")
        self._primary_sha(base_ref)
        for number in slots:
            self.inventory.slot(number)
        gate = Gate(self.inventory)
        gate.check("admission")
        admission = Admission(self.inventory)
        ticket = admission.enqueue(team=team, client=client, owner=self._owner(),
                                   slots=slots, wait_seconds=wait_seconds,
                                   request_id=request_id)
        delay = 0.15
        admitted = False
        rejected = None
        try:
            while time.monotonic() < ticket["deadline"]:
                gate.check("admission")
                try:
                    if rejected is not None:
                        ticket = admission.exclude(ticket, rejected)
                        rejected = None
                    selected = admission.selection(ticket)
                    if selected is not None:
                        try:
                            lease = self.acquire(selected, client=client, base_ref=base_ref,
                                                 allow_pinned=allow_pinned, team=team,
                                                 _ticket=ticket, _flexible=len(slots) > 1)
                        except NumberIneligible:
                            if len(ticket["slots"]) == 1:
                                raise
                            rejected = selected
                            continue
                        admitted = True
                        return lease
                except (AdmissionDeferred, DirectoryLockBusy):
                    pass
                remaining = ticket["deadline"] - time.monotonic()
                if remaining > 0:
                    time.sleep(min(remaining, delay + random.uniform(0, delay / 2)))
                delay = min(2.0, delay * 2)
            raise AdmissionDeferred("timed out waiting for compatible Lean slot")
        finally:
            if not admitted:
                admission.cancel(ticket)

    def _fingerprint(
        self,
        commit_sha: str | None = None,
        *,
        public_dependency_sha: str | None = None,
    ) -> dict[str, Any]:
        commit = commit_sha or _git(self.repo, "rev-parse", "HEAD")
        files: dict[str, str] = {}
        for configured in self.inventory.raw["build"]["fingerprint_files"]:
            result = _run(
                ["git", "show", f"{commit}:{configured}"],
                cwd=self.repo,
                check=False,
            )
            if result.returncode:
                raise SlotError(
                    f"build fingerprint input is missing from {commit}: {configured}"
                )
            files[configured] = hashlib.sha256(result.stdout.encode()).hexdigest()
        fingerprint: dict[str, Any] = {
            "schema_version": SCHEMA_VERSION,
            "repo_role": self.inventory.repo_role,
            "commit_sha": commit,
            "files": files,
        }
        current_dependency_sha = self._dependency_primary_sha()
        if current_dependency_sha is not None:
            if (
                public_dependency_sha is not None
                and current_dependency_sha != public_dependency_sha
            ):
                raise SlotError(
                    "downstream public dependency advanced after lease acquisition: "
                    f"{current_dependency_sha} != {public_dependency_sha}"
                )
            fingerprint["public_dependency_sha"] = current_dependency_sha
        fingerprint["digest"] = canonical_digest(fingerprint)
        return fingerprint

    def _matching_epoch(
        self, commit_sha: str, *, public_dependency_sha: str | None = None
    ) -> dict[str, Any]:
        path = self.inventory.epoch_path()
        epoch = read_json(path)
        expected = self._fingerprint(
            commit_sha, public_dependency_sha=public_dependency_sha
        )
        if epoch.get("fingerprint") != expected:
            raise SlotError(
                "no successful-build epoch matches the acquired commit and dependency fingerprint; "
                "run slotctl build from the primary checkout"
            )
        return epoch

    def _freshness_lock(self):
        return directory_lock(
            self.inventory.state_root / "locks" / "freshness.lock",
            purpose="paired upstream freshness",
        )

    def _integration_lock(self):
        return directory_lock(
            self.inventory.state_root / "locks" / "integration.lock",
            purpose="serialized slot integration",
        )

    def _authoritative_build_lock(self):
        return directory_lock(
            self.inventory.state_root / "locks" / "authoritative-build.lock",
            purpose="authoritative Lean build",
        )

    @controller_authorized("build")
    def build(self) -> dict[str, Any]:
        with self._authoritative_build_lock(), heavy_lock():
            for number in (1, 2, 3):
                lease = self.inventory.lease(number, required=False)
                if (lease and lease.get("repo_role") == self.inventory.repo_role
                        and lease["state"] in {"ACTIVE", "READY_TO_ABSORB", "HANDING_BACK"}):
                    raise SlotError(f"build would replace the prepared epoch of wt{number}")
            return self._build_locked()

    def _build_locked(self) -> dict[str, Any]:
        """Authoritative gate; caller holds both build and heavy admission locks."""
        top = Path(_git(self.repo, "rev-parse", "--show-toplevel")).resolve()
        if top != self.repo:
            raise SlotError(
                "authoritative build must run from the configured primary checkout"
            )
        dirty = self._dirty(self.repo)
        if dirty:
            raise SlotError(
                "authoritative build requires a clean committed primary checkout: "
                + ", ".join(dirty[:8])
            )
        command = [str(item) for item in self.inventory.raw["build"]["command"]]
        cwd = self.repo / self.inventory.raw["build"]["cwd"]
        result = run_heavy(command, cwd=cwd, capture_output=True)
        if result.returncode:
            raise SlotError(
                f"authoritative build failed ({result.returncode}): "
                f"{(result.stderr or result.stdout).strip()}"
            )
        fingerprint = self._fingerprint()
        epoch = {
            "schema_version": SCHEMA_VERSION,
            "repo_role": self.inventory.repo_role,
            "published_at": now_iso(),
            "fingerprint": fingerprint,
            "build_command": command,
        }
        epoch["epoch_id"] = canonical_digest(epoch)
        atomic_json(self.inventory.epoch_path(), epoch)
        return epoch

    def _lake_source(self) -> Path:
        source = self.repo / self.inventory.raw["build"]["cwd"] / ".lake"
        if not source.is_dir() or not (source / "build").exists():
            raise SlotError(f"authoritative Lake cache is missing or unbuilt: {source}")
        return source

    def _replace_lake(self, number: int) -> None:
        source = self._lake_source()
        destination = self.inventory.lean_root(number) / ".lake"
        parent = destination.parent
        temporary = Path(tempfile.mkdtemp(prefix=".lake.slotctl.", dir=parent))
        backup = parent / f".lake.slotctl.backup.{os.getpid()}"
        preserve_temporary = False
        try:
            shutil.rmtree(temporary)
            clone = run_heavy(
                ["cp", "-c", "-R", str(source), str(temporary)],
                capture_output=True,
            )
            if clone.returncode:
                if temporary.exists():
                    shutil.rmtree(temporary)
                shutil.copytree(source, temporary, symlinks=True)
            if backup.exists():
                raise SlotError(
                    f"stale Lake backup requires manual inspection: {backup}"
                )
            if destination.exists():
                os.replace(destination, backup)
            os.replace(temporary, destination)
            if backup.exists():
                shutil.rmtree(backup)
        except (HeavyChildInterrupted, KeyboardInterrupt, SystemExit):
            # A copy descendant may still use this staging directory.
            # Leave it for the same explicit quiescence/recovery audit as
            # the heavy admission; do not delete files under a live process.
            preserve_temporary = True
            raise
        except Exception:
            if not destination.exists() and backup.exists():
                os.replace(backup, destination)
            raise
        finally:
            if not preserve_temporary and temporary.exists():
                shutil.rmtree(temporary)

    def _prepare_inputs(
        self, number: int, lease: dict[str, Any]
    ) -> tuple[Path, str, dict[str, Any]]:
        worktree, _ = self._assert_worktree_identity(number)
        if self._dirty(worktree):
            self._quarantine(number, lease, "worktree became dirty before prepare")
            raise SlotError(f"wt{number} quarantined; worktree became dirty before prepare")
        current_base = self._primary_sha(str(lease["base_ref"]))
        if current_base != lease["base_sha"]:
            self._quarantine(number, lease, "base ref advanced after acquisition")
            raise SlotError(f"wt{number} quarantined; base ref advanced after acquisition")
        if _run(["git", "merge-base", "--is-ancestor", "HEAD", current_base],
                cwd=worktree, check=False).returncode != 0:
            self._quarantine(number, lease, "worktree has unabsorbed or divergent commits before prepare")
            raise SlotError(f"wt{number} quarantined; worktree has unabsorbed or divergent commits before prepare")
        public_dependency_sha = lease.get("public_dependency_sha")
        if lease.get("peer_prepare") is not None:
            self._peer_prepare_plan(number, current_base, lease.get("freshness_admission"),
                                    expected_plan=lease["peer_prepare"])
        else:
            self._assert_paired_dependency(number, public_dependency_sha)
        epoch = self._matching_epoch(current_base, public_dependency_sha=public_dependency_sha)
        return worktree, current_base, epoch

    def prepare(self, number: int) -> dict[str, Any]:
        with self._slot_lock(number):
            lease = self._lease_for_command(number, states={"ACQUIRED"})
            self._prepare_inputs(number, lease)
            from .supervisor import Supervisor

            supervisor = Supervisor(self.inventory)
            paired_inventory = self.inventory.paired_inventory()
            admitted = False
            preparing = False
            try:
                # Acquire the shared lifecycle before publishing PREPARING or
                # mutating a branch/cache/backend. Lock the authoritative cache
                # too, so a build cannot mutate it under the still-old epoch.
                # Exclude integration before it can advance the primary and
                # then contend on its build. All lock acquisitions are
                # nonblocking, including the inverse slot/integration order.
                # Hold all exclusions through ACTIVE publication.
                with (self._integration_lock(), supervisor.lifecycle(),
                      self._authoritative_build_lock(), heavy_lock()):
                    admitted = True
                    worktree, current_base, epoch = self._prepare_inputs(number, lease)
                    peer_plan = lease.get("peer_prepare")
                    paired_supervisor = Supervisor(paired_inventory) if paired_inventory is not None else None
                    if peer_plan is not None:
                        self._peer_prepare_plan(number, current_base, lease["freshness_admission"],
                                                expected_plan=peer_plan, remote=True)
                    preparing = True
                    lease["state"] = "PREPARING"
                    self.inventory.save_lease(number, lease)

                    def normalize_peer() -> None:
                        if peer_plan is None:
                            return
                        peer = Controller(paired_inventory)
                        wt, _ = peer._assert_worktree_identity(number)
                        # Complete the cache copy BEFORE advancing the peer HEAD.
                        # A failed copy leaves the old pin, never a false current pin.
                        peer._replace_lake(number)
                        self._peer_prepare_plan(number, current_base, lease["freshness_admission"],
                                                expected_plan=peer_plan, remote=True)
                        _git(wt, "merge", "--ff-only", "--no-overwrite-ignore", lease["public_dependency_sha"])
                        self._peer_prepare_plan(number, current_base, lease["freshness_admission"],
                                                expected_plan=peer_plan, advanced=True)

                    def publish_active() -> None:
                        # An epoch or base moving during cache replacement must
                        # not be mistaken for the one actually copied.
                        new_epoch = self._matching_epoch(
                            current_base, public_dependency_sha=lease.get("public_dependency_sha")
                        )
                        self._assert_paired_dependency(number, lease.get("public_dependency_sha"))
                        if (new_epoch["epoch_id"] != epoch["epoch_id"]
                                or self._primary_sha(str(lease["base_ref"])) != current_base
                                or _git(worktree, "rev-parse", "HEAD") != current_base
                                or self._dirty(worktree)):
                            raise SlotError("base, epoch or worktree changed during prepare")
                        if peer_plan is not None:
                            self._peer_prepare_plan(number, current_base, lease["freshness_admission"],
                                                    expected_plan=peer_plan, advanced=True, remote=True)
                            lease.pop("peer_prepare")
                        lease["state"] = "ACTIVE"
                        lease["prepared_epoch"] = epoch["epoch_id"]
                        lease["prepared_at"] = now_iso()
                        self.inventory.save_lease(number, lease)

                    if os.environ.get("LEAN_SLOT_SKIP_SUPERVISOR"):
                        normalize_peer()
                        _git(worktree, "merge", "--ff-only", "--no-overwrite-ignore", current_base)
                        self._replace_lake(number)
                        publish_active()
                    elif paired_inventory is not None:
                        with supervisor._activating_from_unlocked(
                            number, paired_supervisor, on_healthy=publish_active
                        ):
                            normalize_peer()
                            _git(worktree, "merge", "--ff-only", "--no-overwrite-ignore", current_base)
                            self._replace_lake(number)
                    else:
                        with supervisor._paused_backend_unlocked(number, on_healthy=publish_active):
                            _git(worktree, "merge", "--ff-only", "--no-overwrite-ignore", current_base)
                            self._replace_lake(number)
            except DirectoryLockBusy as exc:
                if not admitted:
                    raise DirectoryLockBusy(
                        f"{exc}; wt{number} remains ACQUIRED; retry prepare as the same owner"
                    ) from exc
                # A contention-like error after admission is not evidence that
                # no mutation occurred. It must fail closed like any other fault.
                self._quarantine(number, lease, f"prepare failed: {exc}")
                raise SlotError(f"wt{number} quarantined; prepare failed: {exc}") from exc
            except Exception as exc:
                if preparing or not admitted:
                    self._quarantine(number, lease, f"prepare failed: {exc}")
                raise
            return lease

    def ready(self, number: int, *, local_integration: bool = False) -> dict[str, Any]:
        with self._slot_lock(number):
            lease = self._lease_for_command(number, states={"ACTIVE"})
            worktree, _ = self._assert_worktree_identity(number)
            try:
                self._assert_paired_dependency(
                    number, lease.get("public_dependency_sha")
                )
            except SlotError as exc:
                self._quarantine(number, lease, str(exc))
                raise
            dirty = self._dirty(worktree)
            if dirty:
                self._quarantine(
                    number, lease, f"ready requires a clean commit: {dirty[:8]}"
                )
                raise SlotError(
                    f"wt{number} quarantined; ready requires a clean committed worktree"
                )
            commits = int(
                _git(worktree, "rev-list", "--count", f"{lease['base_sha']}..HEAD")
            )
            base_is_ancestor = (
                _run(
                    [
                        "git",
                        "merge-base",
                        "--is-ancestor",
                        str(lease["base_sha"]),
                        "HEAD",
                    ],
                    cwd=worktree,
                    check=False,
                ).returncode
                == 0
            )
            if commits < 1 or not base_is_ancestor:
                raise SlotError(
                    f"wt{number} has no committed changes; use release for a no-change task"
                )
            lease["state"] = "READY_TO_ABSORB"
            lease["ready_head"] = _git(worktree, "rev-parse", "HEAD")
            lease["local_integration"] = local_integration
            self.inventory.save_lease(number, lease)
            return lease

    @controller_authorized("handback", slot=True)
    def handback(self, number: int) -> dict[str, Any]:
        from .handback import finish_locked

        with self._integration_lock(), self._slot_lock(number):
            lease = self._lease_for_command(number, states={"READY_TO_ABSORB", "HANDING_BACK"})
            return finish_locked(self, number, lease)

    @controller_authorized("observe")
    def pending(self) -> dict[str, Any]:
        from .handback import pending

        return pending(self)

    def heartbeat(self, number: int) -> dict[str, Any]:
        with self._slot_lock(number):
            lease = self._lease_for_command(
                number,
                states={"ACQUIRED", "PREPARING", "ACTIVE", "READY_TO_ABSORB"},
            )
            self.inventory.save_lease(number, lease)
            return lease

    def release(self, number: int) -> None:
        with self._slot_lock(number):
            lease = self._lease_for_command(
                number, states={"ACQUIRED", "ACTIVE", "QUARANTINED"}
            )
            worktree, _ = self._assert_worktree_identity(number)
            dirty = self._dirty(worktree)
            try:
                self._assert_release_dependency(number, lease)
            except SlotError as exc:
                self._quarantine(number, lease, str(exc))
                raise
            absorbed, why = self._is_absorbed(worktree, lease)
            if dirty or not absorbed:
                reason = (
                    "release refused: dirty files remain"
                    if dirty
                    else f"release refused: {why}"
                )
                self._quarantine(number, lease, reason)
                raise SlotError(f"wt{number} quarantined; {reason}")
            try:
                self._restore_paired_backend(number)
            except Exception as exc:
                self._quarantine(number, lease, f"counterpart restore failed: {exc}")
                raise
            self.inventory.lease_path(number).unlink()
            self._reconcile_backend(number)

    def _assert_release_dependency(self, number: int, lease: dict[str, Any]) -> None:
        expected = lease.get("public_dependency_sha")
        plan = lease.get("peer_prepare")
        if lease["state"] == "ACQUIRED" and plan:
            # PREPARING is durably recorded before any peer/cache mutation.
            # Only an untouched ACQUIRED reservation can cancel/reclaim on
            # the recorded old peer, never a quarantined or partially prepared one.
            paired = self.inventory.paired_inventory()
            if (paired is None or paired.repo_role != "public"
                    or paired.idle_backend_expected()
                    or not self.inventory.is_paired_downstream()
                    or not isinstance(plan, dict)
                    or set(plan) != {"old_head", "public_epoch"}
                    or not plan["old_head"] or plan["old_head"] == expected):
                raise SlotError("peer preparation cancellation requires untouched leased public peer")
            expected = plan["old_head"]
        self._assert_paired_dependency(number, expected, require_primary_match=False)

    def _is_absorbed(self, worktree: Path, lease: dict[str, Any]) -> tuple[bool, str]:
        """Would freeing this slot lose work? Returns (safe_to_free, explanation).

        The decider is **containment in the integration ref** — the branch `absorb`
        fast-forwards, so work reachable from it is preserved no matter what happens to the
        slot. The lease's recorded `base_ref` is a HINT, not the authority: ordinary hygiene
        (merge a feature branch, delete it) deletes or supersedes it, and testing only
        against it strands a slot whose commits are safely in `main` — with no controller
        verb able to free it. That is the wt2 trap, 2026-08-14.

        Fail-closed: if neither reference resolves, the answer is "not safe".
        """
        integration = str(self.inventory.raw.get("integration_ref", "main"))
        for label, ref in ((f"integration ref {integration!r}", integration),
                           (f"recorded base {lease.get('base_ref')!r}",
                            str(lease.get("base_ref", "")))):
            if not ref:
                continue
            try:
                sha = self._primary_sha(ref)
            except SlotError:
                continue  # a deleted or unresolvable ref is not evidence of loss
            if (
                _run(
                    ["git", "merge-base", "--is-ancestor", "HEAD", sha],
                    cwd=worktree,
                    check=False,
                ).returncode
                == 0
            ):
                return True, f"contained in {label}"
        return False, (
            f"not contained in the integration ref {integration!r} nor in the lease's "
            f"recorded base {lease.get('base_ref')!r} (which may no longer resolve); "
            "merge or rescue the slot's commits before freeing it"
        )

    def _reconcile_backend(self, number: int) -> None:
        """Align a slot's heavy backend with what its (now-updated) lease implies.

        Call AFTER the lease file is gone: `backend_expected` reads the lease, so a
        reconcile that runs first would still see the slot as leased.

        Under `backend_policy: "leased"` nothing else ever stops a backend, and a warm slot
        is not cheap — one holds `lake serve` + `lean --server` + `lean --worker`, measured
        at ~4.4 GB, for the lifetime of the supervisor. Under `"default"` this is a no-op.

        Reclaiming memory must never fail an exit path that has already succeeded, so a
        supervisor error here is reported and swallowed rather than raised: the lease is
        released either way, and a stray backend is a resource cost, not a correctness one.
        """
        if os.environ.get("LEAN_SLOT_SKIP_SUPERVISOR"):
            return
        from .supervisor import Supervisor

        try:
            if not self.inventory.backend_expected(number):
                Supervisor(self.inventory).stop_backend(number)
        except (SlotError, OSError) as exc:  # pragma: no cover - defensive
            print(
                f"slotctl: wt{number} released, but its backend could not be stopped "
                f"({exc}); run `slotctl supervisor start` to reconcile",
                file=sys.stderr,
            )

    def _restore_paired_backend(self, number: int) -> None:
        paired = self.inventory.paired_inventory()
        if paired is None or os.environ.get("LEAN_SLOT_SKIP_SUPERVISOR"):
            return
        from .supervisor import Supervisor

        Supervisor(self.inventory).restore_counterpart(number, Supervisor(paired))

    @controller_authorized("reclaim", slot=True)
    def reclaim(self, number: int, *, confirm_owner_gone: bool = False) -> None:
        with self._slot_lock(number):
            lease = self.inventory.lease(number)
            assert lease is not None
            if lease.get("repo_role") != self.inventory.repo_role:
                raise SlotError(
                    f"repository-role mismatch for stale reclaim of wt{number}: "
                    f"{lease.get('repo_role')} != {self.inventory.repo_role}"
                )
            if lease.get("worktree") != str(self.inventory.worktree(number)):
                raise SlotError(f"worktree mismatch for stale reclaim of wt{number}")
            heartbeat = datetime.strptime(
                str(lease["heartbeat_at"]), "%Y-%m-%dT%H:%M:%SZ"
            ).replace(tzinfo=timezone.utc)
            age = (datetime.now(timezone.utc) - heartbeat).total_seconds()
            timeout = int(self.inventory.raw.get("lease_timeout_seconds", 900))
            if age < timeout:
                # `reclaim` is for SOMEONE ELSE's dead lease. An owner holding a clean slot
                # wants `release`, which accepts QUARANTINED from the owner and needs no
                # wait — routing them here is the common wrong turn, so say so.
                raise SlotError(
                    f"wt{number} heartbeat is only {int(age)}s old; stale threshold is "
                    f"{timeout}s. If this session OWNS the lease and the worktree is clean, "
                    f"use `slotctl release --slot {number}` instead — reclaim is for a lease "
                    "whose owner is gone."
                )
            if lease.get("owner_kind") == "process":
                # Missing ps output can mean sandbox denial. A zero signal
                # verifies kernel-level absence without interrupting a process.
                pid = lease.get("owner_pid")
                if type(pid) is not int or pid <= 0:
                    raise SlotError("invalid owner process")
                try:
                    os.kill(pid, 0)
                except ProcessLookupError:
                    pass
                except (OSError, OverflowError) as exc:
                    raise SlotError("cannot verify owner process absence") from exc
                else:
                    raise SlotError(f"wt{number} owner process is still alive or PID reused")
            elif lease.get("owner_kind") == "session" and not confirm_owner_gone:
                raise SlotError(
                    f"wt{number} has a session owner; rerun with --confirm-owner-gone only after "
                    "verifying that Codex session has ended"
                )
            elif lease.get("owner_kind") not in {"process", "session"}:
                raise SlotError(f"wt{number} has an invalid owner identity")
            if lease.get("state") == "HANDING_BACK":
                from .handback import finish_locked

                with self._integration_lock():
                    finish_locked(self, number, lease)
                return
            worktree, _ = self._assert_worktree_identity(number)
            dirty = self._dirty(worktree)
            try:
                self._assert_release_dependency(number, lease)
            except SlotError as exc:
                self._quarantine(number, lease, str(exc))
                raise
            absorbed, why = self._is_absorbed(worktree, lease)
            if dirty or not absorbed:
                reason = (
                    "stale owner, but dirty files require recovery"
                    if dirty
                    else f"stale owner, and {why}"
                )
                self._quarantine(number, lease, reason)
                raise SlotError(f"wt{number} quarantined; {reason}")
            try:
                self._restore_paired_backend(number)
            except Exception as exc:
                self._quarantine(number, lease, f"counterpart restore failed: {exc}")
                raise
            self.inventory.lease_path(number).unlink()
            self._reconcile_backend(number)

    def _check_equivalent_ready_peers(self, number: int, lease: dict[str, Any],
                                      snapshot: dict[str, Any]) -> None:
        """The public exception may advance only a clean, disjoint READY batch.

        The caller holds all three slot exclusions. A peer's owner still
        performs its own ready/absorb commands; never publish or rewrite a
        peer record here. Downstream reconciliation remains single-owner.
        """
        from .freshness import _portable_archive_parts, _tree_delta

        peers = [(n, self.inventory.lease(n, required=False))
                 for n in (1, 2, 3) if n != number]
        peers = [(n, peer) for n, peer in peers if peer is not None]
        if not peers:
            return
        if self.inventory.repo_role != "public":
            raise SlotError("READY reconciliation deferred: peer lease present")
        base = lease["base_sha"]
        original = lease.get("freshness_admission")
        if (not isinstance(original, dict) or original.get("base_sha") != base
                or not original.get("epoch_id")
                or original.get("disposition") != "source-equivalent-pinned"
                or original.get("upstream_sha") != snapshot["upstream_sha"]):
            raise SlotError("READY reconciliation requires original qualified admission")
        if snapshot["base_sha"] == base:
            if self._matching_epoch(base)["epoch_id"] != original["epoch_id"]:
                raise SlotError("READY reconciliation original epoch changed")
        paths = set()
        spellings = {}
        own_stamp = lease.get("admission")
        own_grant = own_stamp.get("grant") if isinstance(own_stamp, dict) else None
        if type(own_grant) is not int or own_grant <= 0:
            raise SlotError("READY reconciliation original admission grant invalid")
        grants = {own_grant}
        def add_delta(ready: str) -> None:
            # Ordinary serial absorption rebases the remaining owners. A merge
            # commit can contain reviewed changes that a default rebase drops.
            # The exception is deliberately limited to one direct-child commit.
            if _git(self.repo, "show", "-s", "--format=%P", ready).split() != [base]:
                raise SlotError("READY reconciliation batch requires direct-child commits")
            keys = set()
            for raw in _tree_delta(self.repo, base, ready):
                key = _portable_archive_parts(raw)
                if key in keys:
                    raise SlotError("READY reconciliation peer delta has portable path collision")
                keys.add(key)
                raw_parts = tuple(raw.split(b"/"))
                for k in range(1, len(key) + 1):
                    prior = spellings.setdefault(key[:k], raw_parts[:k])
                    if prior != raw_parts[:k]:
                        raise SlotError("READY reconciliation peer delta has portable path collision")
            if not keys or any(
                    p[:len(q)] == q or q[:len(p)] == p
                    for p in keys for q in paths):
                raise SlotError("READY reconciliation peer delta overlaps or is empty")
            paths.update(keys)
        add_delta(lease["ready_head"])
        for n, peer in peers:
            slot = self.inventory.slot(n)
            observed = peer.get("freshness_admission")
            stamp = peer.get("admission")
            grant = stamp.get("grant") if isinstance(stamp, dict) else None
            if (peer.get("state") != "READY_TO_ABSORB"
                    or peer.get("repo_role") != "public"
                    or peer.get("base_ref") != "main"
                    or peer.get("base_sha") != base
                    or peer.get("public_dependency_sha") is not None
                    or peer.get("ready_reconciliation") is not None
                    or peer.get("integrated_head") is not None
                    or peer.get("worktree") != str(self.inventory.worktree(n))
                    or peer.get("branch") != slot["branch"]
                    or peer.get("endpoint") != slot["endpoint_name"]
                    or peer.get("client_auth") != self.inventory.client_auth_mode
                    or not isinstance(observed, dict)
                    or observed.get("base_sha") != base
                    or observed.get("epoch_id") != original["epoch_id"]
                    or observed.get("disposition") != "source-equivalent-pinned"
                    or observed.get("upstream_sha") != original["upstream_sha"]
                    or type(grant) is not int or grant <= 0 or grant in grants):
                raise SlotError("READY reconciliation deferred: peer lease present outside exact READY batch")
            grants.add(grant)
            owner = peer.get("owner_kind")
            owner_hash = peer.get("owner_session_hash")
            if owner == "session":
                if not isinstance(owner_hash, str) or len(owner_hash) != 64 or any(
                        c not in "0123456789abcdef" for c in owner_hash):
                    raise SlotError("READY reconciliation peer session owner invalid")
            elif (owner != "process" or type(peer.get("owner_pid")) is not int
                  or not process_matches(peer["owner_pid"], peer.get("owner_signature"))):
                raise SlotError("READY reconciliation peer process owner invalid or gone")
            if self.inventory.client_auth_mode == "bearer":
                if peer.get("token_hash") != token_hash(self.inventory.token(
                        str(peer.get("client", "")), create=False)):
                    raise SlotError("READY reconciliation peer token mismatch")
            wt, _ = self._assert_worktree_identity(n)
            ready = peer.get("ready_head")
            if (not isinstance(ready, str) or ready == base or self._dirty(wt)
                    or _git(wt, "rev-parse", "HEAD") != ready
                    or _git(wt, "rev-parse", "--path-format=absolute", "--git-common-dir") !=
                    _git(self.repo, "rev-parse", "--path-format=absolute", "--git-common-dir")
                    or _run(["git", "merge-base", "--is-ancestor", base, ready],
                            cwd=wt, check=False).returncode):
                raise SlotError("READY reconciliation peer exact clean committed head invalid")
            add_delta(ready)

    def _absorb_equivalent_parent(self, number: int, lease: dict[str, Any],
                                  snapshot: dict[str, Any]) -> dict[str, Any]:
        """Owner-only exact-parent handback; all ordinary locks are held.

        Record the two-parent candidate before moving either branch. A retry can
        only advance either original ref to that recorded commit, then qualify the
        normal build/cache path. Never modify or reinterpret the original READY
        commit's content, or adopt a different upstream on recovery.
        """
        from .freshness import (exact_equivalent_parent, experiment_reconciliation_tree,
                                verify_equivalent_upstream)
        from .supervisor import Supervisor

        private = self.inventory.is_paired_downstream()
        if (not (self.inventory.is_public_primary() or private)
                or lease["base_ref"] != "main"):
            raise SlotError("exact READY reconciliation requires managed main")
        self._check_equivalent_ready_peers(number, lease, snapshot)
        worktree, _ = self._assert_worktree_identity(number)
        if self._dirty(worktree) or self._dirty(self.repo):
            raise SlotError("READY reconciliation requires clean primary and slot; preserve work")
        self._assert_paired_dependency(number, lease.get("public_dependency_sha"))
        plan = lease.get("ready_reconciliation")
        base = lease["base_sha"]
        ready = lease["ready_head"]
        upstream = snapshot["upstream_sha"]
        if not private and not exact_equivalent_parent(self, base, upstream):
            raise SlotError("READY reconciliation requires an identical-tree descendant of the acquired base")
        if _run(["git", "merge-base", "--is-ancestor", base, ready],
                cwd=worktree, check=False).returncode != 0 or base == ready:
            raise SlotError("READY reconciliation candidate not descended from acquired base")
        ready_tree = _git(worktree, "rev-parse", f"{ready}^{{tree}}")
        extra = {}
        if private:
            pin = lease.get("public_dependency_sha")
            if not pin or pin != snapshot.get("public_dependency_sha"):
                raise SlotError("READY archive reconciliation public dependency changed")
            extra = {"public_dependency_sha": pin}
        verify_equivalent_upstream(self, snapshot)
        target_tree = (experiment_reconciliation_tree(self, base, upstream, ready)
                       if private else ready_tree)
        if plan is None:
            if (snapshot["base_sha"] != base or _git(worktree, "rev-parse", "HEAD") != ready
                    or lease["state"] != "READY_TO_ABSORB"):
                raise SlotError("READY reconciliation exact original refs changed")
            self._matching_epoch(base)
            # Public keeps the exact READY tree. Private preserves the exact
            # disjoint archive and proof deltas, verified by merge-tree.
            message = ("Reconcile READY candidate with experiment-only upstream"
                       if private else "Reconcile READY candidate with identical-tree upstream")
            target = _git(worktree, "commit-tree", target_tree,
                          "-p", upstream, "-p", ready, "-m", message)
            plan = {"base": base, "upstream": upstream, "ready": ready,
                    "tree": target_tree, "target": target, **extra}
            verify_equivalent_upstream(self, snapshot)
            lease["ready_reconciliation"] = plan
            lease["state"] = "INTEGRATING"
            self.inventory.save_lease(number, lease)
        if (set(plan) != {"base", "upstream", "ready", "tree", "target"} | extra.keys()
                or (plan["base"], plan["upstream"], plan["ready"], plan["tree"])
                    != (base, upstream, ready, target_tree)
                or any(plan[k] != value for k, value in extra.items())):
            raise SlotError("READY reconciliation recorded identity mismatch")
        target = plan["target"]
        if (_git(worktree, "show", "-s", "--format=%P", target).split() != [upstream, ready]
                or _git(worktree, "rev-parse", f"{target}^{{tree}}") != target_tree):
            raise SlotError("READY reconciliation recorded candidate tree/parents mismatch")
        if (snapshot["base_sha"] not in {base, target}
                or _git(worktree, "rev-parse", "HEAD") not in {ready, target}):
            raise SlotError("READY reconciliation interrupted; exact refs changed")
        # Verify the tracking target and local HEAD again immediately before the
        # normal non-force integrations, under the same locks. Compliant
        # writers cannot race these operations.
        verify_equivalent_upstream(self, snapshot)
        if _git(worktree, "rev-parse", "HEAD") == ready:
            _git(worktree, "merge", "--ff-only", "--no-overwrite-ignore", target)
        if (_git(worktree, "rev-parse", "HEAD") != target or self._dirty(worktree)):
            raise SlotError("READY reconciliation slot did not reach clean recorded target")
        verify_equivalent_upstream(self, snapshot)
        if snapshot["base_sha"] == base:
            _git(self.repo, "merge", "--ff-only", "--no-overwrite-ignore", target)
        if (_git(self.repo, "rev-parse", "HEAD") != target or self._dirty(self.repo)):
            raise SlotError("READY reconciliation primary did not reach clean recorded target")
        lease["integrated_head"] = target
        lease["state"] = "REBUILDING"
        self.inventory.save_lease(number, lease)
        try:
            epoch = self._matching_epoch(target)
        except SlotError:
            epoch = self._build_locked()
        lease["state"] = "REWARMING"
        self.inventory.save_lease(number, lease)
        supervisor = Supervisor(self.inventory)
        if os.environ.get("LEAN_SLOT_SKIP_SUPERVISOR"):
            self._replace_lake(number)
        else:
            with supervisor.paused_backend(number):
                self._replace_lake(number)
        self._restore_paired_backend(number)
        self.inventory.lease_path(number).unlink()
        self._reconcile_backend(number)
        return {"integrated_head": target, "epoch": epoch}

    @controller_authorized("absorb", slot=True)
    def absorb(self, number: int) -> dict[str, Any]:
        from .freshness import absorption_snapshot, managed, verify_absorption

        is_managed = managed(self)
        # Read-only owner authentication before a possible recovery observation.
        # The lease is authenticated again under the ordinary integration locks.
        prior = self._lease_for_command(number) if is_managed else None
        resume = prior.get("ready_reconciliation") if prior else None
        if resume is not None and not isinstance(resume, dict):
            raise SlotError("invalid READY reconciliation record")
        snapshot = (absorption_snapshot(self, resume=resume) if resume is not None
                    else absorption_snapshot(self) if is_managed else None)
        equivalent = bool(snapshot and snapshot.get("equivalent_parent"))
        with ExitStack() as stack:
            if snapshot is not None:
                stack.enter_context(self._freshness_lock())
            stack.enter_context(self._integration_lock())
            if is_managed:
                for n in (1, 2, 3):
                    peer = self.inventory.lease(n, required=False)
                    if n == number or not peer:
                        continue
                    same = peer.get("repo_role") == self.inventory.repo_role
                    rolling = (peer.get("state") == "READY_TO_ABSORB"
                               and (peer.get("local_integration") is not True
                                    or prior.get("local_integration") is not True))
                    if ((not same and self.inventory.is_public_primary())
                            or (same and rolling)
                            or (same and peer.get("state") in {"ACQUIRED", "ACTIVE", "HANDING_BACK"})):
                        raise SlotError(f"absorb would invalidate wt{n}, use handback")
            if equivalent:
                # Common slot state is shared by both roles. Hold all three
                # exclusions, including the READY owner's lock, before mutation.
                for n in (1, 2, 3):
                    stack.enter_context(self._slot_lock(n))
                stack.enter_context(self._authoritative_build_lock())
                stack.enter_context(heavy_lock())
                lease = self._lease_for_command(number, states={
                    "READY_TO_ABSORB", "INTEGRATING", "REBUILDING", "REWARMING"})
                if lease.get("ready_reconciliation") != resume:
                    raise SlotError("READY reconciliation record changed; retry")
                if lease["state"] != "READY_TO_ABSORB" and resume is None:
                    raise SlotError("only an exact recorded READY reconciliation can resume")
                verify_absorption(self, snapshot)
                return self._absorb_equivalent_parent(number, lease, snapshot)
            with (self._slot_lock(number), self._authoritative_build_lock(),
                  heavy_lock()):
                lease = self._lease_for_command(number, states={"READY_TO_ABSORB"})
                if snapshot is not None:
                    verify_absorption(self, snapshot)
                worktree, _ = self._assert_worktree_identity(number)
                if self._dirty(worktree):
                    self._quarantine(
                        number, lease, "worktree became dirty before integration"
                    )
                    raise SlotError(f"wt{number} quarantined; worktree became dirty")
                try:
                    self._assert_paired_dependency(
                        number, lease.get("public_dependency_sha")
                    )
                except SlotError as exc:
                    self._quarantine(number, lease, str(exc))
                    raise
                current_ready_head = _git(worktree, "rev-parse", "HEAD")
                if current_ready_head != lease.get("ready_head"):
                    self._quarantine(
                        number, lease, "slot HEAD changed after ready audit"
                    )
                    raise SlotError(
                        f"wt{number} quarantined; slot HEAD changed after ready"
                    )
                primary_branch = self._branch(self.repo)
                if primary_branch != lease["base_ref"]:
                    raise SlotError(
                        f"primary checkout is on {primary_branch!r}; switch to "
                        f"{lease['base_ref']!r} before absorb"
                    )
                current_base = self._primary_sha(str(lease["base_ref"]))
                needs_rebase = bool(_run(
                    ["git", "merge-base", "--is-ancestor", current_base, "HEAD"],
                    cwd=worktree, check=False).returncode)
                expected_tree = None
                admission = lease.get("freshness_admission")
                from .freshness import exact_equivalent_parent
                # Public owners originally admitted at a tree-equivalent old
                # parent can be handed back serially after the first owner.
                # Preview and verify the complete exact delta, not just ancestry,
                # before advancing primary. This also fails closed on config or
                # merge-driver behavior that changes reviewed content.
                if (needs_rebase and self.inventory.repo_role == "public"
                        and isinstance(admission, dict)
                        and admission.get("disposition") == "source-equivalent-pinned"
                        and admission.get("base_sha") == lease["base_sha"]
                        and isinstance(admission.get("upstream_sha"), str)
                        and exact_equivalent_parent(self, lease["base_sha"],
                                                    admission["upstream_sha"])):
                    from .freshness import _tree_delta, _verify_portable_archive_tree

                    base = lease["base_sha"]
                    if _git(worktree, "show", "-s", "--format=%P",
                            current_ready_head).split() != [base]:
                        raise SlotError("exact READY serial handback requires direct-child commit")
                    preview = _run(["git", "merge-tree", "--write-tree",
                                    current_base, current_ready_head],
                                   cwd=self.repo, check=False)
                    if preview.returncode or len(preview.stdout.split()) != 1:
                        raise SlotError("exact READY serial handback preview conflicted")
                    expected_tree = preview.stdout.strip()
                    if (_git(self.repo, "cat-file", "-t", expected_tree) != "tree"
                            or _tree_delta(self.repo, current_base, expected_tree)
                               != _tree_delta(self.repo, base, current_ready_head)
                            or _tree_delta(self.repo, current_ready_head, expected_tree)
                               != _tree_delta(self.repo, base, current_base)):
                        raise SlotError("exact READY serial handback preview changed reviewed delta")
                    _verify_portable_archive_tree(self.repo, expected_tree)
                lease["state"] = "INTEGRATING"
                self.inventory.save_lease(number, lease)
                if needs_rebase:
                    result = _run(
                        ["git", "rebase", current_base], cwd=worktree, check=False
                    )
                    if result.returncode:
                        _run(["git", "rebase", "--abort"], cwd=worktree, check=False)
                        self._quarantine(
                            number, lease, "rebase conflict during absorption"
                        )
                        raise SlotError(f"wt{number} quarantined; rebase conflict")
                slot_head = _git(worktree, "rev-parse", "HEAD")
                if expected_tree is not None and (
                        _git(worktree, "rev-parse", f"{slot_head}^{{tree}}") != expected_tree
                        or self._dirty(worktree)):
                    self._quarantine(number, lease, "exact READY serial handback tree mismatch")
                    raise SlotError("exact READY serial handback tree mismatch; primary unchanged")
                try:
                    _git(self.repo, "merge", "--ff-only", "--no-overwrite-ignore", slot_head)
                except SlotError as exc:
                    self._quarantine(
                        number, lease, f"fast-forward integration failed: {exc}"
                    )
                    raise
                lease["state"] = "REBUILDING"
                lease["integrated_head"] = slot_head
                self.inventory.save_lease(number, lease)
                try:
                    epoch = self._build_locked()
                    lease["state"] = "REWARMING"
                    self.inventory.save_lease(number, lease)
                    from .supervisor import Supervisor

                    supervisor = Supervisor(self.inventory)
                    if os.environ.get("LEAN_SLOT_SKIP_SUPERVISOR"):
                        self._replace_lake(number)
                    else:
                        with supervisor.paused_backend(number):
                            self._replace_lake(number)
                except Exception as exc:
                    self._quarantine(
                        number, lease, f"post-integration build/rewarm failed: {exc}"
                    )
                    raise
                try:
                    self._restore_paired_backend(number)
                except Exception as exc:
                    self._quarantine(
                        number, lease, f"counterpart restore failed: {exc}"
                    )
                    raise
                self.inventory.lease_path(number).unlink()
                self._reconcile_backend(number)
                return {"integrated_head": slot_head, "epoch": epoch}

    def status(self) -> dict[str, Any]:
        slots: list[dict[str, Any]] = []
        for number in (1, 2, 3):
            lease = self.inventory.lease(number, required=False)
            entry: dict[str, Any] = {
                "slot": number,
                "repo_role": self.inventory.repo_role,
                "worktree": str(self.inventory.worktree(number)),
                "lease": lease,
            }
            try:
                worktree, slot = self._assert_worktree_identity(number)
                entry.update(
                    {
                        "branch": slot["branch"],
                        "dirty": self._dirty(worktree),
                        "head": _git(worktree, "rev-parse", "HEAD"),
                    }
                )
            except SlotError as exc:
                entry["error"] = str(exc)
            if self.inventory.repo_role in {"private", "downstream"} and lease is None:
                # Read-only dispatcher hint; actual acquire validates current
                # remote and epochs under the existing admission locks.
                try:
                    if not self.inventory.is_paired_downstream():
                        raise SlotError("unqualified downstream inventory role or dependency")
                    from .freshness import _controllers, _ref
                    controllers = _controllers(self, create_state=False)
                    if entry.get("error") or entry.get("dirty"):
                        raise SlotError("private worktree is not clean and registered")
                    base = self._primary_sha("main")
                    if _run(["git", "merge-base", "--is-ancestor", "HEAD", base],
                            cwd=worktree, check=False).returncode:
                        raise SlotError("private worktree is not integrated")
                    pin, head = self._paired_dependency_heads(number)
                    if pin == head:
                        self._matching_epoch(base, public_dependency_sha=pin)
                        entry["paired_dependency_advisory"] = "pinned"
                    else:
                        observed = []
                        for c in controllers:
                            sha = c._primary_sha("main")
                            epoch = c._matching_epoch(sha)
                            observed.append({
                                "repo_role": c.inventory.repo_role, "primary_sha": sha,
                                "epoch_id": epoch["epoch_id"],
                                "public_dependency_sha": epoch["fingerprint"].get("public_dependency_sha"),
                                "upstream_sha": _git(c.repo, "rev-parse", _ref(c)),
                            })
                        snapshot = {"disposition": "current", "base_sha": base,
                                    "public_dependency_sha": pin, "upstream_sha": base,
                                    "epoch_id": self._matching_epoch(base)["epoch_id"],
                                    "observed_repositories": observed}
                        self._peer_prepare_plan(number, base, snapshot)
                        entry["paired_dependency_advisory"] = "preparable"
                except (SlotError, OSError, ValueError, subprocess.SubprocessError) as exc:
                    entry["paired_dependency_advisory"] = "unavailable"
                    entry["paired_dependency_reason"] = str(exc)
            slots.append(entry)
        return {
            "schema_version": SCHEMA_VERSION,
            "repo_role": self.inventory.repo_role,
            "state_root": str(self.inventory.state_root),
            "slots": slots,
        }

    def source_digest(self) -> str:
        paths = [
            self.inventory.source,
            self.repo / ".codex" / "config.template.toml",
            self.repo / ".codex" / "hooks" / "pre_tool_use_policy.py",
            *(self.repo / ".codex" / "agents").glob("*.toml"),
        ]
        digest = hashlib.sha256()
        for path in sorted(paths):
            digest.update(str(path.relative_to(self.repo)).encode())
            digest.update(path.read_bytes())
        return digest.hexdigest()

    def rendered_config(self) -> str:
        template = (self.repo / ".codex" / "config.template.toml").read_text(
            encoding="utf-8"
        )
        bearer_line = (
            'bearer_token_env_var = "LEAN_SLOT_CODEX_TOKEN"'
            if self.inventory.client_auth_mode == "bearer"
            else ""
        )
        agent_dir = self.repo / ".codex" / "agents"
        if self.inventory.client_auth_mode == "bearer":
            agent_dir = self.repo / ".codex" / "generated" / "agents"
        return (
            template.replace("{{SOURCE_DIGEST}}", self.source_digest())
            .replace("{{REPO_ROOT}}", str(self.repo))
            .replace("{{AGENT_CONFIG_DIR}}", str(agent_dir))
            .replace("{{MCP_CLIENT_AUTH}}", bearer_line)
        )

    def rendered_bearer_agent_configs(self) -> dict[Path, str]:
        """Render secure-mode agent profiles without dirtying versioned bases."""

        if self.inventory.client_auth_mode != "bearer":
            return {}
        rendered: dict[Path, str] = {}
        destination_root = self.repo / ".codex" / "generated" / "agents"
        for source in sorted((self.repo / ".codex" / "agents").glob("*.toml")):
            lines: list[str] = ["# GENERATED by scripts/slotctl.py config render."]
            for line in source.read_text(encoding="utf-8").splitlines():
                lines.append(line)
                if line.startswith("url = "):
                    lines.append('bearer_token_env_var = "LEAN_SLOT_CODEX_TOKEN"')
            rendered[destination_root / source.name] = "\n".join(lines) + "\n"
        return rendered

    def render_config(
        self,
        *,
        scope: str,
        force: bool = False,
        rotate_token: bool = False,
    ) -> list[Path]:
        if scope not in {"repo", "workspace", "both"}:
            raise SlotError("config scope must be repo, workspace, or both")
        if scope in {"workspace", "both"} and not bool(
            self.inventory.raw.get("config", {}).get("manage_workspace", True)
        ):
            raise SlotError(
                "this repository overlay does not manage workspace Codex configuration; "
                "render the repo scope and launch Codex from that repository"
            )
        if rotate_token and self.inventory.client_auth_mode != "bearer":
            raise SlotError(
                "token rotation is available only in bearer client-auth mode"
            )
        if rotate_token:
            active = [n for n in (1, 2, 3) if self.inventory.lease(n, required=False)]
            if active:
                raise SlotError(
                    f"cannot rotate Codex token while slots are leased: {active}"
                )
        content = self.rendered_config()
        destinations: list[Path] = []
        if scope in {"repo", "both"}:
            destinations.append(self.repo / ".codex" / "config.toml")
        if scope in {"workspace", "both"}:
            destinations.append(
                self.inventory.workspace_root / ".codex" / "config.toml"
            )
        for destination in destinations:
            if (
                destination.exists()
                and destination.read_text(encoding="utf-8") != content
            ):
                first = destination.read_text(encoding="utf-8").splitlines()[:3]
                generated = any(
                    "GENERATED by scripts/slotctl.py" in line for line in first
                )
                if not (force and generated):
                    raise SlotError(
                        f"refusing to overwrite drifted/local config {destination}; "
                        "inspect it and pass --force only for a generated file"
                    )
        bearer_agents = self.rendered_bearer_agent_configs()
        if rotate_token:
            self.inventory.token("codex", rotate=True)
        for destination, agent_content in bearer_agents.items():
            atomic_write(destination, agent_content)
        for destination in destinations:
            atomic_write(destination, content)
        return destinations

    def claude_mcp_path(self) -> Path:
        """Workspace Claude MCP configuration named by the versioned inventory (spec P4-1)."""
        relative = str(
            self.inventory.raw.get("config", {}).get("claude_mcp", ".mcp.json")
        )
        if Path(relative).is_absolute():
            raise SlotError("config.claude_mcp must be a workspace-relative path")
        return self.inventory.workspace_root / relative

    def render_claude_config(self, *, rollback: bool = False) -> list[Path]:
        from . import claude_config

        return [
            claude_config.render(
                self.inventory, self.claude_mcp_path(), rollback=rollback
            )
        ]

    def session_environment(self, *, client: str, rotate_token: bool = False) -> str:
        if rotate_token and self.inventory.client_auth_mode != "bearer":
            raise SlotError(
                "token rotation is available only in bearer client-auth mode"
            )
        if rotate_token:
            active = [n for n in (1, 2, 3) if self.inventory.lease(n, required=False)]
            if active:
                raise SlotError(
                    f"cannot rotate {client} token while slots are leased: {active}"
                )
        exports = [
            f"export LEAN_SLOT_STATE_DIR={shlex.quote(str(self.inventory.state_root))}"
        ]
        if self.inventory.client_auth_mode == "bearer":
            token = self.inventory.token(client, rotate=rotate_token)
            variable = f"LEAN_SLOT_{client.upper().replace('-', '_')}_TOKEN"
            exports.insert(0, f"export {variable}={shlex.quote(token)}")
        return "\n".join(exports)

    def doctor(self) -> dict[str, Any]:
        checks: list[dict[str, Any]] = []

        def record(name: str, ok: bool, detail: str) -> None:
            checks.append({"name": name, "ok": ok, "detail": detail})

        for number in (1, 2, 3):
            try:
                worktree, _ = self._assert_worktree_identity(number)
                dirty = self._dirty(worktree)
                record(f"wt{number}.identity", True, str(worktree))
                record(
                    f"wt{number}.clean",
                    not dirty,
                    "clean" if not dirty else "; ".join(dirty[:8]),
                )
                primary_head = _git(self.repo, "rev-parse", "HEAD")
                ahead = int(
                    _git(worktree, "rev-list", "--count", f"{primary_head}..HEAD")
                )
                contained = (
                    _run(
                        ["git", "merge-base", "--is-ancestor", "HEAD", primary_head],
                        cwd=worktree,
                        check=False,
                    ).returncode
                    == 0
                )
                record(
                    f"wt{number}.integrated",
                    ahead == 0 and contained,
                    "contained in primary HEAD"
                    if ahead == 0 and contained
                    else f"{ahead} unabsorbed commit(s) or divergent ancestry",
                )
            except SlotError as exc:
                record(f"wt{number}.identity", False, str(exc))
            try:
                lease = self.inventory.lease(number, required=False)
                lease_ok = lease is None or lease.get("state") != "QUARANTINED"
                record(
                    f"wt{number}.lease",
                    lease_ok,
                    "FREE"
                    if lease is None
                    else f"{lease.get('repo_role')}:{lease.get('state')}",
                )
            except SlotError as exc:
                record(f"wt{number}.lease", False, str(exc))
        try:
            auth_mode = self.inventory.client_auth_mode
            record(
                "client_auth",
                True,
                f"{auth_mode} on {self.inventory.raw['server']['host']}",
            )
        except SlotError as exc:
            record("client_auth", False, str(exc))
        primary_dirty = self._dirty(self.repo)
        record(
            "primary.clean",
            not primary_dirty,
            "clean" if not primary_dirty else "; ".join(primary_dirty[:8]),
        )
        try:
            epoch = self._matching_epoch(_git(self.repo, "rev-parse", "HEAD"))
            record("build_epoch", True, str(epoch.get("epoch_id")))
        except SlotError as exc:
            record("build_epoch", False, str(exc))
        expected = self.rendered_config()
        for label, path in (
            ("repo", self.repo / ".codex" / "config.toml"),
            ("workspace", self.inventory.workspace_root / ".codex" / "config.toml"),
        ):
            if label == "workspace" and not bool(
                self.inventory.raw.get("config", {}).get("manage_workspace", True)
            ):
                record(f"config.{label}", True, "not managed by this overlay")
            else:
                ok = path.exists() and path.read_text(encoding="utf-8") == expected
                record(
                    f"config.{label}",
                    ok,
                    "current" if ok else f"missing or drifted: {path}",
                )
        from . import host_limits

        for limit_name, limit_ok, limit_detail in host_limits.evaluate(self.inventory):
            record(limit_name, limit_ok, limit_detail)
        from . import claude_config

        claude_path = self.claude_mcp_path()
        if not claude_path.exists():
            record("config.claude", True, f"not managed here: {claude_path} absent")
        else:
            state, detail = claude_config.block_state(
                read_json(claude_path), self.inventory
            )
            # `not activated` is OK on purpose: Phase 4 is reversible, and a rolled-back
            # workstation must not report a broken control plane (spec P4-3).
            record(
                "config.claude",
                state in {"current", "not activated"},
                f"{state}: {detail}",
            )
        from .supervisor import Supervisor

        supervisor = Supervisor(self.inventory).status()
        running_backends = int(supervisor["global_running_backends"])
        record(
            "heavy_backend_limit",
            running_backends <= int(self.inventory.raw["max_active_slots"]),
            f"{running_backends}/3 running",
        )
        for item in supervisor["slots"]:
            expected_backend = self.inventory.backend_expected(int(item["slot"]))
            record(
                f"wt{item['slot']}.endpoint",
                item["proxy_running"] and item["backend_running"] == expected_backend,
                (
                    "proxy is ALIVE but running stale code/configuration — run "
                    "`slotctl supervisor stop` then `start`; it is serving, not dead"
                    if item.get("proxy_state") == "stale"
                    else f"proxy={item['proxy_running']} backend={item['backend_running']} "
                    f"expected_backend={expected_backend}"
                ),
            )
        paired = self.inventory.paired_inventory()
        if paired is not None:
            for number in (1, 2, 3):
                try:
                    dependency_sha = self._assert_paired_dependency(number)
                    record(
                        f"wt{number}.paired_dependency",
                        True,
                        str(dependency_sha),
                    )
                except SlotError as exc:
                    record(f"wt{number}.paired_dependency", False, str(exc))
        relative_paths = (
            all(
                not Path(str(slot["worktree"])).is_absolute()
                for slot in self.inventory.raw["slots"].values()
            )
            and not Path(str(self.inventory.raw["repo_root"])).is_absolute()
        )
        record(
            "public_boundary",
            self.inventory.repo_role != "public" or relative_paths,
            "versioned public inventory uses relative repository/worktree paths"
            if relative_paths
            else "public inventory contains an absolute repository/worktree path",
        )
        return {
            "schema_version": SCHEMA_VERSION,
            "ok": all(c["ok"] for c in checks),
            "checks": checks,
        }
