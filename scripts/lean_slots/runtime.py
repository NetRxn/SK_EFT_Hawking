"""On-demand, paired Lean endpoint lifecycle for selected managed workspaces.

The two flock files are persistent inodes, never unlinked. Shared activity
admission excludes idle/manual shutdown without serializing worker operations.
The exclusive startup lock protects short receipt publication and a single wake.
Existing lease, integration, freshness, build and supervisor locks remain the
authorities for their respective operations.
"""
from __future__ import annotations

from contextlib import contextmanager
import errno
import fcntl
import os
from pathlib import Path
import secrets
import signal
import stat
import subprocess
import sys
import time
from typing import Iterator

from .controller import Controller
from .freshness import _controllers, _host_idle, check, managed
from .state import (
    DirectoryLockBusy, Inventory, SlotError, atomic_json, canonical_digest, heavy_lock, heavy_lock_path,
    process_matches, process_start_signature, read_json, sha256_bytes, tool_list_key,
)
from .supervisor import Supervisor, _port_open


IDLE_SECONDS = 7200
REFRESH_SECONDS = 600
OBSERVE_SECONDS = 15
START_SECONDS = 15


class RuntimeBusy(SlotError):
    """An active managed operation prevents this lifecycle boundary."""


class IdleClock:
    """Conservative monotonic clock; any observed demand restarts the grace."""

    def __init__(self) -> None:
        self.since: float | None = None
        self.generation: int | None = None

    def observe(self, *, now: float, idle: bool, generation: int) -> bool:
        if not idle:
            self.since = None
        elif self.since is None or generation != self.generation:
            self.since = now
        self.generation = generation
        return self.since is not None and now - self.since >= IDLE_SECONDS


class Runtime:
    @staticmethod
    def enabled(controller: Controller) -> bool:
        """Only the actual managed-workspace marker enables this lifecycle."""
        return managed(controller)

    def __init__(self, inventory: Inventory):
        self.controller = Controller(inventory, create_state=False)
        if not self.enabled(self.controller):
            raise SlotError("on-demand lifecycle requires a selected managed workspace")
        self.root = inventory.state_root / "runtime"

    def _resolve(self) -> None:
        # Wake/stop/diagnosis require the selected pair. Merely protecting a
        # legacy non-wake command must not add paired validation to that
        # command's established transition/build/refresh preconditions.
        self._assert_inventory_current(self.controller.inventory)
        self.controllers = _controllers(self.controller, create_state=False)
        self.public = self.controllers[0]
        if any(c.inventory.idle_backend_expected() for c in self.controllers):
            raise SlotError("on-demand lifecycle requires leased backend policy")

    def _directory(self, *, create: bool) -> None:
        if create:
            self.root.mkdir(mode=0o700, parents=True, exist_ok=True)
        if not os.path.lexists(self.root):
            return
        info = self.root.lstat()
        if (not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid()
                or info.st_mode & 0o077):
            raise SlotError("invalid on-demand runtime directory")

    @contextmanager
    def _lock(self, name: str, *, shared: bool = False,
              nonblocking: bool = False) -> Iterator[None]:
        self._directory(create=True)
        path = self.root / name
        fd = os.open(path, os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
        try:
            info = os.fstat(fd)
            if (not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid()
                    or info.st_mode & 0o077 or info.st_nlink != 1):
                raise SlotError("invalid on-demand runtime lock inode")
            mode = fcntl.LOCK_SH if shared else fcntl.LOCK_EX
            try:
                fcntl.flock(fd, mode | (fcntl.LOCK_NB if nonblocking else 0))
            except OSError as exc:
                if nonblocking and exc.errno in {errno.EACCES, errno.EAGAIN, errno.EWOULDBLOCK}:
                    raise RuntimeBusy("paired runtime has active or pending commands") from exc
                raise
            yield
        finally:
            # Closing our own descriptor releases this kernel lock on exit/crash.
            # Never unlink the inode: that would create a second lock authority.
            os.close(fd)

    def _read(self, name: str) -> dict | None:
        self._directory(create=False)
        path = self.root / name
        if not os.path.lexists(path):
            return None
        info = path.lstat()
        if (not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid()
                or info.st_mode & 0o077 or info.st_nlink != 1):
            raise SlotError("invalid on-demand runtime receipt")
        return read_json(path)

    def _generation(self) -> int:
        value = self._read("activity.json")
        if value is None:
            return 0
        generation = value.get("generation")
        if type(generation) is not int or generation < 0:
            raise SlotError("invalid runtime activity generation")
        return generation

    def _advance_locked(self) -> None:
        atomic_json(self.root / "activity.json", {"generation": self._generation() + 1})

    @staticmethod
    def _assert_inventory_current(inventory: Inventory) -> None:
        # _controllers can return the original loaded public Inventory if
        # there is no downstream sibling. Read and parse the actual source
        # again; otherwise an in-place edit can compare equal to itself.
        if Inventory.load(inventory.source) != inventory:
            raise SlotError("selected runtime inventory changed on disk")

    def _assert_current_inventories(self) -> None:
        for c in self.controllers:
            self._assert_inventory_current(c.inventory)

    def _assert_shared_tool_cache(self) -> None:
        # The tool-list cache is one file in the shared state root. Different
        # keys would let the second role invalidate the first during wake.
        # This is an admission condition, NOT a status or stop condition.
        keys = {tool_list_key(c.inventory.raw["server"]) for c in self.controllers}
        if len(keys) != 1:
            raise SlotError("selected runtime roles require different shared tool-cache keys")

    def _fingerprint(self) -> str:
        self._assert_current_inventories()
        # Include the loaded shared controller and each role's own wrapper/inventory.
        sources = [self.public.repo / "scripts/slotctl.py",
                   *sorted((self.public.repo / "scripts/lean_slots").glob("*.py"))]
        sources += [c.repo / "scripts/slotctl.py" for c in self.controllers[1:]]
        return canonical_digest({
            "sources": {str(p): sha256_bytes(p.read_bytes()) for p in sources},
            "inventories": {str(c.inventory.source): c.inventory.raw for c in self.controllers},
        })

    def _record(self) -> dict | None:
        value = self._read("daemon.json")
        if value is not None:
            if (type(value.get("pid")) is not int or value["pid"] <= 0
                    or not isinstance(value.get("signature"), str) or not value["signature"]
                    or not isinstance(value.get("nonce"), str) or not value["nonce"]
                    or not isinstance(value.get("fingerprint"), str)):
                raise SlotError("invalid runtime daemon identity")
        return value

    @staticmethod
    def _alive(value: dict | None) -> bool:
        return bool(value and process_matches(value["pid"], value["signature"]))

    def _daemon_command(self, nonce: str) -> list[str]:
        inv = self.public.inventory
        return [
            Supervisor(inv).python_executable(), str(self.public.repo / "scripts/slotctl.py"),
            "--inventory", str(inv.source), "_runtime", "--nonce", nonce,
        ]

    def _owns(self, value: dict) -> bool:
        # process_start_signature is ps lstart + command. Compare the whole
        # command after its five date fields, not a substring: paths containing
        # spaces survive this split, and another wrapper embedding our command
        # is not the daemon. An unexpected ps format fails closed.
        fields = value["signature"].split(maxsplit=5)
        return (len(fields) == 6 and len(fields[4]) == 4 and fields[4].isdigit()
                and fields[5] == " ".join(self._daemon_command(value["nonce"])))

    def _ready(self, value: dict) -> bool:
        return self._read("ready.json") == {
            "nonce": value["nonce"], "pid": value["pid"], "signature": value["signature"],
        }

    def _leases(self) -> int:
        # Leases are shared by number, not one set of three per role.
        return sum(self.public.inventory.lease(n, required=False) is not None for n in (1, 2, 3))

    def _paired_busy_reason(self) -> str | None:
        if self._leases():
            return "one or more shared numbered slots have leases"
        locks = self.public.inventory.state_root / "locks"
        if locks.exists() and any(locks.iterdir()):
            return "existing slot, integration, build, freshness or supervisor lock"
        for c in self.controllers:
            inv = c.inventory
            supervisor = Supervisor(inv)
            if supervisor.global_backend_count() or any(
                supervisor.process_state("backend", n) != "down"
                or _port_open(str(inv.raw["server"]["host"]), int(inv.slot(n)["backend_port"]))
                for n in (1, 2, 3)
            ):
                return "live or unknown heavy backend"
        return None

    def _busy_reason(self) -> str | None:
        return (self._paired_busy_reason()
                or ("machine-local heavy Lean admission is held"
                    if os.path.lexists(heavy_lock_path()) else None))

    def _assert_known_proxies(self) -> None:
        # Before changing any front door, reject unknown listening ports across
        # the entire selected pair. Exact known stale proxy identities can stop.
        for c in self.controllers:
            inv = c.inventory
            supervisor = Supervisor(inv)
            for n in (1, 2, 3):
                if _port_open(str(inv.raw["server"]["host"]), int(inv.slot(n)["proxy_port"])):
                    metadata = supervisor._metadata("proxy", n)
                    if not metadata or not process_matches(int(metadata.get("pid", 0)), metadata.get("signature")):
                        raise SlotError("unknown proxy listener; refusing paired lifecycle boundary")

    def _ensure_quiescent(self) -> None:
        reason = self._busy_reason()
        if reason is not None:
            raise RuntimeBusy(f"refusing paired runtime stop: {reason}")
        self._assert_known_proxies()
        # Reuse the conservative host activity check at the destructive boundary.
        _host_idle(self.controllers)

    def _terminate(self, value: dict) -> None:
        if not self._alive(value):
            return
        if not self._owns(value):
            raise SlotError("runtime receipt names an unrelated live process")
        # Exact process identity; never signal a replacement PID or use SIGKILL.
        os.kill(value["pid"], signal.SIGTERM)
        deadline = time.monotonic() + 10
        while self._alive(value) and time.monotonic() < deadline:
            time.sleep(.1)
        if self._alive(value):
            raise SlotError("runtime daemon did not stop; operator verification required")

    def _stop_endpoints(self) -> None:
        # Only the selected, registered pair; Supervisor retains its own
        # process identity and unknown-port checks.
        for c in reversed(self.controllers):
            Supervisor(c.inventory).stop()

    def _spawn_daemon(self) -> None:
        inv = self.public.inventory
        nonce = secrets.token_hex(16)
        command = self._daemon_command(nonce)
        env = os.environ.copy()
        env["LEAN_SLOT_CONFIG"] = str(inv.source)
        env["LEAN_SLOT_STATE_DIR"] = str(inv.state_root)
        env.pop("LEAN_SLOT_PUBLIC_SCRIPTS", None)
        for name in ("LEAN_SLOT_OWNER_SESSION","LEAN_SLOT_OWNER_PID","CODEX_THREAD_ID","CLAUDE_CODE_SESSION_ID"):
            env.pop(name,None)
        (self.root / "ready.json").unlink(missing_ok=True)
        fd = os.open(self.root / "daemon.log",
                     os.O_CREAT | os.O_APPEND | os.O_WRONLY | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
        with os.fdopen(fd, "ab", buffering=0) as log:
            info = os.fstat(log.fileno())
            if (not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid()
                    or info.st_mode & 0o077 or info.st_nlink != 1):
                raise SlotError("invalid runtime log file")
            child = subprocess.Popen(command, cwd=self.public.repo, env=env,
                                     stdin=subprocess.DEVNULL, stdout=log,
                                     stderr=subprocess.STDOUT, start_new_session=True)
        value = None
        try:
            deadline = time.monotonic() + START_SECONDS
            while time.monotonic() < deadline:
                signature = process_start_signature(child.pid)
                if child.poll() is not None:
                    raise SlotError("runtime daemon exited during startup")
                if signature:
                    value = {"pid": child.pid, "signature": signature, "nonce": nonce,
                             "fingerprint": self._fingerprint()}
                    atomic_json(self.root / "daemon.json", value)
                    break
                time.sleep(.05)
            if value is None:
                raise SlotError("runtime daemon identity unavailable")
            while time.monotonic() < deadline:
                if child.poll() is not None:
                    raise SlotError("runtime daemon exited before readiness")
                if self._ready(value) and self._alive(value):
                    return
                time.sleep(.05)
            raise SlotError("runtime daemon did not acknowledge startup")
        except (Exception, KeyboardInterrupt, SystemExit):
            # Popen handle still belongs to this invocation. Stop graceful
            # startup only; if identity cannot be proved gone retain metadata.
            if child.poll() is None:
                child.terminate()
                try:
                    child.wait(timeout=10)
                except subprocess.TimeoutExpired as exc:
                    raise SlotError("runtime startup interrupted; operator verification required") from exc
            (self.root / "daemon.json").unlink(missing_ok=True)
            (self.root / "ready.json").unlink(missing_ok=True)
            raise

    def _ensure_awake_locked(self) -> None:
        self._resolve()
        self._assert_current_inventories()
        self._assert_shared_tool_cache()
        value = self._record()
        if self._alive(value):
            assert value is not None
            if not self._owns(value):
                raise SlotError("runtime receipt names an unrelated live process")
            if value["fingerprint"] != self._fingerprint() or not self._ready(value):
                raise SlotError("runtime daemon is stale or not ready; stop at an idle boundary")
            # Reconcile a missing front door only. Existing process identity,
            # unknown-port and stale-code guards remain the authority.
            for c in self.controllers:
                supervisor = Supervisor(c.inventory)
                for n in (1, 2, 3):
                    if supervisor.process_state("proxy", n) == "down":
                        from .upgrade_gate import Gate
                        with Gate(self.controller.inventory).authorize("wake"):
                            supervisor.start_proxy(n)
                    supervisor.assert_proxy_healthy(n)
            return
        # A missing/dead daemon with outstanding leases is not dormancy.
        # Existing explicit owner recovery is required; never revive stale leases.
        reason = self._paired_busy_reason()
        if reason is not None:
            raise RuntimeBusy(f"refusing runtime wake: {reason}")
        self._assert_known_proxies()
        from .upgrade_gate import Gate
        with Gate(self.controller.inventory).authorize("wake"):
            self._start_cold_locked()

    def _start_cold_locked(self) -> None:
        started: list[tuple[Supervisor, int]] = []
        try:
            for c in self.controllers:
                supervisor = Supervisor(c.inventory)
                before = {n for n in (1, 2, 3) if supervisor.process_state("proxy", n) != "down"}
                cold = supervisor.cached_tool_list() is None
                if cold:
                    # The existing cold harvest can briefly borrow a heavy
                    # backend. Admit that segment before any role mutation.
                    with heavy_lock():
                        supervisor.start()
                        started.extend((supervisor, n) for n in (1, 2, 3) if n not in before)
                        if supervisor.cached_tool_list() is None:
                            raise SlotError("cold runtime tool harvest did not produce a cache")
                else:
                    # Warm front doors do not consume host-heavy admission.
                    supervisor.start(cached_only=True)
                    started.extend((supervisor, n) for n in (1, 2, 3) if n not in before)
            self._spawn_daemon()
        except (Exception, KeyboardInterrupt, SystemExit):
            if not self._alive(self._record()):
                # No lease can have been published: wake precedes acquire.
                # Roll back only front doors this successful role start
                # added, never pre-existing endpoints on a busy cold attempt.
                for supervisor, number in reversed(started):
                    try:
                        supervisor.stop_proxy(number)
                    except (SlotError, OSError) as exc:
                        print(f"runtime startup rollback deferred: {exc}", file=sys.stderr)
            raise

    @contextmanager
    def activity(self, *, wake: bool = False) -> Iterator[None]:
        # Shared through the entire command, including a bounded acquire wait.
        # Startup is separately serialized, and released before worker work.
        with self._lock("activity.lock", shared=True):
            with self._lock("startup.lock"):
                self._advance_locked()
                if wake:
                    self._ensure_awake_locked()
            try:
                yield
            finally:
                with self._lock("startup.lock"):
                    self._advance_locked()

    @staticmethod
    def _lease_absent(path: Path) -> bool:
        # Only ENOENT for the file itself counts. A broken symlink is a reservation.
        fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            try:
                os.stat(path.name, dir_fd=fd, follow_symlinks=False)
            except FileNotFoundError:
                return True
            return False
        finally:
            os.close(fd)

    def _retire_released(self, value: dict) -> None:
        """Retry missed release cleanup under shared activity, without delaying a return."""
        from .upgrade_gate import Gate

        # Receipts only suggest work. Never stop a process on that evidence alone.
        if not (self.root.parent / "processes").is_dir():
            return
        for c in self.controllers:
            inv = c.inventory
            for n in (1, 2, 3):
                try:
                    if (not inv.process_path("backend", n).is_file()
                            or not self._lease_absent(inv.lease_path(n))):
                        continue
                    supervisor = Supervisor(inv)
                    with Gate(inv).authorize("wake"), c._slot_lock(n), supervisor.lifecycle():
                        if inv.idle_backend_expected() or not self._lease_absent(inv.lease_path(n)):
                            continue
                        selected = _controllers(self.controller, create_state=False)
                        if (self._record() != value or self._fingerprint() != value["fingerprint"]
                                or [t.inventory for t in selected] != [t.inventory for t in self.controllers]):
                            raise SlotError("runtime changed before backend retirement")
                        if supervisor.process_state("backend", n) == "running":
                            supervisor._stop_backend_unlocked(n)
                except DirectoryLockBusy:
                    continue  # The next observation retries this number.
                except (OSError, SlotError, ValueError) as exc:
                    print(f"runtime {inv.repo_role} wt{n} retirement deferred: {exc}",
                          file=sys.stderr, flush=True)

    def start(self) -> dict:
        with self.activity(wake=True):
            value = self._record()
            if value is not None:
                self._retire_released(value)
            return self.status()

    def status(self) -> dict:
        self._resolve()
        value = self._record()
        alive = self._alive(value)
        slots = []
        for c in self.controllers:
            slots.extend(Supervisor(c.inventory).status()["slots"])
        listeners = any(item["proxy_running"] or item["backend_running"]
                        or item["proxy_state"] != "down" or item["backend_state"] != "down"
                        for item in slots)
        if not listeners:
            listeners = any(
                _port_open(str(c.inventory.raw["server"]["host"]),
                           int(c.inventory.slot(n)[f"{kind}_port"]))
                for c in self.controllers for n in (1, 2, 3) for kind in ("proxy", "backend")
            )
        leases = self._leases()
        if alive:
            assert value is not None
            phase = ("unknown" if not self._owns(value)
                     else "stale" if value["fingerprint"] != self._fingerprint()
                     else "awake" if self._ready(value) else "starting")
        else:
            phase = "orphaned" if listeners or leases else "dormant"
        return {"state": phase,
                "idle_grace_seconds": IDLE_SECONDS, "shared_slots": 3,
                "active_leases": leases, "slots": slots}

    def stop(self) -> dict:
        # Refuse rather than wait for active/pending operations; no race with a
        # new acquire because admission is excluded until all endpoints stop.
        with self._lock("activity.lock", nonblocking=True):
            with self._lock("startup.lock"):
                self._resolve()
                self._ensure_quiescent()
                value = self._record()
                if value is not None:
                    self._terminate(value)
                self._stop_endpoints()
                (self.root / "daemon.json").unlink(missing_ok=True)
                (self.root / "ready.json").unlink(missing_ok=True)
                return self.status()

    def run(self, nonce: str) -> None:
        os.environ["LEAN_SLOT_OWNER_PID"]=str(os.getpid())
        self._resolve()
        # Internal daemon is started only by the selected public entry point.
        if self.controller.inventory.repo_role != self.public.inventory.repo_role:
            raise SlotError("runtime daemon must use the public inventory")
        deadline = time.monotonic() + START_SECONDS
        while time.monotonic() < deadline:
            value = self._record()
            if value and value["nonce"] == nonce and value["pid"] == os.getpid():
                if (not self._alive(value) or not self._owns(value)
                        or value["fingerprint"] != self._fingerprint()):
                    raise SlotError("runtime daemon identity does not match its receipt")
                break
            time.sleep(.05)
        else:
            raise SlotError("runtime daemon has no startup receipt")
        atomic_json(self.root / "ready.json", {
            "nonce": nonce, "pid": value["pid"], "signature": value["signature"],
        })
        idle = IdleClock()
        next_refresh = time.monotonic() + REFRESH_SECONDS
        while True:
            active = True
            refresh_active = False
            now = time.monotonic()
            try:
                with self._lock("activity.lock", nonblocking=True):
                    if self._record() != value:
                        return
                    active = self._busy_reason() is not None
                    refresh_active = self._leases() > 0
                    if idle.observe(now=now, idle=not active, generation=self._generation()):
                        try:
                            self._ensure_quiescent()
                            # Check current selection again before touching endpoints.
                            self._assert_current_inventories()
                            selected = _controllers(self.controller, create_state=False)
                            if [c.inventory for c in selected] != [c.inventory for c in self.controllers]:
                                raise SlotError("selected runtime inventories changed")
                            self._stop_endpoints()
                        except (SlotError, OSError, ValueError) as exc:
                            print(f"runtime idle stop deferred: {exc}", file=sys.stderr, flush=True)
                            idle.since = None
                        else:
                            (self.root / "daemon.json").unlink(missing_ok=True)
                            (self.root / "ready.json").unlink(missing_ok=True)
                            return
            except RuntimeBusy:
                # A shared activity lock is pending or active demand.
                idle.since = None
                refresh_active = True
            except (SlotError, OSError, ValueError) as exc:
                # Unreadable state is never evidence of idle. Keep admission
                # fail-closed and report the fault instead of orphaning proxies.
                idle.since = None
                print(f"runtime idle check unavailable: {exc}", file=sys.stderr, flush=True)

            if active:
                # Slot and lifecycle locks are non-blocking. A busy pair will
                # retry at the next existing observation, even during a long wait.
                try:
                    with self._lock("activity.lock", shared=True, nonblocking=True):
                        self._retire_released(value)
                except (SlotError, OSError, ValueError) as exc:
                    print(f"runtime backend retirement deferred: {exc}", file=sys.stderr, flush=True)

            if now >= next_refresh:
                next_refresh = now + REFRESH_SECONDS
                if refresh_active:
                    # Existing freshness cadence while work is active; no
                    # perpetual polling of idle/dormant workspaces.
                    try:
                        with self._lock("activity.lock", shared=True, nonblocking=True):
                            if self._record() != value:
                                return
                            selected = _controllers(self.controller, create_state=False)
                            if ([c.inventory for c in selected] != [c.inventory for c in self.controllers]
                                    or self._fingerprint() != value["fingerprint"]):
                                print("runtime freshness deferred: stale runtime; restart at an idle boundary",
                                      file=sys.stderr, flush=True)
                            else:
                                result = check(self.public, refresh=True)
                                if result["builds"] or result["disposition"] not in {
                                    "current", "source-equivalent-pinned", "refreshed"
                                }:
                                    print(f"runtime freshness: {result['disposition']}",
                                          file=sys.stderr, flush=True)
                    except (SlotError, OSError, ValueError) as exc:
                        print(f"runtime freshness unavailable: {exc}", file=sys.stderr, flush=True)
            time.sleep(OBSERVE_SECONDS)
