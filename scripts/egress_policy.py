#!/usr/bin/env python3
"""Check a research request on stdin or propose a scoped grant in the source guard."""
import argparse
import os
import re
import sys
import tempfile
from datetime import date
from pathlib import Path
from types import ModuleType
from urllib.parse import urlsplit

REPO = Path(__file__).resolve().parents[1]
_INFER = {"github.com", "raw.githubusercontent.com"}
_CODE = _INFER | {"gitlab.com", "bitbucket.org", "gist.github.com", "codeberg.org",
                  "sourceforge.net", "hub.docker.com"}
# Common site routes are not repository owners. Review the actual repository
# before approving a grant. Offline validation cannot establish that it exists.
_SITE_ROUTES = set("""
    about account actions apps assets auth blog business codespaces collections contact
    copilot customer-stories dashboard discussions education enterprise enterprises events
    explore features gist github github-copilot github-marketplace github-sponsors issues
    join login logout marketplace new notifications organizations orgs password_reset
    pricing products projects pulls readme search security sessions settings signup site
    solutions sponsors stars support team teams topics trending users watch
""".split())
_LABEL = r"(?!xn--)[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?"
_PROJECT = r"/[a-zA-Z0-9][a-zA-Z0-9-]{0,38}/[a-zA-Z0-9_][a-zA-Z0-9_.-]{0,99}"


def _guard_path():
    path, = REPO.glob(".claude/plugins/*/scripts/harness_web_egress_guard.py")
    if path.resolve() != path:
        raise ValueError
    return path


def _load(path, source):
    # Probe the exact proposed bytes, never a cached import or a half-written file.
    guard = ModuleType("_egress_guard")
    guard.__file__ = str(path)
    exec(compile(source, str(path), "exec"), vars(guard))
    return guard


def _denied(guard, tool, **fields):
    return guard.evaluate({"tool_name": tool, "tool_input": fields}) is not None


def check(kind: str, text: str) -> int:
    """Return 0 for allow, 1 for deny, 2 for errors. Never echo input or guard diagnostics."""
    try:
        path = _guard_path()
        guard = _load(path, path.read_bytes())
        if not text.strip() or re.search(r"[\x00-\x08\x0b-\x1f\x7f\ud800-\udfff]", text):
            return 1
        if kind == "search":
            return int(_denied(guard, "WebSearch", query=text))
        if kind != "fetch":
            return 2
        url, _, prompt = text.partition("\n")
        return int(_denied(guard, "WebFetch", url=url, prompt=prompt))
    except Exception:
        return 2


def _target(value, prefix):
    url = value.startswith("https://")
    if (not value.isascii() or re.search(r"[\s\\%?#\x00-\x1f\x7f]", value)
            or (not url and "/" in value)):
        raise ValueError
    parsed = urlsplit(value if url else "https://" + value)
    host = parsed.netloc.lower()
    if (len(host) > 253 or not re.fullmatch(rf"(?:{_LABEL}\.)+[a-z]{{2,63}}", host)
            or host.endswith((".local", ".internal", ".lan", ".onion", ".localhost", ".arpa"))
            or re.fullmatch(r"(?:ac|co|com|edu|gov|net|org)\.[a-z]{2}", host)):
        raise ValueError
    if host not in _CODE and (
            host in {"github.io", "githubusercontent.com", "docker.com"}
            or host.endswith(".githubusercontent.com")
            or any(host.startswith(h + ".") or host.endswith("." + h) for h in _CODE)):
        raise ValueError
    if parsed.path not in ("", "/"):
        if (prefix is not None or not re.fullmatch(r"(?:/[\w.~+-]+)+/?", parsed.path, re.ASCII)
                or any(part in {".", ".."} for part in parsed.path.split("/"))):
            raise ValueError
        if host in _INFER:
            prefix = "/".join(parsed.path.split("/")[:3])
    if prefix is not None:
        if (not re.fullmatch(_PROJECT, prefix) or ".." in prefix or "--" in prefix.split("/")[1]
                or prefix.lower().endswith((".git", ".")) or "-/" in prefix):
            raise ValueError
        if host in _INFER and prefix.split("/")[1].lower() in _SITE_ROUTES:
            raise ValueError
    elif host in _CODE:
        raise ValueError
    return host, prefix


def _replace(path, original, proposed):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
        tmp = Path(out.name)
        try:
            out.write(proposed)
            out.flush()
            tmp.chmod(path.stat().st_mode & 0o777)
            if path.read_bytes() != original:
                raise ValueError
            os.replace(tmp, path)
        finally:
            tmp.unlink(missing_ok=True)


def propose(domain, reason, date_string, prefix=None) -> tuple[bytes, str]:
    """Validate without writing. A redundant grant returns the original source bytes."""
    path = _guard_path()
    source = path.read_bytes()
    guard = _load(path, source)
    host, prefix = _target(domain, prefix)
    if (not reason.strip() or not reason.isprintable()
            or re.search(r"\b(private|confidential|secret)\b|@|://|\\|(?:^|\s)~?/", reason, re.I)
            or date.fromisoformat(date_string).isoformat() != date_string
            or _denied(guard, "WebSearch", query=reason, url=domain, path=prefix)):
        raise ValueError
    if guard._host_allowed(host) or (prefix and guard._path_allowed(host, prefix)):
        return source, "Already covered. No change."
    if not prefix and any(h == host or h.endswith("." + host) for h, _ in guard._PATH_WHITELIST):
        raise ValueError
    name = "_PATH_WHITELIST" if prefix else "_WHITELIST"
    target = (host, prefix) if prefix else host
    anchor = f"\n{name} = (\n".encode()
    if source.count(anchor) != 1:
        raise ValueError
    entry = f"    {target!r},  # {reason} (added {date_string})\n".encode()
    proposed = source.replace(anchor, anchor + entry)
    fresh = _load(path, proposed)
    if (getattr(fresh, name) != (target, *getattr(guard, name))
            or _denied(fresh, "WebFetch", url=f"https://{host}{prefix or '/'}")):
        raise ValueError
    scope = prefix or " and subdomains"
    return proposed, f"Would grant {host}{scope} (dated {date_string})."


def cmd_add(args):
    path = _guard_path()
    source = path.read_bytes()
    proposed, summary = propose(args.domain, args.reason, args.date, args.path)
    if args.dry_run or proposed == source:
        print(summary)
    else:
        _replace(path, source, proposed)
        print("Updated source. Review and test before committing, syncing and restarting.")
    return 0


class _Parser(argparse.ArgumentParser):
    def error(self, message):
        self.exit(2, "Invalid arguments. Use --help. Supply check input on stdin only.\n")


def main(argv=None):
    parser = _Parser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check", help="read a query or URL on line one followed by optional prompt")
    c.add_argument("kind", choices=("search", "fetch"))
    a = sub.add_parser("add", help="add a host or scope a GitHub HTTPS URL to its repository")
    a.add_argument("domain")
    a.add_argument("--for", dest="reason", required=True, help="public rationale for the grant")
    a.add_argument("--path", help="explicit /owner/repo on a bare host")
    a.add_argument("--date", default=date.today().isoformat())
    a.add_argument("--dry-run", action="store_true")
    args = parser.parse_args(argv)
    try:
        if args.cmd == "check":
            return check(args.kind, sys.stdin.read())
        return cmd_add(args)
    except Exception:
        print("Refused. Check guard, host, repository scope, rationale and date.", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
