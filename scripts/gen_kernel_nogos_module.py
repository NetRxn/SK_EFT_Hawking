#!/usr/bin/env python3
"""Regenerate ``lean/SKEFTHawking/KernelNoGos.lean`` — the Lean-side consolidated fence for the
kernel-verified no-gos.

**DERIVED artifact — never hand-edit the ``.lean`` output.** The single source of truth is the
``KERNEL_NOGO_REGISTRY`` in ``src/core/constants.py`` (already consumed by ``atlas_view.py`` for the
negative frontier and by ``validate.py`` for the ``nogo_substrate_integrity`` gate). This script adds
a *Lean-visible* view of that same registry: it resolves each backing refutation theorem's source
module, then emits a module that

  (a) ``import``s every source module (so the module is in the build closure), and
  (b) re-exports each backing theorem under an ``alias`` whose docstring is the registry's
      ``false_statement`` — i.e. a single browsable place a Lean developer sees the fenced forks.

Because it is generated from the registry, it **cannot drift**: adding a no-go to the registry and
re-running this (or ``sync.py``) regenerates the module; the ``sync_manifest`` staleness edge flags
it if it is ever out of date (pre-commit + ``/sync`` both check it). The compiler itself becomes the
fence — if a backing theorem is renamed/removed, this module fails to build.

Usage:  ``python scripts/gen_kernel_nogos_module.py [--check]``
  (no args) writes the module; ``--check`` exits 1 (without writing) if the on-disk module differs
  from a fresh render — the staleness detector used by ``sync_manifest``.

Stdlib only (plus the in-repo ``src.core.constants``).
"""
from __future__ import annotations

import argparse
import os
from dataclasses import dataclass
import re
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
LEAN = ROOT / "lean"
LEAN_SRC = LEAN / "SKEFTHawking"
OUT = LEAN_SRC / "KernelNoGos.lean"

sys.path.insert(0, str(ROOT))
from src.core.constants import KERNEL_NOGO_REGISTRY  # noqa: E402

class ResolutionError(RuntimeError):
    """A direct, unambiguous source declaration could not be established."""


# This is deliberately a source-command scanner, not a Lean elaborator. The
# registry references explicit declarations; generated/exported aliases and
# syntax extensions are not accepted in place of a source owner.
_IDENT_PART = r"(?:[\w'₀-₉]+|«[^»\n]+»)"
_IDENT = rf"{_IDENT_PART}(?:\.{_IDENT_PART})*"
_MODIFIER = r"(?:private|protected|public|local|scoped|noncomputable|unsafe|partial|meta)"
_PREFIX = rf"(?:(?:@\[[^\]]*\]|{_MODIFIER})\s+)*"
_SCOPE = r"namespace|section|end|mutual"
_DECL = r"theorem|lemma|def|abbrev|opaque|axiom|constant"
_COMMAND_RE = re.compile(
    rf"^[ \t]*(?:(?P<mods>{_PREFIX})(?P<kind>{_SCOPE})"
    rf"(?:[ \t]+(?P<label>{_IDENT}))?[ \t]*$"
    rf"|(?P<declmods>{_PREFIX})(?P<decl>{_DECL})"
    rf"\s+(?P<name>{_IDENT})(?=\s|[(:{{\[⦃]|\.\{{|$))",
    re.MULTILINE,
)
# Unsupported command layouts must not silently establish another scope or
# hide a second possible owner of a registry name. Check these independently
# of the supported command matcher.
_SCOPE_TOKEN_RE = re.compile(rf"(?<![\w'.])(?P<kind>{_SCOPE})(?![\w'.])")
_VISIBILITY_RE = re.compile(
    rf"(?<![\w'.])(?:private|public)\s+{_PREFIX}(?P<command>{_DECL}|{_SCOPE})\b"
)
_ANY_DECL_RE = re.compile(
    rf"\b(?P<decl>{_DECL})\s+(?P<name>{_IDENT})"
    rf"(?=\s|[(:{{\[⦃]|\.\{{|$)"
)
_COMMENT_DELIMITER = re.compile(r"/-|-/")
_LEXEME = re.compile(r'/\-|--|r\#+"|"|«|(?<![\w\'])\'(?:\\.|[^\\\'\n])\'')
_STRING_END = re.compile(r'(?:\\[\s\S]|[^"\\])*"')
_QUOTED_SIMPLE = re.compile(r"«([\w'₀-₉]+)»")


@dataclass(frozen=True)
class Declaration:
    module: str
    kind: str
    path: Path
    line: int


def _mask_noncode(text: str, path: Path) -> str:
    """Blank nested comments and string/char literals, preserving line positions."""
    chunks = []
    pos = 0
    while match := _LEXEME.search(text, pos):
        start, stop = match.span()
        chunks.append(text[pos:start])
        token = match.group()
        if token == "«":
            # Preserve quoted identifiers; comments inside them are not syntax.
            end = text.find("»", stop)
            if end < 0:
                raise ResolutionError(f"unterminated quoted identifier: {path}")
            if "\n" in text[start:end]:
                raise ResolutionError(f"unsupported multiline quoted identifier: {path}")
            chunks.append(text[start:end + 1])
            pos = end + 1
            continue
        if token == "/-":
            depth = 1
            while depth:
                delim = _COMMENT_DELIMITER.search(text, stop)
                if delim is None:
                    raise ResolutionError(f"unterminated block comment: {path}")
                depth += 1 if delim.group() == "/-" else -1
                stop = delim.end()
        elif token == "--":
            end = text.find("\n", stop)
            stop = len(text) if end == -1 else end
        elif token.startswith("r#"):
            end_token = '"' + token[1:-1]
            end = text.find(end_token, stop)
            if end < 0:
                raise ResolutionError(f"unterminated raw string: {path}")
            stop = end + len(end_token)
        elif token == '"':
            end = _STRING_END.match(text, stop)
            if end is None:
                raise ResolutionError(f"unterminated string: {path}")
            stop = end.end()
        chunks.append(re.sub(r"[^\n]", " ", text[start:stop]))
        pos = stop
    chunks.append(text[pos:])
    code = "".join(chunks)
    # A syntax quotation is data, not a source command. Its comments and
    # strings are already masked, so balanced parentheses delimit the quote.
    quote = re.compile(r"`\(")
    parens = re.compile(r"[()]")
    chunks = []
    pos = 0
    while start := quote.search(code, pos):
        chunks.append(code[pos:start.start()])
        stop, depth = start.end(), 1
        while depth:
            token = parens.search(code, stop)
            if token is None:
                raise ResolutionError(f"unterminated syntax quotation: {path}")
            depth += 1 if token.group() == "(" else -1
            stop = token.end()
        chunks.append(re.sub(r"[^\n]", " ", code[start.start():stop]))
        pos = stop
    chunks.append(code[pos:])
    return "".join(chunks)


def _name_parts(name: str) -> tuple[str, ...]:
    # Quoted simple identifier components have the same Lean Name as bare
    # ones. Non-simple quoted components are outside this registry's format;
    # don't conflate an embedded dot with a namespace separator.
    unquoted = _QUOTED_SIMPLE.sub(r"\1", name)
    if "«" in unquoted or "»" in unquoted:
        raise ResolutionError(f"unsupported quoted name {name!r}")
    return tuple(unquoted.split("."))


def _close_scope(scopes: list[tuple[str, tuple[str, ...], bool]], name: str | None,
                 path: Path, line: int) -> None:
    if not scopes:
        raise ResolutionError(f"unmatched end at {path}:{line}")
    if name is None:
        if scopes[-1][1]:
            raise ResolutionError(f"unnamed end for named scope at {path}:{line}")
        scopes.pop()
        return
    closing = _name_parts(name)
    kind = scopes[-1][0]
    # Lean permits one end to remove a suffix crossing consecutive scopes of
    # the same kind (e.g. namespace A.B; namespace C; end B.C).
    while closing and scopes and scopes[-1][0] == kind and scopes[-1][1]:
        _, parts, public = scopes[-1]
        n = min(len(parts), len(closing))
        if closing[-n:] != parts[-n:]:
            break
        closing = closing[:-n]
        if len(parts) == n:
            scopes.pop()
        else:
            scopes[-1] = (kind, parts[:-n], public)
    if closing:
        raise ResolutionError(f"mismatched end {name!r} at {path}:{line}")


def _source_declarations(path: Path, text: str, wanted: set[str]) -> list[tuple[str, Declaration]]:
    code = _mask_noncode(text, path)
    # Lean's #exit command terminates parsing/elaboration of this file.
    # A declaration-like tail cannot be an importable source owner. Ignore
    # quoted identifiers as well as masked comments/strings/quotations.
    control = re.sub(r"«[^»\n]+»", lambda m: " " * len(m.group()), code)
    terminal = re.search(r"(?<![\w'])#exit(?![\w'])", control)
    if terminal:
        code = code[:terminal.start()]
        control = control[:terminal.start()]
    if re.search(r"\bwith_weak_namespace\b", code):
        raise ResolutionError(f"unsupported temporary namespace command: {path}")
    module = ".".join(path.relative_to(LEAN).with_suffix("").parts)
    scopes: list[tuple[str, tuple[str, ...], bool]] = []
    matches = []
    commands = list(_COMMAND_RE.finditer(code))
    known_scope = {m.start("kind") for m in commands if m["kind"]}
    known_decl = {m.start("decl") for m in commands if m["decl"]}
    wanted_short = {name.rsplit(".", 1)[-1] for name in wanted}
    for token in _SCOPE_TOKEN_RE.finditer(control):
        if token.start("kind") not in known_scope:
            raise ResolutionError(f"unsupported scope command at {path}:{code.count(chr(10), 0, token.start()) + 1}")
    # An inline prefix can otherwise detach a visibility modifier from
    # a declaration starting on the following line.
    starts = {m.start("kind" if m["kind"] else "decl"): m.start() for m in commands}
    for token in _VISIBILITY_RE.finditer(control):
        if starts.get(token.start("command"), -1) > token.start():
            line = code.count("\n", 0, token.start()) + 1
            raise ResolutionError(f"unsupported visibility layout at {path}:{line}")
    for token in _ANY_DECL_RE.finditer(code):
        if token.start("decl") in known_decl:
            continue
        if token["name"].split(".")[-1].strip("«»") in wanted_short:
            raise ResolutionError(f"unsupported potential backing declaration at {path}:{code.count(chr(10), 0, token.start()) + 1}")
    # The optional Lean module header is a token, not a whole line. Leading
    # whitespace/comments and a following import on the same line are valid.
    # Public declarations/sections remain importable in this private-default
    # mode. Do not mistake later uses of the word "module" for that header.
    private_default = bool(re.match(r"(?:\ufeff)?\s*module(?=\s|$)", code))
    # Track only explicit top-level commands in this source convention. Scoped
    # section variables/open imports never add a namespace prefix.
    for found in commands:
        line = code.count("\n", 0, found.start()) + 1
        kind = found["kind"]
        if kind in {"namespace", "section", "mutual"}:
            label = found["label"]
            if kind == "namespace" and label is None:
                raise ResolutionError(f"missing namespace name at {path}:{line}")
            mods = re.sub(r"@\[[^\]]*\]", "", found["mods"]).split()
            scopes.append((kind, _name_parts(label) if label else (), "public" in mods))
        elif kind == "end":
            _close_scope(scopes, found["label"], path, line)
        else:
            parts = _name_parts(found["name"])
            prefix = tuple(p for k, labels, _public in scopes if k == "namespace" for p in labels)
            if parts[0] == "_root_":
                fq = ".".join(parts[1:])
            else:
                fq = ".".join(prefix + parts)
            if fq not in wanted:
                continue
            mods = re.sub(r"@\[[^\]]*\]", "", found["declmods"]).split()
            if set(mods) & {"private", "local", "scoped"}:
                continue  # these cannot be imported as that public FQN
            if private_default and "public" not in mods and not any(pub for _, _, pub in scopes):
                continue
            matches.append((fq, Declaration(module, found["decl"], path, line)))
    return matches


def _resolve_declarations(names: set[str]) -> dict[str, Declaration]:
    """Require one explicit in-tree declaration for each registry FQN.

    Read current source, not a possibly stale extracted graph. The generated
    fence cannot contribute its own provenance. No suffix match, first-match
    tie breaker or skipped unreadable source is accepted.
    """
    locations: dict[str, list[Declaration]] = {name: [] for name in names}
    # Raw suffix prefilter only avoids parsing files with no possible target;
    # every candidate still has to match its full namespace-qualified name.
    short = re.compile("|".join(re.escape(n.split(".")[-1]) for n in sorted(names)))
    def unreadable(exc: OSError) -> None:
        raise exc

    files = sorted(Path(folder) / filename
                   for folder, _, filenames in os.walk(LEAN_SRC, onerror=unreadable)
                   for filename in filenames if filename.endswith(".lean"))
    for path in files:
        if path == OUT:
            continue
        text = path.read_text(encoding="utf-8")
        if not short.search(text):
            continue
        for name, declaration in _source_declarations(path, text, names):
            locations[name].append(declaration)
    result = {}
    errors = []
    for name, found in sorted(locations.items()):
        if len(found) != 1:
            details = ", ".join(f"{d.path.relative_to(LEAN)}:{d.line}" for d in found)
            errors.append(f"{name}: {'ambiguous (' + details + ')' if found else 'not found as an explicit public source declaration'}")
        elif found[0].kind in {"axiom", "constant"}:
            errors.append(f"{name}: unsupported backing declaration kind {found[0].kind}")
        else:
            result[name] = found[0]
    if errors:
        raise ResolutionError("unresolved kernel no-go backing declarations:\n" + "\n".join(errors))
    return result

def _alias_name(short: str, used: set[str]) -> str:
    """A collision-free `nogo_`-prefixed alias handle for the KernelNoGos namespace."""
    base = f"nogo_{short}"
    name = base
    i = 2
    while name in used:
        name = f"{base}_{i}"
        i += 1
    used.add(name)
    return name


def _wrap(text: str, width: int = 108, indent: str = "  ") -> list[str]:
    """Soft-wrap a docstring/comment body to keep lines readable (mathlib 100-col convention leeway)."""
    words = text.split()
    lines: list[str] = []
    cur = indent.rstrip("\n")
    for w in words:
        if cur and len(cur) + 1 + len(w) > width:
            lines.append(cur)
            cur = indent + w
        else:
            cur = (cur + " " + w) if cur.strip() else (indent + w)
    if cur.strip():
        lines.append(cur)
    return lines


def render() -> str:
    # Collect, in registry order, each fork's resolved backing theorems.
    forks: list[dict] = []
    imports: set[str] = set()
    names = {t for e in KERNEL_NOGO_REGISTRY.values() for t in (e.get("backing_theorems") or [])}
    locations = _resolve_declarations(names) if names else {}
    for key, e in KERNEL_NOGO_REGISTRY.items():
        fid = e.get("fork_id", key)
        false_statement = (e.get("false_statement") or "").strip()
        # Optional citation bound: exactly what the backing theorems do and do NOT support. Present
        # when an entry has previously been over-cited; rendered verbatim so a reader of the Lean
        # fence sees the limit at the same place they read the claim.
        scope_limit = (e.get("scope_limit") or "").strip()
        kind = e.get("nogo_kind", "?")
        backing = list(e.get("backing_theorems") or [])
        resolved: list[tuple[str, str, Declaration]] = []  # (short, fq, source)
        for t in backing:
            declaration = locations[t]
            imports.add(declaration.module)
            resolved.append((t.split(".")[-1], t, declaration))
        forks.append({
            "key": key, "fid": fid, "false_statement": false_statement, "kind": kind,
            "scope_limit": scope_limit,
            "backing": backing, "resolved": resolved,
        })

    lines: list[str] = []
    ap = lines.append

    # --- module docstring: the human-readable "clearly avoid" index ---
    ap("/-")
    ap("# Kernel-verified NO-GO fence — the consolidated register (GENERATED)")
    ap("")
    ap("**DO NOT HAND-EDIT.** This module is regenerated by `scripts/gen_kernel_nogos_module.py`")
    ap("from the single source of truth `KERNEL_NOGO_REGISTRY` (`src/core/constants.py`) and is kept")
    ap("fresh by the `sync_manifest` staleness edge (pre-commit + `/sync`). It gathers EVERY")
    ap("kernel-checked no-go of the project into one place so future work — and fresh-context")
    ap("workers — see the provably-false forks that must NEVER be re-derived, and so the compiler")
    ap("itself enforces their presence: if a backing refutation theorem is renamed or removed, this")
    ap("module fails to build (the fence is down → investigate before proceeding).")
    ap("")
    ap("Companion registers: the machine `KERNEL_NOGO_REGISTRY` (Python; feeds the atlas negative")
    ap("frontier + `validate.py --check nogo_substrate_integrity`) and the prose")
    ap("`docs/dev-loops/SETTLED_FORKS.md` (policy/route bans, not kernel-encodable).")
    ap("")
    ap("## The register (fork-id → FALSE statement → backing theorem[s])")
    ap("")
    for i, fk in enumerate(forks, 1):
        ap(f"{i}. `{fk['fid']}` [{fk['kind']}]")
        for wl in _wrap(fk["false_statement"] or "(no false-statement recorded)", indent="   "):
            ap(wl)
        if fk["scope_limit"]:
            for wl in _wrap("SCOPE LIMIT — " + fk["scope_limit"], indent="   "):
                ap(wl)
        if fk["resolved"]:
            ap("   backing: " + ", ".join(f"`{s}`" for s, _, _ in fk["resolved"]))
        if not fk["backing"]:
            ap("   (structural/prose fork — no single backing theorem; see SETTLED_FORKS.md)")
        ap("")
    ap("-/")

    # --- imports (deduped, sorted) ---
    for mod in sorted(imports):
        ap(f"import {mod}")
    ap("")
    ap("namespace SKEFTHawking.KernelNoGos")
    ap("")

    # --- per-theorem re-export aliases (the compile-time fence + reusable handles) ---
    used: set[str] = set()
    any_alias = False
    for fk in forks:
        for short, fq, declaration in fk["resolved"]:
            any_alias = True
            handle = _alias_name(short, used)
            summary = (fk["false_statement"] or "").strip()
            # keep the per-alias docstring to a single tight sentence pointing at the fork
            first = summary.split(". ")[0].strip()
            if first and not first.endswith("."):
                first += "."
            limit = (" ⚠ SCOPE-LIMITED — read the SCOPE LIMIT for this fork in the module docstring "
                     "before citing it; it supports LESS than the headline suggests."
                     if fk["scope_limit"] else "")
            backing_role = ("Backing refutation" if declaration.kind in {"theorem", "lemma"}
                            else "Backing construction (not a standalone refutation)")
            ap(f"/-- NO-GO [`{fk['fid']}`] — do NOT re-derive. FALSE: {first} "
               f"{backing_role}: `{fq}`.{limit} -/")
            ap(f"alias {handle} := {fq}")
            ap("")
    if not any_alias:
        ap("-- (no kernel-backed no-gos resolved; every registry entry is structural/prose.)")
        ap("")
    ap("end SKEFTHawking.KernelNoGos")
    out = "\n".join(lines)
    if not out.endswith("\n"):
        out += "\n"
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true",
                    help="exit 1 (without writing) if the on-disk module differs from a fresh render")
    args = ap.parse_args(argv)
    try:
        fresh = render()
    except (ResolutionError, OSError, UnicodeError) as exc:
        print(f"ERROR: kernel no-go generation blocked: {exc}", file=sys.stderr)
        return 1
    if args.check:
        current = OUT.read_text(encoding="utf-8") if OUT.exists() else ""
        if current != fresh:
            print(f"STALE: {OUT.relative_to(ROOT)} differs from a fresh render of KERNEL_NOGO_REGISTRY")
            return 1
        print(f"fresh: {OUT.relative_to(ROOT)}")
        return 0
    OUT.write_text(fresh, encoding="utf-8")
    n_forks = len(KERNEL_NOGO_REGISTRY)
    n_alias = fresh.count("\nalias ")
    print(f"wrote {OUT.relative_to(ROOT)}  ({n_forks} forks, {n_alias} backing-theorem aliases)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
