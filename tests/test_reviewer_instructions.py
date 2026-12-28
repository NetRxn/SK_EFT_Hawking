"""The per-bundle review guide says how to check, never what the answer is.

A result copied into reviewer instructions is a second record that no proof updates: once the
proof is corrected, the reviewer reports the corrected paper as wrong. These tests check the
form of the guide's bundle sections. A fact written in plain words passes them.
"""
from __future__ import annotations

from pathlib import Path
import re

import pytest

from scripts.bundle_registry import BUNDLE_CODES
from scripts.lean_dep_store import read

ROOT = Path(__file__).resolve().parents[1]
GUIDE = ROOT / "docs/agents/claims-reviewer-bundle-prompts.md"

_HEADING = re.compile(r"^### ([A-Z]\d*)\. .*$", re.MULTILINE)
_CODE_SPAN = re.compile(r"`([^`]*)`")
_BUNDLE_REF = re.compile(rf"\b(?:{'|'.join(sorted(BUNDLE_CODES, key=len, reverse=True))})\b")
_STATED = {
    "digit": re.compile(r"\d"),
    "mathematical relation": re.compile(r"[=<>≈≃≅≡≠≤≥∝±×√∣|⁰¹²³⁴-⁹₀-₉ℤℝ]|\\(?:frac|sim|approx|mid|le|ge)\b"),
    "verdict": re.compile(r"\bBLOCKERS?\b|\bfindings?\b|\bPASS\b|\bFAIL\b|\brefuted by\b|\breject\b|\bis (?:an error|wrong|false)\b|\bmust "
                          r"(?:match|equal|read|say|state)\b", re.IGNORECASE),
}


def _sections(text: str) -> dict[str, str]:
    heads = list(_HEADING.finditer(text))
    ends = [h.start() for h in heads[1:]] + [len(text)]
    return {h.group(1): text[h.end():end] for h, end in zip(heads, ends)}


def _stated_answers(section: str) -> list[str]:
    prose = _BUNDLE_REF.sub("", _CODE_SPAN.sub("", section))
    return [f"{kind}: {line.strip()}" for line in prose.splitlines()
            for kind, pattern in _STATED.items() if pattern.search(line)]


def _unresolved(section: str, names: set[str]) -> list[str]:
    """Code spans that are neither a path in the repository nor a known name."""
    return [span for span in _CODE_SPAN.findall(" ".join(section.split()))
            if not (ROOT / span).exists() and span not in names]


@pytest.fixture(scope="module")
def known_names() -> set[str]:
    names = {"EXPERIMENTS", "PARAMETER_PROVENANCE"}
    for record in read(ROOT / "lean/lean_deps.json"):
        names.update((record["name"], record["name"].rsplit(".", 1)[-1]))
        names.update((record["module"], record["module"].rsplit(".", 1)[-1]))
    return names


def test_every_bundle_has_one_section():
    codes = [m.group(1) for m in _HEADING.finditer(GUIDE.read_text(encoding="utf-8"))]
    assert sorted(codes) == sorted(BUNDLE_CODES)


def test_bundle_sections_state_no_answers():
    stated = {code: found for code, body in _sections(GUIDE.read_text(encoding="utf-8")).items()
              if (found := _stated_answers(body))}
    assert not stated, ("Reviewer instructions name the question and the source, not the answer. "
                        f"Move these to the theorem, source, paper or issue: {stated}")


def test_bundle_sections_point_at_things_that_exist(known_names):
    missing = {code: found for code, body in _sections(GUIDE.read_text(encoding="utf-8")).items()
               if (found := _unresolved(body, known_names))}
    assert not missing, f"Unresolved paths or names in the review guide: {missing}"


@pytest.mark.parametrize("line", [
    "- The generation count must satisfy `N_f ≡ 0 mod 3`.",
    "- Newton constant 12π/(N_f Λ²).",
    "- Any prose claiming a continuum Chern integral is a **BLOCKER**.",
    "- D3 and L1 must match on the bound.",
    "- Reject any claim of priority.",
    "- See `lean/SKEFTHawking/NoSuchModule.lean`.",
])
def test_a_stated_answer_in_the_real_guide_is_caught(line, known_names):
    text = GUIDE.read_text(encoding="utf-8")
    seeded = _sections(text.replace("**Examine:**", f"**Examine:**\n{line}", 1))
    assert any(_stated_answers(body) or _unresolved(body, known_names) for body in seeded.values())
