# External Navier–Stokes intake verification — 2026-09-11

Historical receipt of the September 11, 2026 isolated upstream build. Restored
to the documentation archive in December 2026; the JSON and compiler log are
unchanged historical evidence, not a new build. The current project uses the
[curated uniqueness library](../../references/navier-stokes-uniqueness/README.md),
not the historical submodule. Its port manifest owns current source provenance.

Acceptance scope at intake: unmodified pinned source intake and source-backed reuse assessment.
This record does not certify an in-project theorem, a full manuscript review, or
Millennium Prize acceptance.

## Provenance

- Source: `https://github.com/openai/NavierStokesAndEuler.git`.
- Commit: `f9e8bc5b38b6e212696e8a30e3e91517af887bbd`.
- License: Apache-2.0, preserved in the unmodified Git submodule.
- Toolchain: `leanprover/lean4:v4.34.0-rc2`, installed alongside existing toolchains.
- Mathlib: `85e3a25e006c35636f0e53b0e9296caca2685bc0`.
- Comparator: `19e111e2141cf333c7daff0f64c5f24acc91dd2e`.
- Full transitive dependency revisions: upstream `lake-manifest.json` at the pin.

`source-audit.json` records the source-tree SHA, SHA-256 hashes of the Lean source,
and local import closures. The build checkout is a separate workspace-local clone
of the same pin. Hash comparison against the populated submodule passed. Both
upstream working trees were clean at that comparison.

## Checks and limits

| Check | Result | Meaning |
|---|---|---|
| Source commit, clean tree and per-file hash comparison | PASS | Recorded source and the populated submodule agree. |
| Local source import traversal | PASS | NS solution closure has 609 local modules; Euler solution closure has 1,829. Neither imports `ComparatorChallenges`. |
| Lexical escape-token scan after stripping nested comments/strings | PASS in those local closures | No `sorry`, `admit`, `axiom`, `native_decide`, `sorryAx`, `implemented_by`, `unsafe` or `extern` tokens, and no heartbeat override occurrences. This is not elaboration or a transitive dependency axiom proof. |
| Reference placeholder separation | PASS | Four intentional `sorry` tokens occur in the two independent challenge modules; none is in either solution import closure. |
| `lake exe cache get` | PASS, exit 0 | Pinned dependencies fetched and Mathlib cache obtained in the isolated build checkout. |
| `lake build NavierStokes.ComparatorSolution` | PASS, exit 0 | Both exported theorem axiom sets print exactly `{propext, Classical.choice, Quot.sound}`; see `navier-stokes-build.txt`. |
| `lake build Euler.Solution` | NOT RUN | Euler is retained as part of upstream source and inspected for reuse; no local compiler claim is made for it. |
| Independent Comparator + nanoda | NOT RUN | `landrun`, `lean4export` and `nanoda_bin` were absent from PATH. This macOS host does not supply the documented Linux Landrun checking setup. |
| Main-project Lean, Python and dependency-file diff | PASS: unchanged | Intake adds an external submodule and documentation only; no theorem inventory or Lake dependency change. |
| `python3 scripts/verify_scope.py` | Exit 0; nothing mechanical observes these paths | This tool explicitly certifies no full Lean/Python/merge gate for this change. |
| `git diff --check` in intake worktree | PASS | Whitespace check only. |
| Independent read-only scientific/claim review | Bounded PASS | Exact candidate declarations, reuse limits, source hashes and public document boundary inspected; no actionable scientific overclaim found. |

The historical build was isolated from the main project and did not change
its toolchain or compiled state.

Comparator's pinned README describes independent statement comparison and kernel
checking under a Linux sandbox, with a fresh trusted challenge environment. Its
fake-Landrun development path is not equivalent evidence. A later independent run
should use a fresh checking environment, the exact source/dependency pins and the
published challenge configurations with `enable_nanoda: true`.

The complete compiler output is retained in [navier-stokes-build.txt](navier-stokes-build.txt),
with its SHA-256 in the JSON record. The solution target and its dependencies built
successfully; this was not a default-target build of the entire Euler/challenge corpus.

## Review and integration

The independent read-only reviewer inspected the candidate source hashes and
scientific assessment separately from the lead. Its bounded PASS covers source
intake and scoped reuse claims, not compiler completion or Comparator acceptance.
No project proof or formula was authored, so no new hypothesis/axiom registration,
Aristotle submission, numerical verification, figure or paper stage applies.

The original intake used an external source submodule, not a dependency of
the project. This archived evidence is distinct from the later curated Lean
4.36 port and its own verification. It does not qualify the current port or
claim that the upstream breakdown theorems are part of the project. See the
[reference assessment](../../references/NAVIER_STOKES_INTAKE_2026-09-11.md)
for the present integration scope.
