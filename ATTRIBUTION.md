# Attribution

## Authors

- **John Roehm** — project lead, research direction, experimental design, validation architecture,
  parameter verification, editorial decisions

## AI-Assisted Development

This project was developed with extensive assistance from AI tools. Varying degrees of validation are applied during development, commits with the tag **wip** indicate work in progress. The validation framework is described in `docs/validation/VALIDATION_REPORT.md` and the validation reports can be found in `docs/validation/reports/`. The following is a breakdown of contributions by tool:

### Claude Deep Research (Anthropic)
- In-depth literature review and technical analysis - deep integration with all stages of development

### Claude Code (Anthropic)
- Code generation across Python and Lean 4
- Proof development, theorem statement design, module architecture
- Pipeline infrastructure (validation, provenance, claims review)
- Paper drafting and figure generation
- https://claude.ai/claude-code
- Agentic review of figures and claims
- Visualization of provenance pipeline

### Aristotle (Harmonic)
- Automated theorem proving for Lean 4 sorry gaps
- 322 theorems tracked in the Aristotle registry across 44 submissions (a few were
  ultimately completed manually; see `ARISTOTLE_THEOREMS` for the per-theorem run IDs)
- Key contributions (non-exhaustive list): Hopf algebra structure (U_q(sl_2) coproduct/counit/antipode),
  categorical infrastructure (quantum dimensions, trace properties),
  Onsager algebra (Davies isomorphism, Chevalley embedding),
  number field computations (F-symbol involutory, associativity),
  S-matrix verification (unitarity, Verlinde formula),
  and statistical estimator bounds
- Run IDs + the canonical, live theorem count live in `src/core/constants.py` →
  `ARISTOTLE_THEOREMS` (the source of truth; the counts above are reconciled to it — ADR-006)
- New runs use the safe partial-submission process (`scripts/submit_to_aristotle.py`); the
  pre-2026-06-25 full-project process is archived at `scripts/archive/submit_to_aristotle.py`
- https://aristotle.harmonic.fun
- Citation per Aristotle docs: https://aristotle.harmonic.fun/dashboard/docs/citation

### Lean 4 Kernel
- All 2200+ theorems verified by the Lean 4 type checker (`lake build`)
- ~600 theorems use `native_decide` — kernel-evaluated computation over
  decidable types (number fields, finite fusion data, matrix identities)
- No `sorry` in any theorem used by paper claims or downstream proofs

## Extracted Libraries

- **lean-tensor-categories** — categorical hierarchy + number fields extracted
  for Mathlib contribution, located in `NetRxn/lean-tensor-categories/`.
  See that library's ATTRIBUTION.md for extraction-specific provenance.

## Third-Party Lean Sources

- **hyllios/lean_dft** (Apache-2.0, arXiv:2611.32370) — `lean/SKEFTHawking/KatoRellichLowerBound.lean`
  is adapted from its `QM/Schrodinger/KatoRellichLowerBound.lean` and keeps its copyright
  header. That file remains under Apache-2.0; the licence text is at
  `docs/third-party/lean_dft-Apache-2.0.txt`, lean_dft ships no NOTICE file, and the only
  changes are the header and module docstring. Papers using the molecular lower bound credit
  lean_dft for that lemma.
  `lean/SKEFTHawking/KineticSobolevDomain.lean` is adapted from its
  `QM/Schrodinger/Kinetic.lean` under the same terms; its header lists the changes, which are
  the names and argument order of unitary conjugation in the PhysLib revision pinned here.
  Papers stating that the kinetic operator's closure has the Sobolev space `H²` as domain
  credit lean_dft for that theorem.
  `lean/SKEFTHawking/HardyInequality.lean`, `HydrogenFormLowerBound.lean`,
  `KatoRellichCore.lean`, `CoulombHardyBound.lean` and `HydrogenHamiltonian.lean` are its
  `ForMathlib/Analysis/Hardy.lean`, `ForMathlib/Analysis/HydrogenLower.lean`,
  `QM/Schrodinger/KatoRellich.lean`, `QM/Schrodinger/Coulomb.lean` and
  `QM/Schrodinger/Hydrogen.lean` under the same terms; the only changes are the licence
  headers and import lines, listed in each header. Papers using the explicit molecular lower bound
  (`MolecularExplicitBound.lean`) credit lean_dft for Hardy's inequality and the sharp
  one-centre Coulomb inequality on which it rests.
  `MolecularExplicitBound.lean` also adapts parts of the proofs in lean_dft's Hardy and hydrogen
  files; its header lists them. Authors of the lean_dft files used here, as named in their
  headers: Miguel A. L. Marques and the lean_dft contributors.

## Provenance Tracking

- Every experimental parameter traced to a published source via
  `PARAMETER_PROVENANCE` in `src/core/provenance.py`
- Every Aristotle-proved theorem registered in `ARISTOTLE_THEOREMS`
  in `src/core/constants.py` with run UUID
- Every formula references its Lean theorem in `src/core/formulas.py`
- Claims-reviewer agent cross-checks paper claims against computation pipeline

## License

All rights reserved. Individual components may be released under
open-source licenses (see lean-tensor-categories for Apache 2.0).
Files and portions listed under Third-Party Lean Sources remain under the licenses named there.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.