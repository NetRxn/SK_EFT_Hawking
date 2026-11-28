# D10 Discharge Roadmap — discharging the disclosed tracked-Props of the comp-chem / open-system substrate

**Status: substrate audit pending. D10 publication is on hold (2026-11-28).** Source-of-truth for the **discharge `/goal` loop**. Motivated by the
D10 paper's stated "natural next steps" (`papers/D10/paper_draft.tex` §Conclusion): the kernel-verified
foundations of NEGF transport (6BA), DFT (6BB), and Lindblad/GKSL open systems (6BC) ship with a small set of
**disclosed, load-bearing `Prop` hypotheses** (NOT axioms). This roadmap tracks discharging them so the
headline theorems become unconditional (or documents an honest wall). A paper should not advertise next steps
it could discharge; this loop does the discharging.

## D10 publication hold

The [D10 working changelog](../../papers/D10/change_log.md#2026-11-28--local-publication-checkpoint)
records the reviewed candidate. Stage 9 is complete for that local candidate. The claims audit,
venue choice and Stage 13 remain open. The [late-absorption protocol](../LATE_PHASE6_ABSORPTION_PROTOCOL.md)
keeps the landed [zero-energy extension](Phase6BA_Roadmap.md#zero-energy-extension--chiral-loading)
queued.

Before redrafting, reconcile the intended DFT statements in [Phase 6BB](Phase6BB_Roadmap.md)
with the pinned project and dependency declarations, history, and notebook evidence. Search by
type and premises as well as theorem name. For claims about the molecular model, trace the chosen
state space, Hamiltonian domain, energy and density maps, and the results that justify each
variational premise. Separate semiboundedness from existence and attainment of a ground state,
nondegeneracy, and the strict Rayleigh–Ritz inequalities. A witness used for this application
must be tied to the claimed molecular carrier. The existing conditional results are evidence
about the scope of this development. A general claim about classes of formalizations would
require separate evidence.

## Non-negotiables (every wave)
- Kernel-pure `{propext, Classical.choice, Quot.sound}`; zero new `sorry`/`axiom`/`native_decide`; no
  `maxHeartbeats` in proof bodies (decompose into `have`). Verify each headline with `lean_verify`.
- **No new project-local axiom without explicit user sign-off** (Pipeline Invariant #15). A disclosed `Prop`
  with a discharge note is the fallback, never an axiom.
- **Per-Prop budget ≈ ≤ 500 LOC.** If a single discharge clearly exceeds that, ship the reusable infrastructure
  it produced and **leave the Prop disclosed** (documented here) rather than grinding — that is a legitimate
  stop, recorded, not a silent cap.
- MCP-first proof loop (`lean-lsp`); read the relevant `Lit-Search/Phase-*` / Mathlib / PhysLib source
  **directly** (no sub-agent depth-reads for hard proofs).
- Update this roadmap's per-wave **Status** every brick; never push (user action).

## Disclosed-Prop inventory (what this loop discharges)
| Prop | Where | Theorem it gates | Wave |
|---|---|---|---|
| `hkin` (kinetic ess-s.a.) | `MolecularHamiltonian.lean` | `molecularHamiltonian_essSelfAdjoint` | W1✓+W2 |
| `hrel` (Coulomb rel-bound `a<1`, Hardy) | `MolecularHamiltonian.lean` | `molecularHamiltonian_essSelfAdjoint` | W3 |
| `hreal` (CPTP Kraus realization of `e^{tℒ}`) | `LindbladSemigroup.lean` | `traceDist_lindblad_monotone` | W4 |
| `DensityVariational.bddBelow` / `LevyLiebData.fiber_bddBelow` | `HohenbergKohnVariational.lean`, `LevyLiebFunctional.lean` | `hohenberg_kohn_variational`, `levyLieb_*` | W5 |
| (`hpot` — potential symmetric) | — | — | **DONE** (6BB W5, `molecularPotentialOperator_isSymmetric`) |

---

## W1 — Essential-self-adjointness criterion (✅ DONE 2026-06-30, commit `66e0a20c`)
- **Deliverable:** `isSelfAdjoint_closure_of_dense_range` in `lean/SKEFTHawking/KineticEssentialSelfAdjoint.lean`
  — a densely-defined symmetric `S` with `S ± iμ` having DENSE range is essentially self-adjoint (`S.closure`
  self-adjoint). Plus `isClosed_range_sub_I_smul_of_isClosed` (Wave-1 closed-range argument generalized from
  self-adjoint to closed-symmetric). Kernel-pure; in root.
- **Substrate used:** Wave-1 deficiency lemmas (`MolecularHamiltonian.lean`) + PhysLib
  `IsUnbounded.adjoint_closure_eq_adjoint`, `isSymmetric_iff_le_adjoint`, `isUnbounded_of_dense_of_isSymmetric`,
  Mathlib `IsClosable.{closure_isClosed,closure_mono}`.
- **Consumed by:** W2 (the kinetic-operator dense-range result applies this criterion).

## W2 — `hkin`: kinetic operator dense range, via the Fourier multiplier
- **Goal:** `IsSelfAdjoint (molecularSystem N m hm nuclei).kineticOperator.closure` (the disclosed `hkin`),
  then drop `hkin` from `molecularHamiltonian_essSelfAdjoint` (new unconditional-in-`hkin` apex).
- **Route:** (a) PhysLib's `kineticOperator = c • momentumSqOperator` ⟹ reduce via
  `IsEssentiallySelfAdjoint.real_smul` to `momentumSqOperator`; (b) **dense range** `ran(momentumSqOperator ± i) ⊇
  Schwartz`: for `g ∈ 𝓢`, `f := fourierMultiplier (|p|²·c ± i)⁻¹ g ∈ 𝓢` solves `(momentumSq ± i)f = g` — the
  inverse symbol `(|p|²c±i)⁻¹` is a bounded temperate multiplier (Schwartz-preserving); (c) apply **W1** criterion.
- **Substrate:** Mathlib `SchwartzMap.laplacian_eq_fourierMultiplierCLM` (`Δ = −(2π)²·mult ‖·‖²`, ALREADY in
  Mathlib), `fourierTransformCLE`/`fourierMultiplierCLM`; PhysLib `momentumSqOperator`, `IsEssentiallySelfAdjoint`.
  **The PhysLib-momentum ↔ Mathlib-Fourier bridge is the hard, from-scratch step** (no Plancherel-unitary needed —
  the dense-range route avoids it). **Risk:** at/over budget — if the bridge balloons, ship partial infra + keep
  `hkin` disclosed.
- **Status:** ✅ Discharged by `kineticOperator_isSelfAdjoint_closure`.

## W3 — `hrel`: Coulomb relative bound
- **Goal:** `IsRelBounded kineticOperator.closure potentialOperator a b` with `a < 1` (the disclosed `hrel`),
  then drop `hrel`.
- **Original route:** Hardy's inequality `∫_{ℝ³} |u|²/|x|² ≤ 4 ∫ |∇u|²` ⟹ each Coulomb term `‖V_C u‖ ≤ ε‖Δu‖ + C_ε‖u‖`
  with `ε → 0` ⟹ `a < 1`.
- **Substrate:** **Hardy is absent from Mathlib AND PhysLib (verified 2026-06-30)** — fully from-scratch
  (integration-by-parts on ℝ³; PhysLib v4.30.0 distributional-Laplacian fundamental-solution lemmas #1169–#1175
  MAY help the Green's-function step, behind the bump). **Highest budget risk** — if Hardy alone exceeds ~500
  LOC, ship it as its own infrastructure lemma set and keep `hrel` disclosed.
- **Status:** ✅ Discharged by `coulomb_isRelBounded` in `CoulombRelativeBound.lean`.
  The landed proof uses Fourier–Kato and a core-to-closure extension.

## W4 — `hreal`: CPTP semigroup, via the matrix Lie–Trotter product
- **Goal:** `e^{tℒ}` (the vectorized propagator) is CPTP, hence realized by a Kraus channel — discharge the
  `hreal` hypothesis of `traceDist_lindblad_monotone` (and ideally drop it).
- **Route:** split `ℒ = ℒ_jump + ℒ_drift` (`ℒ_jump(ρ)=Σ L_k ρ L_k†` CP via W1-6BC `lindblad_generator_CP`;
  `ℒ_drift(ρ)=e^{-tΓ}ρe^{-tΓ†}` conjugation, CP); Lie–Trotter `e^{t(ℒ_jump+ℒ_drift)} = lim_n (e^{(t/n)ℒ_drift}
  e^{(t/n)ℒ_jump})^n`; each factor CP ⟹ product CP ⟹ limit CP (CP closed under limits).
- **Substrate:** **matrix Lie–Trotter product formula is absent from Mathlib (verified 2026-06-30)** —
  from-scratch (or via `Matrix.exp` series + finite-dim limit). Finite-dimensional, so more tractable than
  W2/W3 but still real. Reuses 6BC `lindblad_generator_CP`, `MatrixMap.of_kraus_CP`, project `krausMap`/CPTP.
- **Status:** ✅ Discharged. `LindbladCPSemigroup.lean` proves complete positivity of the
  nonnegative-time propagator for Hermitian `H` and derives trace-distance contractivity
  without a supplied Kraus realization.

## W5 — DFT structural semiboundedness Props (`bddBelow`, `fiber_bddBelow`)
- **Goal:** discharge the structural `BddBelow` fields of `DensityVariational` / `LevyLiebData` from the Wave-1
  semibounded self-adjoint Hamiltonian (real spectrum bounded below).
- **Next step:** verify which lower-bound, spectral and variational results are available for
  the actual carrier in the current pins. The 2026-06-30 plan proposed a PhysLib v4.30.0 bump.
  Treat that plan as historical and verify the current dependency before proposing any bump.
- **Status:** Open. Semiboundedness is one part of the molecular-to-DFT bridge.

## W6 — Transport ↔ open-system synthesis (Markovian quantum transport) — *feature, not a discharge*
- **Goal:** the D10 §Conclusion's "connect the transport and open-system layers" — a verified treatment linking
  the NEGF steady-state (6BA) to the Lindblad dynamical map (6BC) (e.g. a Lindblad-driven steady-state current).
- **Status:** ⏳ planned (lowest priority; new synthesis, opens after W2–W4).

---

## Sequencing & Definition of Done
**Order:** Reuse W1–W4. Audit W5 and the remaining Phase 6BB bridge before any new proof
dispatch. W6 is a distinct extension.

**Per-wave DoD:** the disclosed `Prop` is discharged (theorem made unconditional, or a strictly-stronger
unconditional companion shipped) OR a documented budget-wall recorded here; module builds clean + kernel-pure
(`lean_verify`); root imports; **the D10 paper (`papers/D10/paper_draft.tex`) updated** to state the now-stronger
result and the supersession ledger noted; `validate.py` green.

**Publication acceptance:** Review the exact claims and their backing for the selected carrier,
complete the applicable pipeline gates, and resolve the hold before absorbing queued work.
The delivered W2–W4 results do not close the DFT application.
