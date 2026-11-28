# Phase 6BB — Density-Functional-Theory Foundations (Molecular Hamiltonian → Hohenberg–Kohn)

**Status: ✅ COMPLETE (2026-06-29).** All four waves PROVEN, kernel-pure `{propext, Classical.choice, Quot.sound}`, zero sorry, zero new axiom, imported into root `SKEFTHawking.lean`; full `lake build` + `lake build SKEFTHawking.ExtractDeps` GREEN (9501 jobs); `validate.py` 45/45 ALL CHECKS PASSED; counts + Inventory_Index refreshed. PhysLib pin user-authorized-bumped #1081→#1120 (Mathlib v4.29.1, no Mathlib bump) for the molecular `SpaceDQuantumSystem` substrate. The two deep analytic inputs of W1 (kinetic ess-s.a. via `kineticOperator.closure`; Coulomb rel-bound a<1 via Hardy) + the W2–W4 QM facts (ground states / energy decomposition / non-degeneracy / semibounded fibers) ship as TRUE, load-bearing, DISCLOSED structural hypotheses (NOT axioms); the Kato–Rellich reduction + the variational arguments are proven unconditionally. **D10 §DFT row: target for first content-lift** (on-disk `papers/D10/` scaffolding per `BUNDLE_LIFT_PROCEDURE`, deferred to first content-lift). Fresh-context adversarial review: dispatched.

**Current scope for D10:** Wave 1 proves self-adjointness of the molecular Coulomb
realization formed with the closed kinetic operator. Waves 2–4 provide conditional variational
arguments. The application to that molecular operator remains open: connect its admissible
states, energy and density maps to the ground-state, strict variational, and density-fiber
hypotheses. See the [D10 discharge roadmap](D10_Discharge_Roadmap.md#d10-publication-hold)
for the proof inventory and publication hold. The status above records the original shipment.

**[Original plan below.]** The verified foundations of density-functional theory: self-adjointness of the molecular many-body Coulomb Hamiltonian (Kato–Rellich), the **Hohenberg–Kohn I** density-determines-potential uniqueness theorem, **Hohenberg–Kohn II** variational principle, and the Levy–Lieb constrained-search functional. The program's strongest *public* computational-chemistry flagship (clean whitespace — no formalized DFT foundations in any prover). Distinct phase in the `6B*` chemistry series. PhysLib's Schmüdgen-grade spectral substrate makes this **MODERATE**, not "years-scale."

**Substrate (verified 2026-06-29 — PhysLib source read + lean MCP):**
- **Reuse (exists):** PhysLib `…/Operators/Unbounded.lean` — `UnboundedOperator` (structure), `.adjoint` (`U†`), `.closure`, `.IsClosed`, `adjoint_dense_of_isClosable`, `closure_isClosed`; `…/SpectralTheory/Basic.lean` — `resolvent`, `defectNumber`/`deficiencySubspace`, `IsClosed.defectNumber_eq_zero_iff` (**self-adjointness via deficiency indices**); `…/SpectralTheory/Symmetric.lean` — `numericalRange`/`realNumericalRange`, `im_eq_zero_of_mem_numericalRange`. Mathlib `LinearPMap` (the `H →ₗ.[ℂ] H` type). Mathlib `Analysis.InnerProductSpace.Rayleigh` — `LinearMap.IsSymmetric.hasEigenvalue_iInf/iSup_of_finiteDimensional` (**extremal** eigenvalue = variational, for HK II). PhysLib `StatisticalMechanics/CanonicalEnsemble/TwoState.lean` — `twoState`, `twoState_partitionFunction_apply` (the finite-T Mermin bridge).
- **Absent → build:** Kato–Rellich relative-boundedness for the molecular Coulomb potential (no ready molecular self-adjointness in Mathlib); HK uniqueness/variational; Levy–Lieb. (Mathlib `Rayleigh` gives only the *extremal* eigenvalue — fine for HK II.)
- **New content:** N-body Coulomb potential + Kato–Rellich ⇒ essential self-adjointness on PhysLib's deficiency machinery; HK I; HK II (via `Rayleigh` extremal); Levy–Lieb.

> **AGENT INSTRUCTIONS — READ BEFORE ANY WORK.** *(Compaction / sub-agent backstop: if `CLAUDE.md` or the mandatory references were missed in a context-recovery or a sub-agent handoff, this is the floor — do not start proving without it.)*
>
> 1. **Bootstrap reads, in order:** workspace `../../CLAUDE.md` + `SK_EFT_Hawking/CLAUDE.md` → `docs/WAVE_EXECUTION_PIPELINE.md` (the **14-stage law** — no skipping/reordering; each stage gates the next) → `SK_EFT_Hawking_Inventory_Index.md`. Paper-shaped output also reads `docs/PAPER_STRATEGY.md` + `docs/BUNDLE_LIFT_PROCEDURE.md`.
> 2. **Read this roadmap end-to-end** before claiming a wave. The **Substrate** block and each wave's **Bricks** name the *exact* PhysLib/project declarations (verified 2026-06-29) — read those sources **directly**; never delegate depth-reading of substrate or `Lit-Search/Phase-*` files to a sub-agent.
> 3. **Dev loop is MCP-first** (`lean-lsp-mcp`): `lean_file_outline` → statement + `sorry` → `lean_goal` → `lean_multi_attempt` (4–6 tactics) → write winner → repeat → `lake build` to finalize. Not write→`lake build`→parse-error.
> 4. **Pipeline disciplines (hard gates):** (a) **Stage 1 — bundle assignment mandatory (Invariant #14):** target **D10** (authorized 2026-06-29 in `PAPER_STRATEGY`) — record it; the `papers/D10/` + `_VALID_BUNDLE_TARGETS` scaffolding is created at **first content-lift** (`BUNDLE_LIFT_PROCEDURE` step 2), not before. (b) **Stage 3 — preemptive-strengthening checklist before EVERY theorem** (drop-conjunct P2 · `norm_num` numerical content · cross-module bridge P6 · trivial-discharge P3/P4/P5 · defining-the-conclusion) + ruthless post-wave audit. (c) **Kernel-purity** `{propext, Classical.choice, Quot.sound}`, zero `sorry`/`native_decide` regression (`lean_verify`); **no new project-local `axiom` without explicit user sign-off (Invariant #15)** — DR "ship as axiom" is advisory; use a disclosed tracked-Prop. (d) **No `set_option maxHeartbeats` in a proof body (Invariant #10)** — decompose into `have` sub-lemmas.
> 5. **This phase:** W1 (molecular Coulomb Hamiltonian + Kato–Rellich self-adjointness) is the **gating analysis wave** — hardest; do it first. HK I is a **constructive reductio**, not an axiom.

**Standing invariants:** kernel-pure `{propext, Classical.choice, Quot.sound}`; **no new project-local axioms (#15)** — HK I is a constructive reductio, not an axiom; no `native_decide`; no `maxHeartbeats` (#10); preemptive-strengthening checklist; never push. Wave sizing ≈ one `/goal` (≤ ~5M tokens). Frame purely as physics (dual publication — quantum-chemistry venues — + flagship scope).

**Bundle target:** **D10** (authorized 2026-06-29; §DFT). Roster-expansion mechanics at first content-lift per `BUNDLE_LIFT_PROCEDURE`. A Stage-1 option (decide at first-lift): split DFT as its own flagship vs. keep it in the shared D10 with transport (6BA) + open-systems (6BC).

---

## Wave 1 — molecular Hamiltonian + self-adjointness
- **Goal:** the N-electron Coulomb Hamiltonian on PhysLib `LinearPMap`; **Kato–Rellich** relative-boundedness of the Coulomb potential w.r.t. the Laplacian ⇒ essential self-adjointness. **Verdict: reachable-moderate** — the hardest wave (Kato's inequality), but on a strong substrate.
- **Why:** without self-adjointness the spectral theory (and every later wave) is ill-posed.
- **Bricks:** PhysLib unbounded spectral theory + symmetric momentum/position; Mathlib `InnerProductSpace.LinearPMap`, Hardy/Kato inequality if present (else build).
- **Done (AC / `/goal` condition):**
  - [ ] `MolecularHamiltonian.lean` builds clean — 0 sorry, kernel-pure (`lean_verify`), no new project-local axiom
  - [ ] N-body Coulomb Hamiltonian defined; `molecularHamiltonian_essSelfAdjoint` proven via Kato–Rellich (hypotheses load-bearing, not vacuous)

## Wave 2 — Hohenberg–Kohn I (uniqueness)
- **Goal:** the ground-state density determines the external potential up to an additive constant (reductio via the Rayleigh–Ritz variational inequality + non-degeneracy). **Verdict: reachable.**
- **Why:** the theorem that makes "functional of the density" well-defined — the conceptual core of DFT.
- **Bricks:** W1 self-adjointness; variational (Rayleigh) inequality.
- **Done (AC / `/goal` condition):**
  - [ ] `HohenbergKohnUniqueness.lean` builds clean — 0 sorry, kernel-pure, no new axiom
  - [ ] `hohenberg_kohn_uniqueness` (potential ↦ density injective up to a constant) proven + a falsifier (two potentials → same density ⇒ ⊥)

## Wave 3 — Hohenberg–Kohn II (variational principle)
- **Goal:** the universal functional `F[n]`; `E_v[n] ≥ E₀` with equality iff `n` is the true ground-state density. **Verdict: reachable.**
- **Why:** the variational handle that makes DFT computable.
- **Bricks:** W2; Rayleigh–Ritz.
- **Done (AC / `/goal` condition):**
  - [ ] `HohenbergKohnVariational.lean` builds clean — 0 sorry, kernel-pure, no new axiom
  - [ ] `hohenberg_kohn_variational` (`E_v[n] ≥ E₀`, equality iff true density) proven on the `Rayleigh` extremal substrate

## Wave 4 — Levy–Lieb constrained search
- **Goal:** the constructive `F_LL[n] = inf_{ψ→n} ⟨ψ| T + V_ee |ψ⟩`; agreement with `F[n]` on v-representable densities; optional finite-T **Mermin** bridge via PhysLib `CanonicalEnsemble`. **Verdict: reachable.**
- **Why:** turns HK II into a constructive object; the finite-T bridge connects to statistical-mechanics substrate.
- **Bricks:** W3; PhysLib `CanonicalEnsemble.twoState` + `twoState_partitionFunction_apply` (the project's `thermalExcitedPop` is *derived* from this in 6AQ — reuse that derivation pattern).
- **Done (AC / `/goal` condition):**
  - [ ] `LevyLiebFunctional.lean` builds clean — 0 sorry, kernel-pure, no new axiom
  - [ ] `levyLieb_functional` + `levyLieb_eq_HK_on_vrep` proven; (optional) finite-T Mermin bridge via `CanonicalEnsemble.twoState`

## Waves 5–8 — discharge of the disclosed tracked-Prop hypotheses (REQUIRED — per axiom/tracked-Prop policy)

The W1–W4 theorems are conditional on TRUE, disclosed, load-bearing `Prop` hypotheses (NOT axioms).
Each has a concrete discharge path, scheduled as **new waves within 6BB** (W5–W8 below). **Discharge
budget: ≤ ~500 LOC per hypothesis** — if a discharge exceeds that it is *not reasonable* in-loop and the
hypothesis stays a disclosed tracked-Prop (documented), not ground out. **The discharge does NOT require
the PhysLib v4.30.0 bump** for W5–W7 — the concrete facts below are absent from PhysLib at every version
(verified 2026-06-29: only the abstract spectral machinery, which 6BB already builds in-tree, lives at
v4.30.0). The bump is relevant only at **W8** (eigenvalue theory); when reached, do it on a **clean
branch with managed blast radius** (test StatMech/QuantumInfo + the parallel agent, as for #1120).

- **`hkin` — kinetic essential self-adjointness** (`IsSelfAdjoint kineticOperator.closure`). Discharge:
  the free kinetic operator `(2m)⁻¹𝐩²` is multiplication by `(2m)⁻¹|p|²` (a real, hence symmetric
  multiplier) under the Fourier transform; Plancherel makes it unitarily equivalent to a self-adjoint
  multiplication operator, so its Schwartz-core restriction is essentially self-adjoint. Substrate:
  **Mathlib `SchwartzMap.fourierTransformCLE` / `fourierIntegral` (Plancherel)** + the in-tree Wave-1
  deficiency/surjectivity substrate (`surjective_sub_I_smul`, `isSelfAdjoint_of_surjective`) — show
  `ran(T̄ ± i) = ⊤` via the Fourier multiplier. (Optional accelerant: PhysLib's v4.30.0 spectral-measure
  / self-adjoint functional calculus #1218/#1239 gives an alternative route, but is not required.)
- **`hrel` — Coulomb relative `T̄`-boundedness with bound `a < 1`** (`IsRelBounded kineticOperator.closure
  potentialOperator a b`). Discharge: **Hardy's inequality** `∫_{ℝ³}|u|²/|x|² ≤ 4∫_{ℝ³}|∇u|²`, giving
  `‖V_C u‖ ≤ ε‖Δu‖ + C_ε‖u‖` with `ε` arbitrarily small (so `a` can be taken `< 1`, in fact `→ 0`).
  Substrate: build Hardy in Mathlib (integration-by-parts on `ℝ^d` + the `1/|x|²` weight) — **absent
  from Mathlib and PhysLib; this is the genuinely new analysis**. PhysLib's distributional-Laplacian
  fundamental-solution lemmas (#1169–#1175, v4.30.0) may help the Green's-function step.
- **`hpot` — potential symmetric** (`IsSymmetricPMap potentialOperator`). Discharge (cheapest):
  `IsSelfAdjoint.isSymmetricPMap` applied to PhysLib `potentialOperator_isSelfAdjoint`, which needs
  `AEStronglyMeasurable (molecularCoulombPotential …)` — true (the Coulomb sum is a.e.-continuous; its
  singularities are measure zero). Pure measurability, no deep analysis.
- **W2–W4 structural hypotheses** (`GroundStateData`/`DensityVariational`/`LevyLiebData` fields:
  ground states exist, energy decomposition, non-degeneracy, semibounded fibers). Discharge: a bridging
  sub-wave that constructs these from the Wave-1 self-adjoint Hamiltonian once it has discrete
  low-lying spectrum (eigenvectors) — needs the spectral theorem / compact-resolvent eigenvalue theory.
  This is where **PhysLib's v4.30.0 spectral theory genuinely helps** (it provides the eigenvalue/
  spectral-measure layer the in-tree substrate stops short of).

> **⇒ The discharge of `hkin`/`hrel` (W6/W7 below) is now owned by the consolidated
> [D10 Discharge Roadmap](D10_Discharge_Roadmap.md)** (opened 2026-06-30; tracks 6BB + 6BC discharges +
> the transport synthesis under one `/goal` loop). The **ess-s.a. criterion** (W6 step (c)) is **✅ DONE**
> there (`isSelfAdjoint_closure_of_dense_range`, commit `66e0a20c`); the Fourier dense-range (W6 step (a/b))
> and Hardy (W7) are the loop's active waves. Status below kept for context; the discharge roadmap is the
> live source-of-truth.

**Wave sequencing of the discharge (each ≤ ~500 LOC; else leave as disclosed tracked-Prop):**
- **W5 — `hpot`** ✅ DONE (2026-06-29, ~45 LOC, kernel-pure): `electronPos_continuous` (via PhysLib `coordCLM`/`mk_continuous`) → `molecularCoulombPotential_measurable` → `molecularPotentialOperator_isSymmetric` → refined apex `molecularHamiltonian_essSelfAdjoint_of_kinetic` (only `hkin`+`hrel` remain disclosed). In `MolecularHamiltonian.lean`; root build green.
- **W6 — `hkin`** ⏸️ DISCLOSED for now, but **route de-risked & pinned (revised 2026-06-29): ~400–500 LOC
  dedicated effort, NOT research-grade** (downgraded from the first assessment after finding the Mathlib
  substrate). Clean route, avoids the (Mathlib-absent) ℝ^d L² Plancherel unitary:
  (a) **bridge** PhysLib `momentumSqOperator` (= ∑𝐩ᵢ²) to Mathlib `Δ` via `SchwartzMap.laplacian_eq_fourierMultiplierCLM`
  (`Δf = −(2π)²·(multiplier ‖·‖²)f`, ALREADY in Mathlib) — `momentumSqOperator = −ℏ²Δ`;
  (b) **dense range** `ran(T±i) ⊇ Schwartz`: for `g∈𝓢`, `f := (fourierMultiplierCLM (|·|²·c ± i)⁻¹) g ∈ 𝓢`
  (the inverse symbol is a bounded temperate multiplier, Schwartz-preserving) solves `(T±i)f = g`;
  (c) **ess-s.a. from dense range**: the symmetric-T criterion `ran(T±i) dense ⟹ IsSelfAdjoint T.closure`
  (≈100 LOC extension of the Wave-1 `isSelfAdjoint_of_surjective` / deficiency lemmas to the closure).
  Left as a dedicated wave (fresh context) rather than ground at extreme session depth; the route is now
  concrete and budget-feasible.
- **W7 — `hrel`** ⏸️ DISCLOSED (Hardy's inequality from scratch — absent from Mathlib *and* PhysLib;
  the hardest, clearly > ~500 LOC). Stays a tracked-Prop; substrate: build Hardy `∫|u|²/|x|²≤4∫|∇u|²`
  on Mathlib (integration-by-parts on ℝ^d; PhysLib v4.30.0 distributional-Laplacian fundamental-solution
  lemmas #1169–#1175 may help the Green's-function step).
- **W8 — W2–W4 bridge** (needs eigenvalue theory; the natural trigger for the deliberate v4.30.0 bump,
  on a clean branch).

None blocks the others; W6+W7 together give a fully *unconditional* `molecularHamiltonian_essSelfAdjoint`.

## Sequencing
W1 (self-adjointness) → W2 (HK I) → W3 (HK II) → W4 (Levy–Lieb). Strictly linear; W1 is the gating analysis wave. Independent of 6BA/6BC/6BD.

## Phase Definition of Done (`/goal` exit — every wave AC above green, then:)
`lake build` + ExtractDeps clean; `validate.py` green; counts + Inventory refreshed; root imports; strengthening review; D10 §DFT row staged for first-lift; roadmap status updated.

**DoD status (2026-06-29):** ✅ all four wave headline theorems PROVEN (kernel-pure, 0 sorry/axiom): W1 `katoRellich`/`molecularHamiltonian_essSelfAdjoint`, W2 `hohenberg_kohn_uniqueness`/`hohenberg_kohn_density_injective`, W3 `hohenberg_kohn_variational`, W4 `levyLieb_functional`/`levyLieb_eq_HK_on_vrep`. ✅ `lake build`+`ExtractDeps` clean (9501 jobs). ✅ `validate.py` 45/45. ✅ counts+Inventory refreshed. ✅ root imports. ✅ roadmap status updated. ✅ ruthless self-audit (W1 vacuity bug caught+fixed via `.closure`). ⏳ fresh-context adversarial review (dispatched). ⏳ D10 §DFT on-disk scaffolding (deferred to first content-lift per `BUNDLE_LIFT_PROCEDURE`).
