# D10 Discharge Roadmap — discharging the disclosed tracked-Props of the comp-chem / open-system substrate

**Status: W1 to W4 done; W5 and W6 open.** Source-of-truth for the **discharge `/goal` loop**. Motivated by the
D10 paper's stated "natural next steps" (`papers/D10/paper_draft.tex` §Conclusion): the kernel-verified
foundations of NEGF transport (6BA), DFT (6BB), and Lindblad/GKSL open systems (6BC) ship with a small set of
**disclosed, load-bearing `Prop` hypotheses** (NOT axioms). This roadmap tracks discharging them so the
headline theorems become unconditional (or documents an honest wall). A paper should not advertise next steps
it could discharge; this loop does the discharging.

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
| `hkin` (kinetic ess-s.a.) | `KineticEssentialSelfAdjoint.lean` | `molecularHamiltonian_essSelfAdjoint` | **DONE** (W1, W2: `kineticOperator_isSelfAdjoint_closure`) |
| `hrel` (Coulomb rel-bound `a<1`) | `CoulombRelativeBound.lean` | `molecularHamiltonian_essSelfAdjoint` | **DONE** (W3: `coulomb_isRelBounded`) |
| `hreal` (CPTP Kraus realization of `e^{tℒ}`) | `LindbladCPSemigroup.lean` | `traceDist_lindblad_monotone` | **DONE** (W4) |
| `LevyLiebData.fiber_bddBelow` | `LevyLiebFunctional.lean` | `levyLieb_functional` | **DONE** for `H²` states (W5: `electronLevyLiebData`) |
| `DensityVariational` (`bddBelow`, `ground`, `nondegen`), `GroundStateData` fields and the strict inequalities of `hohenberg_kohn_uniqueness` | `HohenbergKohnUniqueness.lean`, `HohenbergKohnVariational.lean` | `hohenberg_kohn_uniqueness`, `hohenberg_kohn_variational` | W5 |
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

## W2 — `hkin`: kinetic operator dense range — DONE

`KineticEssentialSelfAdjoint.lean` proves `kineticOperator_isSelfAdjoint_closure` with the Fourier multiplier
on Schwartz functions and the W1 dense-range criterion.

## W3 — `hrel`: Coulomb relative bound — DONE

`CoulombRelativeBound.lean` proves `coulomb_isRelBounded`, a relative bound with `a < 1` for the closed kinetic
operator. `molecularHamiltonian_essSelfAdjoint` in the same file has no `hkin` or `hrel` hypothesis.

## W4 — `hreal`: CPTP semigroup — DONE

`LindbladCPSemigroup.lean` proves `traceDist_lindblad_monotone` from a Hermitian Hamiltonian and the jump
operators, with no realization hypothesis.

## W5 — DFT structural inputs (semiboundedness, ground state, non-degeneracy, energy decomposition)
- **Goal:** discharge the inputs of the Hohenberg–Kohn and Levy–Lieb theorems (first table) from the Wave-1
  self-adjoint Hamiltonian, after proving that it is semibounded.
- **Route:** needs eigenvalue / spectral-measure theory connecting the self-adjoint `T̄ + V` (Wave-1) to a
  ground-state energy infimum. The PhysLib pin is past v4.30.0, so its spectral-theory additions (#1218, #1239)
  need no further bump.
- **Status:** partly done. `LevyLiebElectrons.lean` constructs `LevyLiebData` for antisymmetric electrons with
  spin and proves `groundStateEnergy_eq_iInf_levyLieb`. It covers states in the operator domain (`H²`), not the
  form domain `H¹`. Open: a state attaining the ground-state energy, non-degeneracy, the strict inequalities,
  and the `H¹` search. `DensityVariational.Ev` is defined on all functions, and `F_LL` is `0` off the densities
  of states, so `F_LL[n] + ∫ n v` cannot be used directly as `Ev`.

## W6 — Transport ↔ open-system synthesis (Markovian quantum transport) — *feature, not a discharge*
- **Goal:** the D10 §Conclusion's "connect the transport and open-system layers" — a verified treatment linking
  the NEGF steady-state (6BA) to the Lindblad dynamical map (6BC) (e.g. a Lindblad-driven steady-state current).
- **Status:** ⏳ planned (lowest priority; new synthesis, W2 to W4 are done).

---

## Sequencing & Definition of Done
**Order:** W5 and W6 are independent of each other.

**Per-wave DoD:** the disclosed `Prop` is discharged (theorem made unconditional, or a strictly-stronger
unconditional companion shipped) OR a documented budget-wall recorded here; module builds clean + kernel-pure
(`lean_verify`); root imports; **the D10 paper (`papers/D10/paper_draft.tex`) updated** to state the now-stronger
result and the supersession ledger noted; `validate.py` green.

**Loop DoD (`/goal` exit):** W2 + W4 discharged (or honestly walled-and-documented) AND the D10 paper reflects
the result AND `lake build` + ExtractDeps green AND `validate.py` prints ALL CHECKS PASSED in the transcript AND
a fresh-context `skeft-qa:adversarial-reviewer` ran with ZERO BLOCKER ZERO MAJOR. (W2, W3 and W4 are discharged.
W5 and W6 remain.)
