/-
Copyright (c) 2026 John Roehm. All rights reserved.

# Phase 6x Track T-B.5.1: the generating set {Hadamard, rotation by π/9}

Instantiates the `GeneratingSet` abstraction (Phase 6u Wave 1) with the
Hadamard matrix and the phase gate `diag(e^{-iπ/18}, e^{iπ/18})`.

**These are not braid generators of `SU(2)_7`, despite the names.** No
nonzero multiples of the two matrices satisfy the braid relation
(`hadamard_T_RR7_not_braid` in `SU2kBraidDensity.lean`), and the Hadamard
matrix is the recoupling matrix of three spin-1/2 anyons only at level 2
(`level_eq_two_of_smul_recoupling`). The density theorems about this set are
statements about {Hadamard, phase gate}. The braid representation of
`SU(2)_k` and its density, for `k = 7` and every other level `k ≥ 3` except 4
and 8, are in `SU2kBraidDensity.lean` (`braidRep`, `denseRange_braidRep`).

## Headline definitions

  * `T_RR7_mat : Matrix (Fin 2) (Fin 2) ℂ`: the phase gate
    `T_RR7 := diag(e^{-iπ/18}, e^{iπ/18})`. Only the number `18 = 2·(k+2)` is
    taken from level `k = 7`. The braid generator at that level, scaled to
    determinant one, is `diag(-i e^{-iπ/9}, i e^{iπ/9})`.

  * `T_RR7 : ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)` — bundled SU(2)
    version with membership proof.

  * `readRezayiK7GeneratingSet : GeneratingSet` — the alphabet's
    `GeneratingSet` instance with
      `W := FreeGroup (Fin 2)`,
      `gens := {of 0, of 1}`,
      `ρ_hom := FreeGroup.lift (![H_SU, T_RR7] ∘ .)`,
      `gens_generate` discharged via `FreeGroup.closure_range_of`.

## Reuse from Phase 6u Track T-S

`σ_5_1 := H_SU` (the SU(2)-corrected Hadamard from
`CliffordTGeneratingSet.lean`) is reused verbatim. It is not the recoupling
matrix of `SU(2)_7`, whose diagonal entry is `1/(2 cos(π/9))`, about 0.532,
in place of `1/√2`. Only the gate `T_RR7` is defined here.

## Read–Rezayi reference + BMPRV Niven template

For the states that the names refer to:

  N. Read and E. Rezayi, *Phys. Rev. B* **59** (1999), 8084;
  arXiv:cond-mat/9809384.

The Niven-style algebraic-integer obstruction for the closure-density
discharge follows the canonical Boykin–Mor–Pulver–Roychowdhury–Vatan
template:

  P. O. Boykin, T. Mor, M. Pulver, V. Roychowdhury, F. Vatan,
  *Quantum Inf. Comput.* 6 (2006), 81–95; arXiv:quant-ph/9906054.

The closure-density of `⟨H_SU, T_RR7⟩` in SU(2) is established in
`ReadRezayiK7ClosureDenseWitness.lean` (Track T-B.5.2) following the
BMPRV Niven template (Phase 6u Track T-S.2's `CliffordTInfiniteOrder.lean`).
This file's job is the lightweight `GeneratingSet`-instance setup.

## Pipeline invariants

- **#10** (no `maxHeartbeats`): respected.
- **#15** (no new axioms): respected.
- **Strengthening discipline**: every definition has direct downstream
  consumption (`readRezayiK7GeneratingSet` is the Track T-B.5 substrate
  for all subsequent T-B.5.{2..5} work); `T_RR7_mat_mem_specialUnitaryGroup`
  is load-bearing for the SU(2)-bundled `T_RR7`; no decorative bundled
  forms.

-/

import SKEFTHawking.FKLW.CliffordTGeneratingSet
import SKEFTHawking.FKLW.GenericSU2GeneratingSet
import Mathlib.GroupTheory.FreeGroup.Basic

set_option autoImplicit false

namespace SKEFTHawking.FKLW.GenericSU2

open Matrix Complex Real
open SKEFTHawking.FKLW

/-! ## 1. The level-7 phase gate `T_RR7` as a matrix

The set uses the SU(2)-corrected Hadamard `H_SU` (already in
`CliffordTGeneratingSet.lean`) as the first generator, and the phase gate
`T_RR7 := diag(e^{-iπ/18}, e^{iπ/18})` as the second generator. These are
not braid generators (see the header).

The Niven obstruction in Track T-B.7.2 then runs against
`cos(2·(π/18)) = cos(π/9)`, which satisfies the triple-angle relation
`8 cos³(π/9) − 6 cos(π/9) − 1 = 0` (from `cos(3·(π/9)) = cos(π/3) = 1/2`),
yielding the rational non-integer `1/2 ∈ ℤ̄` contradiction. -/

/-- **Phase gate matrix** `T_RR7 := diag(e^{-iπ/18}, e^{iπ/18})`.

This is not a braid generator of `SU(2)_7` (see the header). Multiplying the diagonal
entries gives `det = 1`, so `T_RR7 ∈ SU(2)` directly (no extra global
phase needed, in contrast to `T_SU` for Clifford+T which required
multiplying by `e^{-iπ/8}` to land in SU(2)). -/
noncomputable def T_RR7_mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-(Complex.I * Real.pi / 18)), 0;
     0, Complex.exp (Complex.I * Real.pi / 18)]

/-! ## 2. SU(2) membership for `T_RR7_mat`

The proof structure mirrors `T_SU_mat_mem_specialUnitaryGroup` in
`CliffordTGeneratingSet.lean` — unitarity reduces to
`exp(z) · conj(exp(z)) = 1` for purely imaginary `z`, and `det = 1`
follows from `exp(-iπ/18) · exp(iπ/18) = exp(0) = 1`. -/

/-- For purely imaginary `z = c·I` (with `c : ℝ`), the product
`cexp(z) · conj(cexp(z)) = 1`.

This is the same helper as `cexp_imag_mul_conj_eq_one` in
`CliffordTGeneratingSet.lean`, inlined here (the original is `private`
and so not re-exportable across modules; the technique is generic and
the duplication cost is ~6 LoC). -/
private theorem cexp_imag_mul_conj_eq_one_RR7 (c : ℝ) :
    Complex.exp (c * Complex.I) * (starRingEnd ℂ) (Complex.exp (c * Complex.I)) = 1 := by
  rw [show (starRingEnd ℂ) (Complex.exp (c * Complex.I))
        = Complex.exp ((starRingEnd ℂ) (c * Complex.I)) from
      (Complex.exp_conj _).symm]
  rw [show (starRingEnd ℂ) ((c : ℂ) * Complex.I) = -(c * Complex.I) by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring]
  rw [← Complex.exp_add, show (c : ℂ) * Complex.I + (-(c * Complex.I)) = 0 from by ring,
      Complex.exp_zero]

/-- `T_RR7_mat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
theorem T_RR7_mat_mem_specialUnitaryGroup :
    T_RR7_mat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · -- Unitary: T_RR7 * T_RR7† = 1.
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T_RR7_mat, Matrix.mul_apply, Fin.sum_univ_two]
    · -- T(0,0) · conj(T(0,0)) = 1.
      rw [show -(Complex.I * (Real.pi : ℂ) / 18) = (-(Real.pi / 18) : ℝ) * Complex.I from by
            push_cast; ring]
      exact cexp_imag_mul_conj_eq_one_RR7 (-(Real.pi / 18))
    · -- T(1,1) · conj(T(1,1)) = 1.
      rw [show Complex.I * (Real.pi : ℂ) / 18 = ((Real.pi / 18) : ℝ) * Complex.I from by
            push_cast; ring]
      exact cexp_imag_mul_conj_eq_one_RR7 (Real.pi / 18)
  · -- det = 1: e^{-iπ/18} · e^{iπ/18} = e^0 = 1.
    rw [show T_RR7_mat = !![Complex.exp (-(Complex.I * (Real.pi : ℂ) / 18)), 0;
                              0, Complex.exp (Complex.I * (Real.pi : ℂ) / 18)] from rfl]
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Complex.exp_add]
    rw [show -(Complex.I * (Real.pi : ℂ) / 18) + Complex.I * (Real.pi : ℂ) / 18 = 0 from by ring]
    exact Complex.exp_zero

/-! ## 3. SU(2)-bundled level-7 phase gate

The bundled element `T_RR7 : ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)`
is the second generator of the set. The first generator is `H_SU` (the
Hadamard matrix, reused from Clifford+T). -/

/-- **The SU(2)-bundled level-7 phase gate**. -/
noncomputable def T_RR7 : ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  ⟨T_RR7_mat, T_RR7_mat_mem_specialUnitaryGroup⟩

/-! ## 4. The Read–Rezayi `SU(2)_7` representation
`ρ_RR7 : FreeGroup (Fin 2) →* SU(2)` -/

/-- **`SU(2)_7` generator function**: maps `0 ↦ H_SU`, `1 ↦ T_RR7`. -/
noncomputable def readRezayiK7GenFn :
    Fin 2 → ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
  | ⟨0, _⟩ => H_SU
  | ⟨1, _⟩ => T_RR7

/-- **The free-group representation** of the pair `H_SU`, `T_RR7`. It is not a representation of
the braid group.

`ρ_RR7 (FreeGroup.of i)` returns `H_SU` for `i = 0`, `T_RR7` for
`i = 1`, and extends to all of `FreeGroup (Fin 2)` by the free-group
universal property. -/
noncomputable def ρ_RR7 :
    FreeGroup (Fin 2) →* ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  FreeGroup.lift readRezayiK7GenFn

/-- `ρ_RR7 (of 0) = H_SU`. -/
@[simp]
theorem ρ_RR7_of_0 :
    ρ_RR7 (FreeGroup.of (⟨0, by decide⟩ : Fin 2)) = H_SU := by
  unfold ρ_RR7
  rw [FreeGroup.lift_apply_of]
  rfl

/-- `ρ_RR7 (of 1) = T_RR7`. -/
@[simp]
theorem ρ_RR7_of_1 :
    ρ_RR7 (FreeGroup.of (⟨1, by decide⟩ : Fin 2)) = T_RR7 := by
  unfold ρ_RR7
  rw [FreeGroup.lift_apply_of]
  rfl

/-! ## 5. The Read–Rezayi `SU(2)_7` `GeneratingSet` instance -/

/-- **`SU(2)_7` `FreeGroup (Fin 2)` generator set** = `{of 0, of 1}`. -/
noncomputable def readRezayiK7Gens : Finset (FreeGroup (Fin 2)) :=
  {FreeGroup.of (⟨0, by decide⟩ : Fin 2),
    FreeGroup.of (⟨1, by decide⟩ : Fin 2)}

/-- The `SU(2)_7` generator set is non-empty. -/
theorem readRezayiK7Gens_nonempty : readRezayiK7Gens.Nonempty := by
  refine ⟨FreeGroup.of (⟨0, by decide⟩ : Fin 2), ?_⟩
  simp [readRezayiK7Gens]

/-- The `SU(2)_7` generators generate `FreeGroup (Fin 2)` as a group. -/
theorem readRezayiK7Gens_generate :
    Subgroup.closure (readRezayiK7Gens : Set (FreeGroup (Fin 2))) =
      (⊤ : Subgroup (FreeGroup (Fin 2))) := by
  have h_eq : (readRezayiK7Gens : Set (FreeGroup (Fin 2)))
              = Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) := by
    ext x
    constructor
    · intro hx
      simp [readRezayiK7Gens] at hx
      rcases hx with hx0 | hx1
      · exact ⟨⟨0, by decide⟩, hx0.symm⟩
      · exact ⟨⟨1, by decide⟩, hx1.symm⟩
    · rintro ⟨i, hi⟩
      simp [readRezayiK7Gens]
      fin_cases i
      · left; exact hi.symm
      · right; exact hi.symm
  rw [h_eq]
  exact FreeGroup.closure_range_of (Fin 2)

/-- **The generating set {Hadamard, phase gate `T_RR7`}**, which is not a set of `SU(2)_7` braid
generators (see the header).

Phase 6x Track T-B.5.1's deliverable. Provides the `GeneratingSet`
substrate for all subsequent Track T-B.5 work (closure-density witness,
ε₀-net, calibration discharge, bundled-strict headline). -/
noncomputable def readRezayiK7GeneratingSet : GeneratingSet where
  W := FreeGroup (Fin 2)
  Wgroup := inferInstance
  ρ_hom := ρ_RR7
  gens := readRezayiK7Gens
  gens_nonempty := readRezayiK7Gens_nonempty
  gens_generate := readRezayiK7Gens_generate

/-! ## 6. Generator membership in `H_of_G readRezayiK7GeneratingSet`

Both `H_SU` and `T_RR7` are in `H_of_G readRezayiK7GeneratingSet`
(since they are images of `FreeGroup.of 0` and `FreeGroup.of 1` under
`ρ_RR7`). Consumed by Track T-B.5.2's closure-density witness. -/

/-- `H_SU ∈ H_of_G readRezayiK7GeneratingSet`. -/
theorem H_SU_mem_H_of_G_RR7 :
    H_SU ∈ H_of_G readRezayiK7GeneratingSet := by
  apply Subgroup.le_topologicalClosure
  refine ⟨FreeGroup.of (⟨0, by decide⟩ : Fin 2), ?_⟩
  exact ρ_RR7_of_0

/-- `T_RR7 ∈ H_of_G readRezayiK7GeneratingSet`. -/
theorem T_RR7_mem_H_of_G_RR7 :
    T_RR7 ∈ H_of_G readRezayiK7GeneratingSet := by
  apply Subgroup.le_topologicalClosure
  refine ⟨FreeGroup.of (⟨1, by decide⟩ : Fin 2), ?_⟩
  exact ρ_RR7_of_1

end SKEFTHawking.FKLW.GenericSU2
