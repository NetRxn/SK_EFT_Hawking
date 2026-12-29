/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of
https://github.com/hyllios/lean_dft; a copy is at docs/third-party/lean_dft-Apache-2.0.txt.
This file remains under that licence. lean_dft ships no NOTICE file.
Changes from the original: this header and the module docstring only.
Authors: Codex (lean_dft); adapted for SK_EFT_Hawking.
-/
import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# The Kato–Rellich lower bound

Adapted from `QM/Schrodinger/KatoRellichLowerBound.lean` of hyllios/lean_dft (Apache-2.0,
commit `3f73d0f5`, arXiv:2611.32370). Statements and proofs are theirs, unchanged, in their
namespace `LinearPMap`; only this header differs. The file compiles at this repository's Lean,
Mathlib and PhysLib pin.

## Main result

* `lowerBound_add_of_relBound`: a nonnegative self-adjoint operator `A` plus a symmetric
  perturbation `B` with `‖B x‖ ≤ a ‖A x‖ + b ‖x‖`, `a < 1`, satisfies
  `re ⟪(A + B) x, x⟫ ≥ -(b / (1 - a)) ‖x‖²` on its domain.
-/

namespace LinearPMap
open Complex ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : H →ₗ.[ℂ] H}

-- Compress B by the positive inverse R. Symmetry gives R L = L† R.
private lemma compressed_nonneg (R L : H →L[ℂ] H) (hR : 0 ≤ R) (hL : ‖L‖ ≤ 1)
    (hS : IsSelfAdjoint (R * L)) : 0 ≤ R + R * L := by
  let S := R * L
  have he : S = L.adjoint * R := by
    change R * L = star L * R
    simpa only [star_mul, hR.isSelfAdjoint.star_eq] using hS.star_eq.symm
  have hn (y : H) : ‖S y‖ ≤ ‖R y‖ := by
    rw [he]
    exact (le_opNorm L.adjoint (R y)).trans (by
      simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg (R y)))
  have hs : star S * S ≤ star R * R := (norm_map_le_norm_map_iff_le S R).mp hn
  have hab : CFC.abs S ≤ R := by
    have h : CFC.abs S ≤ CFC.abs R := CFC.monotone_sqrt hs
    rwa [CFC.abs_of_nonneg R hR] at h
  have hp : 0 ≤ CFC.abs S + S := by
    rw [CFC.abs_add_self S hS]
    exact nsmul_nonneg (CFC.posPart_nonneg S) 2
  exact hp.trans (add_le_add_left hab S)

private lemma shifted_form_nonneg (hA : IsSelfAdjoint A) (hB : B.IsSymmetric)
    (hdom : A.domain ≤ B.domain) (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hab : a + b / c ≤ 1)
    (hbound : ∀ x : A.domain, ‖B ⟨x, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖)
    (x : A.domain) : 0 ≤ (inner ℂ (A x + B ⟨x, hdom x.2⟩) (x : H)).re + c * ‖(x : H)‖ ^ 2 := by
  -- The shifted operator is bijective, and both its inverse and B times its inverse are bounded.
  let P : A.domain →ₗ[ℂ] H := A.toFun + (c : ℂ) • A.domain.subtype
  have hnorm (z : A.domain) : ‖A z‖ ≤ ‖P z‖ ∧ c * ‖(z : H)‖ ≤ ‖P z‖ := by
    have e := @norm_add_sq ℂ H _ _ _ (A z) ((c : ℂ) • (z : H))
    change ‖P z‖ ^ 2 = _ at e
    rw [RCLike.re_to_complex, inner_smul_right] at e
    simp [norm_smul, abs_of_pos hc] at e
    constructor
    · nlinarith [mul_nonneg hc.le (hpos z), sq_nonneg (c * ‖(z : H)‖), norm_nonneg (P z)]
    · nlinarith [mul_nonneg hc.le (hpos z), sq_nonneg ‖A z‖, norm_nonneg (P z)]
  have hreg : -(c : ℂ) ∈ A.regularityDomain := by
    refine ⟨c, hc, fun z => ?_⟩
    simpa [P, sub_neg_eq_add] using (hnorm z).2
  rw [← IsSelfAdjoint.resolventSet'_eq_regularityDomain hA] at hreg
  have hsurj : Function.Surjective P := by
    intro y
    obtain ⟨z, hz⟩ := LinearMap.range_eq_top.mp (mem_resolventSet'_iff.mp hreg).2.1 y
    exact ⟨⟨z, (Submodule.mem_inf.mp z.2).1⟩, by simpa [P, sub_apply, smul_apply] using hz⟩
  have hinj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h := (hnorm z).2
    rw [hz, norm_zero] at h
    have hz0 : ‖(z : H)‖ = 0 := by nlinarith [norm_nonneg (z : H)]
    exact Subtype.ext (norm_eq_zero.mp hz0)
  let E := LinearEquiv.ofBijective P ⟨hinj, hsurj⟩
  have hE (y : H) : P (E.symm y) = y := E.apply_symm_apply y
  have hr (y : H) : ‖(E.symm y : H)‖ ≤ c⁻¹ * ‖y‖ := by
    have h := (hnorm (E.symm y)).2
    rw [hE] at h
    rwa [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  let R := (A.domain.subtype ∘ₗ E.symm.toLinearMap).mkContinuous _ hr
  let L₀ := (B.toFun ∘ₗ Submodule.inclusion hdom) ∘ₗ E.symm.toLinearMap
  have hl (y : H) : ‖L₀ y‖ ≤ 1 * ‖y‖ := calc
    _ ≤ _ := hbound (E.symm y)
    _ ≤ a * ‖y‖ + b * (c⁻¹ * ‖y‖) := by
      gcongr
      · simpa only [hE] using (hnorm (E.symm y)).1
      · exact hr y
    _ ≤ _ := by
      simpa [div_eq_mul_inv, add_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hab (norm_nonneg y)
  let L := L₀.mkContinuous 1 hl
  have hRP (z : A.domain) : R (P z) = (z : H) := congrArg Subtype.val (E.symm_apply_apply z)
  have hLP (z : A.domain) : L (P z) = B ⟨z, hdom z.2⟩ :=
    congrArg (fun u : A.domain => B ⟨u, hdom u.2⟩) (E.symm_apply_apply z)
  -- Transfer symmetry and positivity across the inverse using its full range of arguments.
  have hP (z : A.domain) : P z = A z + (c : ℂ) • (z : H) := rfl
  have hPs (u v : A.domain) : inner ℂ (P u) (v : H) = inner ℂ (u : H) (P v) := by
    simp only [hP, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, (IsSelfAdjoint.isSymmetric hA) u v]
  have hRs (y z : H) : inner ℂ (R y) z = inner ℂ y (R z) := by
    obtain ⟨u, rfl⟩ := hsurj y
    obtain ⟨v, rfl⟩ := hsurj z
    rw [hRP, hRP, hPs]
  have hR : 0 ≤ R := by
    apply nonneg_iff_isPositive.mpr (isPositive_def.mpr ⟨hRs, ?_⟩)
    intro y
    obtain ⟨z, rfl⟩ := hsurj y
    change 0 ≤ (inner ℂ (R (P z)) (P z)).re
    rw [hRP, ← hPs]
    rw [hP, inner_add_left, inner_smul_left]
    simp [← Complex.ofReal_pow]
    nlinarith [hpos z, mul_nonneg hc.le (sq_nonneg ‖(z : H)‖)]
  have hS : (R * L).IsSymmetric := by
    intro y z
    obtain ⟨u, rfl⟩ := hsurj y
    obtain ⟨v, rfl⟩ := hsurj z
    change inner ℂ (R (L (P u))) (P v) = inner ℂ (P u) (R (L (P v)))
    rw [hRs, ← hRs (P u), hRP, hRP, hLP, hLP]
    exact hB ⟨u, hdom u.2⟩ ⟨v, hdom v.2⟩
  have hp := nonneg_iff_isPositive.mp (compressed_nonneg R L hR
    (LinearMap.mkContinuous_norm_le _ zero_le_one hl) (isSelfAdjoint_iff_isSymmetric.mpr hS))
  have h := hp.re_inner_nonneg_left (P x)
  change 0 ≤ (inner ℂ (R (P x) + R (L (P x))) (P x)).re at h
  rw [inner_add_left, hRs (L (P x)), hRP, hLP, ← hPs] at h
  rw [hP, inner_add_left, inner_smul_left] at h
  simpa [← Complex.ofReal_pow, inner_add_left, add_assoc, add_comm, add_left_comm] using h

/-- **Kato–Rellich lower bound.** A symmetric relatively bounded perturbation of a
nonnegative self-adjoint operator has form lower bound `-b / (1 - a)` on its domain. -/
theorem lowerBound_add_of_relBound (hA : IsSelfAdjoint A) (hB : B.IsSymmetric)
    (hdom : A.domain ≤ B.domain) (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re)
    {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hbound : ∀ x : A.domain, ‖B ⟨x, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖)
    (x : (A + B).domain) :
    -(b / (1 - a)) * ‖(x : H)‖ ^ 2 ≤ (inner ℂ ((A + B) x) (x : H)).re := by
  let k := b / (1 - a)
  have hk : 0 ≤ k := div_nonneg hb (sub_nonneg.mpr ha1.le)
  let f (c : ℝ) := (inner ℂ ((A + B) x) (x : H)).re + c * ‖(x : H)‖ ^ 2
  have hf : Continuous f := by fun_prop
  have hclosed : _root_.IsClosed {c | 0 ≤ f c} := isClosed_le continuous_const hf
  have hi : Set.Ioi k ⊆ {c | 0 ≤ f c} := by
    intro c hkc
    have hc := hk.trans_lt hkc
    have hbc := (div_lt_iff₀ (sub_pos.mpr ha1)).mp hkc
    have hab : a + b / c ≤ 1 := by
      have := (div_le_iff₀ hc).mpr (show b ≤ (1 - a) * c by linarith)
      linarith
    exact shifted_form_nonneg hA hB hdom hpos ha hb hc hab hbound ⟨x, x.2.1⟩
  have hk' : k ∈ _root_.closure (Set.Ioi k) := by simp
  have := closure_minimal hi hclosed hk'
  change 0 ≤ (inner ℂ ((A + B) x) (x : H)).re + k * ‖(x : H)‖ ^ 2 at this
  change -k * _ ≤ _
  linarith

end LinearPMap
