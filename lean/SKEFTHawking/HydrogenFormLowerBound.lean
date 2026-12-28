/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of
https://github.com/hyllios/lean_dft; a copy is at docs/third-party/lean_dft-Apache-2.0.txt.
Authors: Codex

This file is `ForMathlib/Analysis/HydrogenLower.lean` of lean_dft (commit 3f73d0f5) and remains under
that licence. lean_dft ships no NOTICE file.
Changes from the original: this header, and the import of its Hardy file names the module here.
Statements and proofs are unchanged.
-/
import SKEFTHawking.HardyInequality

/-!
# Sharp one-centre Coulomb form bound in three selected coordinates

Completing a square with the unit radial vector gives the atomic threshold
even if the wavefunction depends on spectator coordinates. The vector field's
singularity can be removed on a null hyperplane parallel to each line of
integration.
-/

open MeasureTheory Filter Set
open scoped SchwartzMap Topology

namespace SchwartzMap

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" i => EuclideanSpace.single i (1 : ℝ)

private noncomputable def radius (S : Finset (Fin d)) (a x : E) := Real.sqrt (partialSq S a x)
private noncomputable def unitCoord (S : Finset (Fin d)) (a : E) (i : Fin d) (x : E) :=
  (x i - a i) / radius S a x
private noncomputable def coordDiv (S : Finset (Fin d)) (a : E) (i : Fin d) (x : E) :=
  (1 - unitCoord S a i x ^ 2) / radius S a x

variable {S : Finset (Fin d)} {a : EuclideanSpace ℝ (Fin d)}

private lemma radius_sq (x : E) : radius S a x ^ 2 = partialSq S a x :=
  Real.sq_sqrt (partialSq_nonneg ..)

private lemma coord_bound {i : Fin d} (hi : i ∈ S) (x : E) : |unitCoord S a i x| ≤ 1 := by
  rw [unitCoord, abs_div, abs_of_nonneg (show 0 ≤ radius S a x from Real.sqrt_nonneg _)]
  by_cases hz : radius S a x = 0
  · simp [hz]
  apply (div_le_one (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz))).2
  exact le_of_sq_le_sq (by rw [sq_abs, Real.sq_sqrt (partialSq_nonneg ..)]; exact sq_apply_le hi _) (Real.sqrt_nonneg _)

private lemma unit_square_sum (x : E) (hx : 0 < radius S a x) :
    ∑ i ∈ S, unitCoord S a i x ^ 2 = 1 := by
  simp only [unitCoord, div_pow, ← Finset.sum_div]
  change partialSq S a x / radius S a x ^ 2 = 1
  rw [← radius_sq, div_self (pow_ne_zero _ hx.ne')]

private lemma coord_jet {i : Fin d} (hi : i ∈ S) (x : E) (hx : 0 < radius S a x) :
    HasLineDerivAt ℝ (unitCoord S a i) (coordDiv S a i x) x (e i) := by
  have hp := (hasFDerivAt_partialSq S a x).hasLineDerivAt (e i)
  have heq : (∑ j ∈ S, (2 * (x j-a j)) • (EuclideanSpace.proj j : E →L[ℝ] ℝ)) (e i) =
      2 * (x i-a i) := by simp [hi]
  rw [heq] at hp
  have hd := hp.sqrt (by simp only [zero_smul,add_zero]; rw [← radius_sq]; exact pow_ne_zero _ hx.ne')
  have hc₀ : HasFDerivAt (fun y : E => y i-a i) (EuclideanSpace.proj i : E →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt.sub_const (a i)
  have hc := hc₀.hasLineDerivAt (e i)
  have H := hc.div hd (by simpa only [zero_smul,add_zero,radius] using hx.ne')
  apply H.congr_deriv
  simp only [zero_smul, add_zero, show (EuclideanSpace.proj i : E →L[ℝ] ℝ) (e i) = 1 by simp]
  unfold coordDiv unitCoord radius
  field_simp [hx.ne', show Real.sqrt (partialSq S a x) ≠ 0 from hx.ne']

private lemma unit_meas (S : Finset (Fin d)) (a : E) (i : Fin d) : Measurable (unitCoord S a i) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous.sub continuous_const).measurable).div
    (continuous_partialSq S a).sqrt.measurable

private lemma mass_over_radius (hS : 3 ≤ S.card) (f : 𝓢(E,F)) :
    Integrable (fun x => ‖f x‖^2 / radius S a x) := by
  apply ((integrable_norm_sq f).add (integrable_norm_sq_div_partialSq S a hS f)).mono'
    ((f.continuous.norm.pow 2).measurable.div (continuous_partialSq S a).sqrt.measurable).aestronglyMeasurable
  filter_upwards with x
  have h : 0 ≤ radius S a x := Real.sqrt_nonneg _
  change ‖‖f x‖^2 / radius S a x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) h)]
  change _ ≤ ‖f x‖^2 + ‖f x‖^2 / partialSq S a x
  by_cases hz : radius S a x = 0
  · rw [hz, div_zero]; exact add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (partialSq_nonneg ..))
  rw [← radius_sq]
  have hp : 0 < radius S a x := lt_of_le_of_ne h (Ne.symm hz)
  field_simp [hz]
  nlinarith only [mul_nonneg (sq_nonneg (‖f x‖)) (sq_nonneg (radius S a x-1)),
    mul_nonneg (sq_nonneg (‖f x‖)) hp.le]

private lemma div_mass_int (hS : 3 ≤ S.card) (f : 𝓢(E,F)) {i : Fin d} (hi : i ∈ S) :
    Integrable (fun x => coordDiv S a i x * ‖f x‖^2) := by
  apply (mass_over_radius (a := a) hS f).mono'
  · exact (((measurable_const.sub ((unit_meas S a i).pow_const 2)).div
      (continuous_partialSq S a).sqrt.measurable).mul (f.continuous.norm.pow 2).measurable).aestronglyMeasurable
  filter_upwards with x
  have hb := (sq_le_one_iff_abs_le_one _).mpr (coord_bound hi x (a := a))
  have hr : 0 ≤ radius S a x := Real.sqrt_nonneg _
  unfold coordDiv
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hb) hr) (sq_nonneg _))]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg (sq_nonneg (unitCoord S a i x)) (sq_nonneg ‖f x‖)]) hr

private lemma cross_int (f : 𝓢(E,F)) {i : Fin d} (hi : i ∈ S) :
    Integrable (fun x => unitCoord S a i x * (2 * inner ℝ (f x) (fderiv ℝ f x (e i)))) := by
  simpa only [mul_comm (unitCoord S a i _)] using
    (integrable_inner_fderiv f (e i)).bdd_mul (unit_meas S a i).aestronglyMeasurable
      (ae_of_all _ (coord_bound hi))

private lemma coord_ibp (hS : 3 ≤ S.card) (f : 𝓢(E,F)) {i : Fin d} (hi : i ∈ S) :
    (∫ x, unitCoord S a i x * (2 * inner ℝ (f x) (fderiv ℝ f x (e i)))) =
      -(∫ x, coordDiv S a i x * ‖f x‖^2) := by
  obtain ⟨j,hj,hji⟩ := S.exists_mem_ne (by omega) i
  let U := {x : E | x j ≠ a j}
  have hae : ∀ᵐ x ∂volume, x ∈ U :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).quasiMeasurePreserving.ae
      (p := fun y => y j ≠ a j) (Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) j (a j))
  classical
  let W := U.indicator (unitCoord S a i)
  let D := U.indicator (coordDiv S a i)
  have hw : W =ᵐ[volume] unitCoord S a i := hae.mono fun _ hx => indicator_of_mem hx _
  have hd : D =ᵐ[volume] coordDiv S a i := hae.mono fun _ hx => indicator_of_mem hx _
  have jet (x : E) : HasLineDerivAt ℝ W (D x) x (e i) := by
    have stay (t : ℝ) : x + t • (e i) ∈ U ↔ x ∈ U := by
      simp [U, PiLp.add_apply, PiLp.smul_apply, hji]
    by_cases h : x ∈ U
    · have hp : 0 < partialSq S a x :=
        lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_apply_le hj x)
      have hh := coord_jet (a := a) hi x (Real.sqrt_pos.mpr hp)
      simpa [HasLineDerivAt,W,D,stay,h] using hh
    · simp [HasLineDerivAt,W,D,stay,h,indicator_of_notMem,hasDerivAt_const]
  have hi₀ : Integrable (fun x => unitCoord S a i x * ‖f x‖^2) := by
    simpa only [mul_comm (unitCoord S a i _)] using (integrable_norm_sq f).bdd_mul
      (unit_meas S a i).aestronglyMeasurable (ae_of_all _ (coord_bound hi))
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) (f := W) (f' := D)
    (g := fun x => ‖f x‖^2) (g' := fun x => 2 * inner ℝ (f x) (fderiv ℝ f x (e i)))
    ((div_mass_int hS f hi).congr (hd.symm.mul (EventuallyEq.refl _ _)))
    ((cross_int f hi).congr (hw.symm.mul (EventuallyEq.refl _ _)))
    (hi₀.congr (hw.symm.mul (EventuallyEq.refl _ _))) (fun x _ => jet x)
    (fun x _ => by simpa using (hasFDerivAt_norm_sq_apply f x).hasLineDerivAt (e i))
  exact (integral_congr_ae (hw.symm.mul (EventuallyEq.refl _ _))).trans
    (h.trans (congrArg Neg.neg (integral_congr_ae (hd.mul (EventuallyEq.refl _ _)))))

/-- The excess above the atomic energy is exactly the squared norm of the
first-order ground-state equations in the three selected coordinates. -/
theorem hydrogen_ground_form_identity (S : Finset (Fin d)) (a : E) (hS : S.card = 3) (f : 𝓢(E,F)) :
    (∫ x, ∑ i ∈ S, ‖((x i-a i)/Real.sqrt (partialSq S a x)) • f x + fderiv ℝ f x (e i)‖^2) =
      (∫ x, ‖f x‖^2) + (∫ x, ∑ i ∈ S, ‖fderiv ℝ f x (e i)‖^2) -
        2 * (∫ x, ‖f x‖^2 / Real.sqrt (partialSq S a x)) := by
  let G (x : E) := ∑ i ∈ S, ‖fderiv ℝ f x (e i)‖^2
  let C (i : Fin d) (x : E) := unitCoord S a i x * (2 * inner ℝ (f x) (fderiv ℝ f x (e i)))
  have intG : Integrable G := integrable_finsetSum _ fun i _ => integrable_norm_fderiv_sq f _
  have fieldSum (x : E) : (∑ i ∈ S, coordDiv S a i x) = 2 / radius S a x := by
    by_cases hz : radius S a x = 0
    · simp [coordDiv,hz]
    · simp only [coordDiv, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one, hS, unit_square_sum x (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz))]
      norm_num
  have divsum : (∫ x, ∑ i ∈ S, coordDiv S a i x * ‖f x‖^2) =
      2 * (∫ x, ‖f x‖^2 / radius S a x) := by
    simp_rw [← Finset.sum_mul, fieldSum, show ∀ x : E, 2 / radius S a x * ‖f x‖^2 =
      2 * (‖f x‖^2 / radius S a x) from fun _ => by ring]
    rw [integral_const_mul]
  have ibp : (∫ x, ∑ i ∈ S, C i x) = -(2 * ∫ x, ‖f x‖^2 / radius S a x) := by
    rw [← divsum, integral_finsetSum S (fun i hi => div_mass_int (a := a) (i := i) hS.ge f hi),
      integral_finsetSum S (fun i hi => cross_int (a := a) (S := S) (i := i) f hi), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => coord_ibp (a := a) (i := i) hS.ge f hi
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (hS ▸ (by decide : 0 < 3))
  have hae : ∀ᵐ x : E, x j ≠ a j :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).quasiMeasurePreserving.ae
      (p := fun y => y j ≠ a j) (Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) j (a j))
  have eq : (fun x => ∑ i ∈ S, ‖unitCoord S a i x • f x + fderiv ℝ f x (e i)‖^2) =ᵐ[volume]
      (fun x => (‖f x‖^2 + G x) + ∑ i ∈ S, C i x) := by
    filter_upwards [hae] with x hx
    have hr : 0 < radius S a x := Real.sqrt_pos.mpr
      (lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_apply_le hj x))
    have single (i : Fin d) : ‖unitCoord S a i x • f x + fderiv ℝ f x (e i)‖^2 =
        (unitCoord S a i x ^ 2 * ‖f x‖^2 + ‖fderiv ℝ f x (e i)‖^2) + C i x := by
      rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
      dsimp only [C]
      ring
    simp_rw [single, Finset.sum_add_distrib, ← Finset.sum_mul, unit_square_sum x hr, one_mul]
    rfl
  have intC (i : Fin d) (hi : i ∈ S) : Integrable (C i) := cross_int (a := a) f hi
  change (∫ x, ∑ i ∈ S, ‖unitCoord S a i x • f x + fderiv ℝ f x (e i)‖^2) = _
  have ig : Integrable (fun x => ‖f x‖^2 + G x) := (integrable_norm_sq f).add intG
  rw [integral_congr_ae eq, integral_add ig (integrable_finsetSum S intC),
    integral_add (integrable_norm_sq f) intG, ibp]
  rfl

/-- The sharp hydrogenic form bound in three selected coordinates. The other
coordinates are spectators, and the Coulomb centre is arbitrary. -/
theorem hydrogen_lower_partial (S : Finset (Fin d)) (a : E) (hS : S.card = 3) (f : 𝓢(E,F)) :
    2 * (∫ x, ‖f x‖^2 / Real.sqrt (partialSq S a x)) ≤
      (∫ x, ‖f x‖^2) + ∫ x, ∑ i ∈ S, ‖fderiv ℝ f x (e i)‖^2 := by
  have h := hydrogen_ground_form_identity S a hS f
  have nonneg : 0 ≤ ∫ x, ∑ i ∈ S, ‖((x i-a i)/Real.sqrt (partialSq S a x)) • f x +
      fderiv ℝ f x (e i)‖^2 := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [h] at nonneg
  exact sub_nonneg.mp nonneg

/-- The atomic ground-state identity at the origin in an arbitrary
three-dimensional real inner product space. -/
theorem hydrogen_ground_form_identity_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (b : OrthonormalBasis (Fin 3) ℝ V)
    (f : 𝓢(V,F)) :
    (∫ x, ∑ i, ‖(inner ℝ (b i) x / ‖x‖) • f x + fderiv ℝ f x (b i)‖^2) =
      (∫ x, ‖f x‖^2) + (∫ x, ∑ i, ‖fderiv ℝ f x (b i)‖^2) - 2 * (∫ x, ‖f x‖^2 / ‖x‖) := by
  let g := toEuclidean b f
  have h := hydrogen_ground_form_identity Finset.univ 0 (by simp) g
  simp only [partialSq_univ_zero,Real.sqrt_sq (norm_nonneg _),PiLp.zero_apply,sub_zero] at h
  have mp := b.measurePreserving_repr
  have emb := b.repr.toHomeomorph.measurableEmbedding
  rw [← mp.integral_comp emb (fun y => ∑ i, ‖(y i / ‖y‖) • g y + fderiv ℝ g y (e i)‖^2),
    ← mp.integral_comp emb (fun y => ‖g y‖^2),
    ← mp.integral_comp emb (fun y => ∑ i, ‖fderiv ℝ g y (e i)‖^2),
    ← mp.integral_comp emb (fun y => ‖g y‖^2 / ‖y‖)] at h
  simpa only [g,toEuclidean_apply,fderiv_toEuclidean_apply,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.norm_map,OrthonormalBasis.repr_apply_apply] using h

/-- The factorization in three selected coordinates transported to an
orthonormal basis, allowing additional spectator coordinates. -/
theorem hydrogen_ground_form_partial_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (b : OrthonormalBasis (Fin d) ℝ V)
    (S : Finset (Fin d)) (hS : S.card = 3) (f : 𝓢(V,F)) :
    (∫ x, ∑ i ∈ S, ‖(b.repr x i / Real.sqrt (partialSqOf b S 0 x)) • f x + fderiv ℝ f x (b i)‖^2) =
      (∫ x, ‖f x‖^2) + (∫ x, ∑ i ∈ S, ‖fderiv ℝ f x (b i)‖^2) -
      2 * (∫ x, ‖f x‖^2 / Real.sqrt (partialSqOf b S 0 x)) := by
  let g := toEuclidean b f
  have h := hydrogen_ground_form_identity S 0 hS g
  have mp := b.measurePreserving_repr
  have emb := b.repr.toHomeomorph.measurableEmbedding
  simp only [PiLp.zero_apply,sub_zero] at h
  rw [← mp.integral_comp emb (fun y => ∑ i ∈ S, ‖(y i/Real.sqrt (partialSq S 0 y)) • g y + fderiv ℝ g y (e i)‖^2),
    ← mp.integral_comp emb (fun y => ‖g y‖^2),
    ← mp.integral_comp emb (fun y => ∑ i ∈ S, ‖fderiv ℝ g y (e i)‖^2),
    ← mp.integral_comp emb (fun y => ‖g y‖^2 / Real.sqrt (partialSq S 0 y))] at h
  simpa only [g,toEuclidean_apply,fderiv_toEuclidean_apply,LinearIsometryEquiv.symm_apply_apply,
    partialSq,partialSqOf,PiLp.zero_apply,sub_zero,OrthonormalBasis.repr_apply_apply] using h

/-- Sharp one-centre bound in any three members of an orthonormal basis. -/
theorem hydrogen_lower_partialSqOf {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (b : OrthonormalBasis (Fin d) ℝ V)
    (S : Finset (Fin d)) (a : V) (hS : S.card = 3) (f : 𝓢(V,F)) :
    2 * (∫ x, ‖f x‖^2 / Real.sqrt (partialSqOf b S a x)) ≤
      (∫ x, ‖f x‖^2) + ∫ x, ∑ i ∈ S, ‖fderiv ℝ f x (b i)‖^2 := by
  have h := hydrogen_lower_partial S (b.repr a) hS (toEuclidean b f)
  have mp := b.measurePreserving_repr
  have emb := b.repr.toHomeomorph.measurableEmbedding
  rw [← mp.integral_comp emb (fun y => ‖toEuclidean b f y‖^2 / Real.sqrt (partialSq S (b.repr a) y)),
    ← mp.integral_comp emb (fun y => ‖toEuclidean b f y‖^2),
    ← mp.integral_comp emb (fun y => ∑ i ∈ S, ‖fderiv ℝ (toEuclidean b f) y (e i)‖^2)] at h
  simpa only [toEuclidean_apply, fderiv_toEuclidean_apply, LinearIsometryEquiv.symm_apply_apply,
    partialSq_repr] using h

end SchwartzMap
