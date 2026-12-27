/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of
https://github.com/hyllios/lean_dft; a copy is at docs/third-party/lean_dft-Apache-2.0.txt.
Authors: Miguel A. L. Marques

This file is `ForMathlib/Analysis/Hardy.lean` of lean_dft (commit 3f73d0f5) and remains under
that licence. lean_dft ships no NOTICE file.
Changes from the original: this header only.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Hardy's inequality

For `d ≥ 3` and a Schwartz function `f : ℝ^d → F` with values in a real inner product space
(for example `ℂ`),
`∫ ‖f x‖² / ‖x‖² dx ≤ (2 / (d - 2))² ∫ Σ_i ‖∂_i f x‖² dx`,
and the left-hand side is integrable.

## Proof

For `ε > 0` let `q = ‖x‖² + ε²` and `w_i = x_i / q`. Then `Σ_i ∂_i w_i = d/q - 2‖x‖²/q² ≥ (d-2)/q`.
Integrating by parts against `g = ‖f‖²`, whose derivative is `∂_i g = 2⟪f, ∂_i f⟫`,
`(d - 2) ∫ g/q ≤ -Σ_i ∫ ∂_i g · w_i = -2 ∫ ⟪f, Df(x) x⟫ / q`. Pointwise,
`2 ‖f‖ ‖Df(x) x‖ / q ≤ t g/q + Σ_i ‖∂_i f‖² / t` (with `‖Df(x) x‖² ≤ ‖x‖² Σ_i ‖∂_i f‖²` and
`‖x‖² ≤ q`), so with `t = (d-2)/2` we get `∫ g/q ≤ (2/(d-2))² ∫ Σ_i ‖∂_i f‖²`. Fatou's lemma
gives the limit `ε → 0`.

## Main results

* `SchwartzMap.integrable_norm_sq_div_norm_sq`: `‖f x‖² / ‖x‖²` is integrable.
* `SchwartzMap.hardy_inequality`: **Hardy's inequality**.
* `SchwartzMap.hardy_inequality_of_orthonormalBasis`,
  `SchwartzMap.integrable_norm_sq_div_norm_sq_of_orthonormalBasis`:
  the same on any finite-dimensional real inner product space, with the derivatives taken along an
  orthonormal basis (transferred through the isometry `b.repr`).
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace SchwartzMap

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The `i`-th coordinate vector. -/
local notation "e" i => EuclideanSpace.single i (1 : ℝ)

/-- `‖h‖²` is integrable for a Schwartz function `h`. -/
lemma integrable_norm_sq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : 𝓢(W, V)) :
    Integrable (fun x => ‖h x‖ ^ 2) := by
  have := (h.integrable (μ := volume)).norm.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 h)
    h.continuous.norm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_norm]; exact norm_le_seminorm ℝ h x)
  simpa [sq] using this

/-- `‖∂_v h‖²` is integrable for a Schwartz function `h`. -/
lemma integrable_norm_fderiv_sq (h : 𝓢(E, F)) (v : E) :
    Integrable (fun x => ‖fderiv ℝ h x v‖ ^ 2) := by
  refine (integrable_norm_sq (fderivCLM ℝ E F h)).const_mul (‖v‖ ^ 2) |>.mono'
    ((h.smooth ⊤).continuous_fderiv (by simp) |>.clm_apply continuous_const |>.norm.pow 2
      |>.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), fderivCLM_apply, ← mul_pow]
  gcongr
  rw [mul_comm]; exact (fderiv ℝ h x).le_opNorm v

/-! ### The regularized field `(x - a)_S / (ρ + ε²)` -/

section Partial

variable (S : Finset (Fin d)) (a : EuclideanSpace ℝ (Fin d))

/-- The partial squared distance `ρ(x) = Σ_{j ∈ S} (x_j - a_j)²`. -/
noncomputable def partialSq (x : E) : ℝ := ∑ j ∈ S, (x j - a j) ^ 2

lemma partialSq_nonneg (x : E) : 0 ≤ partialSq S a x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma partialSq_univ_zero (x : E) : partialSq Finset.univ 0 x = ‖x‖ ^ 2 := by
  simp [partialSq, EuclideanSpace.real_norm_sq_eq]

lemma continuous_partialSq : Continuous (partialSq (d := d) S a) := by
  unfold partialSq
  exact continuous_finsetSum _ fun j _ =>
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).continuous.sub continuous_const).pow 2)

lemma hasFDerivAt_partialSq (x : E) :
    HasFDerivAt (partialSq S a) (∑ j ∈ S, (2 * (x j - a j)) • (EuclideanSpace.proj j : E →L[ℝ] ℝ))
      x := by
  unfold partialSq
  refine HasFDerivAt.fun_sum fun j _ => ?_
  have h1 : HasFDerivAt (fun y : E => y j - a j) (EuclideanSpace.proj j : E →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).hasFDerivAt.sub_const _
  convert h1.pow 2 using 1
  ext v; simp

/-- The regularized field, `i`-th component: `(x_i - a_i) / (ρ(x) + ε²)`. -/
noncomputable def hardyField (ε : ℝ) (i : Fin d) (x : E) : ℝ :=
  (x i - a i) / (partialSq S a x + ε ^ 2)

/-- Its derivative `∂_i w_i = 1/q - 2 (x_i - a_i)² / q²` for `i ∈ S`. -/
noncomputable def hardyDiv (ε : ℝ) (i : Fin d) (x : E) : ℝ :=
  1 / (partialSq S a x + ε ^ 2) - 2 * (x i - a i) ^ 2 / (partialSq S a x + ε ^ 2) ^ 2

variable {S a}

lemma sq_apply_le {i : Fin d} (hi : i ∈ S) (x : E) : (x i - a i) ^ 2 ≤ partialSq S a x :=
  Finset.single_le_sum (f := fun j => (x j - a j) ^ 2) (fun _ _ => sq_nonneg _) hi

lemma hasFDerivAt_hardyField {ε : ℝ} (hε : 0 < ε) (i : Fin d) (x : E) :
    HasFDerivAt (hardyField S a ε i)
      ((partialSq S a x + ε ^ 2)⁻¹ • EuclideanSpace.proj i -
        ((x i - a i) * ((partialSq S a x + ε ^ 2) ^ 2)⁻¹) •
          (∑ j ∈ S, (2 * (x j - a j)) • (EuclideanSpace.proj j : E →L[ℝ] ℝ))) x := by
  have hq : partialSq S a x + ε ^ 2 ≠ 0 := by have := partialSq_nonneg S a x; positivity
  have h1 : HasFDerivAt (fun y : E => y i - a i) (EuclideanSpace.proj i : E →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt.sub_const _
  have h2 := (hasFDerivAt_partialSq S a x).add_const (ε ^ 2)
  have h3 := (hasDerivAt_inv hq).hasFDerivAt.comp x h2
  have h4 := h1.mul h3
  have hfun : hardyField S a ε i =
      (fun y : E => y i - a i) * ((fun y => y⁻¹) ∘ fun y : E => partialSq S a y + ε ^ 2) := by
    funext y; simp [hardyField, div_eq_mul_inv]
  rw [hfun]
  refine h4.congr_fderiv ?_
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul]
  simp
  ring

lemma fderiv_hardyField_apply {ε : ℝ} (hε : 0 < ε) {i : Fin d} (hi : i ∈ S) (x : E) :
    fderiv ℝ (hardyField S a ε i) x (e i) = hardyDiv S a ε i x := by
  rw [(hasFDerivAt_hardyField hε i x).fderiv, hardyDiv]
  have hs : (∑ j ∈ S, (2 * (x j - a j)) • (EuclideanSpace.proj j : E →L[ℝ] ℝ)) (e i) =
      2 * (x i - a i) := by
    simp
    intro h; exact absurd hi h
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, hs]
  simp
  ring

lemma continuous_hardyField {ε : ℝ} (hε : 0 < ε) (i : Fin d) :
    Continuous (hardyField S a ε i) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous.sub continuous_const).div
    ((continuous_partialSq S a).add continuous_const)
    fun x => by have := partialSq_nonneg S a x; positivity)

lemma continuous_hardyDiv {ε : ℝ} (hε : 0 < ε) (i : Fin d) :
    Continuous (hardyDiv S a ε i) := by
  unfold hardyDiv
  have hc : Continuous fun x : E => partialSq S a x + ε ^ 2 :=
    (continuous_partialSq S a).add continuous_const
  have hi : Continuous fun x : E => x i - a i :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous.sub continuous_const
  exact (continuous_const.div hc fun x => by have := partialSq_nonneg S a x; positivity).sub
    ((continuous_const.mul (hi.pow 2)).div (hc.pow 2)
      fun x => by have := partialSq_nonneg S a x; positivity)

lemma abs_hardyField_le {ε : ℝ} (hε : 0 < ε) {i : Fin d} (hi : i ∈ S) (x : E) :
    |hardyField S a ε i x| ≤ 1 / ε := by
  have hρ := partialSq_nonneg S a x
  have hq : 0 < partialSq S a x + ε ^ 2 := by positivity
  have hsq := sq_apply_le (a := a) hi x
  rw [hardyField, abs_div, abs_of_pos hq, div_le_div_iff₀ hq hε, one_mul]
  have h1 : |x i - a i| ^ 2 ≤ partialSq S a x := by rw [sq_abs]; exact hsq
  nlinarith [abs_nonneg (x i - a i), sq_nonneg (|x i - a i| - ε)]

lemma abs_hardyDiv_le {ε : ℝ} (hε : 0 < ε) {i : Fin d} (hi : i ∈ S) (x : E) :
    |hardyDiv S a ε i x| ≤ 3 / ε ^ 2 := by
  have hρ := partialSq_nonneg S a x
  have hq : ε ^ 2 ≤ partialSq S a x + ε ^ 2 := by linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hq0 : 0 < partialSq S a x + ε ^ 2 := by positivity
  have h1 : 1 / (partialSq S a x + ε ^ 2) ≤ 1 / ε ^ 2 := one_div_le_one_div_of_le hε2 hq
  have h2 : (x i - a i) ^ 2 / (partialSq S a x + ε ^ 2) ^ 2 ≤ 1 / ε ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hε2, one_mul]
    have := sq_apply_le (a := a) hi x
    nlinarith [sq_nonneg (x i - a i), mul_le_mul this hq (by positivity) (by positivity)]
  have h3 : 0 ≤ (x i - a i) ^ 2 / (partialSq S a x + ε ^ 2) ^ 2 := by positivity
  have h4 : 0 ≤ 1 / (partialSq S a x + ε ^ 2) := by positivity
  have e1 : 2 * (x i - a i) ^ 2 / (partialSq S a x + ε ^ 2) ^ 2 =
      2 * ((x i - a i) ^ 2 / (partialSq S a x + ε ^ 2) ^ 2) := by ring
  have e2 : 3 / ε ^ 2 = 3 * (1 / ε ^ 2) := by ring
  rw [hardyDiv, abs_le, e1, e2]
  constructor <;> linarith

/-- `Σ_{i ∈ S} ∂_i w_i ≥ (|S| - 2) / q`. -/
lemma sum_hardyDiv_ge {ε : ℝ} (hε : 0 < ε) (x : E) :
    ((S.card : ℝ) - 2) / (partialSq S a x + ε ^ 2) ≤ ∑ i ∈ S, hardyDiv S a ε i x := by
  have hρ := partialSq_nonneg S a x
  have hq : 0 < partialSq S a x + ε ^ 2 := by positivity
  have hs : ∑ i ∈ S, hardyDiv S a ε i x = S.card / (partialSq S a x + ε ^ 2) -
      2 * partialSq S a x / (partialSq S a x + ε ^ 2) ^ 2 := by
    simp only [hardyDiv, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_div, ← Finset.mul_sum]
    rw [partialSq]; ring
  have key : (S.card : ℝ) / (partialSq S a x + ε ^ 2) -
      2 * partialSq S a x / (partialSq S a x + ε ^ 2) ^ 2 -
      ((S.card : ℝ) - 2) / (partialSq S a x + ε ^ 2) =
        2 * ε ^ 2 / (partialSq S a x + ε ^ 2) ^ 2 := by
    field_simp; ring
  have : 0 ≤ 2 * ε ^ 2 / (partialSq S a x + ε ^ 2) ^ 2 := by positivity
  rw [hs]; linarith

/-! ### Integration by parts -/

omit S a in
lemma hasFDerivAt_norm_sq_apply (f : 𝓢(E, F)) (x : E) :
    HasFDerivAt (fun y => ‖f y‖ ^ 2) (2 • (innerSL ℝ (f x)).comp (fderiv ℝ f x)) x :=
  f.differentiableAt.hasFDerivAt.norm_sq

omit S a in
lemma fderiv_norm_sq_apply' (f : 𝓢(E, F)) (x v : E) :
    fderiv ℝ (fun y => ‖f y‖ ^ 2) x v = 2 * inner ℝ (f x) (fderiv ℝ f x v) := by
  rw [(hasFDerivAt_norm_sq_apply f x).fderiv]
  simp

omit S a in
lemma integrable_inner_fderiv (f : 𝓢(E, F)) (v : E) :
    Integrable (fun x => 2 * inner ℝ (f x) (fderiv ℝ f x v)) := by
  refine ((integrable_norm_sq f).add (integrable_norm_fderiv_sq f v)).mono'
    ((continuous_const.mul (f.continuous.inner ((f.smooth ⊤).continuous_fderiv (by simp)
      |>.clm_apply continuous_const))).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_two]
  simp only [Pi.add_apply]
  have h1 := abs_real_inner_le_norm (f x) (fderiv ℝ f x v)
  nlinarith [sq_nonneg (‖f x‖ - ‖fderiv ℝ f x v‖), norm_nonneg (f x), norm_nonneg (fderiv ℝ f x v)]

/-- Integration by parts: `∫ ‖f‖² ∂_i w_i = -∫ 2⟪f, ∂_i f⟫ w_i`. -/
lemma integral_norm_sq_mul_hardyDiv (f : 𝓢(E, F)) {ε : ℝ} (hε : 0 < ε) {i : Fin d} (hi : i ∈ S) :
    ∫ x, ‖f x‖ ^ 2 * hardyDiv S a ε i x =
      -∫ x, 2 * inner ℝ (f x) (fderiv ℝ f x (e i)) * hardyField S a ε i x := by
  have hw : ∀ x, ‖hardyField S a ε i x‖ ≤ 1 / ε := fun x => abs_hardyField_le hε hi x
  have hdw : ∀ x, ‖hardyDiv S a ε i x‖ ≤ 3 / ε ^ 2 := fun x => abs_hardyDiv_le hε hi x
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := hardyField S a ε i) (g := fun y => ‖f y‖ ^ 2) (v := e i)
    (by simp_rw [fderiv_hardyField_apply hε hi]
        exact (integrable_norm_sq f).bdd_mul (continuous_hardyDiv hε i).aestronglyMeasurable
          (ae_of_all _ hdw))
    (by simp_rw [fderiv_norm_sq_apply']
        exact (integrable_inner_fderiv f _).bdd_mul
          (continuous_hardyField hε i).aestronglyMeasurable
          (ae_of_all _ hw))
    ((integrable_norm_sq f).bdd_mul (continuous_hardyField hε i).aestronglyMeasurable
      (ae_of_all _ hw))
    (fun x _ => (hasFDerivAt_hardyField hε i x).differentiableAt)
    (fun x _ => (hasFDerivAt_norm_sq_apply f x).differentiableAt)
  simp_rw [fderiv_hardyField_apply hε hi, fderiv_norm_sq_apply'] at key
  calc ∫ x, ‖f x‖ ^ 2 * hardyDiv S a ε i x = ∫ x, hardyDiv S a ε i x * ‖f x‖ ^ 2 := by
        simp_rw [mul_comm]
    _ = -∫ x, hardyField S a ε i x * (2 * inner ℝ (f x) (fderiv ℝ f x (e i))) := by
        rw [key, neg_neg]
    _ = _ := by simp_rw [mul_comm (hardyField S a ε i _)]

/-! ### The pointwise bound -/

/-- `-Σ_{i ∈ S} 2⟪u, D_i⟫ w_i ≤ t ‖u‖²/q + Σ_{i ∈ S} ‖D_i‖² / t`. -/
lemma neg_sum_le {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : F) (D : Fin d → F) (x : E) :
    -∑ i ∈ S, 2 * inner ℝ u (D i) * hardyField S a ε i x ≤
      t * (‖u‖ ^ 2 / (partialSq S a x + ε ^ 2)) + (∑ i ∈ S, ‖D i‖ ^ 2) / t := by
  have hρ := partialSq_nonneg S a x
  set q := partialSq S a x + ε ^ 2 with hq_def
  have hq : 0 < q := by positivity
  set Sm := ∑ i ∈ S, |x i - a i| * ‖D i‖
  set G := ∑ i ∈ S, ‖D i‖ ^ 2
  have hS : -∑ i ∈ S, 2 * inner ℝ u (D i) * hardyField S a ε i x ≤ 2 * ‖u‖ * Sm / q := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hardyField]
    have h1 := abs_real_inner_le_norm u (D i)
    have h2 : -(inner ℝ u (D i) * (x i - a i)) ≤ ‖u‖ * (|x i - a i| * ‖D i‖) := by
      calc -(inner ℝ u (D i) * (x i - a i)) ≤ |inner ℝ u (D i) * (x i - a i)| := neg_le_abs _
        _ = |inner ℝ u (D i)| * |x i - a i| := abs_mul _ _
        _ ≤ ‖u‖ * ‖D i‖ * |x i - a i| := by gcongr
        _ = _ := by ring
    have : -(2 * inner ℝ u (D i) * ((x i - a i) / q)) =
        2 * (-(inner ℝ u (D i) * (x i - a i))) / q := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hq.le
  have hS2 : Sm ^ 2 ≤ partialSq S a x * G := by
    have := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => |x i - a i|) (fun i => ‖D i‖)
    simpa [sq_abs, partialSq] using this
  have hxq : partialSq S a x ≤ q := by rw [hq_def]; nlinarith
  have hG : 0 ≤ G := Finset.sum_nonneg fun i _ => by positivity
  have key : 2 * ‖u‖ * Sm ≤ t * ‖u‖ ^ 2 + q * G / t := by
    have he : t * ‖u‖ ^ 2 + Sm ^ 2 / t - 2 * ‖u‖ * Sm = (t * ‖u‖ - Sm) ^ 2 / t := by
      field_simp; ring
    have h1 : 0 ≤ (t * ‖u‖ - Sm) ^ 2 / t := by positivity
    have h2 : Sm ^ 2 / t ≤ q * G / t := by
      gcongr; nlinarith
    linarith
  calc -∑ i ∈ S, 2 * inner ℝ u (D i) * hardyField S a ε i x ≤ 2 * ‖u‖ * Sm / q := hS
    _ ≤ (t * ‖u‖ ^ 2 + q * G / t) / q := by gcongr
    _ = t * (‖u‖ ^ 2 / q) + G / t := by field_simp

/-! ### Hardy's inequality in the coordinates `S` -/

variable (S a)

lemma integrable_norm_sq_div {ε : ℝ} (hε : 0 < ε) (f : 𝓢(E, F)) :
    Integrable (fun x => ‖f x‖ ^ 2 / (partialSq S a x + ε ^ 2)) := by
  have hc : Continuous fun x : E => 1 / (partialSq S a x + ε ^ 2) :=
    continuous_const.div ((continuous_partialSq S a).add continuous_const) fun x =>
      (by have := partialSq_nonneg S a x; positivity : (0 : ℝ) < partialSq S a x + ε ^ 2).ne'
  refine ((integrable_norm_sq f).bdd_mul (c := 1 / ε ^ 2) hc.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)).congr (ae_of_all _ fun x => by simp only; ring)
  have := partialSq_nonneg S a x
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

omit a in
lemma integrable_sum_norm_fderiv_sq (f : 𝓢(E, F)) :
    Integrable (fun x => ∑ i ∈ S, ‖fderiv ℝ f x (e i)‖ ^ 2) :=
  integrable_finsetSum _ fun _ _ => integrable_norm_fderiv_sq f _

/-- Hardy's inequality for the regularized weight `1 / (ρ + ε²)`. -/
theorem hardy_inequality_partial_regularized (hS : 3 ≤ S.card) (f : 𝓢(E, F)) {ε : ℝ}
    (hε : 0 < ε) :
    ∫ x, ‖f x‖ ^ 2 / (partialSq S a x + ε ^ 2) ≤
      (2 / ((S.card : ℝ) - 2)) ^ 2 * ∫ x, ∑ i ∈ S, ‖fderiv ℝ f x (e i)‖ ^ 2 := by
  set c : ℝ := (S.card : ℝ) - 2
  have hc : 0 < c := by
    have : (3 : ℝ) ≤ S.card := by exact_mod_cast hS
    simp only [c]; linarith
  set t := c / 2
  have ht : 0 < t := by positivity
  set I := ∫ x, ‖f x‖ ^ 2 / (partialSq S a x + ε ^ 2)
  set J := ∫ x, ∑ i ∈ S, ‖fderiv ℝ f x (e i)‖ ^ 2
  have hI := integrable_norm_sq_div S a hε f
  have hJ := integrable_sum_norm_fderiv_sq S f
  have hdiv : ∀ i ∈ S, Integrable (fun x => ‖f x‖ ^ 2 * hardyDiv S a ε i x) := fun i hi =>
    (integrable_norm_sq f).mul_bdd (continuous_hardyDiv hε i).aestronglyMeasurable
      (ae_of_all _ fun x => abs_hardyDiv_le hε hi x)
  have hfld : ∀ i ∈ S, Integrable
      (fun x => 2 * inner ℝ (f x) (fderiv ℝ f x (e i)) * hardyField S a ε i x) := fun i hi =>
    (integrable_inner_fderiv f _).mul_bdd (continuous_hardyField hε i).aestronglyMeasurable
      (ae_of_all _ fun x => abs_hardyField_le hε hi x)
  have step1 : c * I ≤ ∑ i ∈ S, ∫ x, ‖f x‖ ^ 2 * hardyDiv S a ε i x := by
    rw [← integral_finsetSum _ hdiv, ← integral_const_mul]
    refine integral_mono (hI.const_mul c) (integrable_finsetSum _ hdiv) fun x => ?_
    simp only
    rw [← Finset.mul_sum, mul_div_assoc', mul_comm c, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (sum_hardyDiv_ge hε x) (by positivity)
  have step2 : ∑ i ∈ S, ∫ x, ‖f x‖ ^ 2 * hardyDiv S a ε i x =
      ∫ x, -∑ i ∈ S, 2 * inner ℝ (f x) (fderiv ℝ f x (e i)) * hardyField S a ε i x := by
    rw [Finset.sum_congr rfl fun i hi => integral_norm_sq_mul_hardyDiv f hε hi, integral_neg,
      integral_finsetSum _ hfld, Finset.sum_neg_distrib]
  have step3 : ∫ x, -∑ i ∈ S, 2 * inner ℝ (f x) (fderiv ℝ f x (e i)) * hardyField S a ε i x ≤
      t * I + J / t := by
    rw [← integral_const_mul, ← integral_div, ← integral_add (hI.const_mul t) (hJ.div_const t)]
    exact integral_mono (integrable_finsetSum _ hfld).neg
      ((hI.const_mul t).add (hJ.div_const t)) fun x =>
        neg_sum_le hε ht (f x) (fun i => fderiv ℝ f x (e i)) x
  have h : c * I ≤ t * I + J / t := by linarith
  have h' : c / 2 * I ≤ 2 * J / c := by
    have : J / (c / 2) = 2 * J / c := by field_simp
    simp only [t] at h; rw [this] at h; linarith
  calc I = (c / 2 * I) / (c / 2) := by field_simp
    _ ≤ (2 * J / c) / (c / 2) := div_le_div_of_nonneg_right h' (by positivity)
    _ = (2 / c) ^ 2 * J := by field_simp

/-- The `L¹` bound behind Hardy's inequality, as a lower Lebesgue integral. -/
lemma lintegral_norm_sq_div_partialSq_le (hS : 3 ≤ S.card) (f : 𝓢(E, F)) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / partialSq S a x) ≤
      ENNReal.ofReal ((2 / ((S.card : ℝ) - 2)) ^ 2 * ∫ x, ∑ i ∈ S, ‖fderiv ℝ f x (e i)‖ ^ 2) := by
  set C := (2 / ((S.card : ℝ) - 2)) ^ 2 * ∫ x, ∑ i ∈ S, ‖fderiv ℝ f x (e i)‖ ^ 2
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  let Fn : ℕ → E → ENNReal := fun n x => ENNReal.ofReal (‖f x‖ ^ 2 / (partialSq S a x + ε n ^ 2))
  have hmeas : ∀ n, Measurable (Fn n) := fun n =>
    ENNReal.measurable_ofReal.comp
      ((f.continuous.norm.pow 2).div ((continuous_partialSq S a).add continuous_const) fun x =>
        (by have := hε n; have := partialSq_nonneg S a x; positivity :
          (0 : ℝ) < partialSq S a x + ε n ^ 2).ne').measurable
  have hbound : ∀ n, ∫⁻ x, Fn n x ≤ ENNReal.ofReal C := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_div S a (hε n) f)
      (ae_of_all _ fun x => by have := hε n; have := partialSq_nonneg S a x; positivity)]
    exact ENNReal.ofReal_le_ofReal (hardy_inequality_partial_regularized S a hS f (hε n))
  have hpt : ∀ x, ENNReal.ofReal (‖f x‖ ^ 2 / partialSq S a x) ≤
      liminf (fun n => Fn n x) atTop := by
    intro x
    by_cases hx : partialSq S a x = 0
    · simp [hx]
    have ht : Tendsto (fun n => Fn n x) atTop
        (𝓝 (ENNReal.ofReal (‖f x‖ ^ 2 / partialSq S a x))) := by
      refine ENNReal.tendsto_ofReal (tendsto_const_nhds.div ?_ hx)
      have h0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n => partialSq S a x + ε n ^ 2) atTop
          (𝓝 (partialSq S a x + 0 ^ 2)) := (h0.pow 2).const_add _
      rwa [zero_pow two_ne_zero, add_zero] at h1
    exact ht.liminf_eq.ge
  calc ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / partialSq S a x)
      ≤ ∫⁻ x, liminf (fun n => Fn n x) atTop := lintegral_mono hpt
    _ ≤ liminf (fun n => ∫⁻ x, Fn n x) atTop := lintegral_liminf_le hmeas
    _ ≤ ENNReal.ofReal C :=
        liminf_le_of_frequently_le (Frequently.of_forall hbound)

lemma aestronglyMeasurable_norm_sq_div_partialSq (f : 𝓢(E, F)) :
    AEStronglyMeasurable (fun x : E => ‖f x‖ ^ 2 / partialSq S a x) :=
  ((f.continuous.norm.pow 2).measurable.div
    (continuous_partialSq S a).measurable).aestronglyMeasurable

/-- `‖f x‖² / ρ(x)` is integrable when `|S| ≥ 3`. -/
theorem integrable_norm_sq_div_partialSq (hS : 3 ≤ S.card) (f : 𝓢(E, F)) :
    Integrable (fun x : E => ‖f x‖ ^ 2 / partialSq S a x) := by
  refine ⟨aestronglyMeasurable_norm_sq_div_partialSq S a f, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ x, ‖‖f x‖ ^ 2 / partialSq S a x‖ₑ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / partialSq S a x) :=
        lintegral_congr fun x => Real.eNorm_eq_ofReal
          (div_nonneg (sq_nonneg _) (partialSq_nonneg S a x))
    _ ≤ _ := lintegral_norm_sq_div_partialSq_le S a hS f
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Hardy's inequality in the coordinates `S`**, centred at `a`: for `|S| ≥ 3`,
`∫ ‖f x‖² / Σ_{i ∈ S} (x_i - a_i)² ≤ (2 / (|S| - 2))² ∫ Σ_{i ∈ S} ‖∂_i f x‖²`. -/
theorem hardy_inequality_partial (hS : 3 ≤ S.card) (f : 𝓢(E, F)) :
    ∫ x, ‖f x‖ ^ 2 / partialSq S a x ≤
      (2 / ((S.card : ℝ) - 2)) ^ 2 * ∫ x, ∑ i ∈ S, ‖fderiv ℝ f x (e i)‖ ^ 2 := by
  have hC : 0 ≤ (2 / ((S.card : ℝ) - 2)) ^ 2 * ∫ x, ∑ i ∈ S, ‖fderiv ℝ f x (e i)‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => div_nonneg (sq_nonneg _) (partialSq_nonneg S a x))
    (aestronglyMeasurable_norm_sq_div_partialSq S a f)]
  exact ENNReal.toReal_le_of_le_ofReal hC (lintegral_norm_sq_div_partialSq_le S a hS f)

end Partial

/-! ### Hardy's inequality in all coordinates -/

/-- `‖f x‖² / ‖x‖²` is integrable for a Schwartz function `f` on `ℝ^d`, `d ≥ 3`. -/
theorem integrable_norm_sq_div_norm_sq (hd : 3 ≤ d) (f : 𝓢(E, F)) :
    Integrable (fun x : E => ‖f x‖ ^ 2 / ‖x‖ ^ 2) := by
  have h := integrable_norm_sq_div_partialSq Finset.univ 0 (by simpa using hd) f
  simpa only [partialSq_univ_zero] using h

/-- **Hardy's inequality**: for `d ≥ 3` and a Schwartz function `f : ℝ^d → F`,
`∫ ‖f x‖² / ‖x‖² ≤ (2 / (d - 2))² ∫ Σ_i ‖∂_i f x‖²`. -/
theorem hardy_inequality (hd : 3 ≤ d) (f : 𝓢(E, F)) :
    ∫ x, ‖f x‖ ^ 2 / ‖x‖ ^ 2 ≤
      (2 / ((d : ℝ) - 2)) ^ 2 * ∫ x, ∑ i, ‖fderiv ℝ f x (e i)‖ ^ 2 := by
  have h := hardy_inequality_partial Finset.univ 0 (by simpa using hd) f
  simpa only [partialSq_univ_zero, Finset.card_univ, Fintype.card_fin] using h

/-! ### Any finite-dimensional inner product space -/

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (b : OrthonormalBasis (Fin d) ℝ V)

/-- `f ∘ b.repr.symm`, a Schwartz function on `ℝ^d`. -/
noncomputable def toEuclidean (f : 𝓢(V, F)) : 𝓢(E, F) :=
  compCLMOfContinuousLinearEquiv ℝ b.repr.symm.toContinuousLinearEquiv f

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma toEuclidean_apply (f : 𝓢(V, F)) (y : E) : toEuclidean b f y = f (b.repr.symm y) := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma fderiv_toEuclidean_apply (f : 𝓢(V, F)) (y : E) (i : Fin d) :
    fderiv ℝ (toEuclidean b f) y (e i) = fderiv ℝ f (b.repr.symm y) (b i) := by
  have h : (toEuclidean b f : E → F) = f ∘ b.repr.symm.toContinuousLinearEquiv := rfl
  rw [h, b.repr.symm.toContinuousLinearEquiv.comp_right_fderiv]
  simp [b.repr_symm_single]

/-- The partial squared distance `Σ_{i ∈ S} ⟪b i, x - a⟫²` on `V`. -/
noncomputable def partialSqOf (S : Finset (Fin d)) (a x : V) : ℝ :=
  ∑ i ∈ S, inner ℝ (b i) (x - a) ^ 2

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma partialSq_repr (S : Finset (Fin d)) (a x : V) :
    partialSq S (b.repr a) (b.repr x) = partialSqOf b S a x := by
  simp only [partialSq, partialSqOf, OrthonormalBasis.repr_apply_apply, inner_sub_right]

/-- **Hardy's inequality in the coordinates `S`** of an orthonormal basis, centred at `a`:
`‖f x‖² / Σ_{i ∈ S} ⟪b i, x - a⟫²` is integrable when `|S| ≥ 3`. -/
theorem integrable_norm_sq_div_partialSqOf (S : Finset (Fin d)) (a : V) (hS : 3 ≤ S.card)
    (f : 𝓢(V, F)) : Integrable (fun x : V => ‖f x‖ ^ 2 / partialSqOf b S a x) := by
  have h := integrable_norm_sq_div_partialSq S (b.repr a) hS (toEuclidean b f)
  have hmp := b.measurePreserving_repr
  rw [← hmp.integrable_comp_emb b.repr.toHomeomorph.measurableEmbedding] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [toEuclidean_apply, partialSq_repr]

/-- **Hardy's inequality in the coordinates `S`** of an orthonormal basis, centred at `a`:
`∫ ‖f x‖² / Σ_{i ∈ S} ⟪b i, x - a⟫² ≤ (2 / (|S| - 2))² ∫ Σ_{i ∈ S} ‖∂_{b i} f x‖²`. -/
theorem hardy_inequality_partialSqOf (S : Finset (Fin d)) (a : V) (hS : 3 ≤ S.card)
    (f : 𝓢(V, F)) :
    ∫ x, ‖f x‖ ^ 2 / partialSqOf b S a x ≤
      (2 / ((S.card : ℝ) - 2)) ^ 2 * ∫ x, ∑ i ∈ S, ‖fderiv ℝ f x (b i)‖ ^ 2 := by
  have h := hardy_inequality_partial S (b.repr a) hS (toEuclidean b f)
  have hmp := b.measurePreserving_repr_symm
  have hemb := b.repr.symm.toHomeomorph.measurableEmbedding
  have e1 : ∫ y : E, ‖toEuclidean b f y‖ ^ 2 / partialSq S (b.repr a) y =
      ∫ x : V, ‖f x‖ ^ 2 / partialSqOf b S a x := by
    rw [← hmp.integral_comp hemb]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [toEuclidean_apply]
    rw [← partialSq_repr, LinearIsometryEquiv.apply_symm_apply]
  have e2 : ∫ y : E, ∑ i ∈ S, ‖fderiv ℝ (toEuclidean b f) y (e i)‖ ^ 2 =
      ∫ x : V, ∑ i ∈ S, ‖fderiv ℝ f x (b i)‖ ^ 2 := by
    simp_rw [fderiv_toEuclidean_apply]
    exact hmp.integral_comp hemb (fun x => ∑ i ∈ S, ‖fderiv ℝ f x (b i)‖ ^ 2)
  rwa [e1, e2] at h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma partialSqOf_univ_zero (x : V) : partialSqOf b Finset.univ 0 x = ‖x‖ ^ 2 := by
  rw [← partialSq_repr, map_zero, partialSq_univ_zero, LinearIsometryEquiv.norm_map]

include b in
/-- **Hardy's inequality** on a finite-dimensional real inner product space, with the derivatives
taken along an orthonormal basis: `‖f x‖² / ‖x‖²` is integrable. -/
theorem integrable_norm_sq_div_norm_sq_of_orthonormalBasis (hd : 3 ≤ d) (f : 𝓢(V, F)) :
    Integrable (fun x : V => ‖f x‖ ^ 2 / ‖x‖ ^ 2) := by
  have h := integrable_norm_sq_div_partialSqOf b Finset.univ 0 (by simpa using hd) f
  simpa only [partialSqOf_univ_zero] using h

/-- **Hardy's inequality** on a finite-dimensional real inner product space:
`∫ ‖f x‖² / ‖x‖² ≤ (2 / (d - 2))² ∫ Σ_i ‖∂_{b i} f x‖²`. -/
theorem hardy_inequality_of_orthonormalBasis (hd : 3 ≤ d) (f : 𝓢(V, F)) :
    ∫ x, ‖f x‖ ^ 2 / ‖x‖ ^ 2 ≤
      (2 / ((d : ℝ) - 2)) ^ 2 * ∫ x, ∑ i, ‖fderiv ℝ f x (b i)‖ ^ 2 := by
  have h := hardy_inequality_partialSqOf b Finset.univ 0 (by simpa using hd) f
  simpa only [partialSqOf_univ_zero, Finset.card_univ, Fintype.card_fin] using h

end General

end SchwartzMap
