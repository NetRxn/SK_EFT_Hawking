/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under the Apache License, Version 2.0. See
../../../docs/references/mertens-cancellation/LICENSE.Apache-2.0 for the license text.
Authors: The PaperLib contributors

Real coordinate integral proof adapted from
PaperLib/Analysis/Matrix/GreenInvariantHomotopy.lean at
e40841e338ca701766205118b02a9f4339ceef94, lines 273–698.
The port isolates the real integral from the matrix Green-function development
and adapts the continuity and integration proofs to the local Mathlib pin.
-/
import SKEFTHawking.TopologicalBand.WilsonDiracTrivial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Positive Wilson–Dirac occupied-band control

The exact scalar integral is evaluated using quarter-chart symmetry and the
boundary circulation of the Wilson–Dirac density. The Pauli density identity
then fixes the occupied Chern sign on the same chart as the trivial control.
-/

open Filter Matrix MeasureTheory Set Topology SKEFTHawking.Topological
open scoped Interval Real

noncomputable section
namespace SKEFTHawking.TopologicalBand

private def wilsonR (x y : ℝ) : ℝ := Real.sqrt (1 + 2 * (1 + Real.cos x) * (1 + Real.cos y))

private def wilsonIntegrand (x y : ℝ) : ℝ :=
  (Real.cos x + Real.cos y + Real.cos x * Real.cos y) / wilsonR x y ^ 3

private def wilsonP (x y : ℝ) : ℝ :=
  ((1 + Real.cos x + Real.cos y) / wilsonR x y - 1) *
    (Real.cos x * Real.sin y / (Real.sin x ^ 2 + Real.sin y ^ 2))

private def wilsonQ (x y : ℝ) : ℝ :=
  (1 - (1 + Real.cos x + Real.cos y) / wilsonR x y) *
    (Real.sin x * Real.cos y / (Real.sin x ^ 2 + Real.sin y ^ 2))

private def wilsonQDerivFst (x y : ℝ) : ℝ :=
  (-((-Real.sin x) * wilsonR x y - (1 + Real.cos x + Real.cos y) *
      (-(Real.sin x * (1 + Real.cos y)) / wilsonR x y)) / wilsonR x y ^ 2) *
    (Real.sin x * Real.cos y / (Real.sin x ^ 2 + Real.sin y ^ 2)) +
  (1 - (1 + Real.cos x + Real.cos y) / wilsonR x y) *
    ((Real.cos x * Real.cos y * (Real.sin x ^ 2 + Real.sin y ^ 2) -
      Real.sin x * Real.cos y * (2 * Real.sin x * Real.cos x)) /
      (Real.sin x ^ 2 + Real.sin y ^ 2) ^ 2)

private def wilsonPDerivSnd (x y : ℝ) : ℝ := -wilsonQDerivFst y x

private lemma wilsonDirac_normSq_eq (x y : ℝ) :
    Real.sin x ^ 2 + Real.sin y ^ 2 + (1 + Real.cos x + Real.cos y) ^ 2 =
      1 + 2 * (1 + Real.cos x) * (1 + Real.cos y) := by
  linear_combination Real.sin_sq_add_cos_sq x + Real.sin_sq_add_cos_sq y

private lemma one_le_wilsonR_sq (x y : ℝ) : 1 ≤ 1 + 2 * (1 + Real.cos x) * (1 + Real.cos y) := by
  nlinarith [Real.neg_one_le_cos x, Real.neg_one_le_cos y]

private lemma one_le_wilsonR (x y : ℝ) : 1 ≤ wilsonR x y :=
  Real.one_le_sqrt.mpr (one_le_wilsonR_sq x y)

private lemma wilsonR_sq (x y : ℝ) :
    wilsonR x y ^ 2 = 1 + 2 * (1 + Real.cos x) * (1 + Real.cos y) :=
  Real.sq_sqrt (by linarith [one_le_wilsonR_sq x y])

private lemma continuous_wilsonR : Continuous fun p : ℝ × ℝ ↦ wilsonR p.1 p.2 := by
  unfold wilsonR; fun_prop

private lemma continuous_wilsonIntegrand : Continuous fun p : ℝ × ℝ ↦ wilsonIntegrand p.1 p.2 :=
  Continuous.div₀ (by fun_prop) (continuous_wilsonR.pow 3)
    fun p ↦ pow_ne_zero 3 (by linarith [one_le_wilsonR p.1 p.2])

private lemma intervalIntegral_two_pi_of_symm {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_symm : ∀ t, g (2 * Real.pi - t) = g t) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), g t = 2 * ∫ t in (0 : ℝ)..Real.pi, g t := by
  have hc := (intervalIntegral.integral_comp_sub_left g (2 * Real.pi)
    (a := (0 : ℝ)) (b := Real.pi)).symm
  simp only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring, hg_symm] at hc
  linarith [intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable
    (μ := volume) 0 Real.pi) (hg_cont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))]

private lemma setIntegral_wilson_y (x : ℝ) :
    (∫ y in Ioc (0 : ℝ) (2 * Real.pi), wilsonIntegrand x y) =
      2 * ∫ y in (0 : ℝ)..Real.pi, wilsonIntegrand x y := by
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hNum : Continuous (fun y : ℝ => Real.cos x + Real.cos y + Real.cos x * Real.cos y) := by
    fun_prop
  have hDen : Continuous (wilsonR x) := by
    unfold wilsonR
    fun_prop
  have hContinuous : Continuous (wilsonIntegrand x) :=
    hNum.div (hDen.pow 3) (fun y => pow_ne_zero 3 (by linarith [one_le_wilsonR x y]))
  exact intervalIntegral_two_pi_of_symm (g := wilsonIntegrand x) hContinuous
    (fun y ↦ by simp [wilsonIntegrand, wilsonR, Real.cos_two_pi_sub])

private lemma setIntegral_torus_wilsonIntegrand :
    ∫ p in Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi),
      wilsonIntegrand p.1 p.2 =
    4 * ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, wilsonIntegrand x y := by
  rw [Measure.volume_eq_prod ℝ ℝ, MeasureTheory.setIntegral_prod _ ((Measure.volume_eq_prod ℝ ℝ) ▸
    ((continuous_wilsonIntegrand.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)))]
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp_rw [setIntegral_wilson_y, intervalIntegral.integral_const_mul]
  rw [intervalIntegral_two_pi_of_symm
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) continuous_wilsonIntegrand 0 Real.pi)
    (fun x ↦ by simp [wilsonIntegrand, wilsonR, Real.cos_two_pi_sub])]
  ring

private lemma hasDerivAt_wilsonR_fst (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ wilsonR t y) (-(Real.sin x * (1 + Real.cos y)) / wilsonR x y) x := by
  have hpos : 0 < 1 + 2 * (1 + Real.cos x) * (1 + Real.cos y) := by linarith [one_le_wilsonR_sq x y]
  have h := ((((Real.hasDerivAt_cos x).const_add 1).const_mul 2).mul_const
    (1 + Real.cos y)).const_add 1
  apply (h.sqrt hpos.ne').congr_deriv
  unfold wilsonR
  ring

private lemma sin_sq_add_sin_sq_pos {x y : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi)
    (hy : y ∈ Set.Ioo 0 Real.pi) : 0 < Real.sin x ^ 2 + Real.sin y ^ 2 :=
  add_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2))
    (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2))

private lemma hasDerivAt_wilsonQ_fst {x y : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi)
    (hy : y ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (fun t : ℝ ↦ wilsonQ t y) (wilsonQDerivFst x y) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 + Real.cos t + Real.cos y) (-Real.sin x) x := by
    simpa using ((hasDerivAt_const x 1).add (Real.hasDerivAt_cos x)).add_const (Real.cos y)
  have hQ1 := (hasDerivAt_const x (1 : ℝ)).sub
    (hnum.div (hasDerivAt_wilsonR_fst x y) (by linarith [one_le_wilsonR x y]))
  have hQ2 := ((Real.hasDerivAt_sin x).mul_const (Real.cos y)).div
    (((Real.hasDerivAt_sin x).pow 2).add_const (Real.sin y ^ 2)) (sin_sq_add_sin_sq_pos hx hy).ne'
  exact (hQ1.mul hQ2).congr_deriv (by unfold wilsonQDerivFst; simp; ring)

private lemma wilsonP_swap (x y : ℝ) : wilsonP y x = -wilsonQ x y := by
  dsimp only [wilsonP, wilsonQ, wilsonR]; rw [show 1 + Real.cos y + Real.cos x =
    1 + Real.cos x + Real.cos y by ring, mul_assoc 2 _ _, mul_comm (1 + Real.cos y) _,
    ← mul_assoc 2 _ _, add_comm (Real.sin y ^ 2) _]; ring

private lemma hasDerivAt_wilsonP_snd {x y : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi)
    (hy : y ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (fun t : ℝ ↦ wilsonP x t) (wilsonPDerivSnd x y) y := by
  rw [show (fun t : ℝ ↦ wilsonP x t) = fun t ↦ -wilsonQ t x from funext fun t ↦ wilsonP_swap t x]
  exact (hasDerivAt_wilsonQ_fst hy hx).neg

private lemma wilsonQDerivFst_sub_wilsonPDerivSnd {x y : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi)
    (hy : y ∈ Set.Ioo 0 Real.pi) :
    wilsonQDerivFst x y - wilsonPDerivSnd x y = wilsonIntegrand x y := by
  dsimp only [wilsonPDerivSnd, wilsonQDerivFst, wilsonIntegrand]
  rw [show wilsonR y x = wilsonR x y by simp only [wilsonR]; ring_nf, add_comm (Real.sin y ^ 2)]
  field_simp [show wilsonR x y ≠ 0 by linarith [one_le_wilsonR x y],
    (sin_sq_add_sin_sq_pos hx hy).ne']
  rw [wilsonR_sq, Real.sin_sq x, Real.sin_sq y]; ring

private lemma continuousOn_wilsonQ_prod {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) :
    ContinuousOn (fun p : ℝ × ℝ ↦ wilsonQ p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b) :=
  (continuousOn_const.sub (ContinuousOn.div₀ (by fun_prop) continuous_wilsonR.continuousOn
    fun p _ ↦ by linarith [one_le_wilsonR p.1 p.2])).mul
    (ContinuousOn.div₀ (by fun_prop) (by apply Continuous.continuousOn; fun_prop) fun p hp ↦
      (sin_sq_add_sin_sq_pos ⟨ha.trans_le hp.1.1, hp.1.2.trans_lt hb⟩
        ⟨ha.trans_le hp.2.1, hp.2.2.trans_lt hb⟩).ne')

private lemma continuousOn_wilsonQDerivFst_prod {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) :
    ContinuousOn (fun p : ℝ × ℝ ↦ wilsonQDerivFst p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b) := by
  let rect := Set.Icc a b ×ˢ Set.Icc a b
  let r (p : ℝ × ℝ) := wilsonR p.1 p.2
  let sn (p : ℝ × ℝ) := Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2
  have hr : ContinuousOn r rect := continuous_wilsonR.continuousOn
  have hs : ContinuousOn sn rect := by
    apply Continuous.continuousOn
    unfold sn
    fun_prop
  have hr_ne (p : ℝ × ℝ) (_ : p ∈ rect) : r p ≠ 0 := by
    dsimp [r]
    linarith [one_le_wilsonR p.1 p.2]
  have hs_ne (p : ℝ × ℝ) (hp : p ∈ rect) : sn p ≠ 0 :=
    (sin_sq_add_sin_sq_pos ⟨ha.trans_le hp.1.1, hp.1.2.trans_lt hb⟩
      ⟨ha.trans_le hp.2.1, hp.2.2.trans_lt hb⟩).ne'
  change ContinuousOn (fun p : ℝ × ℝ ↦
    (-((-Real.sin p.1) * r p - (1 + Real.cos p.1 + Real.cos p.2) *
      (-(Real.sin p.1 * (1 + Real.cos p.2)) / r p)) / r p ^ 2) *
    (Real.sin p.1 * Real.cos p.2 / sn p) +
    (1 - (1 + Real.cos p.1 + Real.cos p.2) / r p) *
    ((Real.cos p.1 * Real.cos p.2 * sn p -
      Real.sin p.1 * Real.cos p.2 * (2 * Real.sin p.1 * Real.cos p.1)) / (sn p) ^ 2)) rect
  have hsin : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sin p.1) rect := by fun_prop
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ 1 + Real.cos p.1 + Real.cos p.2) rect := by fun_prop
  have hnum₁ : ContinuousOn (fun p : ℝ × ℝ ↦ -(Real.sin p.1 * (1 + Real.cos p.2))) rect := by fun_prop
  have hf₁ := hnum₁.div hr hr_ne
  have hf₂ := ((hsin.neg.mul hr).sub (hc.mul hf₁)).neg.div (hr.pow 2)
    (fun p hp ↦ pow_ne_zero 2 (hr_ne p hp))
  have hnum₂ : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sin p.1 * Real.cos p.2) rect := by fun_prop
  have hnum₃ : ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos p.1 * Real.cos p.2) rect := by fun_prop
  have hnum₄ : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * Real.sin p.1 * Real.cos p.1) rect := by fun_prop
  have hf₃ := ((hnum₃.mul hs).sub (hnum₂.mul hnum₄)).div (hs.pow 2)
    (fun p hp ↦ pow_ne_zero 2 (hs_ne p hp))
  exact (hf₂.mul (hnum₂.div hs hs_ne)).add ((continuousOn_const.sub (hc.div hr hr_ne)).mul hf₃)

private lemma continuousOn_wilsonPDerivSnd_prod {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) :
    ContinuousOn (fun p : ℝ × ℝ ↦ wilsonPDerivSnd p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b) :=
  ((continuousOn_wilsonQDerivFst_prod ha hb).comp continuous_swap.continuousOn
    fun _ (hp : _ ∈ Set.Icc a b ×ˢ Set.Icc a b) ↦ ⟨hp.2, hp.1⟩).neg

private lemma wilsonQ_eq_of_sin_pos {x y : ℝ} (hS : Real.sin x ^ 2 + Real.sin y ^ 2 ≠ 0) :
    wilsonQ x y = Real.sin x * Real.cos y /
      (wilsonR x y * (wilsonR x y + (1 + Real.cos x + Real.cos y))) := by
  have hsum : wilsonR x y + (1 + Real.cos x + Real.cos y) ≠ 0 := fun h0 ↦ by
    have : wilsonR x y ^ 2 = (1 + Real.cos x + Real.cos y) ^ 2 := by
      linear_combination (wilsonR x y - (1 + Real.cos x + Real.cos y)) * h0
    linarith [wilsonR_sq x y, wilsonDirac_normSq_eq x y,
      lt_of_le_of_ne (by positivity : 0 ≤ Real.sin x ^ 2 + Real.sin y ^ 2) hS.symm]
  dsimp only [wilsonQ]; field_simp [show wilsonR x y ≠ 0 by linarith [one_le_wilsonR x y], hS, hsum]
  linear_combination Real.sin x * Real.cos y * (wilsonR_sq x y - wilsonDirac_normSq_eq x y)

private lemma abs_wilsonQ_le_of_sin_eq {u y ε : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.pi / 4))
    (hsin_eq : Real.sin u = Real.sin ε) (hd3 : 0 ≤ 1 + Real.cos u + Real.cos y) :
    |wilsonQ u y| ≤ ε := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos])
  have hden1 : 1 ≤ |wilsonR u y * (wilsonR u y + (1 + Real.cos u + Real.cos y))| :=
    (one_le_mul_of_one_le_of_one_le (one_le_wilsonR u y)
      (by linarith [one_le_wilsonR u y])).trans (le_abs_self _)
  rw [wilsonQ_eq_of_sin_pos (by rw [hsin_eq]; positivity), abs_div, abs_mul, hsin_eq]
  exact ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y)
    (abs_nonneg _)) one_pos hden1).trans_eq (by simp [abs_of_pos hsin])).trans (Real.sin_le hε.1.le)

private lemma one_sub_cos_le_half_sq (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have hc := Real.cos_two_mul' (u / 2); rw [two_mul, add_halves] at hc
  linarith [Real.sin_sq_add_cos_sq (u / 2),
    show Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 from sq_le_sq.mpr Real.abs_sin_le_abs]

private lemma half_mul_le_sin {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) : u / 2 ≤ Real.sin u :=
  ((mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    [Real.pi_le_four] : (1 / 2 : ℝ) ≤ 2 / Real.pi) hu0).trans' (by linarith)).trans
    (Real.mul_le_sin hu0 hu1)

private lemma abs_wilsonQ_pi_sub_eps_right_add_le {ε t : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.pi / 4))
    (ht : t ∈ Set.Icc ε (Real.pi / 2)) :
    |wilsonQ (Real.pi - ε) (Real.pi - t) + 2 * ε / (ε ^ 2 + t ^ 2)| ≤ 24 * ε := by
  have hε0 := hε.1; have ht0 := hε0.trans_le ht.1
  have hε_le : ε ≤ Real.pi / 2 := by linarith [hε.2, Real.pi_pos]
  have hsε0 := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [hε.2, Real.pi_pos])
  set D : ℝ := ε ^ 2 + t ^ 2; set S : ℝ := Real.sin ε ^ 2 + Real.sin t ^ 2
  obtain ⟨hS_pos, hD_pos⟩ : 0 < S ∧ 0 < D := ⟨by positivity, by positivity⟩
  have hS_lb : D / 4 ≤ S := by
    linarith [pow_le_pow_left₀ (by positivity) (half_mul_le_sin hε0.le hε_le) 2,
      pow_le_pow_left₀ (by positivity) (half_mul_le_sin ht0.le ht.2) 2]
  let R := wilsonR (Real.pi - ε) (Real.pi - t)
  have hR1 := one_le_wilsonR (Real.pi - ε) (Real.pi - t)
  have h1ct : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
  have hR_sub_one : R - 1 ≤ D := by
    have hR_sq : R ^ 2 = 1 + 2 * (1 - Real.cos ε) * (1 - Real.cos t) := by
      dsimp only [R]; rw [wilsonR_sq, Real.cos_pi_sub, Real.cos_pi_sub]; ring
    nlinarith [mul_le_mul (by linarith [one_sub_cos_le_half_sq ε] : 2 * (1 - Real.cos ε) ≤ ε ^ 2)
      (one_sub_cos_le_half_sq t) h1ct (sq_nonneg ε), sq_nonneg t, sq_nonneg ε,
      (show t ^ 2 ≤ 4 by nlinarith [ht.2, Real.pi_le_four])]
  let α : ℝ := ((1 - Real.cos ε) + (1 - Real.cos t) + (R - 1)) / R
  obtain ⟨hα0, hα_le⟩ : 0 ≤ α ∧ α ≤ 2 * D :=
    ⟨div_nonneg (by linarith [sub_nonneg.mpr (Real.cos_le_one ε)]) (by linarith),
      (div_le_self (by linarith [sub_nonneg.mpr (Real.cos_le_one ε)]) hR1).trans
        (by linarith [one_sub_cos_le_half_sq ε, one_sub_cos_le_half_sq t])⟩
  rw [show wilsonQ (Real.pi - ε) (Real.pi - t) + 2 * ε / D = α * (Real.sin ε * Real.cos t / S) +
      2 * (ε / D - Real.sin ε * Real.cos t / S) by
    dsimp only [α, wilsonQ, R, D, S]
    rw [Real.sin_pi_sub, Real.sin_pi_sub, Real.cos_pi_sub, Real.cos_pi_sub]
    field_simp [show wilsonR (Real.pi - ε) (Real.pi - t) ≠ 0 by linarith, hS_pos.ne']; ring]
  have hterm1 : |α * (Real.sin ε * Real.cos t / S)| ≤ 8 * ε := by
    rw [abs_mul, abs_of_nonneg hα0, abs_div, abs_mul, abs_of_pos hsε0, abs_of_pos hS_pos,
      ← mul_div_assoc]
    exact (div_le_div₀ (by positivity) (mul_le_mul hα_le (mul_le_mul (Real.sin_le hε0.le)
      (Real.abs_cos_le_one t) (abs_nonneg _) hε0.le) (by positivity) (by positivity))
      (div_pos hD_pos (by norm_num)) hS_lb).trans_eq (by field_simp [hD_pos.ne']; ring)
  have hsin_cube (u : ℝ) (hu0 : 0 ≤ u) : u - Real.sin u ≤ u ^ 3 / 4 := (eq_or_lt_of_le hu0).elim
    (by rintro rfl; simp) fun hu ↦ by linarith [Real.sin_gt_sub_cube hu, pow_nonneg hu.le 3]
  have hterm2 : |2 * (ε / D - Real.sin ε * Real.cos t / S)| ≤ 16 * ε := by
    have hsq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) :
        0 ≤ u ^ 2 - Real.sin u ^ 2 ∧ u ^ 2 - Real.sin u ^ 2 ≤ u ^ 4 / 2 :=
      have hsu := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
      ⟨sub_nonneg.mpr (pow_le_pow_left₀ hsu (Real.sin_le hu0) 2), by
        nlinarith [mul_le_mul (hsin_cube u hu0) (add_le_add_left (Real.sin_le hu0) u)
          (add_nonneg hsu hu0) (by positivity)]⟩
    obtain ⟨hDS0, hDS1⟩ : 0 ≤ D - S ∧ D - S ≤ D ^ 2 / 2 :=
      ⟨by linarith [(hsq hε0.le hε_le).1, (hsq ht0.le ht.2).1],
       by nlinarith [(hsq hε0.le hε_le).2, (hsq ht0.le ht.2).2, sq_nonneg ε, sq_nonneg t]⟩
    obtain ⟨hA0, hA1⟩ : 0 ≤ ε - Real.sin ε * Real.cos t ∧ ε - Real.sin ε * Real.cos t ≤ ε * D :=
      ⟨by nlinarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hε0, ht.1, Real.pi_pos], ht.2⟩,
         Real.cos_le_one t, Real.sin_le hε0.le, hsε0.le],
       by nlinarith [mul_le_mul (Real.sin_le hε0.le) (one_sub_cos_le_half_sq t) h1ct hε0.le,
         hsin_cube ε hε0.le, sq_nonneg ε, sq_nonneg t]⟩
    rw [show ε / D - Real.sin ε * Real.cos t / S = (D * (ε - Real.sin ε * Real.cos t) -
        ε * (D - S)) / (D * S) by field_simp [hD_pos.ne', hS_pos.ne']; ring, abs_mul, abs_div,
      abs_of_pos two_pos, abs_of_pos (mul_pos hD_pos hS_pos)]
    exact (mul_le_mul_of_nonneg_left ((div_le_div₀ (by positivity) ((abs_sub _ _).trans (by
      rw [abs_of_nonneg (mul_nonneg hD_pos.le hA0), abs_of_nonneg (mul_nonneg hε0.le hDS0)]
      nlinarith [mul_le_mul_of_nonneg_left hA1 hD_pos.le, mul_le_mul_of_nonneg_left hDS1 hε0.le]))
      (by positivity) (by nlinarith : D ^ 2 / 4 ≤ D * S)).trans_eq
      (show (3 / 2 * ε * D ^ 2) / (D ^ 2 / 4) = 6 * ε by field_simp [hD_pos.ne']; ring))
      two_pos.le).trans (by linarith)
  exact (abs_add_le _ _).trans (by linarith)

private lemma tendsto_integral_atan_eps :
    Tendsto (fun ε : ℝ ↦ ∫ t in ε..(Real.pi / 2), 2 * ε / (ε ^ 2 + t ^ 2))
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ t in ε..(Real.pi / 2), 2 * ε / (ε ^ 2 + t ^ 2)) =
      2 * (Real.arctan ((Real.pi / 2) / ε) - Real.arctan 1) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hderiv t (_ : t ∈ Set.uIcc ε (Real.pi / 2)) :
        HasDerivAt (fun s : ℝ ↦ 2 * Real.arctan (s / ε)) (2 * ε / (ε ^ 2 + t ^ 2)) t := by
      have h0 := ((Real.hasDerivAt_arctan' (t / ε)).comp t
        ((hasDerivAt_id' t).div_const ε)).const_mul 2
      exact h0.congr_deriv (by field_simp [hε.ne', (by positivity : 0 < ε ^ 2 + t ^ 2).ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ 2 * Real.arctan (s / ε))
      hderiv ((continuous_const.div₀ (by fun_prop) fun t ↦ by positivity).intervalIntegrable _ _),
      div_self hε.ne']; ring
  have hatan : Tendsto (fun ε : ℝ ↦ Real.arctan ((Real.pi / 2) / ε)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Filter.Tendsto.const_mul_atTop Real.pi_div_two_pos tendsto_inv_nhdsGT_zero)
  rw [tendsto_congr' heq]; convert ((hatan.sub (tendsto_const_nhds
    (x := Real.arctan 1))).const_mul 2) using 2; rw [Real.arctan_one]; ring

private lemma tendsto_linear_nhdsGT_zero (c : ℝ) : Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝 0) := by
  simpa using ((continuousAt_id (x := (0 : ℝ))).const_mul c).tendsto.mono_left nhdsWithin_le_nhds

private lemma intervalIntegrable_wilsonQ_snd {x a b c d : ℝ} (ha : 0 < a) (hb : b < Real.pi)
    (hx : x ∈ Set.Icc a b) (hcd : c ≤ d) (hc : a ≤ c) (hd : d ≤ b) :
    IntervalIntegrable (fun y : ℝ ↦ wilsonQ x y) volume c d :=
  ((continuousOn_wilsonQ_prod ha hb).comp (Continuous.prodMk_right x).continuousOn fun _
    (hy : _ ∈ Set.Icc c d) ↦ ⟨hx, ⟨hc.trans hy.1, hy.2.trans hd⟩⟩).intervalIntegrable_of_Icc hcd

private lemma tendsto_integral_eps_le {f : ℝ → ℝ → ℝ} (b : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ε ∈ Set.Ioo 0 (Real.pi / 4), ε ≤ b ε ∧ b ε - ε ≤ Real.pi)
    (hf : ∀ ε ∈ Set.Ioo 0 (Real.pi / 4), ∀ y ∈ Set.Ioc ε (b ε), ‖f ε y‖ ≤ C * ε) :
    Tendsto (fun ε : ℝ ↦ ∫ y in ε..(b ε), f ε y) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_linear_nhdsGT_zero (C * Real.pi))
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
  obtain ⟨hle, hsub⟩ := hb ε hε
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
    hf ε hε y (Set.uIoc_of_le hle ▸ hy)).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  nlinarith [mul_le_mul_of_nonneg_left hsub (mul_nonneg hC hε.1.le), hε.1]

private lemma tendsto_integral_wilsonQ_pi_sub_eps :
    Tendsto (fun ε : ℝ ↦ ∫ y in ε..(Real.pi - ε), wilsonQ (Real.pi - ε) y)
      (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) := by
  have hsplit : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ y in ε..(Real.pi - ε), wilsonQ (Real.pi - ε) y) =
      (∫ y in ε..(Real.pi / 2), wilsonQ (Real.pi - ε) y) -
      (∫ t in ε..(Real.pi / 2), 2 * ε / (ε ^ 2 + t ^ 2)) +
      (∫ t in ε..(Real.pi / 2),
        (wilsonQ (Real.pi - ε) (Real.pi - t) + 2 * ε / (ε ^ 2 + t ^ 2))) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
    have hε0 := hε.1; have hle : ε ≤ Real.pi - ε := by linarith [hε.2]
    have hlt : Real.pi - ε < Real.pi := sub_lt_self Real.pi hε0
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ wilsonQ (Real.pi - ε) (Real.pi - t))
        volume ε (Real.pi / 2) := ((continuousOn_wilsonQ_prod hε0 hlt).comp
      (by fun_prop : Continuous fun t : ℝ ↦ (Real.pi - ε, Real.pi - t)).continuousOn fun t
      (ht : t ∈ Set.Icc ε (Real.pi / 2)) ↦ ⟨⟨hle, le_rfl⟩, ⟨by linarith [ht.2, hε.2],
        by linarith [ht.1]⟩⟩).intervalIntegrable_of_Icc (by linarith)
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ 2 * ε / (ε ^ 2 + t ^ 2)) volume ε (Real.pi / 2) :=
      (continuous_const.div₀ (by fun_prop) fun t ↦ by positivity).intervalIntegrable _ _
    have hrefl := (intervalIntegral.integral_comp_sub_left (fun y ↦ wilsonQ (Real.pi - ε) y)
      Real.pi (a := ε) (b := Real.pi / 2)).symm
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hrefl
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := ε) (b := Real.pi / 2)
      (c := Real.pi - ε) (intervalIntegrable_wilsonQ_snd hε0 hlt ⟨hle, le_rfl⟩ (by linarith)
        le_rfl (by linarith)) (intervalIntegrable_wilsonQ_snd hε0 hlt ⟨hle, le_rfl⟩
        (by linarith) (by linarith) le_rfl), hrefl, intervalIntegral.integral_add hint1 hint2]; ring
  rw [tendsto_congr' hsplit]
  simpa using ((tendsto_integral_eps_le (f := fun ε y ↦ wilsonQ (Real.pi - ε) y)
    (fun _ ↦ Real.pi / 2) zero_le_one (fun _ hε ↦ ⟨by linarith [hε.1, hε.2],
      by linarith [hε.1, hε.2]⟩) fun ε hε y hy ↦ by
      have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, hε.1, Real.pi_pos], hy.2⟩
      simpa [Real.norm_eq_abs] using abs_wilsonQ_le_of_sin_eq hε (Real.sin_pi_sub ε)
        (by rw [Real.cos_pi_sub]; linarith [Real.cos_le_one ε])).sub tendsto_integral_atan_eps).add
    (tendsto_integral_eps_le (fun _ ↦ Real.pi / 2) (C := (24 : ℝ)) (by norm_num)
      (fun _ hε ↦ ⟨by linarith [hε.1, hε.2], by linarith [hε.1, hε.2]⟩) fun ε hε t ht ↦ by
        simpa [Real.norm_eq_abs] using abs_wilsonQ_pi_sub_eps_right_add_le hε ⟨ht.1.le, ht.2⟩)

private lemma norm_sub_intervalIntegral_eps_le {g : ℝ → ℝ} (hg : Continuous g) {C ε : ℝ}
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ‖g t‖ ≤ C) (hε0 : 0 < ε) (h4ε : 4 * ε < Real.pi) :
    ‖(∫ t in ε..(Real.pi - ε), g t) - (∫ t in (0 : ℝ)..Real.pi, g t)‖ ≤ 2 * C * ε := by
  have hb a b (hab : a ≤ b) (hlen : b - a = ε) (ha : 0 ≤ a) (hb' : b ≤ Real.pi) :
      ‖∫ t in a..b, g t‖ ≤ C * ε := (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
    hC t (Set.uIoc_of_le hab ▸ ht |> fun h ↦ ⟨ha.trans h.1.le, h.2.trans hb'⟩)).trans_eq
    (by rw [hlen, abs_of_pos hε0])
  have hi a b := hg.intervalIntegrable (μ := volume) a b
  have heq : (∫ t in ε..(Real.pi - ε), g t) - (∫ t in (0 : ℝ)..Real.pi, g t) =
      -(∫ t in (0 : ℝ)..ε, g t) - (∫ t in (Real.pi - ε)..Real.pi, g t) := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 ε) (hi ε (Real.pi - ε)),
      intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi - ε))
        (hi (Real.pi - ε) Real.pi)]
  rw [heq]; exact (norm_sub_le _ _).trans (by
    rw [norm_neg]
    linarith [hb 0 ε hε0.le (sub_zero ε) le_rfl (by linarith),
      hb (Real.pi - ε) Real.pi (by linarith) (by ring) (by linarith) le_rfl])

private lemma integral_quarter_torus_wilsonIntegrand :
    (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, wilsonIntegrand x y) = -Real.pi := by
  have hpi := Real.pi_pos
  have hlim_lhs : Tendsto (fun ε : ℝ ↦
        ∫ x in ε..(Real.pi - ε), ∫ y in ε..(Real.pi - ε), wilsonIntegrand x y)
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, wilsonIntegrand x y)) := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (continuous_wilsonIntegrand.continuousOn (s := Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi))
    let B₀ : ℝ := max B 0
    have hB₀ x (hx : x ∈ Set.Icc (0 : ℝ) Real.pi) y (hy : y ∈ Set.Icc (0 : ℝ) Real.pi) :
        ‖wilsonIntegrand x y‖ ≤ B₀ := (hB (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (tendsto_linear_nhdsGT_zero (4 * Real.pi * B₀))
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
    have hε0 := hε.1; have h4ε : 4 * ε < Real.pi := by linarith [hε.2]
    have hc a b : Continuous fun x ↦ ∫ y in a..b, wilsonIntegrand x y :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) continuous_wilsonIntegrand a b
    have hout := norm_sub_intervalIntegral_eps_le (hc ε (Real.pi - ε)) (C := Real.pi * B₀)
      (fun x hx ↦ (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ hB₀ x hx y (by
        rw [Set.uIoc_of_le (by linarith)] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        ).trans (by rw [abs_of_nonneg (by linarith)]; nlinarith [le_max_right B 0])) hε0 h4ε
    have hmid : ‖(∫ x in (0 : ℝ)..Real.pi, ∫ y in ε..(Real.pi - ε), wilsonIntegrand x y) -
        (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, wilsonIntegrand x y)‖ ≤
        2 * Real.pi * B₀ * ε := by
      rw [← intervalIntegral.integral_sub ((hc ε _).intervalIntegrable 0 Real.pi)
        ((hc 0 _).intervalIntegrable 0 Real.pi)]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
        norm_sub_intervalIntegral_eps_le (continuous_wilsonIntegrand.comp
          (Continuous.prodMk_right x)) (hB₀ x (Set.Ioc_subset_Icc_self
          (Set.uIoc_of_le hpi.le ▸ hx))) hε0 h4ε).trans_eq (by rw [sub_zero, abs_of_pos hpi]; ring)
    rw [← sub_add_sub_cancel _ (∫ x in (0 : ℝ)..Real.pi, ∫ y in ε..(Real.pi - ε),
      wilsonIntegrand x y) _]; exact (norm_add_le _ _).trans (by linarith)
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
        ∫ x in ε..(Real.pi - ε), ∫ y in ε..(Real.pi - ε), wilsonIntegrand x y)
      (𝓝[>] 0) (𝓝 (-Real.pi)) := by
    have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (∫ x in ε..(Real.pi - ε), ∫ y in ε..(Real.pi - ε), wilsonIntegrand x y) = 2 *
          ((∫ y in ε..(Real.pi - ε), wilsonQ (Real.pi - ε) y) -
            (∫ y in ε..(Real.pi - ε), wilsonQ ε y)) := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
      have hε0 := hε.1; have hε_le : ε ≤ Real.pi - ε := by linarith [hε0, hε.2]
      have hlt : Real.pi - ε < Real.pi := sub_lt_self Real.pi hε0
      let S := Set.Icc ε (Real.pi - ε)
      have hsub {z} (hz : z ∈ Set.uIcc ε (Real.pi - ε)) : z ∈ S := by
        rwa [Set.uIcc_of_le hε_le] at hz
      have hmem {z} (hz : z ∈ S) : z ∈ Set.Ioo 0 Real.pi :=
        ⟨by linarith [hz.1, hε0], by linarith [hz.2, hε0]⟩
      let μE : Measure ℝ := volume.restrict (Set.Ioc ε (Real.pi - ε))
      have hOn {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (S ×ˢ S)) : Integrable g (μE.prod μE) := by
        rw [Measure.prod_restrict]
        exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have hPc := continuousOn_wilsonPDerivSnd_prod hε0 hlt; have hP_int_on := hOn hPc
      have hInt (g : ℝ → ℝ → ℝ) (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (S ×ˢ S)) y
          (hy : y ∈ S) : IntervalIntegrable (fun x ↦ g x y) volume ε (Real.pi - ε) :=
        (hg.comp (Continuous.prodMk_left y).continuousOn fun _ (hx : _ ∈ S) ↦
          ⟨hx, hy⟩).intervalIntegrable_of_Icc hε_le
      have hP_int x (hx : x ∈ S) := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y ↦ wilsonP x y) (a := ε) (b := Real.pi - ε)
        (fun y hy ↦ hasDerivAt_wilsonP_snd (hmem hx) (hmem (hsub hy)))
        ((hPc.comp (Continuous.prodMk_right x).continuousOn fun _ (hy : _ ∈ S) ↦
          ⟨hx, hy⟩).intervalIntegrable_of_Icc hε_le)
      have hinner_id y (hy : y ∈ S) : (∫ x in ε..(Real.pi - ε), wilsonIntegrand x y) =
          (wilsonQ (Real.pi - ε) y - wilsonQ ε y) -
          (∫ x in ε..(Real.pi - ε), wilsonPDerivSnd x y) := by
        have hQ := hInt wilsonQDerivFst (continuousOn_wilsonQDerivFst_prod hε0 hlt) y hy
        rw [intervalIntegral.integral_congr (fun x hx ↦ (wilsonQDerivFst_sub_wilsonPDerivSnd
            (hmem (hsub hx)) (hmem hy)).symm), intervalIntegral.integral_sub
            hQ (hInt wilsonPDerivSnd hPc y hy), intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun x ↦ wilsonQ x y) (a := ε) (b := Real.pi - ε) (fun x hx ↦
              hasDerivAt_wilsonQ_fst (hmem (hsub hx)) (hmem hy)) hQ]
      have hQ1 := intervalIntegrable_wilsonQ_snd hε0 hlt ⟨hε_le, le_rfl⟩ hε_le le_rfl le_rfl
      have hQ2 := intervalIntegrable_wilsonQ_snd hε0 hlt ⟨le_rfl, hε_le⟩ hε_le le_rfl le_rfl
      have hswap {g : ℝ × ℝ → ℝ} (hg : Integrable g (μE.prod μE)) :
          (∫ x in ε..(Real.pi - ε), ∫ y in ε..(Real.pi - ε), g (x, y)) =
            ∫ y in ε..(Real.pi - ε), ∫ x in ε..(Real.pi - ε), g (x, y) := by
        simp_rw [intervalIntegral.integral_of_le hε_le]; exact integral_integral_swap hg
      rw [hswap (hOn continuous_wilsonIntegrand.continuousOn), intervalIntegral.integral_congr
          (fun y hy ↦ hinner_id y (hsub hy)), intervalIntegral.integral_sub (hQ1.sub hQ2) (by
            simp_rw [intervalIntegral.integral_of_le hε_le,
              intervalIntegrable_iff_integrableOn_Ioc_of_le hε_le]
            exact hP_int_on.integral_prod_right),
        ← hswap hP_int_on, intervalIntegral.integral_congr (fun x hx ↦ hP_int x (hsub hx))]
      simp_rw [wilsonP_swap, show ∀ x, -wilsonQ (Real.pi - ε) x - -wilsonQ ε x =
        wilsonQ ε x - wilsonQ (Real.pi - ε) x by intro; ring]
      rw [intervalIntegral.integral_sub hQ1 hQ2, intervalIntegral.integral_sub hQ2 hQ1]; ring
    rw [tendsto_congr' heq]
    convert ((tendsto_integral_wilsonQ_pi_sub_eps.sub (tendsto_integral_eps_le
      (f := fun ε y ↦ wilsonQ ε y) (fun ε ↦ Real.pi - ε) zero_le_one
      (fun _ hε ↦ ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩) fun ε hε y _ ↦ by
        have hce := Real.cos_pos_of_mem_Ioo (x := ε)
          ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2, Real.pi_pos]⟩
        simpa [Real.norm_eq_abs] using abs_wilsonQ_le_of_sin_eq hε rfl
          (by linarith [Real.neg_one_le_cos y]))).const_mul 2) using 1; congr 1; ring
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Exact mass-one full-chart Wilson–Dirac determinant integral. -/
private theorem wilsonDirac_one_determinant_integral :
    (∫ p in Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi),
      wilsonIntegrand p.1 p.2) = -(4 * Real.pi) := by
  rw [setIntegral_torus_wilsonIntegrand, integral_quarter_torus_wilsonIntegrand]
  ring

private theorem wilsonDirac_one_norm (p : ℝ × ℝ) :
    Real.sqrt (dNormSq (wilsonDiracD 1 p)) = wilsonR p.1 p.2 := by
  unfold wilsonR
  congr 1
  exact wilsonDirac_normSq_eq p.1 p.2

private theorem wilsonDirac_one_gap (p : ℝ × ℝ) : wilsonDiracD 1 p ≠ 0 := by
  intro h
  have hr := one_le_wilsonR p.1 p.2
  rw [← wilsonDirac_one_norm, h] at hr
  norm_num [dNormSq] at hr

private theorem wilsonDirac_partial_x (m : ℝ) (p : ℝ × ℝ) :
    (fun i => deriv (fun x => wilsonDiracD m (x,p.2) i) p.1) =
      ![Real.cos p.1, 0, -Real.sin p.1] := by
  funext i
  fin_cases i
  · exact (Real.hasDerivAt_sin p.1).deriv
  · exact (hasDerivAt_const p.1 (Real.sin p.2)).deriv
  · exact (((Real.hasDerivAt_cos p.1).const_add m).add_const (Real.cos p.2)).deriv

private theorem wilsonDirac_partial_y (m : ℝ) (p : ℝ × ℝ) :
    (fun i => deriv (fun y => wilsonDiracD m (p.1,y) i) p.2) =
      ![0, Real.cos p.2, -Real.sin p.2] := by
  funext i
  fin_cases i
  · exact (hasDerivAt_const p.2 (Real.sin p.1)).deriv
  · exact (Real.hasDerivAt_sin p.2).deriv
  · exact ((Real.hasDerivAt_cos p.2).const_add (m + Real.cos p.1)).deriv

private theorem wilsonDirac_one_pauli_density (p : ℝ × ℝ) :
    sphereAreaDensity (wilsonDiracD 1 p)
      (fun i => deriv (fun x => wilsonDiracD 1 (x,p.2) i) p.1)
      (fun i => deriv (fun y => wilsonDiracD 1 (p.1,y) i) p.2) /
      Real.sqrt (dNormSq (wilsonDiracD 1 p)) ^ 3 = wilsonIntegrand p.1 p.2 := by
  rw [wilsonDirac_partial_x, wilsonDirac_partial_y, wilsonDirac_one_norm]
  unfold wilsonIntegrand
  congr 1
  simp only [wilsonDiracD, sphereAreaDensity, dotProduct, Fin.sum_univ_three,
    cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, sub_zero]
  linear_combination (Real.cos p.2) * Real.sin_sq_add_cos_sq p.1 +
    (Real.cos p.1) * Real.sin_sq_add_cos_sq p.2

/-- The occupied Chern number at Wilson–Dirac mass one is positive. -/
theorem wilsonDiracAnalyticChern_one : wilsonDiracAnalyticChern 1 = 1 := by
  unfold wilsonDiracAnalyticChern
  rw [occupiedPauli_integral_coordinate_identity (contDiff_wilsonDiracD 1)
    (fun p _ => wilsonDirac_one_gap p)]
  simp_rw [wilsonDirac_one_pauli_density]
  rw [wilsonDirac_one_determinant_integral, neg_mul_neg, inv_mul_cancel₀]
  positivity

end SKEFTHawking.TopologicalBand
