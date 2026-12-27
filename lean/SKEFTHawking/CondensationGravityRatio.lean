import SKEFTHawking.ADWMechanism
import SKEFTHawking.InducedNewtonConstant
import Mathlib

/-!
# The induced Newton constant and the coupling that condenses the gap

A fermion loop with constant gap `C` in a curved background has the heat kernel
`tr e^{-sD²} = n (4πs)⁻² e^{-sC²} (1 - s R/12 + …)` for `n` complex spinor components in total. The
energy of the gap and the coefficient of the curvature `R` are therefore integrals over the same
proper-time regulator `ρ`, and both are fixed by one function
`gapMoment ρ C = ∫ ρ(s)/s² e^{-sC²} ds`.

* `hasDerivAt_potential`: with the tree-level term `C²/(2G)`, the slope of the energy is
  `C (1/G - n/(16π²) · gapMoment ρ C)`.
* `newtonG_eq`: the curvature term gives `G_N = 24π/(n · gapMoment ρ C)`.
* `newtonG_eq_of_stationary`: at every gapped stationary point `G_N = 3/(2π) · G`. The number of
  components and the regulator have dropped out.
* `newtonG_eq_of_minimum`: above the critical coupling every state of lowest energy has a gap and
  this Newton constant. `exists_gapped_minimum`: such a state exists.
* `potential_nonneg_iff`: the ungapped state has the lowest energy exactly when
  `G ≤ 16π²/(n · moment ρ)`.
* `newtonG_zero_eq`: without a gap, `G_N = 3/(2π) · G_c`.

With the cutoff `s ≥ 1/Λ²` the moment is `Λ²` (`moment_sharp`). Then
`ADWMechanism.critical_coupling Λ N = 8π²/(N Λ²)` is the critical coupling of `N` two-component
fermions, `n = 2N` (`criticalG_two_component`), and `N` Dirac fields have `4π²/(N Λ²)`
(`criticalG_dirac`). For the energy in flat space, a sharp cutoff on the momentum corresponds to
`ρ(s) = 1 - (1 + sΛ²) e^{-sΛ²}`, whose moment is also `Λ²`. In curved space a cutoff on the
momentum alone is not of the form used here and gives a different curvature term.

## Scope

The heat-kernel coefficients are inputs. The gap acts as a mass with unit Yukawa coupling and
tree-level term `C²/(2G)`; another normalization rescales `G` and the ratio. For a two-component
fermion the mass is a Majorana mass. One proper-time regulator, a function of `D²`
including `C²`, is used for both terms, and its moment is finite and positive.

`G_N` is the coefficient of the term linear in `R` at constant gap. The gap shifts with `R`, but at
a stationary point this changes the energy only at order `R²`. The expansion assumes `R` small
compared with the scales of the cutoff and the gap. There is no bare term in `1/G_N`, no tree-level
coupling `R C²`, and `G` does not depend on the curvature; each would add to `1/G_N` at the same
order. Fluctuations of the gap and of the metric are neglected, and the vacuum energy is not
computed.
-/

open Real MeasureTheory Set Filter Topology

namespace SKEFTHawking.CondensationGravityRatio

/-- `∫ ρ(s)/s² ds`, the moment of the regulator that sets the critical coupling. -/
noncomputable def moment (ρ : ℝ → ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), ρ s / s ^ 2

/-- `∫ ρ(s)/s² e^{-sC²} ds`, the moment in the presence of a gap `C`. -/
noncomputable def gapMoment (ρ : ℝ → ℝ) (C : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), ρ s / s ^ 2 * exp (-(s * C ^ 2))

/-- Loop energy density of `n` spinor components with gap `C`, relative to `C = 0`. -/
noncomputable def loop (ρ : ℝ → ℝ) (n C : ℝ) : ℝ :=
  -(n / 2) * ∫ s in Ioi (0 : ℝ), ρ s / s * ((1 - exp (-(s * C ^ 2))) / (4 * π * s) ^ 2)

/-- Tree-level term plus loop. -/
noncomputable def potential (ρ : ℝ → ℝ) (n G C : ℝ) : ℝ := C ^ 2 / (2 * G) + loop ρ n C

/-- Size of the coefficient of the curvature in the loop: `n/2` from the determinant, `s/12` per
component from the heat kernel. -/
noncomputable def curvatureCoeff (ρ : ℝ → ℝ) (n C : ℝ) : ℝ :=
  n / 2 * ∫ s in Ioi (0 : ℝ), ρ s / s * (exp (-(s * C ^ 2)) * (s / 12) / (4 * π * s) ^ 2)

/-- Induced Newton constant, from `1/(16πG_N) = curvatureCoeff`. -/
noncomputable def newtonG (ρ : ℝ → ℝ) (n C : ℝ) : ℝ := 1 / (16 * π * curvatureCoeff ρ n C)

/-- Critical coupling of `n` spinor components for a regulator with moment `M`. Its meaning is
`potential_nonneg_iff`. -/
noncomputable def criticalG (n M : ℝ) : ℝ := 16 * π ^ 2 / (n * M)

theorem gapMoment_zero (ρ : ℝ → ℝ) : gapMoment ρ 0 = moment ρ := by
  simp [gapMoment, moment]

/-- The curvature coefficient in terms of the moment. The integrands agree pointwise, so no
hypothesis is needed. If the integral diverges, both sides are `0`. -/
theorem curvatureCoeff_eq (ρ : ℝ → ℝ) (n C : ℝ) :
    curvatureCoeff ρ n C = n / (384 * π ^ 2) * gapMoment ρ C := by
  have h : ∀ s ∈ Ioi (0 : ℝ), ρ s / s * (exp (-(s * C ^ 2)) * (s / 12) / (4 * π * s) ^ 2)
      = 1 / (192 * π ^ 2) * (ρ s / s ^ 2 * exp (-(s * C ^ 2))) := by
    intro s hs
    have hs : 0 < s := hs
    have := pi_pos
    field_simp; ring
  unfold curvatureCoeff gapMoment
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul]
  ring

/-- The induced Newton constant in terms of the moment. If the moment diverges or vanishes, both
sides are `0` and the identity has no content. -/
theorem newtonG_eq (ρ : ℝ → ℝ) (n C : ℝ) : newtonG ρ n C = 24 * π / (n * gapMoment ρ C) := by
  have := pi_pos
  unfold newtonG
  rw [curvatureCoeff_eq]
  rcases eq_or_ne (n * gapMoment ρ C) 0 with h | h
  · rw [h, show n / (384 * π ^ 2) * gapMoment ρ C = n * gapMoment ρ C / (384 * π ^ 2) by ring, h]
    simp
  · have hn := left_ne_zero_of_mul h
    have hm := right_ne_zero_of_mul h
    field_simp; ring

/-- Without a gap the induced Newton constant is `3/(2π)` times the critical coupling. As in
`newtonG_eq`, this has content for a finite positive moment. -/
theorem newtonG_zero_eq (ρ : ℝ → ℝ) (n : ℝ) :
    newtonG ρ n 0 = 3 / (2 * π) * criticalG n (moment ρ) := by
  have := pi_pos
  rw [newtonG_eq, gapMoment_zero]; unfold criticalG
  field_simp; ring

/-- A regulator with positive moment has an integrable `ρ/s²`. -/
theorem integrableOn_of_moment_pos {ρ : ℝ → ℝ} (hM : 0 < moment ρ) :
    IntegrableOn (fun s => ρ s / s ^ 2) (Ioi 0) :=
  Integrable.of_integral_ne_zero hM.ne'

private lemma rewrite_integrand {ρ : ℝ → ℝ} {x s : ℝ} (hs : 0 < s) (hx : 0 < x) :
    ρ s / s * ((1 - exp (-(s * x))) / (4 * π * s) ^ 2)
      = x / (16 * π ^ 2) * (ρ s / s ^ 2 * ((1 - exp (-(s * x))) / (s * x))) := by
  have := pi_pos
  field_simp; ring

private lemma quotient_mem {y : ℝ} (hy : 0 < y) :
    0 ≤ (1 - exp (-y)) / y ∧ (1 - exp (-y)) / y ≤ 1 := by
  have h1 : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h2 := add_one_le_exp (-y)
  exact ⟨div_nonneg (by linarith) hy.le, (div_le_one hy).mpr (by linarith)⟩

private lemma tendsto_quotient {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => (1 - exp (-(s * x))) / (s * x)) (𝓝[>] 0) (𝓝 1) := by
  have h : HasDerivAt (fun y : ℝ => -exp (-y)) 1 0 := by
    simpa using ((hasDerivAt_neg (0 : ℝ)).exp).fun_neg
  have h2 := h.tendsto_slope_zero_right
  have h3 : Tendsto (fun x : ℝ => s * x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => s * x) (𝓝 0) (𝓝 (s * 0)) :=
        (by fun_prop : Continuous fun x : ℝ => s * x).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos hs hx
  refine (h2.comp h3).congr fun x => ?_
  simp [div_eq_inv_mul]; ring_nf; simp

/-- The loop as its quadratic term times an integral of `(1 - e^{-y})/y` over the regulator. -/
theorem loop_eq (ρ : ℝ → ℝ) (n C : ℝ) :
    loop ρ n C = -(n * C ^ 2 / (32 * π ^ 2)) *
      ∫ s in Ioi (0 : ℝ), ρ s / s ^ 2 * ((1 - exp (-(s * C ^ 2))) / (s * C ^ 2)) := by
  rcases eq_or_ne C 0 with rfl | hC
  · simp [loop]
  have hx : 0 < C ^ 2 := by positivity
  unfold loop
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => rewrite_integrand (ρ := ρ) hs hx),
    integral_const_mul]
  ring

/-- The loop lowers the energy by at most the quadratic term. -/
theorem integral_le_moment {ρ : ℝ → ℝ} (hρ : ∀ s > 0, 0 ≤ ρ s)
    (hi : IntegrableOn (fun s => ρ s / s ^ 2) (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    ∫ s in Ioi (0 : ℝ), ρ s / s ^ 2 * ((1 - exp (-(s * x))) / (s * x)) ≤ moment ρ := by
  refine integral_mono_of_nonneg ?_ hi ?_ <;>
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  · exact mul_nonneg (div_nonneg (hρ s hs) (sq_nonneg s)) (quotient_mem (mul_pos hs hx)).1
  · exact mul_le_of_le_one_right (div_nonneg (hρ s hs) (sq_nonneg s))
      (quotient_mem (mul_pos hs hx)).2

/-- For small gaps the loop reaches its quadratic term. -/
theorem tendsto_integral {ρ : ℝ → ℝ} (hρ : ∀ s > 0, 0 ≤ ρ s)
    (hi : IntegrableOn (fun s => ρ s / s ^ 2) (Ioi 0)) :
    Tendsto (fun x : ℝ => ∫ s in Ioi (0 : ℝ), ρ s / s ^ 2 * ((1 - exp (-(s * x))) / (s * x)))
      (𝓝[>] 0) (𝓝 (moment ρ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun s => ρ s / s ^ 2) ?_ ?_ hi ?_
  · refine Eventually.of_forall fun x => hi.aestronglyMeasurable.mul ?_
    exact (by fun_prop :
      Measurable fun s : ℝ => (1 - exp (-(s * x))) / (s * x)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h0 : 0 ≤ ρ s / s ^ 2 := div_nonneg (hρ s hs) (sq_nonneg s)
    have hq := quotient_mem (mul_pos hs hx)
    rw [Real.norm_of_nonneg (mul_nonneg h0 hq.1)]
    exact mul_le_of_le_one_right h0 hq.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa using (tendsto_quotient hs).const_mul (ρ s / s ^ 2)

/-- The ungapped state has the lowest energy exactly up to `criticalG`, for every non-negative
regulator with a finite positive moment. -/
theorem potential_nonneg_iff {ρ : ℝ → ℝ} (hρ : ∀ s > 0, 0 ≤ ρ s)
    (hM : 0 < moment ρ) {n G : ℝ} (hn : 0 < n) (hG : 0 < G) :
    (∀ C, 0 ≤ potential ρ n G C) ↔ G ≤ criticalG n (moment ρ) := by
  have hπ := pi_pos
  have hi := integrableOn_of_moment_pos hM
  have key : ∀ C ≠ 0, potential ρ n G C = C ^ 2 * (1 / (2 * G) - n / (32 * π ^ 2) *
      ∫ s in Ioi (0 : ℝ), ρ s / s ^ 2 * ((1 - exp (-(s * C ^ 2))) / (s * C ^ 2))) := by
    intro C _; unfold potential; rw [loop_eq]; ring
  have hcrit : G ≤ criticalG n (moment ρ) ↔ 0 ≤ 1 / (2 * G) - n / (32 * π ^ 2) * moment ρ := by
    unfold criticalG
    rw [le_div_iff₀ (by positivity), sub_nonneg, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    constructor <;> intro h <;> nlinarith
  rw [hcrit]
  constructor
  · intro h
    have hlim := ((tendsto_integral hρ hi).const_mul (n / (32 * π ^ 2))).const_sub (1 / (2 * G))
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : 0 < x := hx
    have h1 := h (√x)
    rw [key _ (sqrt_pos.mpr hx).ne', sq_sqrt hx.le] at h1
    exact nonneg_of_mul_nonneg_right h1 hx
  · intro h C
    rcases eq_or_ne C 0 with rfl | hC
    · simp [potential, loop]
    · rw [key C hC]
      have := mul_le_mul_of_nonneg_left (integral_le_moment hρ hi (x := C ^ 2) (by positivity))
        (show 0 ≤ n / (32 * π ^ 2) by positivity)
      exact mul_nonneg (sq_nonneg C) (by linarith)

private lemma exp_mem {s C : ℝ} (hs : 0 < s) :
    0 ≤ exp (-(s * C ^ 2)) ∧ exp (-(s * C ^ 2)) ≤ 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr (by have := mul_nonneg hs.le (sq_nonneg C); linarith)⟩

private lemma aesm_exp (C : ℝ) :
    AEStronglyMeasurable (fun s : ℝ => exp (-(s * C ^ 2))) (volume.restrict (Ioi 0)) :=
  (by fun_prop : Continuous fun s : ℝ => exp (-(s * C ^ 2))).aestronglyMeasurable

/-- The slope of the loop. -/
theorem hasDerivAt_loop {ρ : ℝ → ℝ} (hρ : ∀ s > 0, 0 ≤ ρ s)
    (hi : IntegrableOn (fun s => ρ s / s ^ 2) (Ioi 0)) (n C : ℝ) :
    HasDerivAt (loop ρ n) (-(n * C / (16 * π ^ 2)) * gapMoment ρ C) C := by
  have hπ := pi_pos
  let F : ℝ → ℝ → ℝ := fun x s => ρ s / s ^ 2 * ((1 - exp (-(s * x ^ 2))) / s)
  let F' : ℝ → ℝ → ℝ := fun x s => 2 * x * (ρ s / s ^ 2 * exp (-(s * x ^ 2)))
  have hF : loop ρ n = fun x => -(n / (32 * π ^ 2)) * ∫ s in Ioi (0 : ℝ), F x s := by
    funext x; unfold loop
    have h : ∀ s ∈ Ioi (0 : ℝ), ρ s / s * ((1 - exp (-(s * x ^ 2))) / (4 * π * s) ^ 2)
        = 1 / (16 * π ^ 2) * F x s := by
      intro s hs
      have hs : 0 < s := hs
      simp only [F]; field_simp; ring
    rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul]; ring
  have hmeas : ∀ x, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) := fun x =>
    hi.aestronglyMeasurable.mul
      (by fun_prop : Measurable fun s : ℝ => (1 - exp (-(s * x ^ 2))) / s).aestronglyMeasurable
  have hint : Integrable (F C) (volume.restrict (Ioi 0)) := by
    refine (hi.const_mul (C ^ 2)).mono' (hmeas C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs : 0 < s := hs
    have h0 : 0 ≤ ρ s / s ^ 2 := div_nonneg (hρ s hs) (sq_nonneg s)
    have h1 : 0 ≤ (1 - exp (-(s * C ^ 2))) / s :=
      div_nonneg (by linarith [(exp_mem (C := C) hs).2]) hs.le
    have h2 : (1 - exp (-(s * C ^ 2))) / s ≤ C ^ 2 := by
      rw [div_le_iff₀ hs]; have := add_one_le_exp (-(s * C ^ 2)); linarith
    rw [Real.norm_of_nonneg (mul_nonneg h0 h1), mul_comm (C ^ 2)]
    exact mul_le_mul_of_nonneg_left h2 h0
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := C)
    (s := Metric.ball C 1) (bound := fun s => 2 * (|C| + 1) * (ρ s / s ^ 2))
    (Metric.ball_mem_nhds C one_pos) (Eventually.of_forall hmeas) hint
    ((hi.aestronglyMeasurable.mul (aesm_exp C)).const_mul _) ?_ (hi.const_mul _) ?_).2
  · rw [hF]
    have h := hd.const_mul (-(n / (32 * π ^ 2)))
    convert h using 1
    simp only [F', gapMoment]
    rw [integral_const_mul]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x hx
    have hs : 0 < s := hs
    have h0 : 0 ≤ ρ s / s ^ 2 := div_nonneg (hρ s hs) (sq_nonneg s)
    have he := exp_mem (C := x) hs
    have hx' : |x| ≤ |C| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have := abs_sub_abs_le_abs_sub x C; linarith
    simp only [F']
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (mul_nonneg h0 he.1), Real.norm_eq_abs,
      Real.norm_eq_abs, abs_two]
    exact mul_le_mul (by linarith) (mul_le_of_le_one_right h0 he.2) (mul_nonneg h0 he.1)
      (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x _
    have hs : 0 < s := hs
    have h1 : HasDerivAt (fun x : ℝ => -(s * x ^ 2)) (-(s * (2 * x))) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul s).fun_neg
    have h2 := (((h1.exp).const_sub 1).div_const s).const_mul (ρ s / s ^ 2)
    convert h2 using 1
    simp only [F']; field_simp

/-- The slope of the energy. -/
theorem hasDerivAt_potential {ρ : ℝ → ℝ} (hρ : ∀ s > 0, 0 ≤ ρ s)
    (hi : IntegrableOn (fun s => ρ s / s ^ 2) (Ioi 0)) (n G C : ℝ) :
    HasDerivAt (potential ρ n G) (C * (1 / G - n / (16 * π ^ 2) * gapMoment ρ C)) C := by
  have h1 : HasDerivAt (fun C : ℝ => C ^ 2 / (2 * G)) (2 * C / (2 * G)) C := by
    simpa using (hasDerivAt_pow 2 C).div_const (2 * G)
  refine (h1.add (hasDerivAt_loop hρ hi n C)).congr_deriv ?_
  rw [mul_div_mul_left C G two_ne_zero]; ring

/-- **At a gapped stationary point the induced Newton constant is `3/(2π)` times the coupling**,
for every number of components and every regulator `ρ` of this form. -/
theorem newtonG_eq_of_stationary {ρ : ℝ → ℝ} (hρ : ∀ s > 0, 0 ≤ ρ s)
    (hi : IntegrableOn (fun s => ρ s / s ^ 2) (Ioi 0)) {n G C : ℝ} (hG : G ≠ 0) (hC : C ≠ 0)
    (h : HasDerivAt (potential ρ n G) 0 C) : newtonG ρ n C = 3 / (2 * π) * G := by
  have hπ := pi_pos
  have h0 := (mul_eq_zero.mp ((hasDerivAt_potential hρ hi n G C).unique h)).resolve_left hC
  have h1 : n * gapMoment ρ C = 16 * π ^ 2 / G := by
    rw [sub_eq_zero] at h0
    rw [show 16 * π ^ 2 / G = 16 * π ^ 2 * (1 / G) by ring, h0]; field_simp
  rw [newtonG_eq, h1]; field_simp; ring

private lemma continuous_gapMoment {ρ : ℝ → ℝ} (hρ : ∀ s > 0, 0 ≤ ρ s)
    (hi : IntegrableOn (fun s => ρ s / s ^ 2) (Ioi 0)) : Continuous (gapMoment ρ) := by
  refine continuous_of_dominated (bound := fun s => ρ s / s ^ 2)
    (fun C => hi.aestronglyMeasurable.mul (aesm_exp C)) (fun C => ?_) hi
    (Eventually.of_forall fun s => by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h0 : 0 ≤ ρ s / s ^ 2 := div_nonneg (hρ s hs) (sq_nonneg s)
  rw [Real.norm_of_nonneg (mul_nonneg h0 (exp_mem hs).1)]
  exact mul_le_of_le_one_right h0 (exp_mem hs).2

private lemma tendsto_gapMoment {ρ : ℝ → ℝ} (hρ : ∀ s > 0, 0 ≤ ρ s)
    (hi : IntegrableOn (fun s => ρ s / s ^ 2) (Ioi 0)) :
    Tendsto (gapMoment ρ) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun C s => ρ s / s ^ 2 * exp (-(s * C ^ 2)))
    (f := fun _ => 0) (fun s => ρ s / s ^ 2)
    (Eventually.of_forall fun C => hi.aestronglyMeasurable.mul (aesm_exp C))
    (Eventually.of_forall fun C => ?_) hi ?_
  · rw [integral_zero] at h; exact h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h0 : 0 ≤ ρ s / s ^ 2 := div_nonneg (hρ s hs) (sq_nonneg s)
    rw [Real.norm_of_nonneg (mul_nonneg h0 (exp_mem hs).1)]
    exact mul_le_of_le_one_right h0 (exp_mem hs).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h1 : Tendsto (fun C : ℝ => s * C ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop hs
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (ρ s / s ^ 2)

private lemma gapMoment_anti {ρ : ℝ → ℝ} (hρ : ∀ s > 0, 0 ≤ ρ s)
    (hi : IntegrableOn (fun s => ρ s / s ^ 2) (Ioi 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    gapMoment ρ b ≤ gapMoment ρ a := by
  have hint : ∀ C, IntegrableOn (fun s => ρ s / s ^ 2 * exp (-(s * C ^ 2))) (Ioi 0) := fun C => by
    refine hi.mono' (hi.aestronglyMeasurable.mul (aesm_exp C)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h0 : 0 ≤ ρ s / s ^ 2 := div_nonneg (hρ s hs) (sq_nonneg s)
    rw [Real.norm_of_nonneg (mul_nonneg h0 (exp_mem hs).1)]
    exact mul_le_of_le_one_right h0 (exp_mem hs).2
  refine setIntegral_mono_on (hint b) (hint a) measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (div_nonneg (hρ s hs) (sq_nonneg s))
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hs'.le
  linarith

/-- Above the critical coupling a gapped state exists that is stationary and has the lowest
energy. -/
theorem exists_gapped_minimum {ρ : ℝ → ℝ} (hρ : ∀ s > 0, 0 ≤ ρ s) (hM : 0 < moment ρ)
    {n G : ℝ} (hn : 0 < n) (hG : criticalG n (moment ρ) < G) :
    ∃ C > 0, HasDerivAt (potential ρ n G) 0 C ∧ ∀ x, potential ρ n G C ≤ potential ρ n G x := by
  have hπ := pi_pos
  have hi := integrableOn_of_moment_pos hM
  have hG0 : 0 < G := lt_trans (by unfold criticalG; positivity) hG
  let m := 16 * π ^ 2 / (n * G)
  have hm : 0 < m := by positivity
  have hmM : m < moment ρ := by
    unfold criticalG at hG
    rw [div_lt_iff₀ (by positivity)] at hG
    simp only [m]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ gapMoment ρ b < m :=
    ((eventually_ge_atTop 0).and ((tendsto_gapMoment hρ hi).eventually (gt_mem_nhds hm))).exists
  obtain ⟨C, hC, hCm⟩ := intermediate_value_Icc' hb0 (continuous_gapMoment hρ hi).continuousOn
    ⟨hb.le, by rw [gapMoment_zero]; exact hmM.le⟩
  have hC0 : 0 < C := by
    rcases hC.1.eq_or_lt with h | h
    · rw [← h, gapMoment_zero] at hCm; exact absurd hCm hmM.ne'
    · exact h
  have hslope : ∀ x, x * (1 / G - n / (16 * π ^ 2) * gapMoment ρ x)
      = x * (n / (16 * π ^ 2) * (gapMoment ρ C - gapMoment ρ x)) := by
    intro x; rw [hCm]; simp only [m]; congr 1; field_simp
  have hd := fun x => (hasDerivAt_potential hρ hi n G x).congr_deriv (hslope x)
  have hcont : Continuous (potential ρ n G) :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have heven : ∀ x, potential ρ n G |x| = potential ρ n G x := by
    intro x; simp [potential, loop, sq_abs]
  refine ⟨C, hC0, by simpa using hd C, fun x => ?_⟩
  rw [← heven x]
  rcases le_total |x| C with h | h
  · have hanti : AntitoneOn (potential ρ n G) (Icc 0 C) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 C) hcont.continuousOn
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [interior_Icc] at hy
      rw [(hd y).deriv]
      have := gapMoment_anti hρ hi hy.1.le hy.2.le
      exact mul_nonpos_of_nonneg_of_nonpos hy.1.le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    exact hanti ⟨abs_nonneg x, h⟩ ⟨hC0.le, le_rfl⟩ h
  · have hmono : MonotoneOn (potential ρ n G) (Ici C) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici C) hcont.continuousOn
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [interior_Ici] at hy
      have hy : C < y := hy
      rw [(hd y).deriv]
      have := gapMoment_anti hρ hi hC0.le hy.le
      exact mul_nonneg (hC0.trans hy).le (mul_nonneg (by positivity) (by linarith))
    exact hmono self_mem_Ici h h

/-- **Above the critical coupling every state of lowest energy has a gap, and its induced Newton
constant is `3/(2π) · G`.** -/
theorem newtonG_eq_of_minimum {ρ : ℝ → ℝ} (hρ : ∀ s > 0, 0 ≤ ρ s) (hM : 0 < moment ρ)
    {n G x : ℝ} (hn : 0 < n) (hG : criticalG n (moment ρ) < G)
    (h : ∀ y, potential ρ n G x ≤ potential ρ n G y) :
    x ≠ 0 ∧ newtonG ρ n x = 3 / (2 * π) * G := by
  have hG0 : 0 < G := lt_trans (by have := pi_pos; unfold criticalG; positivity) hG
  have hi := integrableOn_of_moment_pos hM
  have hx : x ≠ 0 := by
    rintro rfl
    refine hG.not_ge ((potential_nonneg_iff hρ hM hn hG0).mp fun y => ?_)
    simpa [potential, loop] using h y
  have hd := hasDerivAt_potential hρ hi n G x
  have hmin : IsLocalMin (potential ρ n G) x := Filter.Eventually.of_forall h
  have h0 := hmin.hasDerivAt_eq_zero hd
  exact ⟨hx, newtonG_eq_of_stationary hρ hi hG0.ne' hx (h0 ▸ hd)⟩

/-- Sharp proper-time cutoff `s ≥ 1/Λ²`. -/
noncomputable def sharp (Λ : ℝ) : ℝ → ℝ := indicator (Ioi (1 / Λ ^ 2)) 1

private lemma sharp_div (Λ : ℝ) :
    (fun s => sharp Λ s / s ^ 2) = indicator (Ioi (1 / Λ ^ 2)) (fun s : ℝ => s ^ (-2 : ℝ)) := by
  funext s; unfold sharp
  by_cases h : s ∈ Ioi (1 / Λ ^ 2)
  · have h0 : (0 : ℝ) ≤ 1 / Λ ^ 2 := by positivity
    have hs : 0 < s := h0.trans_lt h
    rw [indicator_of_mem h, indicator_of_mem h, rpow_neg hs.le]
    norm_num
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_div]

theorem sharp_integrable {Λ : ℝ} (hΛ : 0 < Λ) :
    IntegrableOn (fun s => sharp Λ s / s ^ 2) (Ioi 0) := by
  rw [sharp_div]
  exact ((integrableOn_Ioi_rpow_of_lt (by norm_num) (by positivity)).integrable_indicator
    measurableSet_Ioi).integrableOn

theorem moment_sharp {Λ : ℝ} (hΛ : 0 < Λ) : moment (sharp Λ) = Λ ^ 2 := by
  have h0 : (0 : ℝ) < 1 / Λ ^ 2 := by positivity
  unfold moment
  rw [sharp_div, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_right.mpr h0.le,
    integral_Ioi_rpow_of_lt (by norm_num) h0]
  norm_num [rpow_neg_one]

/-- For the sharp cutoff and no gap, `newtonG` is the constant of `InducedNewtonConstant` with
`1/12` per component. -/
theorem newtonG_sharp {n Λ : ℝ} (hn : 0 < n) (hΛ : 0 < Λ) :
    newtonG (sharp Λ) n 0 = InducedNewtonConstant.inducedG (n / 12) Λ := by
  rw [newtonG_eq, gapMoment_zero, moment_sharp hΛ]; unfold InducedNewtonConstant.inducedG
  field_simp; ring

/-- `ADWMechanism.critical_coupling` counts two-component fermions. -/
theorem criticalG_two_component {N Λ : ℝ} (hN : 0 < N) (hΛ : 0 < Λ) :
    criticalG (2 * N) (moment (sharp Λ)) = ADWMechanism.critical_coupling Λ N := by
  rw [moment_sharp hΛ]; unfold criticalG ADWMechanism.critical_coupling; field_simp; ring

/-- `N` Dirac fields have half the critical coupling of `N` two-component fermions. -/
theorem criticalG_dirac {N Λ : ℝ} (hN : 0 < N) (hΛ : 0 < Λ) :
    criticalG (4 * N) (moment (sharp Λ)) = 4 * π ^ 2 / (N * Λ ^ 2) := by
  rw [moment_sharp hΛ]; unfold criticalG; field_simp; ring

/-- For `N` Dirac fields, counted alike in both constants, the ratio is `3/(2π)`. -/
theorem inducedG_dirac_eq_ratio {N Λ : ℝ} (hN : 0 < N) (hΛ : 0 < Λ) :
    InducedNewtonConstant.inducedG (InducedNewtonConstant.strK1Dirac N) Λ
      = 3 / (2 * π) * ADWMechanism.critical_coupling Λ (2 * N) := by
  have h := newtonG_zero_eq (sharp Λ) (4 * N)
  rwa [newtonG_sharp (by positivity) hΛ, show 4 * N = 2 * (2 * N) by ring,
    criticalG_two_component (by positivity) hΛ,
    show 2 * (2 * N) / 12 = InducedNewtonConstant.strK1Dirac N by
      rw [InducedNewtonConstant.strK1Dirac_eq]; ring] at h

end SKEFTHawking.CondensationGravityRatio
