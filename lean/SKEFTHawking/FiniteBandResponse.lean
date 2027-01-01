import SKEFTHawking.FiniteBandSpectrum

/-!
# Response of a mode coupled to a flat band: a Markov error uniform in time

The mode of `FiniteBandSpectrum` is coupled with amplitude decay rate `γ` (its energy decays at
`2γ`) to a bath with a flat band of half width `W`. This file compares its response `g(t)` with the
exponential decay `exp(-γ|t|)`. The model is that of Friedrichs and of Weisskopf and Wigner
(attributions given from memory). No novelty is claimed. This file starts from the memory equation
below. `OscillatorBath.lean` eliminates a bath of finitely many modes from its equations of motion
(`IsAmplitude.hasDerivAt_mode`) and bounds the distance of a finite, equally spaced bath from the
response treated here (`norm_flatBath_sub_exp_le`).

Main results, for all `γ, W > 0`. The condition `γ ≤ W` is not needed, but for `γ/W ≥ π/2` the bound
says no more than the trivial bound 2. The constant `4/π` is not claimed to be sharp for the
response.

* `norm_integral_sub_cauchy_le`, `abs_real_sub_cauchy_le`: any probability law that contains the
  band density is within `(4/π) γ/W` of the Lorentzian law on test functions of modulus at most one,
  and within `(2/π) γ/W` on sets;
* `norm_cavityResponse_sub_exp_le`: `|g(t) - exp(-γ|t|)| ≤ (4/π) γ/W` at every time;
* `tendsto_cavityResponse_sub_cos`, `two_boundWeight_le_of_eventually_le`: at late times the
  response is `2 Z cos(ω_b t)`, so no constant that bounds the error at all late times is below
  `2 Z`. For `W ≫ γ` this floor is exponentially small in `W/γ` (a remark);
* `hasDerivAt_cavityResponse`, `eq_cavityResponse_of_memory_equation`: `g` solves, and is the only
  solution of, `g'(t) = -∫₀ᵗ K(t - s) g(s) ds`, `g(0) = 1`, for `t ≥ 0`, with
  `K(t) = (2γ/π) sin(Wt)/t`;
* `norm_memory_solution_sub_exp_le`: the estimate for any solution of that equation.

Outside the band the Lorentzian has mass `(2/π) arctan (γ/W)`. Inside, it exceeds the band density
only where `W² - ω² < (γ/π)²`, and the mass of that excess is at most what remains between
`(2/π) arctan (γ/W)` and `(2/π) γ/W`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

namespace SKEFTHawking.FiniteBand

/-! ### Comparing two probability laws through a common part -/

section CommonPart

variable {μ lam ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure lam]

lemma isFiniteMeasure_common (h : ν ≤ μ) : IsFiniteMeasure ν := isFiniteMeasure_of_le μ h

lemma real_sub_common (h : ν ≤ μ) (s : Set ℝ) :
    0 ≤ μ.real s - ν.real s ∧ μ.real s - ν.real s ≤ 1 - ν.real univ := by
  have := isFiniteMeasure_common h
  have h1 : (μ - ν) + ν = μ := Measure.sub_add_cancel_of_le h
  have h2 : ∀ t : Set ℝ, μ.real t = (μ - ν).real t + ν.real t := fun t => by
    conv_lhs => rw [← h1]
    exact measureReal_add_apply
  have h3 := h2 univ
  rw [probReal_univ] at h3
  rw [h2 s, h3]
  have h4 : (μ - ν).real s ≤ (μ - ν).real univ := measureReal_mono (subset_univ s)
  have h5 : 0 ≤ (μ - ν).real s := measureReal_nonneg
  constructor <;> linarith

lemma norm_integral_sub_common (h : ν ≤ μ) {g : ℝ → ℂ} (hg : Measurable g)
    (h1 : ∀ ω, ‖g ω‖ ≤ 1) : ‖∫ ω, g ω ∂μ - ∫ ω, g ω ∂ν‖ ≤ 1 - ν.real univ := by
  have := isFiniteMeasure_common h
  have e : (μ - ν) + ν = μ := Measure.sub_add_cancel_of_le h
  have hi : ∀ ρ : Measure ℝ, IsFiniteMeasure ρ → Integrable g ρ := fun ρ _ =>
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ h1)
  have e2 : ∫ ω, g ω ∂μ = ∫ ω, g ω ∂(μ - ν) + ∫ ω, g ω ∂ν := by
    conv_lhs => rw [← e]
    exact integral_add_measure (hi _ inferInstance) (hi _ inferInstance)
  have e3 : μ.real univ = (μ - ν).real univ + ν.real univ := by
    conv_lhs => rw [← e]
    exact measureReal_add_apply
  rw [probReal_univ] at e3
  rw [e2, add_sub_cancel_right]
  have := norm_integral_le_of_norm_le_const (μ := μ - ν) (ae_of_all _ h1)
  linarith

/-- Two probability laws with a common part `ν` give, for every test function bounded by one,
expectations that differ by at most twice the mass missing from `ν`. -/
lemma norm_integral_sub_le_common (h : ν ≤ μ) (h' : ν ≤ lam) {g : ℝ → ℂ} (hg : Measurable g)
    (h1 : ∀ ω, ‖g ω‖ ≤ 1) :
    ‖∫ ω, g ω ∂μ - ∫ ω, g ω ∂lam‖ ≤ 2 * (1 - ν.real univ) := by
  have e1 := norm_integral_sub_common h hg h1
  have e2 := norm_integral_sub_common h' hg h1
  have e3 := norm_sub_le (∫ ω, g ω ∂μ - ∫ ω, g ω ∂ν) (∫ ω, g ω ∂lam - ∫ ω, g ω ∂ν)
  rw [sub_sub_sub_cancel_right] at e3
  linarith

end CommonPart

/-! ### The Lorentzian and the band density -/

/-- The Lorentzian density `(γ/π) / (ω² + γ²)`. -/
noncomputable def lorentzDensity (γ ω : ℝ) : ℝ := γ / Real.pi / (ω ^ 2 + γ ^ 2)

lemma lorentzDensity_nonneg {γ : ℝ} (hγ : 0 < γ) (ω : ℝ) : 0 ≤ lorentzDensity γ ω := by
  have := Real.pi_pos
  rw [lorentzDensity]
  positivity

lemma lorentzDensity_eq {γ : ℝ} (hγ : 0 < γ) :
    lorentzDensity γ = cauchyPDFReal 0 γ.toNNReal := by
  ext ω
  rw [lorentzDensity, cauchyPDFReal_def, Real.coe_toNNReal _ hγ.le, sub_zero]
  field_simp

lemma integrable_lorentzDensity {γ : ℝ} (hγ : 0 < γ) : Integrable (lorentzDensity γ) := by
  rw [lorentzDensity_eq hγ]
  exact integrable_cauchyPDFReal 0

lemma cauchyMeasure_eq {γ : ℝ} (hγ : 0 < γ) : cauchyMeasure 0 γ.toNNReal
    = volume.withDensity fun ω => ENNReal.ofReal (lorentzDensity γ ω) := by
  rw [cauchyMeasure_of_scale_ne_zero 0 (by simpa using hγ), lorentzDensity_eq hγ]
  rfl

/-- `arctan x ≤ x - x³ / (3 (1 + x²))` for `x ≥ 0`, with no upper limit on `x`. -/
lemma arctan_le_sub_cube {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / (3 * (1 + x ^ 2)) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y - y ^ 3 / (3 * (1 + y ^ 2)) - Real.arctan y)
      (2 * y ^ 4 / (3 * (1 + y ^ 2) ^ 2)) y := by
    intro y
    have h0 : 3 * (1 + y ^ 2) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => 3 * (1 + y ^ 2)) (3 * (2 * y)) y := by
      simpa using ((hasDerivAt_pow 2 y).const_add 1).const_mul 3
    have h2 : HasDerivAt (fun y : ℝ => y - y ^ 3 / (3 * (1 + y ^ 2)) - Real.arctan y)
        (1 - (((3 : ℕ) : ℝ) * y ^ (3 - 1) * (3 * (1 + y ^ 2)) - y ^ 3 * (3 * (2 * y)))
          / (3 * (1 + y ^ 2)) ^ 2 - 1 / (1 + y ^ 2)) y :=
      ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div h1 h0)).sub (Real.hasDerivAt_arctan y)
    have h3 : 1 + y ^ 2 ≠ 0 := by positivity
    have h4 : 1 - (((3 : ℕ) : ℝ) * y ^ (3 - 1) * (3 * (1 + y ^ 2)) - y ^ 3 * (3 * (2 * y)))
          / (3 * (1 + y ^ 2)) ^ 2 - 1 / (1 + y ^ 2) = 2 * y ^ 4 / (3 * (1 + y ^ 2) ^ 2) := by
      push_cast
      field_simp
      ring
    rwa [h4] at h2
  have hm : Monotone fun y : ℝ => y - y ^ 3 / (3 * (1 + y ^ 2)) - Real.arctan y :=
    monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => by
      rw [(hd y).deriv]
      positivity
  have h := hm hx
  simp at h
  linarith

lemma sq_le_sinh_sq (t : ℝ) : t ^ 2 ≤ Real.sinh t ^ 2 := by
  rcases le_total 0 t with h | h
  · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) 2
  · have h1 := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
    rw [Real.sinh_neg] at h1
    nlinarith

/-- `log² ((W + ω)/(W - ω)) ≤ 4 ω² / (W² - ω²)` inside the band. -/
lemma log_ratio_sq_le {W ω : ℝ} (hω : ω ∈ Ioo (-W) W) :
    Real.log ((W + ω) / (W - ω)) ^ 2 ≤ 4 * ω ^ 2 / (W ^ 2 - ω ^ 2) := by
  have h1 : 0 < W + ω := by linarith [hω.1]
  have h2 : 0 < W - ω := by linarith [hω.2]
  set y := (W + ω) / (W - ω) with hy
  have hy0 : 0 < y := div_pos h1 h2
  have h3 := sq_le_sinh_sq (Real.log y / 2)
  have h4 : Real.sinh (Real.log y / 2) ^ 2 = (y + y⁻¹ - 2) / 4 := by
    have hE : Real.exp (Real.log y / 2) ^ 2 = y := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log hy0]
    have hE' : Real.exp (-(Real.log y / 2)) ^ 2 = y⁻¹ := by
      rw [Real.exp_neg, inv_pow, hE]
    have hI : Real.exp (Real.log y / 2) * Real.exp (-(Real.log y / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [Real.sinh_eq]
    linear_combination hE / 4 + hE' / 4 - hI / 2
  have h5 : (y + y⁻¹ - 2) / 4 = ω ^ 2 / (W ^ 2 - ω ^ 2) := by
    have h6 : W ^ 2 - ω ^ 2 = (W - ω) * (W + ω) := by ring
    rw [hy, inv_div, h6]
    field_simp
    ring
  rw [h4, h5] at h3
  calc _ = 4 * (Real.log y / 2) ^ 2 := by ring
    _ ≤ 4 * (ω ^ 2 / (W ^ 2 - ω ^ 2)) := by linarith
    _ = _ := by ring

/-- Away from the band edges the Lorentzian lies below the band density. -/
lemma lorentz_le_band {γ W ω : ℝ} (hγ : 0 < γ) (hω : ω ∈ Ioo (-W) W)
    (h : (γ / Real.pi) ^ 2 ≤ W ^ 2 - ω ^ 2) : lorentzDensity γ ω ≤ bandDensity γ W ω := by
  have hpi := Real.pi_pos
  have hk : 0 < γ / Real.pi := div_pos hγ hpi
  have h1 : 0 < W + ω := by linarith [hω.1]
  have h2 : 0 < W - ω := by linarith [hω.2]
  have hd : 0 < W ^ 2 - ω ^ 2 := lt_of_lt_of_le (by positivity) h
  rw [bandDensity, indicator_of_mem hω, lorentzDensity]
  set L := Real.log ((W + ω) / (W - ω)) with hL
  have hS : bandShift γ W ω = γ / Real.pi * L := rfl
  have h3 : bandShift γ W ω ^ 2 ≤ (2 * ω) ^ 2 := by
    have h4 := log_ratio_sq_le hω
    rw [le_div_iff₀ hd] at h4
    have h5 := mul_le_mul_of_nonneg_left h (sq_nonneg L)
    rw [hS, mul_pow]
    nlinarith
  have hsign : 0 ≤ bandShift γ W ω * ω := by
    rw [hS]
    rcases le_total 0 ω with h0 | h0
    · have : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ h2]; linarith)
      positivity
    · have : L ≤ 0 := Real.log_nonpos (by positivity) (by rw [div_le_iff₀ h2]; linarith)
      have h6 := mul_nonneg_of_nonpos_of_nonpos this h0
      calc (0 : ℝ) ≤ γ / Real.pi * (L * ω) := by positivity
        _ = _ := by ring
  have h7 : (ω - bandShift γ W ω) ^ 2 ≤ ω ^ 2 := by
    have h8 := sq_le_sq.mp h3
    have h9 : bandShift γ W ω * ω = |bandShift γ W ω| * |ω| := by
      rw [← abs_mul, abs_of_nonneg hsign]
    have h10 : |2 * ω| = 2 * |ω| := by rw [abs_mul, abs_two]
    rw [h10] at h8
    have h11 := mul_le_mul_of_nonneg_left h8 (abs_nonneg (bandShift γ W ω))
    have h12 := sq_abs (bandShift γ W ω)
    nlinarith
  gcongr

lemma integral_lorentz_band {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    ∫ ω in Ioo (-W) W, lorentzDensity γ ω = 1 - 2 / Real.pi * Real.arctan (γ / W) := by
  have hpi := Real.pi_pos
  have hd : ∀ ω ∈ uIcc (-W) W, HasDerivAt (fun ω : ℝ => 1 / Real.pi * Real.arctan (ω / γ))
      (lorentzDensity γ ω) ω := by
    intro ω _
    have h1 : HasDerivAt (fun ω : ℝ => 1 / Real.pi * Real.arctan (ω / γ))
        (1 / Real.pi * (1 / (1 + (ω / γ) ^ 2) * (1 / γ))) ω :=
      (((hasDerivAt_id ω).div_const γ).arctan).const_mul _
    have h2 : 1 / Real.pi * (1 / (1 + (ω / γ) ^ 2) * (1 / γ)) = lorentzDensity γ ω := by
      rw [lorentzDensity]
      have : γ ^ 2 + ω ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    rwa [h2] at h1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (integrable_lorentzDensity hγ).intervalIntegrable, neg_div, Real.arctan_neg]
  have h3 := Real.arctan_inv_of_pos (div_pos hγ hW)
  rw [inv_div] at h3
  rw [h3]
  field_simp
  ring

/-- The bound on the Lorentzian next to the band edges. -/
noncomputable def edgeHeight (γ W : ℝ) : ℝ :=
  γ / Real.pi / (W ^ 2 + γ ^ 2 - (γ / Real.pi) ^ 2)

lemma edgeHeight_den_pos {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    0 < W ^ 2 + γ ^ 2 - (γ / Real.pi) ^ 2 := by
  have h3 := Real.pi_gt_three
  have h1 : γ / Real.pi ≤ γ := div_le_self hγ.le (by linarith)
  have h2 : (γ / Real.pi) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith [sq_pos_of_pos hW]

/-- Pointwise lower bound of the common density by the Lorentzian on the band minus a constant
next to the two edges. -/
lemma common_lower {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) (ω : ℝ) :
    (Ioo (-W) W).indicator (lorentzDensity γ) ω
      - (Ioo (W - (γ / Real.pi) ^ 2 / W) W).indicator (fun _ => edgeHeight γ W) ω
      - (Ioo (-W) (-W + (γ / Real.pi) ^ 2 / W)).indicator (fun _ => edgeHeight γ W) ω
      ≤ min (lorentzDensity γ ω) (bandDensity γ W ω) := by
  have hpi := Real.pi_pos
  have hden := edgeHeight_den_pos hγ hW
  have hc : 0 ≤ edgeHeight γ W := by rw [edgeHeight]; positivity
  have hl := lorentzDensity_nonneg hγ ω
  have hb := bandDensity_nonneg (W := W) hγ ω
  have i1 : 0 ≤ (Ioo (W - (γ / Real.pi) ^ 2 / W) W).indicator (fun _ => edgeHeight γ W) ω :=
    indicator_nonneg (fun _ _ => hc) ω
  have i2 : 0 ≤ (Ioo (-W) (-W + (γ / Real.pi) ^ 2 / W)).indicator
      (fun _ => edgeHeight γ W) ω := indicator_nonneg (fun _ _ => hc) ω
  have hm : 0 ≤ min (lorentzDensity γ ω) (bandDensity γ W ω) := le_min hl hb
  by_cases hω : ω ∈ Ioo (-W) W
  · rw [indicator_of_mem hω]
    by_cases h : (γ / Real.pi) ^ 2 ≤ W ^ 2 - ω ^ 2
    · rw [min_eq_left (lorentz_le_band hγ hω h)]
      linarith
    · push Not at h
      have hle : lorentzDensity γ ω ≤ edgeHeight γ W := by
        rw [lorentzDensity, edgeHeight]
        gcongr
        linarith
      rcases le_total 0 ω with h0 | h0
      · have hmem : ω ∈ Ioo (W - (γ / Real.pi) ^ 2 / W) W := by
          refine ⟨?_, hω.2⟩
          have : W - ω < (γ / Real.pi) ^ 2 / W := by
            rw [lt_div_iff₀ hW]
            nlinarith [hω.2]
          linarith
        rw [indicator_of_mem hmem]
        linarith
      · have hmem : ω ∈ Ioo (-W) (-W + (γ / Real.pi) ^ 2 / W) := by
          refine ⟨hω.1, ?_⟩
          have : W + ω < (γ / Real.pi) ^ 2 / W := by
            rw [lt_div_iff₀ hW]
            nlinarith [hω.1]
          linarith
        rw [indicator_of_mem hmem]
        linarith
  · rw [indicator_of_notMem hω]
    linarith

/-- The mass missing from the common part of the Lorentzian and the band density is at most
`(2/π) γ/W`. The excess of the Lorentzian next to the edges is paid for by the gap between
`arctan (γ/W)` and `γ/W`. -/
lemma missing_mass_le {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    1 - ∫ ω, min (lorentzDensity γ ω) (bandDensity γ W ω) ≤ 2 / Real.pi * (γ / W) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set d := (γ / Real.pi) ^ 2 / W with hd
  have hd0 : 0 < d := by positivity
  have hden := edgeHeight_den_pos hγ hW
  have j0 : Integrable ((Ioo (-W) W).indicator (lorentzDensity γ)) :=
    (integrable_lorentzDensity hγ).indicator measurableSet_Ioo
  have j1 : Integrable ((Ioo (W - d) W).indicator fun _ : ℝ => edgeHeight γ W) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))
  have j2 : Integrable ((Ioo (-W) (-W + d)).indicator fun _ : ℝ => edgeHeight γ W) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))
  have v1 : ∫ ω, (Ioo (W - d) W).indicator (fun _ : ℝ => edgeHeight γ W) ω
      = d * edgeHeight γ W := by
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
      sub_sub_cancel, max_eq_left hd0.le]
  have v2 : ∫ ω, (Ioo (-W) (-W + d)).indicator (fun _ : ℝ => edgeHeight γ W) ω
      = d * edgeHeight γ W := by
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
      add_sub_cancel_left, max_eq_left hd0.le]
  have hmono := integral_mono ((j0.sub j1).sub j2)
    ((integrable_lorentzDensity hγ).inf (integrable_bandDensity (W := W) hγ))
    (common_lower hγ hW)
  have hsplit : ∫ ω, (((Ioo (-W) W).indicator (lorentzDensity γ)
      - (Ioo (W - d) W).indicator (fun _ : ℝ => edgeHeight γ W))
      - (Ioo (-W) (-W + d)).indicator (fun _ : ℝ => edgeHeight γ W)) ω
      = (1 - 2 / Real.pi * Real.arctan (γ / W)) - d * edgeHeight γ W - d * edgeHeight γ W := by
    rw [integral_sub' (j0.sub j1) j2, integral_sub' j0 j1, v1, v2,
      integral_indicator measurableSet_Ioo, integral_lorentz_band hγ hW]
  rw [hsplit] at hmono
  have hmin : ∫ ω, (lorentzDensity γ ⊓ bandDensity γ W) ω
      = ∫ ω, min (lorentzDensity γ ω) (bandDensity γ W ω) := rfl
  rw [hmin] at hmono
  -- the scalar inequality
  set x := γ / W with hx
  have hx0 : 0 < x := div_pos hγ hW
  have h1 := arctan_le_sub_cube hx0.le
  have h2 : Real.pi * (d * edgeHeight γ W)
      = x ^ 3 / (Real.pi ^ 2 + (Real.pi ^ 2 - 1) * x ^ 2) := by
    have h3 : Real.pi ^ 2 + (Real.pi ^ 2 - 1) * x ^ 2
        = Real.pi ^ 2 / W ^ 2 * (W ^ 2 + γ ^ 2 - (γ / Real.pi) ^ 2) := by
      rw [hx]
      field_simp
      ring
    rw [h3, hd, edgeHeight, hx]
    field_simp
  have h4 : x ^ 3 / (Real.pi ^ 2 + (Real.pi ^ 2 - 1) * x ^ 2) ≤ x ^ 3 / (3 * (1 + x ^ 2)) := by
    gcongr
    nlinarith [sq_nonneg x, mul_self_nonneg (Real.pi - 3),
      mul_nonneg (sq_nonneg x) (by nlinarith : (0 : ℝ) ≤ Real.pi ^ 2 - 4)]
  have h5 : Real.arctan x + Real.pi * (d * edgeHeight γ W) ≤ x := by
    rw [h2]
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 / Real.pi)
  have h7 : 2 / Real.pi * (Real.arctan x + Real.pi * (d * edgeHeight γ W))
      = 2 / Real.pi * Real.arctan x + 2 * (d * edgeHeight γ W) := by
    field_simp
  linarith

/-! ### The total variation estimate -/

/-- The common part of the Lorentzian law and the band density. -/
noncomputable def commonMeasure (γ W : ℝ) : Measure ℝ :=
  volume.withDensity fun ω => ENNReal.ofReal (min (lorentzDensity γ ω) (bandDensity γ W ω))

lemma commonMeasure_missing {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    1 - (commonMeasure γ W).real univ ≤ 2 / Real.pi * (γ / W) := by
  have hi : Integrable fun ω => min (lorentzDensity γ ω) (bandDensity γ W ω) :=
    (integrable_lorentzDensity hγ).inf (integrable_bandDensity (W := W) hγ)
  have h0 : ∀ ω, 0 ≤ min (lorentzDensity γ ω) (bandDensity γ W ω) := fun ω =>
    le_min (lorentzDensity_nonneg hγ ω) (bandDensity_nonneg hγ ω)
  have h : (commonMeasure γ W).real univ
      = ∫ ω, min (lorentzDensity γ ω) (bandDensity γ W ω) := by
    rw [commonMeasure, measureReal_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0),
      ENNReal.toReal_ofReal (integral_nonneg h0)]
  rw [h]
  exact missing_mass_le hγ hW

lemma commonMeasure_le_cauchy {γ : ℝ} (hγ : 0 < γ) (W : ℝ) :
    commonMeasure γ W ≤ cauchyMeasure 0 γ.toNNReal := by
  rw [cauchyMeasure_eq hγ]
  exact withDensity_mono (ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal (min_le_left _ _))

lemma commonMeasure_le_of_band_le {γ W : ℝ} {μ : Measure ℝ}
    (hμ : volume.withDensity (fun ω => ENNReal.ofReal (bandDensity γ W ω)) ≤ μ) :
    commonMeasure γ W ≤ μ :=
  (withDensity_mono (ae_of_all _ fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _))).trans hμ

/-- **Total variation estimate, dual form.** Let `μ` be any probability law on the frequency axis
that contains the flat-band density `ρ` on `(-W, W)`; the rest of its mass may sit anywhere. For
every test function of modulus at most one, its expectation under `μ` and under the Lorentzian law
of half width `γ` differ by at most `(4/π) γ/W`. No relation between `γ` and `W` is assumed. -/
theorem norm_integral_sub_cauchy_le {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {μ : Measure ℝ}
    [IsProbabilityMeasure μ]
    (hμ : volume.withDensity (fun ω => ENNReal.ofReal (bandDensity γ W ω)) ≤ μ) {g : ℝ → ℂ}
    (hg : Measurable g) (h1 : ∀ ω, ‖g ω‖ ≤ 1) :
    ‖∫ ω, g ω ∂μ - ∫ ω, g ω ∂cauchyMeasure 0 γ.toNNReal‖ ≤ 4 / Real.pi * (γ / W) := by
  have h := norm_integral_sub_le_common (commonMeasure_le_of_band_le hμ)
    (commonMeasure_le_cauchy hγ W) hg h1
  have h2 := commonMeasure_missing hγ hW
  calc _ ≤ 2 * (1 - (commonMeasure γ W).real univ) := h
    _ ≤ 2 * (2 / Real.pi * (γ / W)) := by linarith
    _ = _ := by ring

/-- **Total variation estimate, on sets.** Under the same hypotheses the probabilities that `μ`
and the Lorentzian law give to any set of frequencies differ by at most `(2/π) γ/W`. -/
theorem abs_real_sub_cauchy_le {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {μ : Measure ℝ}
    [IsProbabilityMeasure μ]
    (hμ : volume.withDensity (fun ω => ENNReal.ofReal (bandDensity γ W ω)) ≤ μ) (s : Set ℝ) :
    |μ.real s - (cauchyMeasure 0 γ.toNNReal).real s| ≤ 2 / Real.pi * (γ / W) := by
  have h1 := real_sub_common (commonMeasure_le_of_band_le hμ) s
  have h2 := real_sub_common (commonMeasure_le_cauchy hγ W) s
  have h3 := commonMeasure_missing hγ hW
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma band_le_modeMeasure (γ W : ℝ) :
    volume.withDensity (fun ω => ENNReal.ofReal (bandDensity γ W ω)) ≤ modeMeasure γ W := by
  rw [modeMeasure]
  exact Measure.le_add_right le_rfl

/-! ### The response of the mode -/

/-- The plane wave `ω ↦ exp(-i ω t)`. -/
noncomputable def phase (t ω : ℝ) : ℂ := Complex.exp (((-(ω * t) : ℝ) : ℂ) * Complex.I)

lemma norm_phase (t ω : ℝ) : ‖phase t ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma continuous_phase (t : ℝ) : Continuous (phase t) := by
  unfold phase
  fun_prop

/-- The response `g(t) = ∫ exp(-i ω t) dμ₀(ω)` of the coupled mode: the Fourier transform of its
spectral measure `modeMeasure`. -/
noncomputable def cavityResponse (γ W t : ℝ) : ℂ := ∫ ω, phase t ω ∂modeMeasure γ W

lemma fourier_exp_neg_abs {γ : ℝ} (hγ : 0 < γ) (w : ℝ) :
    FourierTransform.fourier (fun v : ℝ => ((Real.exp (-(γ * |v|)) : ℝ) : ℂ)) w
      = ((2 * Real.pi * lorentzDensity γ (2 * Real.pi * w) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set a : ℂ := γ - ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I with ha
  set b : ℂ := -γ - ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I with hb
  have hare : a.re = γ := by simp [ha]
  have hbre : b.re = -γ := by simp [hb]
  have e1 : ∀ v ∈ Iic (0 : ℝ), Complex.exp (((-2 * Real.pi * v * w : ℝ) : ℂ) * Complex.I)
      • ((Real.exp (-(γ * |v|)) : ℝ) : ℂ) = Complex.exp (a * v) := by
    intro v hv
    rw [abs_of_nonpos hv, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add, ha]
    congr 1
    push_cast
    ring
  have e2 : ∀ v ∈ Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * v * w : ℝ) : ℂ) * Complex.I)
      • ((Real.exp (-(γ * |v|)) : ℝ) : ℂ) = Complex.exp (b * v) := by
    intro v hv
    rw [abs_of_pos hv, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add, hb]
    congr 1
    push_cast
    ring
  have i1 := (integrableOn_exp_mul_complex_Iic (by rw [hare]; exact hγ) 0).congr_fun
    (fun v hv => (e1 v hv).symm) measurableSet_Iic
  have i2 := (integrableOn_exp_mul_complex_Ioi (by rw [hbre]; linarith) 0).congr_fun
    (fun v hv => (e2 v hv).symm) measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi i1 i2, setIntegral_congr_fun measurableSet_Iic e1,
    setIntegral_congr_fun measurableSet_Ioi e2,
    integral_exp_mul_complex_Iic (by rw [hare]; exact hγ),
    integral_exp_mul_complex_Ioi (by rw [hbre]; linarith)]
  have ha0 : a ≠ 0 := fun h => by rw [h] at hare; simp at hare; linarith
  have hb0 : b ≠ 0 := fun h => by rw [h] at hbre; simp at hbre; linarith
  have hab : a * b = -(((2 * Real.pi * w : ℝ) : ℂ) ^ 2 + (γ : ℂ) ^ 2) := by
    rw [ha, hb]
    linear_combination ((2 * Real.pi * w : ℝ) : ℂ) ^ 2 * Complex.I_sq
  have hq : ((2 * Real.pi * w : ℝ) : ℂ) ^ 2 + (γ : ℂ) ^ 2 ≠ 0 := by
    intro h
    rw [h, neg_zero] at hab
    exact mul_ne_zero ha0 hb0 hab
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hsum : 1 / a + -1 / b = (b - a) / (a * b) := by
    field_simp
    ring
  rw [hsum, hab, lorentzDensity]
  have hba : b - a = -(2 * γ) := by rw [ha, hb]; ring
  rw [hba, neg_div_neg_eq]
  have hreal : 2 * γ / ((2 * Real.pi * w) ^ 2 + γ ^ 2)
      = 2 * Real.pi * (γ / Real.pi / ((2 * Real.pi * w) ^ 2 + γ ^ 2)) := by
    have := Real.pi_pos
    field_simp
  exact_mod_cast hreal

/-- The characteristic function of the Lorentzian (Cauchy) law: `∫ exp(-iωt) dL_γ = exp(-γ|t|)`.
It is obtained by Fourier inversion. -/
theorem integral_phase_cauchy {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    ∫ ω, phase t ω ∂cauchyMeasure 0 γ.toNNReal = ((Real.exp (-(γ * |t|)) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set f : ℝ → ℂ := fun v => ((Real.exp (-(γ * |v|)) : ℝ) : ℂ) with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hF : FourierTransform.fourier f
      = fun w : ℝ => ((2 * Real.pi * lorentzDensity γ (2 * Real.pi * w) : ℝ) : ℂ) :=
    funext fun w => fourier_exp_neg_abs hγ w
  have hfi : Integrable f := by
    have i1 : IntegrableOn f (Iic 0) :=
      (integrableOn_exp_mul_complex_Iic (a := (γ : ℂ)) (by simpa using hγ) 0).congr_fun
        (fun v hv => by
          simp only [hf]
          rw [abs_of_nonpos hv, Complex.ofReal_exp]
          congr 1
          push_cast
          ring) measurableSet_Iic
    have i2 : IntegrableOn f (Ioi 0) :=
      (integrableOn_exp_mul_complex_Ioi (a := (-γ : ℂ)) (by simpa using hγ) 0).congr_fun
        (fun v hv => by
          simp only [hf]
          rw [abs_of_pos hv, Complex.ofReal_exp]
          congr 1
          push_cast
          ring) measurableSet_Ioi
    have i3 := i1.union i2
    rwa [Iic_union_Ioi, integrableOn_univ] at i3
  have hFi : Integrable (FourierTransform.fourier f) := by
    rw [hF]
    exact (((integrable_lorentzDensity hγ).comp_mul_left' h2pi.ne').const_mul _).ofReal
  have hinv := congrFun (hfc.fourierInv_fourier_eq hfi hFi) (-t)
  rw [hF, Real.fourierInv_eq'] at hinv
  rw [cauchyMeasure_eq hγ, integral_withDensity_eq_integral_toReal_smul
    (by rw [lorentzDensity_eq hγ]; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hft : f (-t) = ((Real.exp (-(γ * |t|)) : ℝ) : ℂ) := by rw [hf]; simp only [abs_neg]
  rw [← hft, ← hinv]
  have hcv := Measure.integral_comp_mul_left
    (fun ω : ℝ => (ENNReal.ofReal (lorentzDensity γ ω)).toReal • phase t ω) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr h2pi)] at hcv
  have hcv2 : ∫ ω, (ENNReal.ofReal (lorentzDensity γ ω)).toReal • phase t ω
      = (2 * Real.pi) • ∫ v, (ENNReal.ofReal (lorentzDensity γ (2 * Real.pi * v))).toReal
        • phase t (2 * Real.pi * v) := by
    rw [hcv, smul_smul, mul_inv_cancel₀ h2pi.ne', one_smul]
  rw [hcv2, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (lorentzDensity_nonneg hγ _), smul_smul, phase, Complex.real_smul,
    smul_eq_mul, mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- **The finite-band response is exponential up to `(4/π) γ/W`, at every time.** For a mode
coupled with amplitude decay rate `γ` to a bath with a flat band of half width `W`, the response
differs from the exponential decay `exp(-γ|t|)` by at most `(4/π) γ/W`, uniformly in `t`. The
condition `γ ≤ W` is not needed; for `γ/W ≥ π/2` the bound is no better than the trivial one. -/
theorem norm_cavityResponse_sub_exp_le {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) (t : ℝ) :
    ‖cavityResponse γ W t - ((Real.exp (-(γ * |t|)) : ℝ) : ℂ)‖ ≤ 4 / Real.pi * (γ / W) := by
  have := isProbabilityMeasure_modeMeasure hγ hW
  rw [cavityResponse, ← integral_phase_cauchy hγ t]
  exact norm_integral_sub_cauchy_le hγ hW (band_le_modeMeasure γ W)
    (continuous_phase t).measurable fun ω => (norm_phase t ω).le

/-! ### Late times: the bound states do not decay -/

lemma phase_add_neg (t b : ℝ) :
    phase t b + phase t (-b) = 2 * ((Real.cos (b * t) : ℝ) : ℂ) := by
  rw [phase, phase, Complex.ofReal_cos, Complex.cos]
  have e1 : ((-(-b * t) : ℝ) : ℂ) * Complex.I = ((b * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e2 : ((-(b * t) : ℝ) : ℂ) * Complex.I = -((b * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, e2]
  ring

/-- The response is a band contribution plus the undamped oscillation of the two bound states. -/
theorem cavityResponse_eq {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) (t : ℝ) :
    cavityResponse γ W t = (∫ ω, phase t ω * (bandDensity γ W ω : ℂ))
      + ((2 * boundWeight γ W * Real.cos (boundFrequency γ W * t) : ℝ) : ℂ) := by
  rw [cavityResponse, integral_modeMeasure hγ hW (continuous_phase t).measurable
    (C := 1) fun ω => (norm_phase t ω).le, phase_add_neg]
  congr 1
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
    · intro ω hω
      rw [bandDensity, indicator_of_notMem hω]
      simp
  · push_cast
    ring

/-- The band contribution dies out at late times (Riemann-Lebesgue). -/
lemma tendsto_band_part (γ W : ℝ) :
    Tendsto (fun t : ℝ => ∫ ω, phase t ω * (bandDensity γ W ω : ℂ)) atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  have h := Real.tendsto_integral_exp_smul_cocompact (fun ω => (bandDensity γ W ω : ℂ))
  have h2 : Tendsto (fun t : ℝ => t / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity)).mono_right atTop_le_cocompact
  refine (h.comp h2).congr fun t => ?_
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, phase]
  congr 3
  congr 1
  field_simp

/-- At late times the response is the undamped oscillation `2 Z cos(ω_b t)`. -/
theorem tendsto_cavityResponse_sub_cos {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    Tendsto (fun t : ℝ => cavityResponse γ W t
      - ((2 * boundWeight γ W * Real.cos (boundFrequency γ W * t) : ℝ) : ℂ)) atTop (𝓝 0) := by
  refine (tendsto_band_part γ W).congr fun t => ?_
  rw [cavityResponse_eq hγ hW, add_sub_cancel_right]

/-- **Late-time floor of the error.** Any constant that bounds the deviation from exponential
decay at all sufficiently late times is at least `2 Z`, twice the weight of a bound state. -/
theorem two_boundWeight_le_of_eventually_le {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {C : ℝ}
    (h : ∀ᶠ t in atTop, ‖cavityResponse γ W t - ((Real.exp (-(γ * |t|)) : ℝ) : ℂ)‖ ≤ C) :
    2 * boundWeight γ W ≤ C := by
  have hpi := Real.pi_pos
  have hb : 0 < boundFrequency γ W := hW.trans (boundFrequency_spec hγ hW).1
  have hZ := boundWeight_pos hγ hW
  have hseq : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi / boundFrequency γ W)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hexp : Tendsto (fun t : ℝ => ((Real.exp (-(γ * |t|)) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(γ * |t|))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_abs_atTop_atTop.const_mul_atTop hγ)
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp h1
  have h2 := ((tendsto_cavityResponse_sub_cos hγ hW).sub hexp).comp hseq
  have h3 : Tendsto (fun n : ℕ => cavityResponse γ W ((n : ℝ) * (2 * Real.pi / boundFrequency γ W))
      - ((Real.exp (-(γ * |(n : ℝ) * (2 * Real.pi / boundFrequency γ W)|)) : ℝ) : ℂ)) atTop
      (𝓝 ((2 * boundWeight γ W : ℝ) : ℂ)) := by
    have h4 := h2.add_const ((2 * boundWeight γ W : ℝ) : ℂ)
    rw [sub_zero, zero_add] at h4
    refine h4.congr fun n => ?_
    have h5 : Real.cos (boundFrequency γ W
        * ((n : ℝ) * (2 * Real.pi / boundFrequency γ W))) = 1 := by
      have : boundFrequency γ W * ((n : ℝ) * (2 * Real.pi / boundFrequency γ W))
          = n * (2 * Real.pi) := by field_simp
      rw [this, Real.cos_nat_mul_two_pi]
    simp only [Function.comp]
    rw [h5, mul_one]
    ring
  have h6 := le_of_tendsto h3.norm (hseq.eventually h)
  rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h6

/-- No bound on the deviation from exponential decay can vanish at late times. -/
theorem not_tendsto_zero_of_bound {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {ε : ℝ → ℝ}
    (h : ∀ᶠ t in atTop, ‖cavityResponse γ W t - ((Real.exp (-(γ * |t|)) : ℝ) : ℂ)‖ ≤ ε t) :
    ¬ Tendsto ε atTop (𝓝 0) := by
  intro h0
  have hZ := boundWeight_pos hγ hW
  have h1 := two_boundWeight_le_of_eventually_le hγ hW (C := boundWeight γ W)
    ((h.and (h0.eventually (gt_mem_nhds hZ))).mono fun t ht => ht.1.trans ht.2.le)
  linarith

/-! ### Laplace transforms of Fourier transforms of finite measures -/

section Laplace

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

lemma measurable_phase_uncurry : Measurable fun x : ℝ × ℝ => phase x.1 x.2 := by
  unfold phase
  fun_prop

lemma integrable_laplace_prod {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) {p : ℂ} (hp : 0 < p.re) :
    Integrable (Function.uncurry fun t ω : ℝ => Complex.exp (-p * t) * (f ω * phase t ω))
      ((volume.restrict (Ioi 0)).prod μ) := by
  have h1 : Integrable (fun t : ℝ => Complex.exp (-p * t)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hp) 0
  have h2 : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C hC
  refine (h1.mul_prod h2).mono ?_ (ae_of_all _ fun x => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    refine Measurable.mul (by fun_prop) ?_
    exact (hf.comp measurable_snd).mul measurable_phase_uncurry
  · simp only [Function.uncurry]
    rw [norm_mul, norm_mul, norm_mul, norm_phase, mul_one]

lemma laplace_phase {p : ℂ} (hp : 0 < p.re) (c : ℂ) (ω : ℝ) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-p * t) * (c * phase t ω) = c / (p + Complex.I * ω) := by
  have h : ∀ t : ℝ, Complex.exp (-p * t) * (c * phase t ω)
      = c * Complex.exp ((-p - Complex.I * ω) * t) := by
    intro t
    rw [phase, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hre : (-p - Complex.I * ω).re < 0 := by simpa using hp
  simp_rw [h]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hre]
  have e : -p - Complex.I * ω = -(p + Complex.I * ω) := by ring
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, e, neg_div_neg_eq, mul_one_div]

lemma laplace_fourier {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) {p : ℂ} (hp : 0 < p.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-p * t) * ∫ ω, f ω * phase t ω ∂μ) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Complex.exp (-p * t) * ∫ ω, f ω * phase t ω ∂μ
      = ∫ ω, f ω / (p + Complex.I * ω) ∂μ := by
  have hi := integrable_laplace_prod μ hf hC hp
  constructor
  · refine hi.integral_prod_left.congr (ae_of_all _ fun t => ?_)
    exact integral_const_mul (Complex.exp (-p * t)) fun ω => f ω * phase t ω
  · have h := integral_integral_swap hi
    simp_rw [laplace_phase hp, integral_const_mul] at h
    exact h

lemma continuous_fourier {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) : Continuous fun t : ℝ => ∫ ω, f ω * phase t ω ∂μ := by
  refine continuous_of_dominated (bound := fun _ => C) (fun t => ?_) (fun t => ?_)
    (integrable_const C) (ae_of_all _ fun ω => ?_)
  · exact (hf.mul (continuous_phase t).measurable).aestronglyMeasurable
  · filter_upwards [hC] with ω h
    rwa [norm_mul, norm_phase, mul_one]
  · unfold phase
    fun_prop

lemma hasDerivAt_fourier {b : ℝ} (hb : ∀ᵐ ω ∂μ, |ω| ≤ b) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ ω, phase t ω ∂μ)
      (∫ ω, (-Complex.I * ω) * phase t ω ∂μ) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (bound := fun _ => b)
    (F := fun t ω => phase t ω) (F' := fun t ω : ℝ => (-Complex.I * ω) * phase t ω)
    univ_mem (Eventually.of_forall fun s => (continuous_phase s).aestronglyMeasurable)
    (Integrable.of_bound (continuous_phase t).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (norm_phase t ω).le)) ?_ ?_ (integrable_const b)
      (ae_of_all _ fun ω s _ => ?_)).2
  · exact Measurable.aestronglyMeasurable
      (Measurable.mul (by fun_prop) (continuous_phase t).measurable)
  · filter_upwards [hb] with ω h s _
    rw [norm_mul, norm_phase, mul_one, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real]
    exact h
  · have h1 : HasDerivAt (fun s : ℝ => -Complex.I * ω * (s : ℂ)) (-Complex.I * ω) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I * ω)
    have h2 := h1.cexp
    have h3 : (fun s : ℝ => Complex.exp (-Complex.I * ω * (s : ℂ))) = fun s => phase s ω := by
      ext s
      rw [phase]
      congr 1
      push_cast
      ring
    rw [h3] at h2
    have h4 : Complex.exp (-Complex.I * ω * (s : ℂ)) = phase s ω := congrFun h3 s
    rw [h4, mul_comm] at h2
    exact h2

end Laplace

/-- A continuous function on the half line that vanishes at the origin and whose Laplace transform
vanishes for `Re p > 0` is zero. Only the line `Re p = 1` is used. -/
lemma eq_zero_of_laplace {h : ℝ → ℂ} (hc : Continuous h) (h0 : h 0 = 0)
    (hi : IntegrableOn (fun t : ℝ => Complex.exp (-1 * t) * h t) (Ioi 0))
    (hL : ∀ p : ℂ, 0 < p.re → ∫ t in Ioi (0 : ℝ), Complex.exp (-p * t) * h t = 0) {t : ℝ}
    (ht : 0 ≤ t) : h t = 0 := by
  rcases ht.eq_or_lt with h1 | h1
  · rw [← h1, h0]
  set F : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun t => Complex.exp (-1 * t) * h t with hF
  have hFc : Continuous F := by
    refine continuous_indicator (fun a ha => ?_) (by fun_prop)
    rw [frontier_Ioi, mem_singleton_iff] at ha
    rw [ha, h0, mul_zero]
  have hFi : Integrable F := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  have hFF : FourierTransform.fourier F = 0 := by
    ext w
    rw [Real.fourier_real_eq_integral_exp_smul, Pi.zero_apply]
    have e : ∀ v : ℝ, Complex.exp (((-2 * Real.pi * v * w : ℝ) : ℂ) * Complex.I) • F v
        = (Ioi (0 : ℝ)).indicator
          (fun t : ℝ => Complex.exp (-(1 + 2 * Real.pi * w * Complex.I) * t) * h t) v := by
      intro v
      rw [hF]
      by_cases hv : v ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hv, indicator_of_mem hv, smul_eq_mul, ← mul_assoc,
          ← Complex.exp_add]
        congr 2
        push_cast
        ring
      · rw [indicator_of_notMem hv, indicator_of_notMem hv, smul_zero]
    rw [integral_congr_ae (ae_of_all _ e), integral_indicator measurableSet_Ioi]
    exact hL _ (by simp)
  have hinv := hFc.fourierInv_fourier_eq hFi (by rw [hFF]; exact integrable_zero _ _ _)
  have h2 : F t = 0 := by
    rw [← hinv, hFF, Real.fourierInv_eq']
    simp
  rw [hF, indicator_of_mem (show t ∈ Ioi (0 : ℝ) from h1)] at h2
  exact (mul_eq_zero.mp h2).resolve_left (Complex.exp_ne_zero _)

/-! ### The memory equation -/

/-- The memory kernel of the flat band, `K(t) = (2γ/π) sin(Wt)/t` with `K(0) = 2γW/π`. -/
noncomputable def memoryKernel (γ W t : ℝ) : ℝ := 2 * γ * W / Real.pi * Real.sinc (W * t)

/-- The memory kernel away from `t = 0`, in the form used for the Volterra equation. -/
theorem memoryKernel_of_ne {γ W t : ℝ} (hW : 0 < W) (ht : t ≠ 0) :
    memoryKernel γ W t = 2 * γ / Real.pi * Real.sin (W * t) / t := by
  rw [memoryKernel, Real.sinc_of_ne_zero (mul_ne_zero hW.ne' ht)]
  field_simp

lemma continuous_memoryKernel (γ W : ℝ) : Continuous (memoryKernel γ W) := by
  unfold memoryKernel
  exact continuous_const.mul (Real.continuous_sinc.comp (by fun_prop))

lemma abs_memoryKernel_le {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) (t : ℝ) :
    |memoryKernel γ W t| ≤ 2 * γ * W / Real.pi := by
  have hpi := Real.pi_pos
  rw [memoryKernel, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)

/-- The memory kernel is the Fourier transform of the constant coupling density `γ/π` on the
band. -/
theorem memoryKernel_eq_fourier {γ W : ℝ} (hW : 0 < W) (t : ℝ) :
    (memoryKernel γ W t : ℂ)
      = ∫ ω, ((γ / Real.pi : ℝ) : ℂ) * phase t ω ∂volume.restrict (Ioc (-W) W) := by
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith)]
  by_cases ht : t = 0
  · have h : ∀ ω : ℝ, phase 0 ω = 1 := fun ω => by simp [phase]
    rw [ht, memoryKernel, mul_zero, Real.sinc_zero, mul_one]
    simp_rw [h]
    rw [intervalIntegral.integral_const, Complex.real_smul, mul_one, ← Complex.ofReal_mul]
    congr 1
    ring
  · have h : ∀ ω : ℝ, phase t ω = Complex.exp ((-(t : ℂ) * Complex.I) * ω) := fun ω => by
      rw [phase]
      congr 1
      push_cast
      ring
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hc : -(t : ℂ) * Complex.I ≠ 0 := mul_ne_zero (neg_ne_zero.mpr htc) Complex.I_ne_zero
    simp_rw [h]
    rw [integral_exp_mul_complex hc, memoryKernel_of_ne hW ht]
    have hs : Complex.exp (-(t : ℂ) * Complex.I * (W : ℂ))
        - Complex.exp (-(t : ℂ) * Complex.I * ((-W : ℝ) : ℂ))
        = -(2 * Complex.I) * Complex.sin ((W : ℂ) * t) := by
      rw [Complex.sin]
      have e1 : -(t : ℂ) * Complex.I * (W : ℂ) = -((W : ℂ) * t) * Complex.I := by ring
      have e2 : -(t : ℂ) * Complex.I * ((-W : ℝ) : ℂ) = (W : ℂ) * t * Complex.I := by
        push_cast; ring
      rw [e1, e2]
      linear_combination (Complex.exp (-((W : ℂ) * t) * Complex.I)
        - Complex.exp ((W : ℂ) * t * Complex.I)) * Complex.I_sq
    rw [hs]
    have hI := Complex.I_ne_zero
    push_cast
    field_simp

/-- The Laplace transform of the memory kernel is the self-energy on the rotated axis. -/
lemma laplace_memoryKernel {γ W : ℝ} (hW : 0 < W) {p : ℂ} (hp : 0 < p.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-p * t) * (memoryKernel γ W t : ℂ)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Complex.exp (-p * t) * (memoryKernel γ W t : ℂ)
      = Complex.I * selfEnergy γ W (Complex.I * p) := by
  have h := laplace_fourier (volume.restrict (Ioc (-W) W))
    (f := fun _ => ((γ / Real.pi : ℝ) : ℂ)) measurable_const (ae_of_all _ fun _ => le_rfl) hp
  simp_rw [← memoryKernel_eq_fourier hW] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [selfEnergy, intervalIntegral.integral_of_le (by linarith), ← mul_assoc,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  have e : p + Complex.I * ω = -Complex.I * (Complex.I * p - ω) := by
    linear_combination p * Complex.I_sq
  rw [e, ← div_div, div_neg, Complex.div_I]
  ring

section Volterra

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {b γ W : ℝ}

/-- The defect of the memory equation for the Fourier transform of `μ`. -/
noncomputable def memoryDefect (μ : Measure ℝ) (γ W t : ℝ) : ℂ :=
  (∫ ω, (-Complex.I * ω) * phase t ω ∂μ)
    + ∫ s in (0 : ℝ)..t, (∫ ω, phase s ω ∂μ) * (memoryKernel γ W (t - s) : ℂ)

lemma continuous_charge (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Continuous fun t : ℝ => ∫ ω, phase t ω ∂μ := by
  have h := continuous_fourier μ (f := fun _ => 1) measurable_const (C := 1) (by simp)
  simpa only [one_mul] using h

omit [IsProbabilityMeasure μ] in
lemma ae_norm_moment_le (hb : ∀ᵐ ω ∂μ, |ω| ≤ b) :
    ∀ᵐ ω : ℝ ∂μ, ‖-Complex.I * (ω : ℂ)‖ ≤ b := by
  filter_upwards [hb] with ω h
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
  exact h

lemma continuous_memoryDefect (hb : ∀ᵐ ω ∂μ, |ω| ≤ b) :
    Continuous (memoryDefect μ γ W) := by
  unfold memoryDefect
  refine (continuous_fourier μ (f := fun ω : ℝ => -Complex.I * (ω : ℂ)) (by fun_prop)
    (ae_norm_moment_le hb)).add ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t s : ℝ => (∫ ω, phase s ω ∂μ) * (memoryKernel γ W (t - s) : ℂ)) ?_ continuous_id
  exact ((continuous_charge μ).comp continuous_snd).mul (Complex.continuous_ofReal.comp
    ((continuous_memoryKernel γ W).comp (continuous_fst.sub continuous_snd)))

/-- The Laplace transform of the defect vanishes when the Stieltjes transform of `μ` is the
resolvent of the coupled mode. -/
lemma laplace_memoryDefect (hγ : 0 < γ) (hW : 0 < W) (hb : ∀ᵐ ω ∂μ, |ω| ≤ b)
    (hS : ∀ z : ℂ, 0 < z.im → ∫ ω, 1 / (z - (ω : ℂ)) ∂μ = 1 / (z - selfEnergy γ W z))
    {p : ℂ} (hp : 0 < p.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-p * t) * memoryDefect μ γ W t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Complex.exp (-p * t) * memoryDefect μ γ W t = 0 := by
  have hz : 0 < (Complex.I * p).im := by simpa using hp
  obtain ⟨iK, eK⟩ := laplace_memoryKernel (γ := γ) hW hp
  have hG := laplace_fourier μ (f := fun _ => 1) measurable_const (C := 1) (by simp) hp
  simp only [one_mul] at hG
  obtain ⟨iG, eG⟩ := hG
  obtain ⟨iD, eD⟩ := laplace_fourier μ (f := fun ω => -Complex.I * ω) (by fun_prop)
    (ae_norm_moment_le hb) hp
  have hpw : ∀ ω : ℝ, p + Complex.I * ω = -Complex.I * (Complex.I * p - ω) := fun ω => by
    linear_combination p * Complex.I_sq
  have hne : ∀ ω : ℝ, Complex.I * p - (ω : ℂ) ≠ 0 := fun ω h => by
    have h1 := congrArg Complex.im h
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at h1
    exact hz.ne' h1
  have hI := Complex.I_ne_zero
  have hres : Integrable (fun ω : ℝ => 1 / (Complex.I * p - (ω : ℂ))) μ := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
      (1 / (Complex.I * p).im) (ae_of_all _ fun ω => ?_)
    rw [norm_div, norm_one]
    have h := Complex.abs_im_le_norm (Complex.I * p - ω)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hz] at h
    gcongr
  have eG' : ∫ ω, 1 / (p + Complex.I * ω) ∂μ
      = Complex.I * (1 / (Complex.I * p - selfEnergy γ W (Complex.I * p))) := by
    rw [← hS _ hz, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [hpw, ← div_div, div_neg, Complex.div_I]
    ring
  have eD' : ∫ ω, -Complex.I * (ω : ℂ) / (p + Complex.I * ω) ∂μ
      = p * ∫ ω, 1 / (p + Complex.I * ω) ∂μ - 1 := by
    have h1 : ∀ ω : ℝ, -Complex.I * (ω : ℂ) / (p + Complex.I * ω)
        = p * Complex.I * (1 / (Complex.I * p - ω)) - 1 := fun ω => by
      have := hne ω
      rw [hpw]
      field_simp
      ring
    rw [integral_congr_ae (ae_of_all _ h1), integral_sub (hres.const_mul _) (integrable_const 1),
      integral_const_mul, hS _ hz, integral_const, probReal_univ, one_smul, eG']
    ring
  -- the convolution term
  have hconv : ∀ t : ℝ, ∫ s in (0 : ℝ)..t,
      (ContinuousLinearMap.mul ℝ ℂ) (Complex.exp (-p * s) * ∫ ω, phase s ω ∂μ)
        (Complex.exp (-p * ((t - s : ℝ) : ℂ)) * (memoryKernel γ W (t - s) : ℂ))
      = Complex.exp (-p * t)
        * ∫ s in (0 : ℝ)..t, (∫ ω, phase s ω ∂μ) * (memoryKernel γ W (t - s) : ℂ) := by
    intro t
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ContinuousLinearMap.mul_apply']
    have he : Complex.exp (-p * t)
        = Complex.exp (-p * s) * Complex.exp (-p * ((t - s : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
    ring
  have cE := integral_posConvolution iG iK (ContinuousLinearMap.mul ℝ ℂ)
  have cI := integrable_posConvolution iG iK (ContinuousLinearMap.mul ℝ ℂ)
  simp_rw [hconv] at cE
  have cI' : IntegrableOn (fun t : ℝ => Complex.exp (-p * t)
      * ∫ s in (0 : ℝ)..t, (∫ ω, phase s ω ∂μ) * (memoryKernel γ W (t - s) : ℂ)) (Ioi 0) := by
    refine cI.integrableOn.congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [posConvolution, indicator_of_mem ht]
    exact hconv t
  simp only [memoryDefect, mul_add]
  refine ⟨iD.add cI', ?_⟩
  rw [integral_add iD cI', eD, cE, eG, eK, ContinuousLinearMap.mul_apply', eD', eG']
  have h3 := sub_selfEnergy_ne_zero hγ hW hz
  have h4 := mul_one_div_cancel h3
  linear_combination h4 + (selfEnergy γ W (Complex.I * p)
    * (1 / (Complex.I * p - selfEnergy γ W (Complex.I * p)))) * Complex.I_sq

/-- A probability law of bounded support and mean zero whose Stieltjes transform is the resolvent
`1/(z - Σ(z))` has a Fourier transform that solves the memory equation. -/
theorem memory_equation_of_stieltjes (hγ : 0 < γ) (hW : 0 < W) (hb : ∀ᵐ ω ∂μ, |ω| ≤ b)
    (hm : ∫ ω, (ω : ℂ) ∂μ = 0)
    (hS : ∀ z : ℂ, 0 < z.im → ∫ ω, 1 / (z - (ω : ℂ)) ∂μ = 1 / (z - selfEnergy γ W z))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t : ℝ => ∫ ω, phase t ω ∂μ)
      (-∫ s in (0 : ℝ)..t, (memoryKernel γ W (t - s) : ℂ) * ∫ ω, phase s ω ∂μ) t := by
  have h0 : memoryDefect μ γ W 0 = 0 := by
    have h1 : ∀ ω : ℝ, phase 0 ω = 1 := fun ω => by simp [phase]
    rw [memoryDefect, intervalIntegral.integral_same, add_zero]
    simp_rw [h1, mul_one]
    rw [integral_const_mul, hm, mul_zero]
  have hz := eq_zero_of_laplace (continuous_memoryDefect (γ := γ) (W := W) hb) h0
    (laplace_memoryDefect hγ hW hb hS (p := 1) (by simp)).1
    (fun p hp => (laplace_memoryDefect hγ hW hb hS hp).2) ht
  have hd := hasDerivAt_fourier μ hb t
  have e : ∫ ω, (-Complex.I * ω) * phase t ω ∂μ
      = -∫ s in (0 : ℝ)..t, (memoryKernel γ W (t - s) : ℂ) * ∫ ω, phase s ω ∂μ := by
    rw [memoryDefect] at hz
    rw [eq_neg_of_add_eq_zero_left hz]
    congr 1
    exact intervalIntegral.integral_congr fun s _ => mul_comm _ _
  rwa [e] at hd

end Volterra

/-! ### The spectral measure satisfies the hypotheses -/

lemma bandDensity_neg (γ W ω : ℝ) : bandDensity γ W (-ω) = bandDensity γ W ω := by
  have hmem : -ω ∈ Ioo (-W) W ↔ ω ∈ Ioo (-W) W := by
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hS : bandShift γ W (-ω) = -bandShift γ W ω := by
    rw [bandShift, bandShift, ← mul_neg, ← Real.log_inv, inv_div, sub_neg_eq_add,
      ← sub_eq_add_neg]
  by_cases h : ω ∈ Ioo (-W) W
  · rw [bandDensity, indicator_of_mem h, indicator_of_mem (hmem.mpr h), hS]
    congr 2
    ring
  · rw [bandDensity, indicator_of_notMem h, indicator_of_notMem (fun h' => h (hmem.mp h'))]

/-- The spectral measure is carried by `[-ω_b, ω_b]`. -/
lemma ae_abs_le_boundFrequency {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    ∀ᵐ ω ∂modeMeasure γ W, |ω| ≤ boundFrequency γ W := by
  have hb := (boundFrequency_spec hγ hW).1
  have hb0 : 0 < boundFrequency γ W := hW.trans hb
  rw [modeMeasure, ae_add_measure_iff]
  constructor
  · rw [ae_withDensity_iff (measurable_bandDensity γ W).ennreal_ofReal]
    refine ae_of_all _ fun ω h => ?_
    by_cases hω : ω ∈ Ioo (-W) W
    · exact (abs_le.mpr ⟨hω.1.le, hω.2.le⟩).trans hb.le
    · rw [bandDensity, indicator_of_notMem hω] at h
      simp at h
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_add_measure_iff]
    have hm : MeasurableSet {ω : ℝ | |ω| ≤ boundFrequency γ W} :=
      measurableSet_le (by fun_prop) measurable_const
    constructor
    · rw [ae_dirac_iff hm, abs_of_pos hb0]
    · rw [ae_dirac_iff hm, abs_neg, abs_of_pos hb0]

/-- The spectral measure has mean zero, by the symmetry of the band. -/
lemma integral_id_modeMeasure {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    ∫ ω, (ω : ℂ) ∂modeMeasure γ W = 0 := by
  have hb := (boundFrequency_spec hγ hW).1
  set b := boundFrequency γ W with hbdef
  have hb0 : 0 < b := hW.trans hb
  set T : ℝ → ℝ := fun ω => max (-b) (min b ω) with hT
  have hTid : ∀ ω : ℝ, |ω| ≤ b → T ω = ω := by
    intro ω h
    obtain ⟨h1, h2⟩ := abs_le.mp h
    rw [hT]
    simp only
    rw [min_eq_right h2, max_eq_right h1]
  have hTb : ∀ ω : ℝ, ‖((T ω : ℝ) : ℂ)‖ ≤ b := by
    intro ω
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have h1 : ∫ ω, (ω : ℂ) ∂modeMeasure γ W = ∫ ω, ((T ω : ℝ) : ℂ) ∂modeMeasure γ W := by
    refine integral_congr_ae ?_
    filter_upwards [ae_abs_le_boundFrequency hγ hW] with ω h
    rw [hTid ω h]
  have hmeas : Measurable fun ω : ℝ => ((T ω : ℝ) : ℂ) := by
    rw [hT]
    fun_prop
  rw [h1, integral_modeMeasure hγ hW hmeas hTb, ← hbdef, hTid b (by rw [abs_of_pos hb0]),
    hTid (-b) (by rw [abs_neg, abs_of_pos hb0])]
  have h2 : ∫ ω in Ioo (-W) W, (bandDensity γ W ω : ℂ) * ((T ω : ℝ) : ℂ)
      = ∫ ω, (bandDensity γ W ω : ℂ) * (ω : ℂ) := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    by_cases hω : ω ∈ Ioo (-W) W
    · rw [indicator_of_mem hω, hTid ω ((abs_le.mpr ⟨hω.1.le, hω.2.le⟩).trans hb.le)]
    · rw [indicator_of_notMem hω, bandDensity, indicator_of_notMem hω]
      simp
  have h3 : ∫ ω, (bandDensity γ W ω : ℂ) * (ω : ℂ) = 0 := by
    have h4 := integral_neg_eq_self (μ := (volume : Measure ℝ))
      (fun ω : ℝ => (bandDensity γ W ω : ℂ) * (ω : ℂ))
    have h5 : ∀ ω : ℝ, (bandDensity γ W (-ω) : ℂ) * ((-ω : ℝ) : ℂ)
        = -((bandDensity γ W ω : ℂ) * (ω : ℂ)) := fun ω => by
      rw [bandDensity_neg]
      push_cast
      ring
    simp_rw [h5] at h4
    rw [integral_neg] at h4
    exact self_eq_neg.mp h4.symm
  rw [h2, h3]
  push_cast
  ring

/-- The response starts at one. -/
theorem cavityResponse_zero {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) : cavityResponse γ W 0 = 1 := by
  have := isProbabilityMeasure_modeMeasure hγ hW
  have h : ∀ ω : ℝ, phase 0 ω = 1 := fun ω => by simp [phase]
  rw [cavityResponse]
  simp_rw [h]
  rw [integral_const, probReal_univ, one_smul]

/-- **The response solves the memory equation of the flat band**:
`g'(t) = -∫₀ᵗ K(t - s) g(s) ds` with `K(t) = (2γ/π) sin(Wt)/t`. By
`eq_cavityResponse_of_memory_equation` it is the only solution for `t ≥ 0`. For a bath of finitely
many modes the elimination that leads to an equation of this form is
`OscillatorBath.IsAmplitude.hasDerivAt_mode` in `OscillatorBath.lean`. -/
theorem hasDerivAt_cavityResponse {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (cavityResponse γ W)
      (-∫ s in (0 : ℝ)..t, (memoryKernel γ W (t - s) : ℂ) * cavityResponse γ W s) t := by
  have := isProbabilityMeasure_modeMeasure hγ hW
  exact memory_equation_of_stieltjes hγ hW (ae_abs_le_boundFrequency hγ hW)
    (integral_id_modeMeasure hγ hW) (fun z hz => modeMeasure_stieltjes hγ hW hz) ht

/-! ### Uniqueness, and the estimate for any solution of the memory equation -/

/-- The homogeneous memory equation with zero initial value has only the zero solution. -/
lemma memory_unique_zero {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {d : ℝ → ℂ} (hd : Continuous d)
    (h0 : d 0 = 0) (hd' : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt d
      (-∫ s in (0 : ℝ)..t, (memoryKernel γ W (t - s) : ℂ) * d s) (Ici t) t) {T : ℝ}
    (hT : 0 ≤ T) : d T = 0 := by
  have hpi := Real.pi_pos
  set M := 2 * γ * W / Real.pi with hM
  have hM0 : 0 ≤ M := by positivity
  have hn : Continuous fun s => ‖d s‖ := hd.norm
  set D : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ‖d s‖ with hD
  have hDnn : ∀ t, 0 ≤ t → 0 ≤ D t := fun t ht =>
    intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _
  have hDmono : ∀ s t, 0 ≤ s → s ≤ t → D s ≤ D t := fun s t hs hst =>
    intervalIntegral.integral_mono_interval le_rfl hs hst
      (ae_of_all _ fun _ => norm_nonneg _) (hn.intervalIntegrable _ _)
  have hconv : ∀ t, 0 ≤ t →
      ‖-∫ s in (0 : ℝ)..t, (memoryKernel γ W (t - s) : ℂ) * d s‖ ≤ M * D t := by
    intro t ht
    rw [norm_neg, hD]
    simp only
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s _ => ?_)
      ((hn.const_mul M).intervalIntegrable _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_memoryKernel_le hγ hW _) (norm_nonneg _)
  have hnorm : ∀ t, 0 ≤ t → ‖d t‖ ≤ M * D t * t := by
    intro t ht
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment (a := 0) (b := t)
      hd.continuousOn (fun x hx => hd' x hx.1)
      (fun x hx => (hconv x hx.1).trans
        (mul_le_mul_of_nonneg_left (hDmono x t hx.1 hx.2.le) hM0)) t ⟨ht, le_rfl⟩
    rwa [h0, sub_zero, sub_zero] at h
  have hDderiv : ∀ x, HasDerivAt D ‖d x‖ x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hn.intervalIntegrable _ _)
      hn.stronglyMeasurable.stronglyMeasurableAtFilter hn.continuousAt
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := D) (f' := fun x => ‖d x‖)
    (δ := 0) (K := M * T) (ε := 0) (a := 0) (b := T)
    (fun x _ => (hDderiv x).continuousAt.continuousWithinAt)
    (fun x _ => (hDderiv x).hasDerivWithinAt)
    (by rw [hD]; simp) (fun x hx => by
      rw [norm_norm, add_zero, Real.norm_of_nonneg (hDnn x hx.1)]
      have h1 := hnorm x hx.1
      have h2 : M * D x * x ≤ M * D x * T :=
        mul_le_mul_of_nonneg_left hx.2.le (mul_nonneg hM0 (hDnn x hx.1))
      linarith) T ⟨hT, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hG
  have hDT : D T = 0 := norm_le_zero_iff.mp hG
  have h := hnorm T hT
  rw [hDT, mul_zero, zero_mul] at h
  exact norm_le_zero_iff.mp h

/-- **The memory equation determines the response.** Every solution of
`y'(t) = -∫₀ᵗ K(t - s) y(s) ds`, `y(0) = 1` on the half line is the Fourier transform of
`modeMeasure` there. -/
theorem eq_cavityResponse_of_memory_equation {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {y : ℝ → ℂ}
    (y0 : y 0 = 1) (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-∫ s in (0 : ℝ)..t, (memoryKernel γ W (t - s) : ℂ) * y s) (Ici 0) t) {t : ℝ}
    (ht : 0 ≤ t) : y t = cavityResponse γ W t := by
  have := isProbabilityMeasure_modeMeasure hγ hW
  have hgc : Continuous (cavityResponse γ W) := continuous_charge (modeMeasure γ W)
  have hyc : Continuous fun t : ℝ => y (max t 0) := by
    have h1 : ContinuousOn y (Ici 0) := fun x hx => (hy x hx).continuousWithinAt
    exact h1.comp_continuous (by fun_prop) fun x => mem_Ici.mpr (le_max_right x 0)
  have h := memory_unique_zero hγ hW (d := fun t => y (max t 0) - cavityResponse γ W t)
    (hyc.sub hgc) (by simp only [max_self]; rw [y0, cavityResponse_zero hγ hW, sub_self])
    (fun s hs => by
      have h1 : HasDerivWithinAt (fun t : ℝ => y (max t 0))
          (-∫ r in (0 : ℝ)..s, (memoryKernel γ W (s - r) : ℂ) * y r) (Ici s) s :=
        ((hy s hs).mono (Ici_subset_Ici.mpr hs)).congr
          (fun x hx => by rw [max_eq_left (hs.trans hx)]) (by rw [max_eq_left hs])
      have h2 := h1.sub (hasDerivAt_cavityResponse hγ hW hs).hasDerivWithinAt
      have hk : ∀ f : ℝ → ℂ, Continuous f → IntervalIntegrable
          (fun r => (memoryKernel γ W (s - r) : ℂ) * f r) volume 0 s := fun f hf =>
        ((Complex.continuous_ofReal.comp ((continuous_memoryKernel γ W).comp
          (continuous_const.sub continuous_id))).mul hf).intervalIntegrable _ _
      have h3 : ∫ r in (0 : ℝ)..s, (memoryKernel γ W (s - r) : ℂ) * y r
          = ∫ r in (0 : ℝ)..s, (memoryKernel γ W (s - r) : ℂ) * y (max r 0) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hs] at hr
        rw [max_eq_left hr.1]
      have h4 : -(∫ r in (0 : ℝ)..s, (memoryKernel γ W (s - r) : ℂ) * y r)
          - -(∫ r in (0 : ℝ)..s, (memoryKernel γ W (s - r) : ℂ) * cavityResponse γ W r)
          = -∫ r in (0 : ℝ)..s, (memoryKernel γ W (s - r) : ℂ)
            * (y (max r 0) - cavityResponse γ W r) := by
        rw [h3, ← neg_sub', ← intervalIntegral.integral_sub (hk _ hyc) (hk _ hgc)]
        simp_rw [mul_sub]
      rw [h4] at h2
      exact h2) ht
  rw [max_eq_left ht] at h
  exact sub_eq_zero.mp h

/-- **Uniform Markov error for the memory equation.** Every solution of the flat-band memory
equation with unit initial value stays within `(4/π) γ/W` of `exp(-γt)` for all `t ≥ 0`. The
bound has no growth in `t`, and by `not_tendsto_zero_of_bound` no bound can vanish at
late times. -/
theorem norm_memory_solution_sub_exp_le {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {y : ℝ → ℂ}
    (y0 : y 0 = 1) (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-∫ s in (0 : ℝ)..t, (memoryKernel γ W (t - s) : ℂ) * y s) (Ici 0) t) {t : ℝ}
    (ht : 0 ≤ t) : ‖y t - ((Real.exp (-(γ * t)) : ℝ) : ℂ)‖ ≤ 4 / Real.pi * (γ / W) := by
  rw [eq_cavityResponse_of_memory_equation hγ hW y0 hy ht]
  have h := norm_cavityResponse_sub_exp_le hγ hW t
  rwa [abs_of_nonneg ht] at h

end SKEFTHawking.FiniteBand
