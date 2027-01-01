import Mathlib

/-!
# Spectral measure of a mode coupled to a flat band

A single mode is coupled linearly to a continuum with constant coupling density `γ/π` on the band
`(-W, W)`. Frequencies are measured from the mode frequency, which sits at the band centre
(rotating frame). The model is the linear oscillator-bath model of Friedrichs and of Weisskopf and
Wigner (attributions given from memory). No novelty is claimed for the model or for its spectrum.

The object of this file is an explicit measure `modeMeasure γ W`:

* on the band it has the density `(γ/π) / ((ω - S(ω))² + γ²)` with the level shift
  `S(ω) = (γ/π) log ((W + ω)/(W - ω))`;
* outside the band it has two point masses `Z` at `±ω_b`, where `ω_b > W` is the unique solution of
  `ω = (γ/π) log ((ω + W)/(ω - W))`.

Main results, for all `γ, W > 0`:

* `existsUnique_boundFrequency`: existence and uniqueness of `ω_b`;
* `boundWeight_eq_deriv`: `Z` is the residue factor `1 / (1 - S̃'(ω_b))`;
* `modeMeasure_stieltjes`: the Stieltjes transform of the measure is the resolvent
  `1 / (z - Σ(z))`, with `Σ(z) = (γ/π) ∫ dξ / (z - ξ)` over the band;
* `isProbabilityMeasure_modeMeasure`: the total mass is one.

The proof uses the variable `ζ` with `z = W coth (ζ/2)`. The plane cut along the band becomes the
strip `|Im ζ| < π`, the two sides of the band become its two edges, and the logarithm disappears.
The resolvent is then the reciprocal of an entire function with three zeros in the strip, and the
residue formula `strip_residues` gives the Stieltjes transform. The operator model itself is not
formalized here. The link to the dynamics is the memory equation, proved in `FiniteBandResponse`.
-/

open MeasureTheory Set Filter Topology

namespace SKEFTHawking.FiniteBand

/-! ### A Cauchy integral formula on the strip `|Im ζ| ≤ π` -/

lemma integrable_lorentz {p : ℝ} (hp : 0 < p) :
    Integrable (fun u : ℝ => p / (u ^ 2 + p ^ 2)) := by
  have h := (integrable_inv_one_add_sq.comp_div hp.ne').const_mul p⁻¹
  refine h.congr (ae_of_all _ fun u => ?_)
  field_simp
  ring

lemma integral_lorentz {p : ℝ} (hp : 0 < p) :
    ∫ u : ℝ, p / (u ^ 2 + p ^ 2) = Real.pi := by
  have h : ∀ u : ℝ, p / (u ^ 2 + p ^ 2) = p⁻¹ * (1 + (u / p) ^ 2)⁻¹ := by
    intro u
    field_simp
    ring
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) p,
    integral_univ_inv_one_add_sq, abs_of_pos hp, smul_eq_mul, inv_mul_cancel_left₀ hp.ne']

lemma integrable_oddPart {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    Integrable (fun u : ℝ => u / (u ^ 2 + p ^ 2) - u / (u ^ 2 + r ^ 2)) := by
  have hc1 : ∀ s : ℝ, 0 < s → Continuous (fun u : ℝ => u / (u ^ 2 + s ^ 2)) := by
    intro s hs
    refine Continuous.div continuous_id (by fun_prop : Continuous fun u : ℝ => u ^ 2 + s ^ 2) ?_
    intro u
    exact (by positivity : (0 : ℝ) < u ^ 2 + s ^ 2).ne'
  have hc :Continuous (fun u : ℝ => u / (u ^ 2 + p ^ 2) - u / (u ^ 2 + r ^ 2)) :=
    (hc1 p hp).sub (hc1 r hr)
  refine ((integrable_lorentz hr).const_mul (|r ^ 2 - p ^ 2| / (2 * p * r))).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have h1 : u / (u ^ 2 + p ^ 2) - u / (u ^ 2 + r ^ 2)
      = (r ^ 2 - p ^ 2) * (u / (u ^ 2 + p ^ 2)) * (1 / (u ^ 2 + r ^ 2)) := by
    field_simp
    ring
  have h2 : |u / (u ^ 2 + p ^ 2)| ≤ 1 / (2 * p) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < u ^ 2 + p ^ 2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (|u| - p), sq_abs u]
  have h3 : |r ^ 2 - p ^ 2| / (2 * p * r) * (r / (u ^ 2 + r ^ 2))
      = |r ^ 2 - p ^ 2| * (1 / (2 * p)) * (1 / (u ^ 2 + r ^ 2)) := by
    field_simp
  rw [Real.norm_eq_abs, h1, h3, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (u ^ 2 + r ^ 2))]
  gcongr

lemma integral_oddPart (p r : ℝ) :
    ∫ u : ℝ, (u / (u ^ 2 + p ^ 2) - u / (u ^ 2 + r ^ 2)) = 0 := by
  have h := integral_neg_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ => u / (u ^ 2 + p ^ 2) - u / (u ^ 2 + r ^ 2))
  have h2 : ∀ u : ℝ, (-u) / ((-u) ^ 2 + p ^ 2) - (-u) / ((-u) ^ 2 + r ^ 2)
      = -(u / (u ^ 2 + p ^ 2) - u / (u ^ 2 + r ^ 2)) := by
    intro u
    rw [neg_sq]
    ring
  simp_rw [h2] at h
  rw [integral_neg] at h
  linarith

/-- The difference of the Cauchy kernels on the two edges of the strip. -/
noncomputable def edgeKernel (a : ℂ) (u : ℝ) : ℂ :=
  1 / ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I - a)
    - 1 / ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I - a)

lemma one_div_edge {x p : ℝ} (hp : p ≠ 0) :
    1 / ((x : ℂ) - (p : ℂ) * Complex.I)
      = ((x / (x ^ 2 + p ^ 2) : ℝ) : ℂ) + ((p / (x ^ 2 + p ^ 2) : ℝ) : ℂ) * Complex.I := by
  have h : (x : ℂ) - (p : ℂ) * Complex.I ≠ 0 := by
    intro h
    apply hp
    have := congrArg Complex.im h
    simpa using this
  have h2 : ((x : ℂ) ^ 2 + (p : ℂ) ^ 2) ≠ 0 := by
    have : x ^ 2 + p ^ 2 ≠ 0 := by positivity
    exact_mod_cast this
  push_cast
  rw [div_eq_iff h]
  field_simp
  linear_combination (p : ℂ) ^ 2 * Complex.I_sq

lemma edgeKernel_eq {a : ℂ} (ha : |a.im| < Real.pi) (u : ℝ) :
    edgeKernel a u
      = (((u - a.re) / ((u - a.re) ^ 2 + (Real.pi + a.im) ^ 2)
          - (u - a.re) / ((u - a.re) ^ 2 + (Real.pi - a.im) ^ 2) : ℝ) : ℂ)
        + (((Real.pi + a.im) / ((u - a.re) ^ 2 + (Real.pi + a.im) ^ 2)
          + (Real.pi - a.im) / ((u - a.re) ^ 2 + (Real.pi - a.im) ^ 2) : ℝ) : ℂ)
          * Complex.I := by
  obtain ⟨h1, h2⟩ := abs_lt.mp ha
  have e1 : (u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I - a
      = ((u - a.re : ℝ) : ℂ) - ((Real.pi + a.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  have e2 : (u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I - a
      = ((u - a.re : ℝ) : ℂ) - ((-(Real.pi - a.im) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [edgeKernel, e1, e2, one_div_edge (by linarith), one_div_edge (by linarith), neg_sq]
  push_cast
  ring

lemma integrable_edgeKernel {a : ℂ} (ha : |a.im| < Real.pi) : Integrable (edgeKernel a) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp ha
  have hp : 0 < Real.pi + a.im := by linarith
  have hr : 0 < Real.pi - a.im := by linarith
  have h := ((integrable_oddPart hp hr).comp_sub_right a.re).ofReal (𝕜 := ℂ)
  have h' := ((((integrable_lorentz hp).add (integrable_lorentz hr)).comp_sub_right
    a.re).ofReal (𝕜 := ℂ)).mul_const Complex.I
  exact (h.add h').congr (ae_of_all _ fun u => (edgeKernel_eq ha u).symm)

lemma integral_edgeKernel {a : ℂ} (ha : |a.im| < Real.pi) :
    ∫ u : ℝ, edgeKernel a u = 2 * Real.pi * Complex.I := by
  obtain ⟨h1, h2⟩ := abs_lt.mp ha
  have hp : 0 < Real.pi + a.im := by linarith
  have hr : 0 < Real.pi - a.im := by linarith
  have h := ((integrable_oddPart hp hr).comp_sub_right a.re).ofReal (𝕜 := ℂ)
  have h' := ((((integrable_lorentz hp).add (integrable_lorentz hr)).comp_sub_right
    a.re).ofReal (𝕜 := ℂ)).mul_const Complex.I
  rw [integral_congr_ae (ae_of_all _ fun u => edgeKernel_eq ha u)]
  refine (integral_add h h').trans ?_
  rw [integral_mul_const]
  have i1 : ∫ u : ℝ, ((((u - a.re) / ((u - a.re) ^ 2 + (Real.pi + a.im) ^ 2)
      - (u - a.re) / ((u - a.re) ^ 2 + (Real.pi - a.im) ^ 2) : ℝ)) : ℂ) = 0 := by
    rw [integral_complex_ofReal,integral_sub_right_eq_self (fun u : ℝ =>
      u / (u ^ 2 + (Real.pi + a.im) ^ 2) - u / (u ^ 2 + (Real.pi - a.im) ^ 2)) a.re,
      integral_oddPart, Complex.ofReal_zero]
  have i2 : ∫ u : ℝ, ((((Real.pi + a.im) / ((u - a.re) ^ 2 + (Real.pi + a.im) ^ 2)
      + (Real.pi - a.im) / ((u - a.re) ^ 2 + (Real.pi - a.im) ^ 2) : ℝ)) : ℂ)
        = 2 * Real.pi := by
    rw [integral_complex_ofReal,integral_sub_right_eq_self (fun u : ℝ =>
      (Real.pi + a.im) / (u ^ 2 + (Real.pi + a.im) ^ 2)
        + (Real.pi - a.im) / (u ^ 2 + (Real.pi - a.im) ^ 2)) a.re,
      integral_add (integrable_lorentz hp) (integrable_lorentz hr), integral_lorentz hp,
      integral_lorentz hr]
    push_cast
    ring
  calc _ = (0 : ℂ) + (2 * Real.pi) * Complex.I := by
        congr 1
        congr 1
    _ = _ := by ring

lemma differentiableAt_dslope_strip {q : ℂ → ℂ} {a : ℂ} (ha : |a.im| < Real.pi)
    (hq : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → DifferentiableAt ℂ q ζ) {ζ : ℂ}
    (hζ : |ζ.im| ≤ Real.pi) : DifferentiableAt ℂ (dslope q a) ζ := by
  by_cases h : ζ = a
  · subst h
    have ho : IsOpen {w : ℂ | |w.im| < Real.pi} :=
      isOpen_lt (by fun_prop) continuous_const
    have hn : {w : ℂ | |w.im| < Real.pi} ∈ 𝓝 ζ := ho.mem_nhds ha
    exact ((Complex.differentiableOn_dslope hn).mpr fun w hw =>
      (hq w (le_of_lt hw)).differentiableWithinAt).differentiableAt hn
  · exact (differentiableAt_dslope_of_ne h).mpr (hq ζ hζ)

lemma dslope_edge {q : ℂ → ℂ} {a ζ : ℂ} (h : ζ ≠ a) :
    dslope q a ζ = q ζ / (ζ - a) - q a * (1 / (ζ - a)) := by
  rw [dslope_of_ne _ h, slope_def_field]
  ring

/-- Cauchy's formula on the strip `|Im ζ| ≤ π`: for a bounded holomorphic `q`, integrable on the
two edges, the difference of the two edge integrals of `q ζ / (ζ - a)` is `2 π i q(a)`. -/
lemma strip_cauchy {q : ℂ → ℂ} {a : ℂ} (ha : |a.im| < Real.pi)
    (hq : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → DifferentiableAt ℂ q ζ) {C : ℝ}
    (hC : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → ‖q ζ‖ ≤ C)
    (hl : Integrable fun u : ℝ => q ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)
      / ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I - a))
    (hu : Integrable fun u : ℝ => q ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)
      / ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I - a)) :
    ∫ u : ℝ, (q ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)
          / ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I - a)
        - q ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)
          / ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I - a))
      = 2 * Real.pi * Complex.I * q a := by
  have hpi := Real.pi_pos
  obtain ⟨ha1, ha2⟩ := abs_lt.mp ha
  set H := dslope q a with hH
  have him : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by intro x y; simp
  have hre : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by intro x y; simp
  have hdiff : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → DifferentiableAt ℂ H ζ := fun ζ hζ =>
    differentiableAt_dslope_strip ha hq hζ
  have hcl : Continuous fun u : ℝ => H ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    exact ContinuousAt.comp (f := fun u : ℝ => (u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)
      (hdiff _ (by rw [him, abs_neg, abs_of_pos hpi])).continuousAt (by fun_prop)
  have hcu : Continuous fun u : ℝ => H ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    exact ContinuousAt.comp (f := fun u : ℝ => (u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)
      (hdiff _ (by rw [him, abs_of_pos hpi])).continuousAt (by fun_prop)
  -- the edge difference of `H`
  have hedge : ∀ u : ℝ, H ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)
      - H ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)
      = (q ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)
          / ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I - a)
        - q ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)
          / ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I - a)) - q a * edgeKernel a u := by
    intro u
    have n1 : (u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I ≠ a := by
      intro h
      have := congrArg Complex.im h
      rw [him] at this
      linarith
    have n2 : (u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I ≠ a := by
      intro h
      have := congrArg Complex.im h
      rw [him] at this
      linarith
    rw [hH, dslope_edge n1, dslope_edge n2, edgeKernel]
    ring
  have hint : Integrable fun u : ℝ => H ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)
      - H ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I) :=
    ((hl.sub hu).sub ((integrable_edgeKernel ha).const_mul (q a))).congr
      (ae_of_all _ fun u => (hedge u).symm)
  -- the vertical sides vanish
  have hbound : ∀ x y : ℝ, |a.re| < |x| → |y| ≤ Real.pi →
      ‖H ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * C / (|x| - |a.re|) := by
    intro x y hx hy
    have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ a := by
      intro h
      have := congrArg Complex.re h
      rw [hre] at this
      rw [this] at hx
      exact lt_irrefl _ hx
    have h1 : |x| - |a.re| ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - a‖ := by
      have := Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * Complex.I - a)
      rw [Complex.sub_re, hre] at this
      exact (abs_sub_abs_le_abs_sub x a.re).trans this
    have h2 : ‖q ((x : ℂ) + (y : ℂ) * Complex.I) - q a‖ ≤ 2 * C := by
      refine (norm_sub_le _ _).trans ?_
      have := hC ((x : ℂ) + (y : ℂ) * Complex.I) (by rwa [him])
      have := hC a ha.le
      linarith
    have h3 : 0 ≤ C := (norm_nonneg _).trans (hC a ha.le)
    rw [hH, dslope_of_ne _ hne, slope_def_field, norm_div]
    have h4 : 0 < |x| - |a.re| := by linarith
    gcongr
  have hside : ∀ s : ℝ, |s| = 1 →
      Tendsto (fun T : ℝ => ∫ y in (-Real.pi)..Real.pi,
        H (((s * T : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro s hs
    have hlim : Tendsto (fun T : ℝ => 2 * C / (T - |a.re|) * |Real.pi - -Real.pi|) atTop
        (𝓝 0) := by
      have : Tendsto (fun T : ℝ => 2 * C / (T - |a.re|)) atTop (𝓝 0) :=
        Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id) _
      simpa using this.mul_const |Real.pi - -Real.pi|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop |a.re|] with T hT
    have hT0 : 0 < T := (abs_nonneg _).trans_lt hT
    have habs : |s * T| = T := by rw [abs_mul, hs, one_mul, abs_of_pos hT0]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le (by linarith)] at hy
    have := hbound (s * T) y (by rwa [habs]) (abs_le.mpr ⟨hy.1.le, hy.2⟩)
    rwa [habs] at this
  have hrect : ∀ T : ℝ, (∫ u in (-T)..T, (H ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)
      - H ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)))
      + Complex.I • (∫ y in (-Real.pi)..Real.pi,
          H (((1 * T : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      - Complex.I • (∫ y in (-Real.pi)..Real.pi,
          H ((((-1) * T : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro T
    have hmem : ∀ ζ : ℂ, ζ.im ∈ uIcc (-Real.pi) Real.pi → |ζ.im| ≤ Real.pi := by
      intro ζ h
      rw [uIcc_of_le (by linarith)] at h
      exact abs_le.mpr ⟨h.1, h.2⟩
    have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn H
      ⟨-T, -Real.pi⟩ ⟨T, Real.pi⟩
      (fun ζ hζ => (hdiff ζ (hmem ζ hζ.2)).continuousAt.continuousWithinAt)
      (fun ζ hζ => (hdiff ζ (hmem ζ (by
        have := hζ.2
        exact Ioo_subset_Icc_self this))).differentiableWithinAt)
    rw [intervalIntegral.integral_sub (hcl.intervalIntegrable _ _) (hcu.intervalIntegrable _ _),
      one_mul, neg_one_mul]
    exact h
  have hzero : ∫ u : ℝ, (H ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)
      - H ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)) = 0 := by
    have l1 := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
    have l2 := (hside 1 (by simp)).const_smul Complex.I
    have l3 := (hside (-1) (by simp)).const_smul Complex.I
    have l4 := (l1.add l2).sub l3
    have l5 := l4.congr fun T => hrect T
    have := tendsto_nhds_unique l5 tendsto_const_nhds
    simpa using this
  have hs := integral_sub (hl.sub hu) ((integrable_edgeKernel ha).const_mul (q a))
  simp only [Pi.sub_apply] at hs
  rw [integral_congr_ae (ae_of_all _ hedge), hs, integral_const_mul,
    integral_edgeKernel ha] at hzero
  rw [sub_eq_zero.mp hzero]
  ring

lemma deriv_factor {P R : ℂ → ℂ} {a : ℂ} (h : ∀ ζ, P ζ = (ζ - a) * R ζ)
    (hR : DifferentiableAt ℂ R a) : deriv P a = R a := by
  have h1 : HasDerivAt (fun ζ : ℂ => (ζ - a) * R ζ) (1 * R a + (a - a) * deriv R a) a :=
    ((hasDerivAt_id a).sub_const a).mul hR.hasDerivAt
  rw [funext h, h1.deriv]
  ring

lemma factor_zero {P : ℂ → ℂ} (hP : Differentiable ℂ P) {a : ℂ} (h : P a = 0) :
    Differentiable ℂ (dslope P a) ∧ ∀ ζ, P ζ = (ζ - a) * dslope P a ζ := by
  refine ⟨?_, fun ζ => ?_⟩
  · have := (Complex.differentiableOn_dslope (c := a) (univ_mem)).mpr hP.differentiableOn
    exact differentiableOn_univ.mp this
  · have := sub_smul_dslope P a ζ
    rw [h, sub_zero, smul_eq_mul] at this
    exact this.symm

lemma strip_factor {P : ℂ → ℂ} (hP : Differentiable ℂ P) {a b c : ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (Pa : P a = 0) (Pb : P b = 0) (Pc : P c = 0)
    (da : deriv P a ≠ 0) (db : deriv P b ≠ 0) (dc : deriv P c ≠ 0)
    (hz : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → P ζ = 0 → ζ = a ∨ ζ = b ∨ ζ = c) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ (∀ ζ : ℂ, |ζ.im| ≤ Real.pi → Q ζ ≠ 0) ∧
      (∀ ζ, P ζ = (ζ - a) * ((ζ - b) * ((ζ - c) * Q ζ))) ∧
      deriv P a = (a - b) * ((a - c) * Q a) ∧ deriv P b = (b - a) * ((b - c) * Q b) ∧
      deriv P c = (c - a) * ((c - b) * Q c) := by
  obtain ⟨d1, f1⟩ := factor_zero hP Pa
  set P1 := dslope P a
  have P1b : P1 b = 0 := by
    have := f1 b
    rw [Pb] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr hab.symm)
  have P1c : P1 c = 0 := by
    have := f1 c
    rw [Pc] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr hac.symm)
  obtain ⟨d2, f2⟩ := factor_zero d1 P1b
  set P2 := dslope P1 b
  have P2c : P2 c = 0 := by
    have := f2 c
    rw [P1c] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr hbc.symm)
  obtain ⟨d3, f3⟩ := factor_zero d2 P2c
  set Q := dslope P2 c
  have fP : ∀ ζ, P ζ = (ζ - a) * ((ζ - b) * ((ζ - c) * Q ζ)) := fun ζ => by
    rw [f1, f2, f3]
  have Da : deriv P a = (a - b) * ((a - c) * Q a) :=
    deriv_factor (R := fun ζ => (ζ - b) * ((ζ - c) * Q ζ)) fP (by fun_prop)
  have Db : deriv P b = (b - a) * ((b - c) * Q b) :=
    deriv_factor (R := fun ζ => (ζ - a) * ((ζ - c) * Q ζ))
      (fun ζ => by rw [fP]; ring) (by fun_prop)
  have Dc : deriv P c = (c - a) * ((c - b) * Q c) :=
    deriv_factor (R := fun ζ => (ζ - a) * ((ζ - b) * Q ζ))
      (fun ζ => by rw [fP]; ring) (by fun_prop)
  have Qa : Q a ≠ 0 := fun h => da (by rw [Da, h]; ring)
  have Qb : Q b ≠ 0 := fun h => db (by rw [Db, h]; ring)
  have Qc : Q c ≠ 0 := fun h => dc (by rw [Dc, h]; ring)
  have hQ : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → Q ζ ≠ 0 := by
    intro ζ hζ h
    have h0 : P ζ = 0 := by rw [fP, h]; ring
    rcases hz ζ hζ h0 with h1 | h1 | h1
    · exact Qa (h1 ▸ h)
    · exact Qb (h1 ▸ h)
    · exact Qc (h1 ▸ h)
  exact ⟨Q, d3, hQ, fP, Da, Db, Dc⟩

lemma strip_decay {P Q : ℂ → ℂ} {a b c : ℂ} (hQd : Differentiable ℂ Q)
    (hQ : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → Q ζ ≠ 0)
    (fP : ∀ ζ, P ζ = (ζ - a) * ((ζ - b) * ((ζ - c) * Q ζ))) {C T : ℝ}
    (hd : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → T ≤ |ζ.re| → P ζ ≠ 0 ∧
      (1 + ζ.re ^ 2) * ‖(ζ - a) * ((ζ - b) * (ζ - c))‖ ≤ C * ‖P ζ‖) :
    ∃ K : ℝ, ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → (1 + ζ.re ^ 2) * ‖(Q ζ)⁻¹‖ ≤ K := by
  have hcomp : IsCompact (Icc (-|T|) |T| ×ℂ Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun ζ : ℂ => (1 + ζ.re ^ 2) * ‖(Q ζ)⁻¹‖)
      (Icc (-|T|) |T| ×ℂ Icc (-Real.pi) Real.pi) := by
    have h1 : Continuous fun ζ : ℂ => 1 + ζ.re ^ 2 := by fun_prop
    refine h1.continuousOn.mul (ContinuousOn.norm ?_)
    exact hQd.continuous.continuousOn.inv₀ fun ζ hζ =>
      hQ ζ (abs_le.mpr ⟨hζ.2.1, hζ.2.2⟩)
  obtain ⟨K, hK⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max K C, fun ζ hζ => ?_⟩
  by_cases hT : |ζ.re| ≤ |T|
  · have h1 := hK ζ ⟨abs_le.mp hT, abs_le.mp hζ⟩
    exact (le_trans (le_abs_self _) h1).trans (le_max_left _ _)
  · push Not at hT
    obtain ⟨hP0, h1⟩ := hd ζ hζ ((le_abs_self T).trans hT.le)
    have hQn : 0 < ‖Q ζ‖ := norm_pos_iff.mpr (hQ ζ hζ)
    have hfac : P ζ = (ζ - a) * ((ζ - b) * (ζ - c)) * Q ζ := by rw [fP]; ring
    have hn : 0 < ‖(ζ - a) * ((ζ - b) * (ζ - c))‖ := by
      refine norm_pos_iff.mpr fun h => hP0 ?_
      rw [hfac, h, zero_mul]
    rw [hfac, norm_mul _ (Q ζ)] at h1
    have h4 : 1 + ζ.re ^ 2 ≤ C * ‖Q ζ‖ := by
      refine le_of_mul_le_mul_right ?_ hn
      calc _ ≤ _ := h1
        _ = _ := by ring
    refine le_trans ?_ (le_max_right K C)
    rw [norm_inv, ← div_eq_mul_inv, div_le_iff₀ hQn]
    exact h4

lemma strip_edge_integrable {q : ℂ → ℂ} {a : ℂ} (ha : |a.im| < Real.pi) {K σ : ℝ}
    (hσ : |σ| = Real.pi) (hq : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → DifferentiableAt ℂ q ζ)
    (hK : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → (1 + ζ.re ^ 2) * ‖q ζ‖ ≤ K) :
    Integrable fun u : ℝ => q ((u : ℂ) + (σ : ℂ) * Complex.I)
      / ((u : ℂ) + (σ : ℂ) * Complex.I - a) := by
  have him : ∀ x : ℝ, ((x : ℂ) + (σ : ℂ) * Complex.I).im = σ := by intro x; simp
  have hre : ∀ x : ℝ, ((x : ℂ) + (σ : ℂ) * Complex.I).re = x := by intro x; simp
  have hgap : ∀ u : ℝ, Real.pi - |a.im| ≤ ‖(u : ℂ) + (σ : ℂ) * Complex.I - a‖ := by
    intro u
    have h := Complex.abs_im_le_norm ((u : ℂ) + (σ : ℂ) * Complex.I - a)
    rw [Complex.sub_im, him] at h
    rw [← hσ]
    exact (abs_sub_abs_le_abs_sub σ a.im).trans h
  have hpos : 0 < Real.pi - |a.im| := by linarith
  have hc1 : Continuous fun u : ℝ => q ((u : ℂ) + (σ : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    exact ContinuousAt.comp (f := fun u : ℝ => (u : ℂ) + (σ : ℂ) * Complex.I)
      (hq _ (by rw [him, hσ])).continuousAt (by fun_prop)
  have hc2 : Continuous fun u : ℝ => (u : ℂ) + (σ : ℂ) * Complex.I - a := by fun_prop
  have hc := hc1.div hc2 fun u => norm_pos_iff.mp (hpos.trans_le (hgap u))
  refine (integrable_inv_one_add_sq.const_mul (K / (Real.pi - |a.im|))).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have h1 := hK ((u : ℂ) + (σ : ℂ) * Complex.I) (by rw [him, hσ])
  rw [hre] at h1
  have h0 : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have h2 : ‖q ((u : ℂ) + (σ : ℂ) * Complex.I)‖ ≤ K * (1 + u ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h0]
    linarith
  have h3 : 0 ≤ K * (1 + u ^ 2)⁻¹ := (norm_nonneg _).trans h2
  rw [norm_div]
  calc _ ≤ K * (1 + u ^ 2)⁻¹ / (Real.pi - |a.im|) := by
        gcongr
        exact hgap u
    _ = _ := by ring

lemma strip_cauchy' {q : ℂ → ℂ} {a : ℂ} (ha : |a.im| < Real.pi) {K : ℝ}
    (hq : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → DifferentiableAt ℂ q ζ)
    (hK : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → (1 + ζ.re ^ 2) * ‖q ζ‖ ≤ K) :
    Integrable (fun u : ℝ => q ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)
          / ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I - a)
        - q ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)
          / ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I - a)) ∧
    ∫ u : ℝ, (q ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)
          / ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I - a)
        - q ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)
          / ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I - a))
      = 2 * Real.pi * Complex.I * q a := by
  have h1 := strip_edge_integrable ha (by rw [abs_neg, abs_of_pos Real.pi_pos]) hq hK
  have h2 := strip_edge_integrable ha (abs_of_pos Real.pi_pos) hq hK
  refine ⟨h1.sub h2, strip_cauchy (C := K) ha hq (fun ζ hζ => ?_) h1 h2⟩
  refine le_trans ?_ (hK ζ hζ)
  nlinarith [mul_nonneg (sq_nonneg ζ.re) (norm_nonneg (q ζ))]

lemma partial_fractions {a b c ζ Q : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ζ ≠ a) (hb : ζ ≠ b) (hc : ζ ≠ c) :
    1 / ((ζ - a) * ((ζ - b) * ((ζ - c) * Q)))
      = 1 / ((a - b) * (a - c)) * (Q⁻¹ / (ζ - a)) + 1 / ((b - a) * (b - c)) * (Q⁻¹ / (ζ - b))
        + 1 / ((c - a) * (c - b)) * (Q⁻¹ / (ζ - c)) := by
  have h1 := sub_ne_zero.mpr hab
  have h2 := sub_ne_zero.mpr hac
  have h3 := sub_ne_zero.mpr hbc
  have h4 := sub_ne_zero.mpr ha
  have h5 := sub_ne_zero.mpr hb
  have h6 := sub_ne_zero.mpr hc
  have h7 := sub_ne_zero.mpr hab.symm
  have h8 := sub_ne_zero.mpr hac.symm
  have h9 := sub_ne_zero.mpr hbc.symm
  by_cases hQ : Q = 0
  · simp [hQ]
  field_simp
  ring

lemma integral_comb3 {f g₁ g₂ g₃ : ℝ → ℂ} {c₁ c₂ c₃ v₁ v₂ v₃ : ℂ} (h₁ : Integrable g₁)
    (h₂ : Integrable g₂) (h₃ : Integrable g₃) (e₁ : ∫ u, g₁ u = v₁) (e₂ : ∫ u, g₂ u = v₂)
    (e₃ : ∫ u, g₃ u = v₃) (hf : ∀ u, f u = c₁ * g₁ u + c₂ * g₂ u + c₃ * g₃ u) :
    ∫ u, f u = c₁ * v₁ + c₂ * v₂ + c₃ * v₃ := by
  simp_rw [hf]
  have i1 := h₁.const_mul c₁
  have i2 := h₂.const_mul c₂
  have i3 := h₃.const_mul c₃
  have i12 : Integrable fun u => c₁ * g₁ u + c₂ * g₂ u := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, e₁, e₂, e₃]

/-- Residue formula on the strip for the reciprocal of an entire function with exactly three
zeros there, all simple and interior. -/
lemma strip_residues {P : ℂ → ℂ} (hP : Differentiable ℂ P) {a b c : ℂ}
    (ha : |a.im| < Real.pi) (hb : |b.im| < Real.pi) (hc : |c.im| < Real.pi)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (Pa : P a = 0) (Pb : P b = 0) (Pc : P c = 0)
    (da : deriv P a ≠ 0) (db : deriv P b ≠ 0) (dc : deriv P c ≠ 0)
    (hz : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → P ζ = 0 → ζ = a ∨ ζ = b ∨ ζ = c) {C T : ℝ}
    (hd : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → T ≤ |ζ.re| → P ζ ≠ 0 ∧
      (1 + ζ.re ^ 2) * ‖(ζ - a) * ((ζ - b) * (ζ - c))‖ ≤ C * ‖P ζ‖) :
    ∫ u : ℝ, (1 / P ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)
        - 1 / P ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I))
      = 2 * Real.pi * Complex.I * (1 / deriv P a + 1 / deriv P b + 1 / deriv P c) := by
  obtain ⟨Q, hQd, hQ, fP, Da, Db, Dc⟩ := strip_factor hP hab hac hbc Pa Pb Pc da db dc hz
  obtain ⟨K, hK⟩ := strip_decay hQd hQ fP hd
  have hq : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → DifferentiableAt ℂ (fun ζ => (Q ζ)⁻¹) ζ :=
    fun ζ hζ => (hQd ζ).inv (hQ ζ hζ)
  obtain ⟨ia, ea⟩ := strip_cauchy' ha hq hK
  obtain ⟨ib, eb⟩ := strip_cauchy' hb hq hK
  obtain ⟨ic, ec⟩ := strip_cauchy' hc hq hK
  have hne : ∀ (u s : ℝ) (d : ℂ), |s| = Real.pi → |d.im| < Real.pi →
      (u : ℂ) + (s : ℂ) * Complex.I ≠ d := by
    intro u s d hs hd h
    rw [← h] at hd
    simp [hs] at hd
  have hm : |(-Real.pi)| = Real.pi := by rw [abs_neg, abs_of_pos Real.pi_pos]
  have hp : |Real.pi| = Real.pi := abs_of_pos Real.pi_pos
  refine (integral_comb3 (c₁ := 1 / ((a - b) * (a - c))) (c₂ := 1 / ((b - a) * (b - c)))
    (c₃ := 1 / ((c - a) * (c - b))) ia ib ic ea eb ec fun u => ?_).trans ?_
  · have e1 := partial_fractions (Q := Q ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)) hab hac
      hbc (hne u _ a hm ha) (hne u _ b hm hb) (hne u _ c hm hc)
    have e2 := partial_fractions (Q := Q ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)) hab hac
      hbc (hne u _ a hp ha) (hne u _ b hp hb) (hne u _ c hp hc)
    rw [← fP] at e1 e2
    rw [e1, e2]
    ring
  · rw [Da, Db, Dc]
    simp only [one_div, mul_inv]
    ring

/-! ### The flat band: shift, density, bound states, spectral measure -/

/-- The level shift inside the band, `S(ω) = (γ/π) log ((W + ω)/(W - ω))`. -/
noncomputable def bandShift (γ W ω : ℝ) : ℝ := γ / Real.pi * Real.log ((W + ω) / (W - ω))

/-- The level shift above the band, `(γ/π) log ((ω + W)/(ω - W))`. -/
noncomputable def outerShift (γ W ω : ℝ) : ℝ := γ / Real.pi * Real.log ((ω + W) / (ω - W))

/-- The spectral density of the coupled mode: `(γ/π) / ((ω - S(ω))² + γ²)` on `(-W, W)` and
zero outside. -/
noncomputable def bandDensity (γ W : ℝ) : ℝ → ℝ :=
  (Ioo (-W) W).indicator fun ω => γ / Real.pi / ((ω - bandShift γ W ω) ^ 2 + γ ^ 2)

/-- The bound-state equation in hyperbolic form. -/
lemma outerShift_fixed_iff {γ W ω : ℝ} (hγ : 0 < γ) (hW : 0 < W) (hω : W < ω) :
    ω = outerShift γ W ω ↔
      ω * Real.sinh (Real.pi * ω / γ / 2) = W * Real.cosh (Real.pi * ω / γ / 2) := by
  have hpi := Real.pi_pos
  have h1 : 0 < ω - W := by linarith
  have h2 : 0 < ω + W := by linarith
  have hE : Real.exp (Real.pi * ω / γ)
      = Real.exp (Real.pi * ω / γ / 2) * Real.exp (Real.pi * ω / γ / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hI : Real.exp (-(Real.pi * ω / γ / 2)) * Real.exp (Real.pi * ω / γ / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (Real.pi * ω / γ / 2)
  have step1 : ω = outerShift γ W ω ↔ Real.exp (Real.pi * ω / γ) = (ω + W) / (ω - W) := by
    have hX : 0 < (ω + W) / (ω - W) := div_pos h2 h1
    constructor
    · intro h
      have h3 : Real.pi * ω / γ = Real.log ((ω + W) / (ω - W)) := by
        rw [div_eq_iff hγ.ne']
        rw [outerShift, div_mul_eq_mul_div, eq_div_iff hpi.ne'] at h
        linarith
      rw [h3, Real.exp_log hX]
    · intro h
      rw [outerShift, ← h, Real.log_exp]
      field_simp
  rw [step1, eq_div_iff h1.ne', hE, Real.sinh_eq, Real.cosh_eq]
  constructor
  · intro h
    have h3 : Real.exp (Real.pi * ω / γ / 2) * (ω - W)
        = (ω + W) * Real.exp (-(Real.pi * ω / γ / 2)) := by
      apply mul_right_cancel₀ hp.ne'
      linear_combination h - (ω + W) * hI
    linear_combination h3 / 2
  · intro h
    linear_combination 2 * Real.exp (Real.pi * ω / γ / 2) * h + (ω + W) * hI

lemma strictMonoOn_sub_outerShift {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    StrictMonoOn (fun ω => ω - outerShift γ W ω) (Ioi W) := by
  intro x hx y hy hxy
  have hx' : 0 < x - W := sub_pos.mpr hx
  have hy' : 0 < y - W := sub_pos.mpr hy
  have h : (y + W) / (y - W) < (x + W) / (x - W) := by
    rw [div_lt_div_iff₀ hy' hx']
    nlinarith
  have h2 := Real.log_lt_log (div_pos (by linarith) hy') h
  have h3 : outerShift γ W y < outerShift γ W x :=
    mul_lt_mul_of_pos_left h2 (div_pos hγ Real.pi_pos)
  simp only
  linarith

/-- There is exactly one frequency above the band at which the level shift equals the frequency:
the bound state outside the band. -/
theorem existsUnique_boundFrequency {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    ∃! ω : ℝ, W < ω ∧ ω = outerShift γ W ω := by
  have hpi := Real.pi_pos
  set k := γ / Real.pi with hk
  have hk0 : 0 < k := div_pos hγ hpi
  set ε := 2 * W * Real.exp (-(3 * W / k)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 2 * W := by
    have : Real.exp (-(3 * W / k)) < 1 := by
      rw [← Real.exp_zero]
      have : 0 < 3 * W / k := by positivity
      exact Real.exp_lt_exp.mpr (by linarith)
    nlinarith
  have hlow : W + ε - outerShift γ W (W + ε) < 0 := by
    have h1 : Real.exp (3 * W / k) ≤ (W + ε + W) / (W + ε - W) := by
      rw [add_sub_cancel_left, le_div_iff₀ hε0, hε, mul_left_comm, ← Real.exp_add]
      simp only [add_neg_cancel, Real.exp_zero]
      have := Real.exp_pos (-(3 * W / k))
      nlinarith
    have h2 := (Real.le_log_iff_exp_le (by
      exact (Real.exp_pos _).trans_le h1)).mpr h1
    have h3 : 3 * W ≤ outerShift γ W (W + ε) := by
      calc 3 * W = k * (3 * W / k) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hk0.le
    linarith
  have hhigh : 0 < W + 2 * k + ε - outerShift γ W (W + 2 * k + ε) := by
    have h0 : 0 < W + 2 * k + ε - W := by linarith
    have h1 := Real.log_le_sub_one_of_pos
      (div_pos (by positivity : 0 < W + 2 * k + ε + W) h0)
    have h2 : (W + 2 * k + ε + W) / (W + 2 * k + ε - W) - 1 = 2 * W / (2 * k + ε) := by
      field_simp
      ring
    have h3 : 2 * W / (2 * k + ε) ≤ 2 * W / (2 * k) := by
      gcongr
      linarith
    have h4 : outerShift γ W (W + 2 * k + ε) ≤ k * (2 * W / (2 * k)) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0.le
    have h5 : k * (2 * W / (2 * k)) = W := by field_simp
    linarith
  have hcont : ContinuousOn (fun ω => ω - outerShift γ W ω)
      (Icc (W + ε) (W + 2 * k + ε)) := by
    intro ω hω
    have h1 : 0 < ω - W := by linarith [hω.1]
    have h2 : 0 < ω + W := by linarith
    have hq : ContinuousAt (fun ω : ℝ => (ω + W) / (ω - W)) ω :=
      ContinuousAt.div (continuousAt_id.add continuousAt_const)
        (continuousAt_id.sub continuousAt_const) h1.ne'
    exact (continuousAt_id.sub (continuousAt_const.mul
      (hq.log (div_pos h2 h1).ne'))).continuousWithinAt
  obtain ⟨ω, hω, h0⟩ := intermediate_value_Icc (by linarith) hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hlow.le, hhigh.le⟩)
  have hωW : W < ω := by linarith [hω.1]
  refine ⟨ω, ⟨hωW, sub_eq_zero.mp h0⟩, fun y hy => ?_⟩
  exact (strictMonoOn_sub_outerShift hγ hW).injOn hy.1 hωW
    ((sub_eq_zero.mpr hy.2).trans h0.symm)

/-- The bound-state frequency `ω_b > W`, the solution of `ω = (γ/π) log ((ω + W)/(ω - W))`. -/
noncomputable def boundFrequency (γ W : ℝ) : ℝ :=
  Classical.epsilon fun ω => W < ω ∧ ω = outerShift γ W ω

lemma boundFrequency_spec {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    W < boundFrequency γ W ∧ boundFrequency γ W = outerShift γ W (boundFrequency γ W) :=
  Classical.epsilon_spec (existsUnique_boundFrequency hγ hW).exists

lemma eq_boundFrequency {γ W ω : ℝ} (hγ : 0 < γ) (hW : 0 < W) (h : W < ω)
    (h' : ω = outerShift γ W ω) : ω = boundFrequency γ W :=
  (existsUnique_boundFrequency hγ hW).unique ⟨h, h'⟩ (boundFrequency_spec hγ hW)

/-- The weight of each of the two bound states,
`Z = 1 / (1 + 2 γ W / (π (ω_b² - W²)))`. -/
noncomputable def boundWeight (γ W : ℝ) : ℝ :=
  1 / (1 + 2 * γ * W / (Real.pi * (boundFrequency γ W ^ 2 - W ^ 2)))

lemma boundWeight_pos {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) : 0 < boundWeight γ W := by
  have h := (boundFrequency_spec hγ hW).1
  have h1 : 0 < boundFrequency γ W ^ 2 - W ^ 2 := by nlinarith
  rw [boundWeight]
  have := Real.pi_pos
  positivity

/-- The weight is the residue factor `1 / (1 - S̃'(ω_b))` of the resolvent at the bound state,
where `S̃` is the level shift above the band. -/
theorem boundWeight_eq_deriv {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    boundWeight γ W = 1 / (1 - deriv (outerShift γ W) (boundFrequency γ W)) := by
  have h := (boundFrequency_spec hγ hW).1
  set ω := boundFrequency γ W with hω
  have hpi := Real.pi_pos
  have h1 : 0 < ω - W := by linarith
  have h2 : 0 < ω + W := by linarith
  have h3 : 0 < ω ^ 2 - W ^ 2 := by nlinarith
  have hd : HasDerivAt (outerShift γ W) (γ / Real.pi *
      (((1 : ℝ) * (ω - W) - (ω + W) * 1) / (ω - W) ^ 2 / ((ω + W) / (ω - W)))) ω :=
    ((((hasDerivAt_id ω).add_const W).div ((hasDerivAt_id ω).sub_const W) h1.ne').log
      (div_pos h2 h1).ne').const_mul _
  rw [hd.deriv, boundWeight, ← hω]
  congr 1
  have h4 : ω ^ 2 - W ^ 2 = (ω - W) * (ω + W) := by ring
  rw [h4]
  field_simp
  ring

/-- The spectral measure of the coupled mode: the density `bandDensity` on the band and two point
masses `Z` at the bound-state frequencies `±ω_b`. -/
noncomputable def modeMeasure (γ W : ℝ) : Measure ℝ :=
  volume.withDensity (fun ω => ENNReal.ofReal (bandDensity γ W ω))
    + ENNReal.ofReal (boundWeight γ W) •
      (Measure.dirac (boundFrequency γ W) + Measure.dirac (-boundFrequency γ W))

/-! ### The resolvent denominator in the strip variable `z = W coth (ζ/2)` -/

/-- `z sinh(ζ/2) - W cosh(ζ/2)`, which vanishes where `W coth(ζ/2) = z`. -/
noncomputable def poleFactor (W : ℝ) (z ζ : ℂ) : ℂ :=
  z * Complex.sinh (ζ / 2) - W * Complex.cosh (ζ / 2)

/-- `W cosh(ζ/2) - k ζ sinh(ζ/2)`, which vanishes where `W coth(ζ/2) = k ζ`. -/
noncomputable def levelFactor (W k : ℝ) (ζ : ℂ) : ℂ :=
  W * Complex.cosh (ζ / 2) - k * ζ * Complex.sinh (ζ / 2)

lemma differentiable_poleFactor (W : ℝ) (z : ℂ) : Differentiable ℂ (poleFactor W z) := by
  unfold poleFactor
  fun_prop

lemma differentiable_levelFactor (W k : ℝ) : Differentiable ℂ (levelFactor W k) := by
  unfold levelFactor
  fun_prop

lemma levelFactor_neg (W k : ℝ) (ζ : ℂ) : levelFactor W k (-ζ) = levelFactor W k ζ := by
  rw [levelFactor, levelFactor, neg_div, Complex.cosh_neg, Complex.sinh_neg]
  ring

lemma hasDerivAt_sinh_half (ζ : ℂ) :
    HasDerivAt (fun ζ : ℂ => Complex.sinh (ζ / 2)) (Complex.cosh (ζ / 2) * (1 / 2)) ζ :=
  ((hasDerivAt_id ζ).div_const 2).csinh

lemma hasDerivAt_cosh_half (ζ : ℂ) :
    HasDerivAt (fun ζ : ℂ => Complex.cosh (ζ / 2)) (Complex.sinh (ζ / 2) * (1 / 2)) ζ :=
  ((hasDerivAt_id ζ).div_const 2).ccosh

lemma deriv_poleFactor (W : ℝ) (z ζ : ℂ) : deriv (poleFactor W z) ζ
    = (z * Complex.cosh (ζ / 2) - W * Complex.sinh (ζ / 2)) / 2 := by
  have h := ((hasDerivAt_sinh_half ζ).const_mul z).sub
    ((hasDerivAt_cosh_half ζ).const_mul (W : ℂ))
  have h' : HasDerivAt (poleFactor W z) _ ζ := h
  rw [h'.deriv]
  ring

lemma deriv_levelFactor (W k : ℝ) (ζ : ℂ) : deriv (levelFactor W k) ζ
    = W * Complex.sinh (ζ / 2) / 2 - k * Complex.sinh (ζ / 2)
      - k * ζ * Complex.cosh (ζ / 2) / 2 := by
  have h := ((hasDerivAt_cosh_half ζ).const_mul (W : ℂ)).sub
    (((hasDerivAt_id ζ).const_mul (k : ℂ)).mul (hasDerivAt_sinh_half ζ))
  have h' : HasDerivAt (levelFactor W k) _ ζ := h
  rw [h'.deriv]
  simp only [id]
  ring

lemma sinh_half_split (u v : ℝ) : Complex.sinh (((u : ℂ) + (v : ℂ) * Complex.I) / 2)
    = ((Real.sinh (u / 2) * Real.cos (v / 2) : ℝ) : ℂ)
      + ((Real.cosh (u / 2) * Real.sin (v / 2) : ℝ) : ℂ) * Complex.I := by
  have h : ((u : ℂ) + (v : ℂ) * Complex.I) / 2
      = ((u / 2 : ℝ) : ℂ) + ((v / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  push_cast
  ring

lemma cosh_half_split (u v : ℝ) : Complex.cosh (((u : ℂ) + (v : ℂ) * Complex.I) / 2)
    = ((Real.cosh (u / 2) * Real.cos (v / 2) : ℝ) : ℂ)
      + ((Real.sinh (u / 2) * Real.sin (v / 2) : ℝ) : ℂ) * Complex.I := by
  have h : ((u : ℂ) + (v : ℂ) * Complex.I) / 2
      = ((u / 2 : ℝ) : ℂ) + ((v / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  push_cast
  ring

lemma levelFactor_ne_zero_of_pos {W k : ℝ} (hW : 0 < W) (hk : 0 < k) {u v : ℝ}
    (hv : 0 < v) (hv' : v ≤ Real.pi) : levelFactor W k ((u : ℂ) + (v : ℂ) * Complex.I) ≠ 0 := by
  intro h
  rw [levelFactor, sinh_half_split, cosh_half_split] at h
  have hs : 0 < Real.sin (v / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos (v / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hch := Real.cosh_pos (u / 2)
  have hid := Real.cosh_sq (u / 2)
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im] at h1 h2
  set S := Real.sinh (u / 2)
  set D := Real.cosh (u / 2)
  set s := Real.sin (v / 2)
  set c := Real.cos (v / 2)
  have key : -(W * (s * c)) = k * v * (S ^ 2 * c ^ 2 + D ^ 2 * s ^ 2) := by
    linear_combination (S * c) * h2 - (D * s) * h1 + W * s * c * hid
  have h3 : 0 < k * v * (S ^ 2 * c ^ 2 + D ^ 2 * s ^ 2) := by positivity
  have h4 : 0 ≤ W * (s * c) := by positivity
  linarith

lemma levelFactor_ne_zero {W k : ℝ} (hW : 0 < W) (hk : 0 < k) {ζ : ℂ}
    (hζ : |ζ.im| ≤ Real.pi) (h0 : ζ.im ≠ 0) : levelFactor W k ζ ≠ 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hζ
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [← levelFactor_neg, ← Complex.re_add_im (-ζ)]
    exact levelFactor_ne_zero_of_pos hW hk (by simpa using h) (by simpa using by linarith)
  · rw [← Complex.re_add_im ζ]
    exact levelFactor_ne_zero_of_pos hW hk h h2

lemma exp_split_lower (p q ζ : ℂ) :
    ‖p‖ * Real.exp (ζ.re / 2) - ‖q‖ * Real.exp (-(ζ.re / 2))
      ≤ ‖p * Complex.exp (ζ / 2) + q * Complex.exp (-(ζ / 2))‖ := by
  have h1 : ‖p * Complex.exp (ζ / 2)‖ = ‖p‖ * Real.exp (ζ.re / 2) := by
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp
  have h2 : ‖q * Complex.exp (-(ζ / 2))‖ = ‖q‖ * Real.exp (-(ζ.re / 2)) := by
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp
  have h3 := norm_sub_norm_le (p * Complex.exp (ζ / 2)) (-(q * Complex.exp (-(ζ / 2))))
  rwa [norm_neg, h1, h2, sub_neg_eq_add] at h3

lemma poleFactor_exp (W : ℝ) (z ζ : ℂ) : poleFactor W z ζ
    = ((z - W) / 2) * Complex.exp (ζ / 2) + (-(z + W) / 2) * Complex.exp (-(ζ / 2)) := by
  rw [poleFactor, Complex.sinh, Complex.cosh]
  ring

lemma levelFactor_exp (W k : ℝ) (ζ : ℂ) : levelFactor W k ζ
    = ((W - k * ζ) / 2) * Complex.exp (ζ / 2)
      + ((W + k * ζ) / 2) * Complex.exp (-(ζ / 2)) := by
  rw [levelFactor, Complex.sinh, Complex.cosh]
  ring

lemma exp_growth_pos {p : ℂ} (hp : p ≠ 0) (q : ℂ) : ∃ T : ℝ, ∀ ζ : ℂ, T ≤ ζ.re →
    ‖p‖ / 2 * Real.exp (ζ.re / 2)
      ≤ ‖p * Complex.exp (ζ / 2) + q * Complex.exp (-(ζ / 2))‖ := by
  have hp0 : 0 < ‖p‖ := norm_pos_iff.mpr hp
  refine ⟨4 * ‖q‖ / ‖p‖, fun ζ hζ => le_trans ?_ (exp_split_lower p q ζ)⟩
  have hT : 0 ≤ 4 * ‖q‖ / ‖p‖ := by positivity
  have h1 : Real.exp (-(ζ.re / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 := Real.add_one_le_exp (ζ.re / 2)
  have h3 : 4 * ‖q‖ ≤ ζ.re * ‖p‖ := (div_le_iff₀ hp0).mp hζ
  have h4 : ‖q‖ * Real.exp (-(ζ.re / 2)) ≤ ‖q‖ :=
    mul_le_of_le_one_right (norm_nonneg q) h1
  have h5 := mul_le_mul_of_nonneg_left h2 hp0.le
  nlinarith

lemma poleFactor_growth {W : ℝ} {z : ℂ} (h1 : z - W ≠ 0) (h2 : z + W ≠ 0) :
    ∃ δ T : ℝ, 0 < δ ∧ ∀ ζ : ℂ, T ≤ |ζ.re| →
      δ * Real.exp (|ζ.re| / 2) ≤ ‖poleFactor W z ζ‖ := by
  have hp : (z - W) / 2 ≠ 0 := div_ne_zero h1 two_ne_zero
  have hq : -(z + W) / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h2) two_ne_zero
  obtain ⟨T1, hT1⟩ := exp_growth_pos hp (-(z + W) / 2)
  obtain ⟨T2, hT2⟩ := exp_growth_pos hq ((z - W) / 2)
  refine ⟨min (‖(z - W) / 2‖ / 2) (‖-(z + W) / 2‖ / 2), max T1 T2,
    lt_min (half_pos (norm_pos_iff.mpr hp)) (half_pos (norm_pos_iff.mpr hq)), fun ζ hζ => ?_⟩
  rcases le_total 0 ζ.re with h | h
  · rw [abs_of_nonneg h] at hζ ⊢
    rw [poleFactor_exp]
    refine le_trans ?_ (hT1 ζ ((le_max_left _ _).trans hζ))
    gcongr
    exact min_le_left _ _
  · rw [abs_of_nonpos h] at hζ ⊢
    have h3 := hT2 (-ζ) (by simpa using (le_max_right _ _).trans hζ)
    rw [neg_div 2 ζ, neg_neg, Complex.neg_re] at h3
    have e : poleFactor W z ζ = -(z + W) / 2 * Complex.exp (-(ζ / 2))
        + (z - W) / 2 * Complex.exp (ζ / 2) := by rw [poleFactor_exp]; ring
    rw [e]
    refine le_trans ?_ h3
    gcongr
    exact min_le_right _ _

lemma levelFactor_growth_pos {W k : ℝ} (hW : 0 < W) (hk : 0 < k) {ζ : ℂ}
    (h2 : 2 ≤ ζ.re) (h3 : 3 * W + 1 ≤ k * ζ.re) :
    1 / 4 * Real.exp (ζ.re / 2) ≤ ‖levelFactor W k ζ‖ := by
  rw [levelFactor_exp]
  refine le_trans ?_ (exp_split_lower _ _ ζ)
  have hm : ‖(k : ℂ) * ζ‖ = k * ‖ζ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
  have hnW : ‖(W : ℂ)‖ = W := by rw [Complex.norm_real, Real.norm_of_nonneg hW.le]
  have hm2 : 3 * W + 1 ≤ k * ‖ζ‖ :=
    h3.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_re_le_norm ζ)) hk.le)
  have hp : (k * ‖ζ‖ - W) / 2 ≤ ‖((W : ℂ) - k * ζ) / 2‖ := by
    rw [norm_div, Complex.norm_ofNat, norm_sub_rev]
    have := norm_sub_norm_le ((k : ℂ) * ζ) W
    rw [hm, hnW] at this
    linarith
  have hq : ‖((W : ℂ) + k * ζ) / 2‖ ≤ (W + k * ‖ζ‖) / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    have := norm_add_le (W : ℂ) ((k : ℂ) * ζ)
    rw [hm, hnW] at this
    linarith
  have he : 2 ≤ Real.exp (ζ.re / 2) := by
    have := Real.add_one_le_exp (ζ.re / 2)
    linarith
  have he' : Real.exp (-(ζ.re / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h5 := mul_le_mul_of_nonneg_right hp (Real.exp_pos (ζ.re / 2)).le
  have h6 : ‖((W : ℂ) + k * ζ) / 2‖ * Real.exp (-(ζ.re / 2)) ≤ (W + k * ‖ζ‖) / 2 :=
    (mul_le_of_le_one_right (norm_nonneg _) he').trans hq
  have h7 := mul_nonneg (sub_nonneg.mpr hm2) (by linarith : 0 ≤ Real.exp (ζ.re / 2) - 1)
  have h8 := mul_nonneg hW.le (sub_nonneg.mpr he)
  nlinarith

lemma levelFactor_growth {W k : ℝ} (hW : 0 < W) (hk : 0 < k) :
    ∃ T : ℝ, ∀ ζ : ℂ, T ≤ |ζ.re| →
      1 / 4 * Real.exp (|ζ.re| / 2) ≤ ‖levelFactor W k ζ‖ := by
  refine ⟨max 2 ((3 * W + 1) / k), fun ζ hζ => ?_⟩
  have h1 := (le_max_left _ _).trans hζ
  have h2 : 3 * W + 1 ≤ k * |ζ.re| := by
    have := (div_le_iff₀ hk).mp ((le_max_right _ _).trans hζ)
    linarith
  rcases le_total 0 ζ.re with h | h
  · rw [abs_of_nonneg h] at h1 h2 ⊢
    exact levelFactor_growth_pos hW hk h1 h2
  · rw [abs_of_nonpos h] at h1 h2 ⊢
    rw [← levelFactor_neg]
    have := levelFactor_growth_pos hW hk (ζ := -ζ) (by simpa using h1) (by simpa using h2)
    simpa using this

/-- The product of the two factors grows faster than any cubic, uniformly on the strip. -/
lemma product_growth {W k : ℝ} (hW : 0 < W) (hk : 0 < k) {z : ℂ} (h1 : z - W ≠ 0)
    (h2 : z + W ≠ 0) (a b c : ℂ) : ∃ C T : ℝ, ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → T ≤ |ζ.re| →
      poleFactor W z ζ * levelFactor W k ζ ≠ 0 ∧
      (1 + ζ.re ^ 2) * ‖(ζ - a) * ((ζ - b) * (ζ - c))‖
        ≤ C * ‖poleFactor W z ζ * levelFactor W k ζ‖ := by
  obtain ⟨δ, T1, hδ, hA⟩ := poleFactor_growth h1 h2
  obtain ⟨T2, hE⟩ := levelFactor_growth hW hk
  set M : ℝ := 1 + Real.pi + ‖a‖ + ‖b‖ + ‖c‖ with hM
  refine ⟨960 * Real.exp M / δ, max T1 T2, fun ζ hi hr => ?_⟩
  have a1 := hA ζ ((le_max_left _ _).trans hr)
  have a2 := hE ζ ((le_max_right _ _).trans hr)
  have hlow : δ / 4 * Real.exp |ζ.re| ≤ ‖poleFactor W z ζ * levelFactor W k ζ‖ := by
    rw [norm_mul]
    calc _ = (δ * Real.exp (|ζ.re| / 2)) * (1 / 4 * Real.exp (|ζ.re| / 2)) := by
          have : Real.exp |ζ.re| = Real.exp (|ζ.re| / 2) * Real.exp (|ζ.re| / 2) := by
            rw [← Real.exp_add]; ring_nf
          rw [this]; ring
      _ ≤ _ := by gcongr
  refine ⟨norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlow), ?_⟩
  set t : ℝ := |ζ.re| + M with ht
  have hpi := Real.pi_pos
  have hnζ : ‖ζ‖ ≤ |ζ.re| + Real.pi := (Complex.norm_le_abs_re_add_abs_im ζ).trans (by linarith)
  have na := norm_nonneg a
  have nb := norm_nonneg b
  have nc := norm_nonneg c
  have nr := abs_nonneg ζ.re
  have f1 : ‖ζ - a‖ ≤ t := (norm_sub_le _ _).trans (by linarith)
  have f2 : ‖ζ - b‖ ≤ t := (norm_sub_le _ _).trans (by linarith)
  have f3 : ‖ζ - c‖ ≤ t := (norm_sub_le _ _).trans (by linarith)
  have ht1 : 1 ≤ t := by linarith
  have f4 : 1 + ζ.re ^ 2 ≤ 2 * t ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have f5 : t ^ 5 ≤ 120 * Real.exp t := by
    have := Real.pow_div_factorial_le_exp t (by linarith) 5
    rw [div_le_iff₀ (by positivity)] at this
    norm_num [Nat.factorial] at this
    linarith
  have f6 : Real.exp t = Real.exp M * Real.exp |ζ.re| := by rw [← Real.exp_add, ht, add_comm]
  rw [norm_mul, norm_mul]
  calc (1 + ζ.re ^ 2) * (‖ζ - a‖ * (‖ζ - b‖ * ‖ζ - c‖)) ≤ 2 * t ^ 2 * (t * (t * t)) := by
        gcongr
    _ = 2 * t ^ 5 := by ring
    _ ≤ 240 * (Real.exp M * Real.exp |ζ.re|) := by rw [← f6]; linarith
    _ = 960 * Real.exp M / δ * (δ / 4 * Real.exp |ζ.re|) := by field_simp; ring
    _ ≤ _ := by gcongr

/-! ### The edges of the strip are the two sides of the band -/

/-- The parametrization `u ↦ W tanh(u/2)` of the band. -/
noncomputable def bandMap (W u : ℝ) : ℝ := W * (Real.sinh (u / 2) / Real.cosh (u / 2))

lemma bandMap_mem {W : ℝ} (hW : 0 < W) (u : ℝ) : bandMap W u ∈ Ioo (-W) W := by
  have hc := Real.cosh_pos (u / 2)
  have h1 := Real.sinh_lt_cosh (u / 2)
  have h2 := Real.sinh_lt_cosh (-(u / 2))
  rw [Real.sinh_neg, Real.cosh_neg] at h2
  have h3 : Real.sinh (u / 2) / Real.cosh (u / 2) < 1 := (div_lt_one hc).mpr h1
  have h4 : -1 < Real.sinh (u / 2) / Real.cosh (u / 2) := by
    rw [lt_div_iff₀ hc]
    linarith
  constructor <;> rw [bandMap] <;> nlinarith

lemma bandMap_ratio {W : ℝ} (hW : 0 < W) (u : ℝ) :
    (W + bandMap W u) / (W - bandMap W u) = Real.exp u := by
  have hc := Real.cosh_pos (u / 2)
  have h1 := bandMap_mem hW u
  have h2 : W - bandMap W u ≠ 0 := by linarith [h1.2]
  have e1 : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (u / 2) * (Real.cosh (u / 2) - Real.sinh (u / 2)) = 1 := by
    rw [Real.cosh_sub_sinh, ← Real.exp_add]; simp
  have e3 := Real.cosh_add_sinh (u / 2)
  rw [div_eq_iff h2, e1, bandMap]
  field_simp
  rw [e3]
  linear_combination (-Real.exp (u / 2)) * e2

lemma bandMap_image {W : ℝ} (hW : 0 < W) : bandMap W '' univ = Ioo (-W) W := by
  ext y
  constructor
  · rintro ⟨u, -, rfl⟩
    exact bandMap_mem hW u
  · intro hy
    have h1 : 0 < W + y := by linarith [hy.1]
    have h2 : 0 < W - y := by linarith [hy.2]
    refine ⟨Real.log ((W + y) / (W - y)), mem_univ _, ?_⟩
    have h := bandMap_ratio hW (Real.log ((W + y) / (W - y)))
    have hm := bandMap_mem hW (Real.log ((W + y) / (W - y)))
    have h3 : W - bandMap W (Real.log ((W + y) / (W - y))) ≠ 0 := by linarith [hm.2]
    rw [Real.exp_log (div_pos h1 h2), div_eq_div_iff h3 h2.ne'] at h
    nlinarith

lemma bandMap_injective {W : ℝ} (hW : 0 < W) : Function.Injective (bandMap W) := by
  intro u v h
  have h1 := bandMap_ratio hW u
  rw [h, bandMap_ratio hW v] at h1
  exact (Real.exp_injective h1).symm

lemma bandShift_bandMap {W : ℝ} (hW : 0 < W) (γ u : ℝ) :
    bandShift γ W (bandMap W u) = γ / Real.pi * u := by
  rw [bandShift, bandMap_ratio hW, Real.log_exp]

lemma hasDerivAt_bandMap (W u : ℝ) :
    HasDerivAt (bandMap W) (W / (2 * Real.cosh (u / 2) ^ 2)) u := by
  have hc := (Real.cosh_pos (u / 2)).ne'
  have h1 : HasDerivAt (fun u : ℝ => Real.sinh (u / 2)) (Real.cosh (u / 2) * (1 / 2)) u :=
    ((hasDerivAt_id u).div_const 2).sinh
  have h2 : HasDerivAt (fun u : ℝ => Real.cosh (u / 2)) (Real.sinh (u / 2) * (1 / 2)) u :=
    ((hasDerivAt_id u).div_const 2).cosh
  have h3 := (h1.div h2 hc).const_mul W
  have h4 : W * ((Real.cosh (u / 2) * (1 / 2) * Real.cosh (u / 2)
      - Real.sinh (u / 2) * (Real.sinh (u / 2) * (1 / 2))) / Real.cosh (u / 2) ^ 2)
      = W / (2 * Real.cosh (u / 2) ^ 2) := by
    have := Real.cosh_sq (u / 2)
    have h5 : Real.cosh (u / 2) * (1 / 2) * Real.cosh (u / 2)
        - Real.sinh (u / 2) * (Real.sinh (u / 2) * (1 / 2)) = 1 / 2 := by linarith
    rw [h5]
    field_simp
  rw [h4] at h3
  exact h3

lemma integral_band_eq {W : ℝ} (hW : 0 < W) (f : ℝ → ℂ) :
    ∫ ω in Ioo (-W) W, f ω
      = ∫ u : ℝ, ((W / (2 * Real.cosh (u / 2) ^ 2) : ℝ) : ℂ) * f (bandMap W u) := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (hasDerivAt_bandMap W u).hasDerivWithinAt) (bandMap_injective hW).injOn f
  rw [bandMap_image hW, setIntegral_univ] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [abs_of_pos (div_pos hW (by have := Real.cosh_pos (u / 2); positivity)),
    Complex.real_smul]

lemma edge_value {W k : ℝ} (z : ℂ) (u : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    poleFactor W z ((u : ℂ) + ((σ * Real.pi : ℝ) : ℂ) * Complex.I)
        * levelFactor W k ((u : ℂ) + ((σ * Real.pi : ℝ) : ℂ) * Complex.I)
      = -((Real.cosh (u / 2) : ℂ) ^ 2 * (z - bandMap W u)
          * (bandMap W u - k * u - σ * (k * Real.pi) * Complex.I)) := by
  have hsin : Real.sin (σ * Real.pi / 2) = σ := by
    have h0 : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ
    rcases mul_eq_zero.mp h0 with h | h
    · rw [sub_eq_zero.mp h, one_mul, Real.sin_pi_div_two]
    · rw [eq_neg_of_add_eq_zero_left h, neg_one_mul, neg_div, Real.sin_neg,
        Real.sin_pi_div_two]
  have hcos : Real.cos (σ * Real.pi / 2) = 0 := by
    have := Real.sin_sq_add_cos_sq (σ * Real.pi / 2)
    rw [hsin, hσ] at this
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have hx0 : W * Real.sinh (u / 2) = bandMap W u * Real.cosh (u / 2) := by
    have hc := (Real.cosh_pos (u / 2)).ne'
    rw [bandMap]
    field_simp
  have hx : (W : ℂ) * (Real.sinh (u / 2) : ℂ)
      = (bandMap W u : ℂ) * (Real.cosh (u / 2) : ℂ) := by exact_mod_cast hx0
  have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  rw [poleFactor, levelFactor, sinh_half_split, cosh_half_split, hsin, hcos]
  simp only [Complex.ofReal_mul, mul_zero, Complex.ofReal_zero, zero_add]
  generalize (Real.sinh (u / 2) : ℂ) = S at hx ⊢
  generalize (Real.cosh (u / 2) : ℂ) = C at hx ⊢
  generalize (bandMap W u : ℂ) = x at hx ⊢
  have hA : z * (C * σ * Complex.I) - W * (S * σ * Complex.I)
      = σ * Complex.I * (C * (z - x)) := by
    linear_combination (-(σ : ℂ) * Complex.I) * hx
  have hB : (W : ℂ) * (S * σ * Complex.I)
      - k * (u + σ * Real.pi * Complex.I) * (C * σ * Complex.I)
      = σ * Complex.I * (C * (x - k * u - σ * (k * Real.pi) * Complex.I)) := by
    linear_combination ((σ : ℂ) * Complex.I) * hx
  rw [hA, hB]
  linear_combination (C ^ 2 * (z - x) * (x - k * u - σ * (k * Real.pi) * Complex.I))
    * ((σ : ℂ) ^ 2 * Complex.I_sq - hσ')

/-- The jump of the reciprocal across the strip is the spectral density, in the band variable. -/
lemma edge_jump {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {z : ℂ} (hz : 0 < z.im) (u : ℝ) :
    1 / (poleFactor W z ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)
        * levelFactor W (γ / Real.pi) ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I))
      - 1 / (poleFactor W z ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)
        * levelFactor W (γ / Real.pi) ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I))
      = 4 * Real.pi * Complex.I / W * (((W / (2 * Real.cosh (u / 2) ^ 2) : ℝ) : ℂ)
        * ((bandDensity γ W (bandMap W u) : ℂ) * (1 / (z - bandMap W u)))) := by
  have hpi := Real.pi_pos
  have e1 := edge_value (W := W) (k := γ / Real.pi) z u (σ := -1) (by norm_num)
  have e2 := edge_value (W := W) (k := γ / Real.pi) z u (σ := 1) (by norm_num)
  rw [neg_one_mul] at e1
  rw [one_mul] at e2
  rw [e1, e2, bandDensity, indicator_of_mem (bandMap_mem hW u), bandShift_bandMap hW]
  have hk : ((γ / Real.pi : ℝ) : ℂ) * (Real.pi : ℂ) = γ := by
    have : γ / Real.pi * Real.pi = γ := by field_simp
    exact_mod_cast this
  rw [hk]
  have hzx : z - (bandMap W u : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hC : (Real.cosh (u / 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos (u / 2)).ne'
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  set d : ℝ := bandMap W u - γ / Real.pi * u with hd
  have hdc : (bandMap W u : ℂ) - ((γ / Real.pi : ℝ) : ℂ) * u = (d : ℂ) := by
    rw [hd]; push_cast; ring
  rw [hdc]
  have n1 : (d : ℂ) - ((-1 : ℝ) : ℂ) * γ * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have n2 : (d : ℂ) - ((1 : ℝ) : ℂ) * γ * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hprod : ((d : ℂ) - ((-1 : ℝ) : ℂ) * γ * Complex.I)
      * ((d : ℂ) - ((1 : ℝ) : ℂ) * γ * Complex.I) = (d : ℂ) ^ 2 + (γ : ℂ) ^ 2 := by
    push_cast
    linear_combination (-(γ : ℂ) ^ 2) * Complex.I_sq
  have n3 : (d : ℂ) ^ 2 + (γ : ℂ) ^ 2 ≠ 0 := hprod ▸ mul_ne_zero n1 n2
  have hdiff : 1 / ((d : ℂ) - ((-1 : ℝ) : ℂ) * γ * Complex.I)
      - 1 / ((d : ℂ) - ((1 : ℝ) : ℂ) * γ * Complex.I)
      = -(2 * γ * Complex.I) / ((d : ℂ) ^ 2 + (γ : ℂ) ^ 2) := by
    rw [div_sub_div _ _ n1 n2, hprod]
    congr 1
    push_cast
    ring
  generalize (Real.cosh (u / 2)) = C at hC ⊢
  generalize z - (bandMap W u : ℂ) = y at hzx ⊢
  have hL : ∀ v : ℂ, 1 / -((C : ℂ) ^ 2 * y * v) = -(1 / ((C : ℂ) ^ 2 * y)) * (1 / v) := by
    intro v
    rw [one_div, one_div, one_div, inv_neg, mul_inv ((C : ℂ) ^ 2 * y) v]
    ring
  rw [hL, hL, ← mul_sub, hdiff]
  push_cast
  field_simp
  ring

/-! ### The three zeros -/

/-- The zero of `poleFactor W z` in the open strip. -/
noncomputable def stripRoot (W : ℝ) (z : ℂ) : ℂ := Complex.log (z + W) - Complex.log (z - W)

lemma add_real_ne_zero {z : ℂ} (hz : 0 < z.im) (x : ℝ) : z + x ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma sub_real_ne_zero {z : ℂ} (hz : 0 < z.im) (x : ℝ) : z - x ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma arg_mem_of_im_pos {w : ℂ} (hw : 0 < w.im) : 0 ≤ w.arg ∧ w.arg < Real.pi := by
  refine ⟨Complex.arg_nonneg_iff.mpr hw.le, lt_of_le_of_ne (Complex.arg_le_pi w) fun h => ?_⟩
  exact hw.ne' (Complex.arg_eq_pi_iff.mp h).2

lemma stripRoot_im (W : ℝ) {z : ℂ} (hz : 0 < z.im) : |(stripRoot W z).im| < Real.pi := by
  have h1 := arg_mem_of_im_pos (w := z + W) (by simpa using hz)
  have h2 := arg_mem_of_im_pos (w := z - W) (by simpa using hz)
  rw [stripRoot, Complex.sub_im, Complex.log_im, Complex.log_im, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma stripRoot_exp (W : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Complex.exp (stripRoot W z) * (z - W) = z + W := by
  have h1 := add_real_ne_zero hz W
  have h2 := sub_real_ne_zero hz W
  rw [stripRoot, Complex.exp_sub, Complex.exp_log h1, Complex.exp_log h2, div_mul_cancel₀ _ h2]

lemma poleFactor_eq_zero_iff_exp (W : ℝ) (z ζ : ℂ) :
    poleFactor W z ζ = 0 ↔ Complex.exp ζ * (z - W) = z + W := by
  have hE : Complex.exp ζ = Complex.exp (ζ / 2) * Complex.exp (ζ / 2) := by
    rw [← Complex.exp_add]; ring_nf
  have hI : Complex.exp (-(ζ / 2)) * Complex.exp (ζ / 2) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [poleFactor_exp, hE]
  constructor
  · intro h
    linear_combination 2 * Complex.exp (ζ / 2) * h + (z + W) * hI
  · intro h
    apply mul_right_cancel₀ (Complex.exp_ne_zero (ζ / 2))
    linear_combination h / 2 - (z + W) / 2 * hI

lemma poleFactor_eq_zero (W : ℝ) {z ζ : ℂ} (hz : 0 < z.im) (hζ : |ζ.im| ≤ Real.pi)
    (h : poleFactor W z ζ = 0) : ζ = stripRoot W z := by
  have h1 := (poleFactor_eq_zero_iff_exp W z ζ).mp h
  rw [← stripRoot_exp W hz] at h1
  have h2 := mul_right_cancel₀ (sub_real_ne_zero hz W) h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
  have h3 := congrArg Complex.im hn
  have h4 := abs_lt.mp (stripRoot_im W hz)
  have h5 := abs_le.mp hζ
  have hpi := Real.pi_pos
  simp at h3
  have h6 : (n : ℝ) < 1 := by nlinarith
  have h7 : (-1 : ℝ) < n := by nlinarith
  have h8 : n = 0 := by
    have : n < 1 := by exact_mod_cast h6
    have : -1 < n := by exact_mod_cast h7
    omega
  rw [hn, h8]
  simp

/-- The strip position of the bound state, `π ω_b / γ`. -/
noncomputable def boundStrip (γ W : ℝ) : ℝ := Real.pi * boundFrequency γ W / γ

lemma boundStrip_pos {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) : 0 < boundStrip γ W :=
  div_pos (mul_pos Real.pi_pos (hW.trans (boundFrequency_spec hγ hW).1)) hγ

lemma boundStrip_eq {γ W : ℝ} (hγ : 0 < γ) :
    γ / Real.pi * boundStrip γ W = boundFrequency γ W := by
  have := Real.pi_pos
  rw [boundStrip]
  field_simp

lemma boundStrip_hyp {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    boundFrequency γ W * Real.sinh (boundStrip γ W / 2)
      = W * Real.cosh (boundStrip γ W / 2) :=
  (outerShift_fixed_iff hγ hW (boundFrequency_spec hγ hW).1).mp (boundFrequency_spec hγ hW).2

lemma levelFactor_ofReal (W k u : ℝ) : levelFactor W k (u : ℂ)
    = ((W * Real.cosh (u / 2) - k * u * Real.sinh (u / 2) : ℝ) : ℂ) := by
  rw [levelFactor]
  push_cast
  ring

lemma level_real_zero {γ W u : ℝ} (hγ : 0 < γ) (hW : 0 < W) (hu : 0 < u)
    (h : W * Real.cosh (u / 2) - γ / Real.pi * u * Real.sinh (u / 2) = 0) :
    u = boundStrip γ W := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sinh (u / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hsc := Real.sinh_lt_cosh (u / 2)
  have hω : W < γ / Real.pi * u := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_right hcon hs.le
    nlinarith
  have hu' : Real.pi * (γ / Real.pi * u) / γ = u := by field_simp
  have h1 := eq_boundFrequency hγ hW hω
    ((outerShift_fixed_iff hγ hW hω).mpr (by rw [hu']; linarith))
  rw [boundStrip, ← h1, hu']

lemma levelFactor_eq_zero {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {ζ : ℂ}
    (hζ : |ζ.im| ≤ Real.pi) (h : levelFactor W (γ / Real.pi) ζ = 0) :
    ζ = (boundStrip γ W : ℂ) ∨ ζ = ((-boundStrip γ W : ℝ) : ℂ) := by
  have him : ζ.im = 0 := by
    by_contra h0
    exact levelFactor_ne_zero hW (div_pos hγ Real.pi_pos) hζ h0 h
  have hre : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [hre] at h ⊢
  rcases lt_trichotomy ζ.re 0 with h1 | h1 | h1
  · right
    rw [← levelFactor_neg, ← Complex.ofReal_neg, levelFactor_ofReal] at h
    have := level_real_zero hγ hW (neg_pos.mpr h1) (by exact_mod_cast h)
    rw [← this, neg_neg]
  · rw [h1, levelFactor_ofReal] at h
    simp at h
    exact absurd h hW.ne'
  · left
    rw [levelFactor_ofReal] at h
    rw [level_real_zero hγ hW h1 (by exact_mod_cast h)]

lemma levelFactor_bound {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    levelFactor W (γ / Real.pi) (boundStrip γ W : ℂ) = 0 := by
  rw [levelFactor_ofReal, boundStrip_eq hγ, boundStrip_hyp hγ hW, sub_self, Complex.ofReal_zero]

/-- The residue at a bound state is its weight. -/
lemma bound_residue {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    Real.sinh (boundStrip γ W / 2) * (W * Real.sinh (boundStrip γ W / 2) / 2
      - γ / Real.pi * Real.sinh (boundStrip γ W / 2)
      - boundFrequency γ W * Real.cosh (boundStrip γ W / 2) / 2)
      = -(W / 2) / boundWeight γ W := by
  have hpi := Real.pi_pos
  have h1 := boundStrip_hyp hγ hW
  have h2 := Real.cosh_sq (boundStrip γ W / 2)
  have h3 := (boundFrequency_spec hγ hW).1
  set S := Real.sinh (boundStrip γ W / 2)
  set C := Real.cosh (boundStrip γ W / 2)
  rw [boundWeight]
  set ω := boundFrequency γ W
  have h4 : 0 < ω ^ 2 - W ^ 2 := by nlinarith
  have hC : C = ω * S / W := by field_simp; linarith
  have hS : S ^ 2 = W ^ 2 / (ω ^ 2 - W ^ 2) := by
    rw [hC] at h2
    field_simp at h2 ⊢
    linear_combination h2
  have h5 : S * (W * S / 2 - γ / Real.pi * S - ω * C / 2)
      = S ^ 2 * (W / 2 - γ / Real.pi - ω ^ 2 / (2 * W)) := by
    rw [hC]
    field_simp
  rw [h5, hS, div_div_eq_mul_div, div_one]
  field_simp
  ring

/-- The self-energy of the flat band, `(γ/π) ∫ dξ / (z - ξ)` over the band. -/
noncomputable def selfEnergy (γ W : ℝ) (z : ℂ) : ℂ :=
  (γ / Real.pi : ℝ) * ∫ ξ in (-W)..W, 1 / (z - ξ)

lemma selfEnergy_eq (γ W : ℝ) {z : ℂ} (hz : 0 < z.im) :
    selfEnergy γ W z = (γ / Real.pi : ℝ) * stripRoot W z := by
  have hd : ∀ ξ ∈ uIcc (-W) W,
      HasDerivAt (fun ξ : ℝ => -Complex.log (z - ξ)) (1 / (z - ξ)) ξ := by
    intro ξ _
    have h1 : HasDerivAt (fun ξ : ℝ => z - (ξ : ℂ)) (-1) ξ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_sub z
    have h2 := (h1.clog_real (Complex.mem_slitPlane_iff.mpr
      (Or.inr (by simpa using hz.ne')))).neg
    convert h2 using 1
    ring
  have hc : IntervalIntegrable (fun ξ : ℝ => 1 / (z - (ξ : ℂ))) volume (-W) W := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.div (by fun_prop) fun ξ => sub_real_ne_zero hz ξ
  rw [selfEnergy, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc, stripRoot]
  congr 1
  push_cast
  ring_nf

lemma stripRoot_im_ne (W : ℝ) (hW : 0 < W) {z : ℂ} (hz : 0 < z.im) :
    (stripRoot W z).im ≠ 0 := by
  intro h
  have h1 : stripRoot W z = ((stripRoot W z).re : ℂ) := Complex.ext (by simp) (by simp [h])
  have h2 := stripRoot_exp W hz
  rw [h1, ← Complex.ofReal_exp] at h2
  set x := Real.exp (stripRoot W z).re
  have h3 := congrArg Complex.im h2
  have h4 := congrArg Complex.re h2
  simp at h3 h4
  have h5 : x = 1 := by
    have : (x - 1) * z.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h6 | h6
    · linarith
    · exact absurd h6 hz.ne'
  rw [h5] at h4
  linarith

/-- The resolvent denominator `z - Σ(z)` has no zero in the upper half-plane. -/
lemma sub_selfEnergy_ne_zero {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {z : ℂ} (hz : 0 < z.im) :
    z - selfEnergy γ W z ≠ 0 := by
  intro h
  apply levelFactor_ne_zero hW (div_pos hγ Real.pi_pos) (stripRoot_im W hz).le
    (stripRoot_im_ne W hW hz)
  have hroot : poleFactor W z (stripRoot W z) = 0 :=
    (poleFactor_eq_zero_iff_exp W z _).mpr (stripRoot_exp W hz)
  rw [selfEnergy_eq γ W hz] at h
  rw [poleFactor] at hroot
  rw [levelFactor]
  linear_combination Complex.sinh (stripRoot W z / 2) * h - hroot

/-- The derivatives of the product of the two factors at its three zeros. -/
lemma product_derivs {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {z : ℂ} (hz : 0 < z.im) :
    deriv (fun ζ => poleFactor W z ζ * levelFactor W (γ / Real.pi) ζ) (boundStrip γ W : ℂ)
        = -(W / 2) * (z - boundFrequency γ W) / boundWeight γ W ∧
    deriv (fun ζ => poleFactor W z ζ * levelFactor W (γ / Real.pi) ζ)
        ((-boundStrip γ W : ℝ) : ℂ)
        = -(W / 2) * (z + boundFrequency γ W) / boundWeight γ W ∧
    deriv (fun ζ => poleFactor W z ζ * levelFactor W (γ / Real.pi) ζ) (stripRoot W z)
        = W / 2 * (z - selfEnergy γ W z) := by
  have hprod : ∀ ζ : ℂ, deriv (fun ζ => poleFactor W z ζ * levelFactor W (γ / Real.pi) ζ) ζ
      = deriv (poleFactor W z) ζ * levelFactor W (γ / Real.pi) ζ
        + poleFactor W z ζ * deriv (levelFactor W (γ / Real.pi)) ζ := fun ζ =>
    deriv_fun_mul (differentiable_poleFactor W z ζ) (differentiable_levelFactor W _ ζ)
  have hres : (Real.sinh (boundStrip γ W / 2) : ℂ)
      * (W * Real.sinh (boundStrip γ W / 2) / 2
        - (γ / Real.pi : ℝ) * Real.sinh (boundStrip γ W / 2)
        - boundFrequency γ W * Real.cosh (boundStrip γ W / 2) / 2)
      = -(W / 2) / boundWeight γ W := by exact_mod_cast bound_residue hγ hW
  have hhyp : (boundFrequency γ W : ℂ) * Real.sinh (boundStrip γ W / 2)
      = W * Real.cosh (boundStrip γ W / 2) := by exact_mod_cast boundStrip_hyp hγ hW
  have hkb : ((γ / Real.pi : ℝ) : ℂ) * boundStrip γ W = boundFrequency γ W := by
    exact_mod_cast boundStrip_eq (W := W) hγ
  have hs : Complex.sinh ((boundStrip γ W : ℂ) / 2) = (Real.sinh (boundStrip γ W / 2) : ℂ) := by
    push_cast; rfl
  have hc : Complex.cosh ((boundStrip γ W : ℂ) / 2) = (Real.cosh (boundStrip γ W / 2) : ℂ) := by
    push_cast; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hprod, levelFactor_bound hγ hW, mul_zero, zero_add, deriv_levelFactor, poleFactor,
      hs, hc, hkb, ← hhyp]
    linear_combination (z - boundFrequency γ W) * hres
  · have h0 : levelFactor W (γ / Real.pi) ((-boundStrip γ W : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_neg, levelFactor_neg, levelFactor_bound hγ hW]
    have hk2 : ((γ / Real.pi : ℝ) : ℂ) * (-(boundStrip γ W : ℂ)) = -boundFrequency γ W := by
      rw [mul_neg, hkb]
    rw [hprod, h0, mul_zero, zero_add, deriv_levelFactor, poleFactor, Complex.ofReal_neg, hk2,
      neg_div, Complex.sinh_neg, Complex.cosh_neg, hs, hc, ← hhyp]
    linear_combination (z + boundFrequency γ W) * hres
  · have h0 : poleFactor W z (stripRoot W z) = 0 :=
      (poleFactor_eq_zero_iff_exp W z _).mpr (stripRoot_exp W hz)
    rw [hprod, h0, zero_mul, add_zero, deriv_poleFactor, levelFactor, selfEnergy_eq γ W hz]
    rw [poleFactor] at h0
    have hid := Complex.cosh_sq (stripRoot W z / 2)
    set S := Complex.sinh (stripRoot W z / 2)
    set C := Complex.cosh (stripRoot W z / 2)
    have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    have hC : C = z * S / W := by
      field_simp
      linear_combination -h0
    have hS : S ^ 2 * (z ^ 2 - W ^ 2) = W ^ 2 := by
      rw [hC] at hid
      field_simp at hid
      linear_combination hid
    rw [hC]
    field_simp
    linear_combination (z - (γ / Real.pi : ℝ) * stripRoot W z) * hS

/-- The band part of the Stieltjes transform of the spectral measure. -/
lemma band_stieltjes {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {z : ℂ} (hz : 0 < z.im) :
    ∫ ω in Ioo (-W) W, (bandDensity γ W ω : ℂ) * (1 / (z - ω))
      = 1 / (z - selfEnergy γ W z) - boundWeight γ W * (1 / (z - boundFrequency γ W))
        - boundWeight γ W * (1 / (z + boundFrequency γ W)) := by
  have hpi := Real.pi_pos
  have hk : 0 < γ / Real.pi := div_pos hγ hpi
  have hb := boundStrip_pos hγ hW
  have hroot : poleFactor W z (stripRoot W z) = 0 :=
    (poleFactor_eq_zero_iff_exp W z _).mpr (stripRoot_exp W hz)
  have him := stripRoot_im_ne W hW hz
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have hZ : (boundWeight γ W : ℂ) ≠ 0 := by exact_mod_cast (boundWeight_pos hγ hW).ne'
  have n1 := sub_real_ne_zero hz (boundFrequency γ W)
  have n2 := add_real_ne_zero hz (boundFrequency γ W)
  obtain ⟨D1, D2, D3⟩ := product_derivs hγ hW hz
  have n3 := sub_selfEnergy_ne_zero hγ hW hz
  have hW2 : -((W : ℂ) / 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hWc two_ne_zero)
  obtain ⟨C, T, hCT⟩ := product_growth hW hk (sub_real_ne_zero hz W) (add_real_ne_zero hz W)
    (boundStrip γ W : ℂ) ((-boundStrip γ W : ℝ) : ℂ) (stripRoot W z)
  have hres := strip_residues (P := fun ζ => poleFactor W z ζ * levelFactor W (γ / Real.pi) ζ)
    ((differentiable_poleFactor W z).mul (differentiable_levelFactor W _))
    (a := (boundStrip γ W : ℂ)) (b := ((-boundStrip γ W : ℝ) : ℂ)) (c := stripRoot W z)
    (by simpa using hpi) (by simpa using hpi) (stripRoot_im W hz)
    (by
      intro h
      have : boundStrip γ W = -boundStrip γ W := by exact_mod_cast h
      linarith)
    (fun h => him (by rw [← h, Complex.ofReal_im]))
    (fun h => him (by rw [← h, Complex.ofReal_im]))
    (by rw [levelFactor_bound hγ hW, mul_zero])
    (by rw [Complex.ofReal_neg, levelFactor_neg, levelFactor_bound hγ hW, mul_zero])
    (by rw [hroot, zero_mul])
    (by rw [D1]; exact div_ne_zero (mul_ne_zero hW2 n1) hZ)
    (by rw [D2]; exact div_ne_zero (mul_ne_zero hW2 n2) hZ)
    (by rw [D3]; exact mul_ne_zero (div_ne_zero hWc two_ne_zero) n3)
    (fun ζ hζ h => by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact Or.inr (Or.inr (poleFactor_eq_zero W hz hζ h1))
      · rcases levelFactor_eq_zero hγ hW hζ h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)) hCT
  rw [D1, D2, D3, integral_congr_ae (ae_of_all _ fun u => edge_jump hγ hW hz u),
    integral_const_mul, ← integral_band_eq hW (fun ω => (bandDensity γ W ω : ℂ) * (1 / (z - ω)))]
    at hres
  have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hI := Complex.I_ne_zero
  have hcoef : 4 * (Real.pi : ℂ) * Complex.I / W ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpc) hI) hWc
  apply mul_left_cancel₀ hcoef
  rw [hres]
  field_simp
  ring

/-! ### The spectral measure: integrals, Stieltjes transform, total mass -/

lemma bandDensity_nonneg {γ W : ℝ} (hγ : 0 < γ) (ω : ℝ) : 0 ≤ bandDensity γ W ω := by
  have := Real.pi_pos
  exact indicator_nonneg (fun _ _ => by positivity) ω

lemma bandDensity_le {γ W : ℝ} (hγ : 0 < γ) (ω : ℝ) : bandDensity γ W ω
    ≤ (Ioo (-W) W).indicator (fun _ => γ / Real.pi / γ ^ 2) ω := by
  have := Real.pi_pos
  refine indicator_le_indicator ?_
  gcongr
  nlinarith [sq_nonneg (ω - bandShift γ W ω)]

lemma measurable_bandDensity (γ W : ℝ) : Measurable (bandDensity γ W) := by
  have h : Measurable fun ω => bandShift γ W ω := by
    unfold bandShift
    fun_prop
  exact Measurable.indicator (by fun_prop) measurableSet_Ioo

lemma integrable_bandDensity {γ W : ℝ} (hγ : 0 < γ) : Integrable (bandDensity γ W) := by
  have hc : Integrable ((Ioo (-W) W).indicator fun _ : ℝ => γ / Real.pi / γ ^ 2) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))
  refine hc.mono' (measurable_bandDensity γ W).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (bandDensity_nonneg hγ ω)]
  exact bandDensity_le hγ ω

lemma isFiniteMeasure_bandPart {γ W : ℝ} (hγ : 0 < γ) :
    IsFiniteMeasure (volume.withDensity fun ω => ENNReal.ofReal (bandDensity γ W ω)) :=
  isFiniteMeasure_withDensity_ofReal (integrable_bandDensity hγ).2

lemma isFiniteMeasure_modeMeasure {γ W : ℝ} (hγ : 0 < γ) :
    IsFiniteMeasure (modeMeasure γ W) := by
  have := isFiniteMeasure_bandPart (W := W) hγ
  have h2 : IsFiniteMeasure (ENNReal.ofReal (boundWeight γ W) •
      (Measure.dirac (boundFrequency γ W) + Measure.dirac (-boundFrequency γ W))) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [modeMeasure]
  infer_instance

/-- Integration against the spectral measure: a band integral plus the two bound states. -/
theorem integral_modeMeasure {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {g : ℝ → ℂ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ ω, ‖g ω‖ ≤ C) :
    ∫ ω, g ω ∂modeMeasure γ W = (∫ ω in Ioo (-W) W, (bandDensity γ W ω : ℂ) * g ω)
      + boundWeight γ W * (g (boundFrequency γ W) + g (-boundFrequency γ W)) := by
  have := isFiniteMeasure_bandPart (W := W) hγ
  have hi : ∀ μ : Measure ℝ, IsFiniteMeasure μ → Integrable g μ := fun μ _ =>
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  have h2 : Integrable g (ENNReal.ofReal (boundWeight γ W) •
      (Measure.dirac (boundFrequency γ W) + Measure.dirac (-boundFrequency γ W))) :=
    hi _ (Measure.smul_finite _ ENNReal.ofReal_ne_top)
  rw [modeMeasure, integral_add_measure (hi _ this) h2, integral_smul_measure,
    integral_add_measure (hi _ inferInstance) (hi _ inferInstance), integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (boundWeight_pos hγ hW).le, Complex.real_smul]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_bandDensity γ W).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (bandDensity_nonneg hγ ω), Complex.real_smul]
  by_cases h : ω ∈ Ioo (-W) W
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, bandDensity, indicator_of_notMem h]
    simp

lemma norm_resolvent_le {z : ℂ} (hz : 0 < z.im) (ω : ℝ) : ‖1 / (z - ω)‖ ≤ 1 / z.im := by
  rw [norm_div, norm_one]
  have h := Complex.abs_im_le_norm (z - ω)
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hz] at h
  gcongr

lemma measurable_resolvent (z : ℂ) : Measurable fun ω : ℝ => 1 / (z - (ω : ℂ)) := by
  fun_prop

/-- **Stieltjes transform of the spectral measure.** In the upper half-plane the explicit measure
(band density plus two point masses) has the resolvent of the coupled mode as its Stieltjes
transform, `∫ dμ₀(ω) / (z - ω) = 1 / (z - Σ(z))` with the flat-band self-energy `Σ`. -/
theorem modeMeasure_stieltjes {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, 1 / (z - (ω : ℂ)) ∂modeMeasure γ W = 1 / (z - selfEnergy γ W z) := by
  rw [integral_modeMeasure hγ hW (measurable_resolvent z) (norm_resolvent_le hz),
    band_stieltjes hγ hW hz]
  push_cast
  ring

lemma norm_selfEnergy_le {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {z : ℂ} (hz : 0 < z.im) :
    ‖selfEnergy γ W z‖ ≤ γ / Real.pi * (2 * W) / z.im := by
  have hk : 0 < γ / Real.pi := div_pos hγ Real.pi_pos
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -W) (b := W)
    (f := fun ξ : ℝ => 1 / (z - (ξ : ℂ))) (C := 1 / z.im) fun ξ _ => norm_resolvent_le hz ξ
  have h2 : |W - -W| = 2 * W := by rw [abs_of_pos (by linarith)]; ring
  rw [h2] at h
  rw [selfEnergy, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
  calc _ ≤ γ / Real.pi * (1 / z.im * (2 * W)) := by gcongr
    _ = _ := by ring

/-- If `v n / z n → 0` then `z n / (z n - v n) → 1`. -/
lemma tendsto_ratio_one {z v : ℕ → ℂ} (hz0 : ∀ n, z n ≠ 0)
    (h1 : Tendsto (fun n => v n / z n) atTop (𝓝 0)) :
    Tendsto (fun n => z n * (1 / (z n - v n))) atTop (𝓝 1) := by
  have h3 : Tendsto (fun n => 1 - v n / z n) atTop (𝓝 ((1 : ℂ) - 0)) := h1.const_sub 1
  rw [sub_zero] at h3
  have h2 := h3.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr fun n => ?_
  rw [one_sub_div (hz0 n), inv_div, mul_one_div]

lemma tendsto_div_of_norm_le {z v : ℕ → ℂ} {B : ℝ} (hzn : ∀ n, ‖z n‖ = (n : ℝ) + 1)
    (hv : ∀ n, ‖v n‖ ≤ B) : Tendsto (fun n => v n / z n) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
  rw [mul_zero] at h
  refine squeeze_zero_norm (fun n => ?_) h
  have h4 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_div, hzn, mul_one_div]
  exact div_le_div_of_nonneg_right (hv n) h4.le

lemma tendsto_mass (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℕ → ℂ}
    (hzn : ∀ n, ‖z n‖ = (n : ℝ) + 1) (hzi : ∀ n, (z n).im = (n : ℝ) + 1) :
    Tendsto (fun n => ∫ ω, z n * (1 / (z n - (ω : ℂ))) ∂μ) atTop (𝓝 (∫ _ω, (1 : ℂ) ∂μ)) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hz0 : ∀ n, z n ≠ 0 := fun n => norm_pos_iff.mp (by rw [hzn]; exact hpos n)
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => ((measurable_resolvent (z n)).const_mul _).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · rw [norm_mul, hzn]
    have h := norm_resolvent_le (by rw [hzi]; exact hpos n) ω (z := z n)
    rw [hzi] at h
    have h2 := mul_le_mul_of_nonneg_left h (hpos n).le
    rwa [mul_one_div_cancel (hpos n).ne'] at h2
  · exact tendsto_ratio_one (v := fun _ => (ω : ℂ)) hz0
      (tendsto_div_of_norm_le hzn fun _ => le_rfl)

/-- **The spectral measure has total mass one**: the band carries `1 - 2Z` and the two bound
states carry `Z` each. The proof is the contour integral of the resolvent, not a normalization
by definition. -/
theorem isProbabilityMeasure_modeMeasure {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    IsProbabilityMeasure (modeMeasure γ W) := by
  have hfin := isFiniteMeasure_modeMeasure (W := W) hγ
  obtain ⟨z, hzim, hznorm⟩ : ∃ z : ℕ → ℂ, (∀ n, (z n).im = (n : ℝ) + 1) ∧
      ∀ n, ‖z n‖ = (n : ℝ) + 1 := by
    refine ⟨fun n => (((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I, fun n => by simp, fun n => ?_⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact Real.norm_of_nonneg (by positivity)
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hzpos : ∀ n, 0 < (z n).im := fun n => by rw [hzim]; exact hpos n
  have hz0 : ∀ n, z n ≠ 0 := fun n => norm_pos_iff.mp (by rw [hznorm]; exact hpos n)
  have hL := tendsto_mass (modeMeasure γ W) hznorm hzim
  have hR : Tendsto (fun n => z n * (1 / (z n - selfEnergy γ W (z n)))) atTop (𝓝 1) := by
    refine tendsto_ratio_one (v := fun n => selfEnergy γ W (z n)) hz0
      (tendsto_div_of_norm_le (B := γ / Real.pi * (2 * W)) hznorm fun n => ?_)
    have h3 := norm_selfEnergy_le hγ hW (hzpos n)
    have h4 : 0 ≤ γ / Real.pi * (2 * W) := by
      have := Real.pi_pos
      positivity
    refine h3.trans (div_le_self h4 ?_)
    rw [hzim]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hEq : ∀ n, ∫ ω, z n * (1 / (z n - (ω : ℂ))) ∂modeMeasure γ W
      = z n * (1 / (z n - selfEnergy γ W (z n))) := fun n => by
    rw [integral_const_mul, modeMeasure_stieltjes hγ hW (hzpos n)]
  have h := tendsto_nhds_unique hL (hR.congr fun n => (hEq n).symm)
  rw [integral_const, Complex.real_smul, mul_one] at h
  have h2 : (modeMeasure γ W).real univ = 1 := by exact_mod_cast h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h2⟩

/-- The mass of the band is `1 - 2Z`: what the two bound states leave. -/
theorem integral_bandDensity {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    ∫ ω in Ioo (-W) W, bandDensity γ W ω = 1 - 2 * boundWeight γ W := by
  have := isProbabilityMeasure_modeMeasure hγ hW
  have h := integral_modeMeasure hγ hW (g := fun _ => 1) measurable_const (C := 1) (by simp)
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h
  rw [integral_complex_ofReal] at h
  have h2 : (1 : ℝ) = (∫ ω in Ioo (-W) W, bandDensity γ W ω) + boundWeight γ W * (1 + 1) := by
    exact_mod_cast h
  linarith

end SKEFTHawking.FiniteBand
