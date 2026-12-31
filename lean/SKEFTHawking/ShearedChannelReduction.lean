/-
# Two chosen scalar models for reducing a channel to one dimension

This module proves self-contained facts about two explicitly chosen scalar models.

**Model 1 (uniform subsonic strip).** A Galilean scalar wave in a uniform flow `v`, with
transverse wavenumber `q`, has the dispersion relation `(ω - v k)² = c² (k² + q²)`. A real axial
wavenumber `k` exists exactly when `ω² ≥ (c² - v²) q²`. The static cutoff `ω² ≥ c² q²` is the
case `v = 0` and overestimates the threshold whenever `v ≠ 0` and `q > 0`.

**Model 2 (averaged relation, constant `c`, prescribed parallel flow `u φ`).** For a probability
measure `μ` on the cross-section and a profile `φ ∈ L²(μ)` of mean one, put `β = ∫ φ² ∂μ`. The
chosen averaged relation is `∫ (V - u φ)² ∂μ = c²`. Its upstream branch
`V_m(u) = u - √(c² - (β - 1) u²)` vanishes for positive `u` only at `u_H = c / √β`, with slope `β`.

## Scope

* Every statement here is about these chosen scalar models and nothing else.
* A sheared profile is vortical, so the potential-flow acoustic metric is not derived for it.
* The long-wave limit that would give the averaged relation of Model 2 is NOT proved here. The
  relation is taken as a definition of the model.
* Using the averaged relation for a channel would need reflecting walls, waves long compared with
  the width `W`, and a slow gradient, `κ W / c ≪ 1`. None of these is assumed or checked here.
* No device shift and no replacement percentage follows from this module. Other closures of the
  transverse problem can give a different sign or no correction; this is not proved here.

`QuasiOneDReduction.surface_gravity_correction_bound` takes its bound as a hypothesis, and
`DiracFluidWKB.channelCutoffEnergy` is the static cutoff `c_s k_n`. Neither is used here. Model 1
recovers the form `c q` only at `v = 0`.
-/

import Mathlib

namespace SKEFTHawking.ShearedChannelReduction

open MeasureTheory ProbabilityTheory Set

/-! ## Model 1: the uniform subsonic strip -/

/-- The Model 1 dispersion relation `(ω - v k)² = c² (k² + q²)`: a Galilean scalar wave of speed
`c` in a uniform flow `v`, with real transverse wavenumber `q`, frequency `ω` and real axial
wavenumber `k`. This is a definition of the chosen model. -/
def StripDispersion (c v q ω k : ℝ) : Prop :=
  (ω - v * k) ^ 2 = c ^ 2 * (k ^ 2 + q ^ 2)

/-- The root of the Model 1 relation with the plus sign,
`k₊ = (-vω + c √(ω² - (c² - v²) q²)) / (c² - v²)`. It is a root only for subsonic flow at or above
the threshold; the Lean square root of a negative number is `0`. -/
noncomputable def axialRootPlus (c v q ω : ℝ) : ℝ :=
  (-(v * ω) + c * √(ω ^ 2 - (c ^ 2 - v ^ 2) * q ^ 2)) / (c ^ 2 - v ^ 2)

/-- The root of the Model 1 relation with the minus sign,
`k₋ = (-vω - c √(ω² - (c² - v²) q²)) / (c² - v²)`. -/
noncomputable def axialRootMinus (c v q ω : ℝ) : ℝ :=
  (-(v * ω) - c * √(ω ^ 2 - (c ^ 2 - v ^ 2) * q ^ 2)) / (c ^ 2 - v ^ 2)

/-- Subsonic flow, `|v| < c`, gives `0 < c² - v²`. -/
theorem subsonic_gap_pos {c v : ℝ} (hv : |v| < c) : 0 < c ^ 2 - v ^ 2 := by
  have h := abs_lt.mp hv
  nlinarith [h.1, h.2]

/-- The Model 1 relation is the quadratic `(c² - v²) k² + 2 v ω k + (c² q² - ω²) = 0` in `k`.
No hypothesis on the parameters is needed. -/
theorem stripDispersion_iff_quadratic (c v q ω k : ℝ) :
    StripDispersion c v q ω k ↔
      (c ^ 2 - v ^ 2) * (k * k) + (2 * v * ω) * k + (c ^ 2 * q ^ 2 - ω ^ 2) = 0 := by
  unfold StripDispersion
  constructor <;> intro h <;> linarith

/-- **Discriminant factorization.** The discriminant in `k` of the Model 1 quadratic is
`4 c² (ω² - (c² - v²) q²)`. No hypothesis on the parameters is needed. -/
theorem strip_discrim (c v q ω : ℝ) :
    discrim (c ^ 2 - v ^ 2) (2 * v * ω) (c ^ 2 * q ^ 2 - ω ^ 2)
      = 4 * c ^ 2 * (ω ^ 2 - (c ^ 2 - v ^ 2) * q ^ 2) := by
  unfold discrim
  ring

/-- Completed square for the Model 1 relation. Hypothesis `hv : |v| < c` (subsonic flow, which
already forces `c > 0`). -/
theorem stripDispersion_iff_sq {c v : ℝ} (hv : |v| < c) (q ω k : ℝ) :
    StripDispersion c v q ω k ↔
      ((c ^ 2 - v ^ 2) * k + v * ω) ^ 2 = c ^ 2 * (ω ^ 2 - (c ^ 2 - v ^ 2) * q ^ 2) := by
  have hg := subsonic_gap_pos hv
  have key : ((c ^ 2 - v ^ 2) * k + v * ω) ^ 2 - c ^ 2 * (ω ^ 2 - (c ^ 2 - v ^ 2) * q ^ 2)
      = (c ^ 2 - v ^ 2) * (c ^ 2 * (k ^ 2 + q ^ 2) - (ω - v * k) ^ 2) := by ring
  unfold StripDispersion
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at key
    linarith
  · intro h
    rw [h, sub_self] at key
    rcases mul_eq_zero.mp key.symm with h0 | h0
    · exact absurd h0 hg.ne'
    · linarith

/-- **The roots.** Hypotheses: `hv : |v| < c` (subsonic flow, which forces `c > 0`) and
`hω : (c² - v²) q² ≤ ω²` (at or above threshold). Then the real solutions `k` of the Model 1
relation are exactly `axialRootPlus` and `axialRootMinus`. -/
theorem stripDispersion_iff_roots {c v q ω : ℝ} (hv : |v| < c)
    (hω : (c ^ 2 - v ^ 2) * q ^ 2 ≤ ω ^ 2) (k : ℝ) :
    StripDispersion c v q ω k ↔ k = axialRootPlus c v q ω ∨ k = axialRootMinus c v q ω := by
  have hg := subsonic_gap_pos hv
  have hs : c ^ 2 * (ω ^ 2 - (c ^ 2 - v ^ 2) * q ^ 2)
      = (c * √(ω ^ 2 - (c ^ 2 - v ^ 2) * q ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hω)]
  rw [stripDispersion_iff_sq hv, hs, sq_eq_sq_iff_eq_or_eq_neg, axialRootPlus, axialRootMinus,
    eq_div_iff hg.ne', eq_div_iff hg.ne']
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

/-- **Threshold of the moving strip.** Hypothesis `hv : |v| < c` (subsonic flow, which forces
`c > 0`). A real axial wavenumber exists if and only if `ω² ≥ (c² - v²) q²`. The sign of `q` is
not used; the physical case is `q > 0`. -/
theorem exists_real_axial_iff {c v : ℝ} (hv : |v| < c) (q ω : ℝ) :
    (∃ k : ℝ, StripDispersion c v q ω k) ↔ (c ^ 2 - v ^ 2) * q ^ 2 ≤ ω ^ 2 := by
  constructor
  · rintro ⟨k, hk⟩
    have hc : 0 < c := (abs_nonneg v).trans_lt hv
    have h := (stripDispersion_iff_sq hv q ω k).mp hk
    have h0 : 0 ≤ c ^ 2 * (ω ^ 2 - (c ^ 2 - v ^ 2) * q ^ 2) := h ▸ sq_nonneg _
    linarith [nonneg_of_mul_nonneg_right h0 (by positivity : 0 < c ^ 2)]
  · intro hω
    exact ⟨_, (stripDispersion_iff_roots hv hω _).mpr (Or.inl rfl)⟩

/-- **Below threshold there is no real axial wavenumber.** Hypotheses: `hv : |v| < c` (subsonic)
and `hω : ω² < (c² - v²) q²`. -/
theorem no_real_axial_below {c v q ω : ℝ} (hv : |v| < c)
    (hω : ω ^ 2 < (c ^ 2 - v ^ 2) * q ^ 2) (k : ℝ) : ¬ StripDispersion c v q ω k :=
  fun hk => absurd ((exists_real_axial_iff hv q ω).mp ⟨k, hk⟩) (not_le.mpr hω)

/-- **At threshold there is exactly one real axial wavenumber**, `k = -vω / (c² - v²)`.
Hypotheses: `hv : |v| < c` (subsonic) and `hω : ω² = (c² - v²) q²`. -/
theorem stripDispersion_iff_at_threshold {c v q ω : ℝ} (hv : |v| < c)
    (hω : ω ^ 2 = (c ^ 2 - v ^ 2) * q ^ 2) (k : ℝ) :
    StripDispersion c v q ω k ↔ k = -(v * ω) / (c ^ 2 - v ^ 2) := by
  rw [stripDispersion_iff_roots hv hω.ge, axialRootPlus, axialRootMinus, hω]
  simp

/-- Uniqueness form of `stripDispersion_iff_at_threshold`, same hypotheses. -/
theorem existsUnique_real_axial_at_threshold {c v q ω : ℝ} (hv : |v| < c)
    (hω : ω ^ 2 = (c ^ 2 - v ^ 2) * q ^ 2) : ∃! k : ℝ, StripDispersion c v q ω k :=
  ⟨_, (stripDispersion_iff_at_threshold hv hω _).mpr rfl,
    fun k hk => (stripDispersion_iff_at_threshold hv hω k).mp hk⟩

/-- **Static case.** Hypothesis `hc : 0 < c`. With `v = 0` the threshold is the static transverse
cutoff `ω² ≥ c² q²`. -/
theorem exists_real_axial_static_iff {c : ℝ} (hc : 0 < c) (q ω : ℝ) :
    (∃ k : ℝ, StripDispersion c 0 q ω k) ↔ c ^ 2 * q ^ 2 ≤ ω ^ 2 := by
  have h := exists_real_axial_iff (c := c) (v := 0) (by simpa using hc) q ω
  simpa using h

/-- **The static cutoff overestimates the moving threshold.** Hypotheses: `hv : |v| < c`
(subsonic), `hv0 : v ≠ 0` (moving), `hq : 0 < q`. There is a frequency with a real axial
wavenumber in the moving strip and none in the static strip of the same `c` and `q`. -/
theorem exists_real_axial_below_static_cutoff {c v q : ℝ} (hv : |v| < c) (hv0 : v ≠ 0)
    (hq : 0 < q) :
    ∃ ω : ℝ, ω ^ 2 < c ^ 2 * q ^ 2 ∧ (∃ k : ℝ, StripDispersion c v q ω k) ∧
      ¬ ∃ k : ℝ, StripDispersion c 0 q ω k := by
  have hc : 0 < c := (abs_nonneg v).trans_lt hv
  have hg := subsonic_gap_pos hv
  have hsq : √((c ^ 2 - v ^ 2) * q ^ 2) ^ 2 = (c ^ 2 - v ^ 2) * q ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hlt : √((c ^ 2 - v ^ 2) * q ^ 2) ^ 2 < c ^ 2 * q ^ 2 := by
    rw [hsq]
    have : 0 < v ^ 2 * q ^ 2 := by positivity
    linarith
  exact ⟨_, hlt, (exists_real_axial_iff hv q _).mpr hsq.ge,
    fun h => absurd ((exists_real_axial_static_iff hc q _).mp h) (not_le.mpr hlt)⟩

/-- **Concrete moving example.** For `c = 1`, `v = 3/5`, `q = 1`, `ω = 13/15` the real wavenumber
`k = -7/24` solves the Model 1 relation, although `ω² < c² q²`. The numbers are chosen for exact
arithmetic and describe no device. -/
theorem moving_strip_example :
    StripDispersion 1 (3 / 5) 1 (13 / 15) (-7 / 24) ∧
      (13 / 15 : ℝ) ^ 2 < 1 ^ 2 * 1 ^ 2 := by
  unfold StripDispersion
  constructor <;> norm_num

/-! ### Transverse modes with literal walls -/

/-- `Y` is a transverse solution of `Y'' = -q² Y` on `[0, W]`, with first derivative `Y'`:
`Y` is continuous on the closed interval, and on the open interval `Y` has derivative `Y'` and
`Y'` has derivative `-q² Y`. No boundary condition is included. -/
structure IsTransverseSolution (W q : ℝ) (Y Y' : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn Y (Icc 0 W)
  hasDeriv : ∀ y ∈ Ioo 0 W, HasDerivAt Y (Y' y) y
  hasDeriv₂ : ∀ y ∈ Ioo 0 W, HasDerivAt Y' (-q ^ 2 * Y y) y

/-- A function that is constant on `[0, W]` and vanishes at the wall `y = 0` is zero on `[0, W]`.
Hypotheses: `hW : 0 < W`, `hconst` (constant value `a` on the interval), `h0` (Dirichlet
condition at one wall). -/
theorem constant_eq_zero_of_wall {W a : ℝ} {Y : ℝ → ℝ} (hW : 0 < W)
    (hconst : ∀ y ∈ Icc 0 W, Y y = a) (h0 : Y 0 = 0) : ∀ y ∈ Icc 0 W, Y y = 0 := by
  intro y hy
  rw [hconst y hy, ← hconst 0 ⟨le_rfl, hW.le⟩, h0]

/-- **No uniform mode between Dirichlet walls.** Hypotheses: `h` (`Y` solves `Y'' = 0` on
`[0, W]`, the case `q = 0`), `h0 : Y 0 = 0` and `hW0 : Y W = 0`. Then `Y` vanishes on `[0, W]`.
For `W ≤ 0` the interval is empty or a single wall, so no sign hypothesis is needed. -/
theorem dirichlet_zero_mode_trivial {W : ℝ} {Y Y' : ℝ → ℝ}
    (h : IsTransverseSolution W 0 Y Y') (h0 : Y 0 = 0) (hW0 : Y W = 0) :
    ∀ y ∈ Icc 0 W, Y y = 0 := by
  intro y hy
  rcases eq_or_lt_of_le hy.1 with hy0 | hy0
  · rw [← hy0, h0]
  rcases eq_or_lt_of_le hy.2 with hyW | hyW
  · rw [hyW, hW0]
  obtain ⟨a, ha, hslopea⟩ := exists_hasDerivAt_eq_slope Y Y' hy0
    (h.continuousOn.mono (Icc_subset_Icc le_rfl hyW.le))
    (fun x hx => h.hasDeriv x ⟨hx.1, hx.2.trans hyW⟩)
  obtain ⟨b, hb, hslopeb⟩ := exists_hasDerivAt_eq_slope Y Y' hyW
    (h.continuousOn.mono (Icc_subset_Icc hy0.le le_rfl))
    (fun x hx => h.hasDeriv x ⟨hy0.trans hx.1, hx.2⟩)
  have hab : a < b := ha.2.trans hb.1
  have hmem : ∀ x ∈ Icc a b, x ∈ Ioo 0 W := fun x hx =>
    ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
  obtain ⟨e, he, hslopee⟩ := exists_hasDerivAt_eq_slope Y' (fun x => -(0 : ℝ) ^ 2 * Y x) hab
    (fun x hx => (h.hasDeriv₂ x (hmem x hx)).continuousAt.continuousWithinAt)
    (fun x hx => h.hasDeriv₂ x (hmem x (Ioo_subset_Icc_self hx)))
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have heq : Y' b = Y' a := by
    have h1 : (Y' b - Y' a) / (b - a) = 0 := by rw [← hslopee]; simp
    have := (div_eq_zero_iff.mp h1).resolve_right hba
    linarith
  have hy' : 0 < W - y := sub_pos.mpr hyW
  rw [hslopea, hslopeb, h0, hW0, sub_zero, sub_zero, zero_sub,
    div_eq_div_iff hy'.ne' hy0.ne'] at heq
  have hW : W ≠ 0 := (hy0.trans hyW).ne'
  have hz : Y y * W = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_right hW

/-- **A nonzero Dirichlet mode has `q ≠ 0`.** Hypotheses: `h` (`Y'' = -q² Y` on `[0, W]`),
`h0`, `hW0` (both walls Dirichlet), `hne` (`Y` is not identically zero on `[0, W]`).

Only `q ≠ 0` is proved. The quantization `q = n π / W` is NOT proved here;
`dirichlet_sine_mode` shows only that `q = π / W` is attained. -/
theorem dirichlet_mode_wavenumber_ne_zero {W q : ℝ} {Y Y' : ℝ → ℝ}
    (h : IsTransverseSolution W q Y Y') (h0 : Y 0 = 0) (hW0 : Y W = 0)
    (hne : ∃ y ∈ Icc 0 W, Y y ≠ 0) : q ≠ 0 := by
  rintro rfl
  obtain ⟨y, hy, hYy⟩ := hne
  exact hYy (dirichlet_zero_mode_trivial h h0 hW0 y hy)

/-- **The Dirichlet hypotheses are satisfiable.** For `hW : 0 < W`, `sin (π y / W)` solves the
transverse equation with `q = π / W`, vanishes at both walls and is nonzero at `W / 2`. -/
theorem dirichlet_sine_mode {W : ℝ} (hW : 0 < W) :
    IsTransverseSolution W (Real.pi / W) (fun y => Real.sin (Real.pi / W * y))
        (fun y => Real.pi / W * Real.cos (Real.pi / W * y)) ∧
      Real.sin (Real.pi / W * 0) = 0 ∧ Real.sin (Real.pi / W * W) = 0 ∧
      Real.sin (Real.pi / W * (W / 2)) ≠ 0 := by
  have hlin : ∀ y : ℝ, HasDerivAt (fun y => Real.pi / W * y) (Real.pi / W) y := fun y => by
    simpa using (hasDerivAt_id y).const_mul (Real.pi / W)
  refine ⟨⟨by fun_prop, fun y _ => ?_, fun y _ => ?_⟩, by simp, ?_, ?_⟩
  · convert (hlin y).sin using 1
    ring
  · convert ((hlin y).cos).const_mul (Real.pi / W) using 1
    ring
  · rw [div_mul_cancel₀ _ hW.ne', Real.sin_pi]
  · rw [show Real.pi / W * (W / 2) = Real.pi / 2 by field_simp, Real.sin_pi_div_two]
    exact one_ne_zero

/-- **The constant is a nonzero Neumann mode.** The physical case is `W > 0`. The constant function `1` solves the
transverse equation with `q = 0`, and its one-sided derivative vanishes at both walls. So the
uniform mode excluded by `dirichlet_mode_wavenumber_ne_zero` is allowed by Neumann walls. -/
theorem neumann_constant_mode (W : ℝ) :
    IsTransverseSolution W 0 (fun _ => 1) (fun _ => 0) ∧
      HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Icc 0 W) 0 ∧
      HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Icc 0 W) W ∧ (1 : ℝ) ≠ 0 := by
  refine ⟨⟨continuousOn_const, fun y _ => hasDerivAt_const y _, fun y _ => ?_⟩,
    hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _, one_ne_zero⟩
  simpa using hasDerivAt_const y (0 : ℝ)

/-! ## Model 2: the averaged relation in a prescribed parallel flow -/

section Averaged

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ : Ω → ℝ}

/-- The profile factor `β = ∫ φ² ∂μ` of a cross-section profile `φ`. The integral is `0` when `φ²`
is not integrable; the theorems below assume `φ ∈ L²(μ)`. -/
noncomputable def profileBeta (μ : Measure Ω) (φ : Ω → ℝ) : ℝ := ∫ y, φ y ^ 2 ∂μ

/-- **`β - 1` is the variance of the profile.** Hypotheses: `μ` is a probability measure,
`hφ` (`φ ∈ L²(μ)`), `hmean : ∫ φ ∂μ = 1`. -/
theorem profileBeta_sub_one_eq_variance [IsProbabilityMeasure μ] (hφ : MemLp φ 2 μ)
    (hmean : ∫ y, φ y ∂μ = 1) : profileBeta μ φ - 1 = Var[φ; μ] := by
  rw [variance_eq_sub hφ, hmean, profileBeta]
  simp

/-- **`β ≥ 1`** (Cauchy-Schwarz for a probability measure). Hypotheses: `μ` is a probability
measure, `hφ` (`φ ∈ L²(μ)`), `hmean : ∫ φ ∂μ = 1`. -/
theorem one_le_profileBeta [IsProbabilityMeasure μ] (hφ : MemLp φ 2 μ)
    (hmean : ∫ y, φ y ∂μ = 1) : 1 ≤ profileBeta μ φ := by
  have h := variance_nonneg φ μ
  rw [← profileBeta_sub_one_eq_variance hφ hmean] at h
  linarith

/-- **Expansion of the averaged square.** `∫ (V - u φ)² ∂μ = V² - 2 u V + β u²`. Hypotheses: `μ`
is a probability measure, `hφ` (`φ ∈ L²(μ)`), `hmean : ∫ φ ∂μ = 1`. `V` and `u` are any reals. -/
theorem integral_sub_flow_sq [IsProbabilityMeasure μ] (hφ : MemLp φ 2 μ)
    (hmean : ∫ y, φ y ∂μ = 1) (V u : ℝ) :
    ∫ y, (V - u * φ y) ^ 2 ∂μ = V ^ 2 - 2 * u * V + profileBeta μ φ * u ^ 2 := by
  have h1 : Integrable φ μ := hφ.integrable one_le_two
  have h2 : Integrable (fun y => φ y ^ 2) μ := hφ.integrable_sq
  have h3 : Integrable (fun y => V ^ 2 - 2 * u * V * φ y) μ :=
    (integrable_const _).sub (h1.const_mul _)
  have e : (fun y => (V - u * φ y) ^ 2)
      = fun y => (V ^ 2 - 2 * u * V * φ y) + u ^ 2 * φ y ^ 2 := by
    funext y; ring
  rw [e, integral_add h3 (h2.const_mul _),
    integral_sub (integrable_const _) (h1.const_mul _), integral_const_mul, integral_const_mul,
    hmean, profileBeta]
  simp
  ring

/-- **Equality case: `β = 1` if and only if `φ = 1` almost everywhere.** Hypotheses: `μ` is a
probability measure, `hφ` (`φ ∈ L²(μ)`), `hmean : ∫ φ ∂μ = 1`. -/
theorem profileBeta_eq_one_iff [IsProbabilityMeasure μ] (hφ : MemLp φ 2 μ)
    (hmean : ∫ y, φ y ∂μ = 1) : profileBeta μ φ = 1 ↔ φ =ᵐ[μ] fun _ => 1 := by
  have hexp := integral_sub_flow_sq hφ hmean 1 1
  have hint : Integrable (fun y => (1 - 1 * φ y) ^ 2) μ :=
    ((memLp_const (1 : ℝ)).sub (hφ.const_mul 1)).integrable_sq
  have hzero := integral_eq_zero_iff_of_nonneg (μ := μ)
    (f := fun y => (1 - 1 * φ y) ^ 2) (fun y => sq_nonneg _) hint
  have hb : profileBeta μ φ = 1 ↔ ∫ y, (1 - 1 * φ y) ^ 2 ∂μ = 0 := by
    rw [hexp]
    constructor <;> intro h <;> linarith
  rw [hb, hzero]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Pi.zero_apply, one_mul, sq_eq_zero_iff, sub_eq_zero]
  exact eq_comm

/-- The averaged relation in completed-square form: `∫ (V - u φ)² ∂μ = c²` if and only if
`(V - u)² = c² - (β - 1) u²`. Hypotheses: `μ` is a probability measure, `hφ` (`φ ∈ L²(μ)`),
`hmean : ∫ φ ∂μ = 1`. -/
theorem averaged_relation_iff_sq [IsProbabilityMeasure μ] (hφ : MemLp φ 2 μ)
    (hmean : ∫ y, φ y ∂μ = 1) (c u V : ℝ) :
    ∫ y, (V - u * φ y) ^ 2 ∂μ = c ^ 2 ↔
      (V - u) ^ 2 = c ^ 2 - (profileBeta μ φ - 1) * u ^ 2 := by
  rw [integral_sub_flow_sq hφ hmean]
  constructor <;> intro h <;> linarith

/-- **Real range of the averaged relation.** A real `V` with `∫ (V - u φ)² ∂μ = c²` exists if and
only if `(β - 1) u² ≤ c²`. Hypotheses: `μ` is a probability measure, `hφ` (`φ ∈ L²(μ)`),
`hmean : ∫ φ ∂μ = 1`. The signs of `c` and `u` are not used. The averaged relation is the chosen
model; its derivation as a long-wave limit is not proved here. -/
theorem exists_averaged_speed_iff [IsProbabilityMeasure μ] (hφ : MemLp φ 2 μ)
    (hmean : ∫ y, φ y ∂μ = 1) (c u : ℝ) :
    (∃ V : ℝ, ∫ y, (V - u * φ y) ^ 2 ∂μ = c ^ 2) ↔ (profileBeta μ φ - 1) * u ^ 2 ≤ c ^ 2 := by
  constructor
  · rintro ⟨V, hV⟩
    have h := (averaged_relation_iff_sq hφ hmean c u V).mp hV
    linarith [sq_nonneg (V - u)]
  · intro h
    refine ⟨u - √(c ^ 2 - (profileBeta μ φ - 1) * u ^ 2),
      (averaged_relation_iff_sq hφ hmean c u _).mpr ?_⟩
    rw [sub_sub_cancel_left, neg_sq, Real.sq_sqrt (by linarith)]

end Averaged

/-- The upstream branch `V_m(u) = u - √(c² - (β - 1) u²)` of the Model 2 averaged relation. It has
its intended meaning only on the real range `(β - 1) u² ≤ c²`; outside it the real square root
returns zero. -/
noncomputable def upstreamBranch (c β u : ℝ) : ℝ := u - √(c ^ 2 - (β - 1) * u ^ 2)

/-- **`V_m(u)` is the smaller solution of the averaged relation.** Hypotheses: `μ` is a
probability measure, `hφ` (`φ ∈ L²(μ)`), `hmean : ∫ φ ∂μ = 1`, and `hu : (β - 1) u² ≤ c²` (the
real range). -/
theorem upstreamBranch_isLeast {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ : Ω → ℝ}
    [IsProbabilityMeasure μ] (hφ : MemLp φ 2 μ) (hmean : ∫ y, φ y ∂μ = 1) {c u : ℝ}
    (hu : (profileBeta μ φ - 1) * u ^ 2 ≤ c ^ 2) :
    IsLeast {V : ℝ | ∫ y, (V - u * φ y) ^ 2 ∂μ = c ^ 2} (upstreamBranch c (profileBeta μ φ) u) := by
  constructor
  · rw [mem_ofPred_eq, averaged_relation_iff_sq hφ hmean, upstreamBranch, sub_sub_cancel_left,
      neg_sq, Real.sq_sqrt (by linarith)]
  · intro V hV
    have h := (averaged_relation_iff_sq hφ hmean c u V).mp hV
    have h' := Real.abs_le_sqrt h.le
    unfold upstreamBranch
    linarith [neg_abs_le (V - u)]

/-- The shifted critical mean flow `u_H = c / √β` of Model 2, used for `β > 0`. -/
noncomputable def criticalFlow (c β : ℝ) : ℝ := c / √β

/-- `u_H > 0`. Hypotheses: `hc : 0 < c`, `hβ : 0 < β`. -/
theorem criticalFlow_pos {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) : 0 < criticalFlow c β :=
  div_pos hc (Real.sqrt_pos.mpr hβ)

/-- `β u_H² = c²`. Hypothesis: `hβ : 0 < β`. -/
theorem beta_mul_criticalFlow_sq {c β : ℝ} (hβ : 0 < β) : β * criticalFlow c β ^ 2 = c ^ 2 := by
  rw [criticalFlow, div_pow, Real.sq_sqrt hβ.le]
  field_simp

/-- **`u_H` lies strictly inside the real branch:** `(β - 1) u_H² < c²`. Hypotheses:
`hc : 0 < c`, `hβ : 0 < β` (a mean-one profile has `β ≥ 1` by `one_le_profileBeta`). -/
theorem criticalFlow_inside {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    (β - 1) * criticalFlow c β ^ 2 < c ^ 2 := by
  have h1 := beta_mul_criticalFlow_sq (c := c) hβ
  have h2 : 0 < criticalFlow c β ^ 2 := pow_pos (criticalFlow_pos hc hβ) 2
  linarith

/-- **Unique positive zero of the upstream branch.** Hypotheses: `hc : 0 < c`, `hβ : 0 < β`,
`hu : 0 < u`. Then `V_m(u) = 0` if and only if `u = c / √β`. -/
theorem upstreamBranch_eq_zero_iff {c β u : ℝ} (hc : 0 < c) (hβ : 0 < β) (hu : 0 < u) :
    upstreamBranch c β u = 0 ↔ u = criticalFlow c β := by
  have hH := criticalFlow_pos hc hβ
  have h1 := beta_mul_criticalFlow_sq (c := c) hβ
  rw [upstreamBranch, sub_eq_zero, eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos hu,
    ← pow_left_inj₀ hu.le hH.le two_ne_zero]
  constructor
  · intro h
    exact mul_left_cancel₀ hβ.ne' (by linarith)
  · intro h
    rw [← h] at h1
    linarith

/-- The value of the square root at `u_H` is `u_H`. Hypotheses: `hc : 0 < c`, `hβ : 0 < β`. -/
theorem sqrt_at_criticalFlow {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    √(c ^ 2 - (β - 1) * criticalFlow c β ^ 2) = criticalFlow c β := by
  have h := (upstreamBranch_eq_zero_iff hc hβ (criticalFlow_pos hc hβ)).mpr rfl
  unfold upstreamBranch at h
  linarith

/-- **Slope of the upstream branch at its zero.** `V_m'(u_H) = β`. Hypotheses: `hc : 0 < c`,
`hβ : 0 < β`. -/
theorem hasDerivAt_upstreamBranch {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    HasDerivAt (upstreamBranch c β) β (criticalFlow c β) := by
  have hin := criticalFlow_inside hc hβ
  have hH := criticalFlow_pos hc hβ
  have hpoly : HasDerivAt (fun u : ℝ => c ^ 2 - (β - 1) * u ^ 2)
      (-((β - 1) * (2 * criticalFlow c β))) (criticalFlow c β) := by
    simpa using ((hasDerivAt_pow 2 (criticalFlow c β)).const_mul (β - 1)).const_sub (c ^ 2)
  have h := (hasDerivAt_id (criticalFlow c β)).sub (hpoly.sqrt (sub_pos.mpr hin).ne')
  rw [sqrt_at_criticalFlow hc hβ] at h
  have hslope : 1 - -((β - 1) * (2 * criticalFlow c β)) / (2 * criticalFlow c β) = β := by
    field_simp
    ring
  rw [hslope] at h
  exact h

/-- **Gradient of the branch velocity along the channel.** Hypotheses: `hc : 0 < c`,
`hβ : 0 < β`, `hux : u x_H = c / √β`, and `hu` (`u` has derivative `u'` at `x_H`). Then
`d/dx V_m(u(x)) = β u'` at `x_H`.

This compares the branch gradient with the mean-flow gradient at the SAME shifted point `x_H`
only. It is not a comparison with the gradient at the mean sonic point `u = c` or at the
centre-line sonic point, and it gives no device shift. The
averaged relation behind `V_m` is the chosen scalar model. A sheared profile is vortical, so the
potential-flow acoustic metric is not derived for it. -/
theorem hasDerivAt_upstreamBranch_comp {c β u' x_H : ℝ} {u : ℝ → ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hux : u x_H = criticalFlow c β) (hu : HasDerivAt u u' x_H) :
    HasDerivAt (fun x => upstreamBranch c β (u x)) (β * u') x_H := by
  have h := hasDerivAt_upstreamBranch hc hβ
  rw [← hux] at h
  exact h.comp x_H hu

/-! ### Concrete profile check -/

/-- The parabolic profile `φ(y) = 6 y (1 - y)` on the unit cross-section `[0, 1]`. -/
def parabola (y : ℝ) : ℝ := 6 * y * (1 - y)

/-- Lebesgue measure on the unit cross-section `(0, 1]`. The end points carry no mass. -/
noncomputable def unitSection : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unitSection := ⟨by simp [unitSection]⟩

/-- The parabolic profile is in `L²` of the unit cross-section, so the Model 2 results apply. -/
theorem parabola_memLp : MemLp parabola 2 unitSection := by
  have hc : Continuous parabola := by unfold parabola; fun_prop
  refine MemLp.of_bound hc.aestronglyMeasurable 6 ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun y hy => ?_
  rw [Real.norm_eq_abs, abs_le, parabola]
  constructor <;> nlinarith [hy.1, hy.2, mul_nonneg hy.1.le (sub_nonneg.mpr hy.2)]

/-- The parabolic profile has mean one. -/
theorem parabola_mean : ∫ y, parabola y ∂unitSection = 1 := by
  have e : parabola = fun y : ℝ => 6 * y - 6 * y ^ 2 := by funext y; unfold parabola; ring
  rw [unitSection, ← intervalIntegral.integral_of_le zero_le_one, e,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  norm_num

/-- **Concrete check:** the parabolic profile has `β = 6/5`. This is a property of the chosen
profile on a unit cross-section with constant `c`; it is not a device value. -/
theorem parabola_profileBeta : profileBeta unitSection parabola = 6 / 5 := by
  have e : (fun y : ℝ => parabola y ^ 2)
      = fun y : ℝ => (36 * y ^ 2 - 72 * y ^ 3) + 36 * y ^ 4 := by
    funext y; unfold parabola; ring
  rw [profileBeta, unitSection, ← intervalIntegral.integral_of_le zero_le_one, e,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

end SKEFTHawking.ShearedChannelReduction
