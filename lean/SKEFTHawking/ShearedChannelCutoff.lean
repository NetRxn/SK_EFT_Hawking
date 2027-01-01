import SKEFTHawking.ShearedChannelReduction

/-!
# Cutoffs, critical flow and wall modes of the two scalar channel models

This module completes four statements about the scalar models of
`SKEFTHawking.ShearedChannelReduction`.

* The criterion `(c² - v²) q² ≤ ω²` for a real axial wavenumber holds for every `v² ≠ c²`, so a
  supersonic strip has no cutoff. At `v² = c²` the criterion fails, and the correct one is given.
* For `c ≠ 0` and `v² ≠ c²`, the frequencies with a real axial wavenumber in the moving strip and
  none in the static one are exactly those with `(c² - v²) q² ≤ ω² < c² q²`.
* In the averaged model the least solution is zero exactly at the mean flow `c / √β`.
* A nonzero mode between Dirichlet walls exists exactly when `q = n π / W` with `n` a nonzero
  integer.

Everything here is about the chosen scalar models. No device value follows. The estimates are
elementary and no novelty is claimed.
-/

namespace SKEFTHawking.ShearedChannelReduction

open MeasureTheory Set

/-! ## The axial criterion away from and at the sonic point -/

/-- **Axial criterion for every nonsonic flow.** For `v² ≠ c²` a real axial wavenumber exists if
and only if `(c² - v²) q² ≤ ω²`. This contains `exists_real_axial_iff`, which assumes `|v| < c`. -/
theorem exists_real_axial_iff_of_sq_ne {c v : ℝ} (hv : v ^ 2 ≠ c ^ 2) (q ω : ℝ) :
    (∃ k : ℝ, StripDispersion c v q ω k) ↔ (c ^ 2 - v ^ 2) * q ^ 2 ≤ ω ^ 2 := by
  simp only [stripDispersion_iff_quadratic]
  constructor
  · rintro ⟨k, hk⟩
    have h := discrim_eq_sq_of_quadratic_eq_zero hk
    rw [strip_discrim] at h
    rcases eq_or_ne c 0 with rfl | hc
    · nlinarith [sq_nonneg (v * q), sq_nonneg ω]
    · have h0 : 0 ≤ 4 * c ^ 2 * (ω ^ 2 - (c ^ 2 - v ^ 2) * q ^ 2) := h ▸ sq_nonneg _
      linarith [nonneg_of_mul_nonneg_right h0 (by positivity : 0 < 4 * c ^ 2)]
  · intro hω
    refine exists_quadratic_eq_zero (sub_ne_zero.mpr hv.symm)
      ⟨2 * c * √(ω ^ 2 - (c ^ 2 - v ^ 2) * q ^ 2), ?_⟩
    rw [strip_discrim]
    linear_combination (-4 * c ^ 2) * Real.mul_self_sqrt (sub_nonneg.mpr hω)

/-- **A supersonic strip has no cutoff.** If `c² < v²`, every frequency and every transverse
wavenumber admit a real axial wavenumber. -/
theorem exists_real_axial_of_supersonic {c v : ℝ} (hv : c ^ 2 < v ^ 2) (q ω : ℝ) :
    ∃ k : ℝ, StripDispersion c v q ω k :=
  (exists_real_axial_iff_of_sq_ne hv.ne' q ω).mpr
    ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.le) (sq_nonneg q)).trans (sq_nonneg ω))

/-- **Axial criterion at the sonic point.** If `v² = c²` and `c ≠ 0`, a real axial wavenumber
exists if and only if `ω ≠ 0` or `q = 0`. The relation is then linear in `k`. -/
theorem exists_real_axial_sonic_iff {c v : ℝ} (hv : v ^ 2 = c ^ 2) (hc : c ≠ 0) (q ω : ℝ) :
    (∃ k : ℝ, StripDispersion c v q ω k) ↔ ω ≠ 0 ∨ q = 0 := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hc (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
  simp only [stripDispersion_iff_quadratic, hv, sub_self, zero_mul, zero_add]
  constructor
  · rintro ⟨k, hk⟩
    by_contra! h
    obtain ⟨rfl, hq⟩ := h
    have h0 : c ^ 2 * q ^ 2 = 0 := by linarith
    exact (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hq)) h0
  · rintro (hω | rfl)
    · refine ⟨(ω ^ 2 - c ^ 2 * q ^ 2) / (2 * v * ω), ?_⟩
      field_simp
      ring
    · rcases eq_or_ne ω 0 with rfl | hω
      · exact ⟨0, by ring⟩
      · refine ⟨ω / (2 * v), ?_⟩
        field_simp
        ring

/-- **The hypothesis `v² ≠ c²` is needed.** At `v² = c²` with `c ≠ 0` and `q ≠ 0`, the frequency
`ω = 0` satisfies `(c² - v²) q² ≤ ω²` and has no real axial wavenumber. -/
theorem sonic_criterion_fails {c v q : ℝ} (hv : v ^ 2 = c ^ 2) (hc : c ≠ 0) (hq : q ≠ 0) :
    (c ^ 2 - v ^ 2) * q ^ 2 ≤ (0 : ℝ) ^ 2 ∧ ¬ ∃ k : ℝ, StripDispersion c v q 0 k :=
  ⟨by simp [hv], by simp [exists_real_axial_sonic_iff hv hc, hq]⟩

/-! ## The window between the two cutoffs -/

/-- **The whole window.** For `c ≠ 0` and `v² ≠ c²`, a frequency has a real axial wavenumber in the
moving strip and none in the static strip if and only if `(c² - v²) q² ≤ ω² < c² q²`. The flow may
be supersonic; then the lower condition always holds. Both hypotheses are needed: see
`sonic_criterion_fails` for `v² = c²`, and for `c = 0`, `v ≠ 0` every `ω ≠ 0` has a real axial
wavenumber in the moving strip only. -/
theorem moving_not_static_iff {c v : ℝ} (hc : c ≠ 0) (hv : v ^ 2 ≠ c ^ 2) (q ω : ℝ) :
    ((∃ k : ℝ, StripDispersion c v q ω k) ∧ ¬ ∃ k : ℝ, StripDispersion c 0 q ω k) ↔
      (c ^ 2 - v ^ 2) * q ^ 2 ≤ ω ^ 2 ∧ ω ^ 2 < c ^ 2 * q ^ 2 := by
  have h0 : (0 : ℝ) ^ 2 ≠ c ^ 2 := by
    rw [zero_pow two_ne_zero]
    exact (pow_ne_zero 2 hc).symm
  rw [exists_real_axial_iff_of_sq_ne hv, exists_real_axial_iff_of_sq_ne h0, not_le,
    zero_pow two_ne_zero, sub_zero]

/-- **The window is nonempty exactly for a moving strip with `q ≠ 0`.** Hypothesis: `c ≠ 0`. -/
theorem window_nonempty_iff {c : ℝ} (hc : c ≠ 0) (v q : ℝ) :
    (∃ ω : ℝ, (c ^ 2 - v ^ 2) * q ^ 2 ≤ ω ^ 2 ∧ ω ^ 2 < c ^ 2 * q ^ 2) ↔ v ≠ 0 ∧ q ≠ 0 := by
  constructor
  · rintro ⟨ω, h1, h2⟩
    constructor <;> rintro rfl <;> nlinarith [sq_nonneg ω]
  · rintro ⟨hv0, hq⟩
    have hs : √(max 0 ((c ^ 2 - v ^ 2) * q ^ 2)) ^ 2 = max 0 ((c ^ 2 - v ^ 2) * q ^ 2) :=
      Real.sq_sqrt (le_max_left _ _)
    refine ⟨_, (le_max_right _ _).trans hs.ge, ?_⟩
    have h1 : 0 < v ^ 2 * q ^ 2 := by positivity
    have h2 : 0 < c ^ 2 * q ^ 2 := by positivity
    rw [hs]
    exact max_lt h2 (by linarith)

/-! ## The critical mean flow of the averaged model -/

/-- **Critical mean flow of the averaged model.** Let `μ` be a probability measure on the section
and `φ ∈ L²(μ)` a profile of mean one. For `c ≥ 0` and every real `u`, the least `V` with
`∫ (V - u φ)² ∂μ = c²` exists and is zero if and only if `u = c / √β`, with `β = ∫ φ² ∂μ`. The
real range of the relation is part of the conclusion and is not assumed. For `u < 0` the value zero
can solve the relation, but then `2 u` is a smaller solution. -/
theorem isLeast_averaged_zero_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ : Ω → ℝ}
    [IsProbabilityMeasure μ] (hφ : MemLp φ 2 μ) (hmean : ∫ y, φ y ∂μ = 1) {c : ℝ}
    (hc : 0 ≤ c) (u : ℝ) :
    IsLeast {V : ℝ | ∫ y, (V - u * φ y) ^ 2 ∂μ = c ^ 2} 0 ↔ u = c / √(profileBeta μ φ) := by
  have hβ : 0 < profileBeta μ φ := one_pos.trans_le (one_le_profileBeta hφ hmean)
  have hs := Real.sqrt_pos.mpr hβ
  have hs2 := Real.sq_sqrt hβ.le
  have hmem (V : ℝ) : V ∈ {V : ℝ | ∫ y, (V - u * φ y) ^ 2 ∂μ = c ^ 2} ↔
      V ^ 2 - 2 * u * V + profileBeta μ φ * u ^ 2 = c ^ 2 := by
    rw [mem_ofPred_eq, integral_sub_flow_sq hφ hmean]
  rw [eq_div_iff hs.ne']
  constructor
  · intro h
    have h0 := (hmem 0).mp h.1
    have hu : 0 ≤ 2 * u := h.2 ((hmem _).mpr (by linear_combination h0))
    refine (pow_left_inj₀ (mul_nonneg (by linarith) hs.le) hc two_ne_zero).mp ?_
    rw [mul_pow, hs2]
    linear_combination h0
  · intro h
    have hu : 0 ≤ u := nonneg_of_mul_nonneg_left (h ▸ hc) hs
    have h0 : profileBeta μ φ * u ^ 2 = c ^ 2 := by rw [← h, mul_pow, hs2, mul_comm]
    refine ⟨(hmem 0).mpr (by linear_combination h0), fun V hV ↦ ?_⟩
    have h1 : V * (V - 2 * u) = 0 := by linear_combination (hmem V).mp hV - h0
    rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith

/-- **Parabolic profile.** For `φ(y) = 6 y (1 - y)` on the unit section, the least averaged speed
is zero exactly at the mean flow `c / √(6/5)`. This is a property of the chosen profile. -/
theorem parabola_isLeast_zero_iff {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    IsLeast {V : ℝ | ∫ y, (V - u * parabola y) ^ 2 ∂unitSection = c ^ 2} 0 ↔
      u = c / √(6 / 5) := by
  rw [isLeast_averaged_zero_iff parabola_memLp parabola_mean hc u, parabola_profileBeta]

/-! ## Modes between Dirichlet walls -/

/-- **Shape of a mode that vanishes at the wall `y = 0`.** For `q ≠ 0` a solution of
`Y'' = -q² Y` on `[0, W]` with `Y 0 = 0` is a multiple of `sin (q y)`. For `W ≤ 0` the interval is
empty or a single wall, so no sign hypothesis on `W` is needed. -/
theorem eqOn_sin_of_wall {W q : ℝ} {Y Y' : ℝ → ℝ} (hq : q ≠ 0)
    (h : IsTransverseSolution W q Y Y') (h0 : Y 0 = 0) :
    ∃ a : ℝ, EqOn Y (fun y => a * Real.sin (q * y)) (Icc 0 W) := by
  rcases le_or_gt W 0 with hW | hW
  · refine ⟨0, fun y hy => ?_⟩
    obtain rfl : y = 0 := le_antisymm (hy.2.trans hW) hy.1
    simpa using h0
  have hlin (y : ℝ) : HasDerivAt (fun y => q * y) q y := by
    simpa using (hasDerivAt_id y).const_mul q
  have hconst (F : ℝ → ℝ) (hF : ∀ y ∈ Ioo 0 W, HasDerivAt F 0 y) :
      ∃ a, ∀ y ∈ Ioo 0 W, F y = a :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hF y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hF y hy).deriv)
  obtain ⟨p, hp⟩ := hconst (fun y => Y' y * Real.sin (q * y) - q * Y y * Real.cos (q * y))
    fun y hy => by
      convert ((h.hasDeriv₂ y hy).mul (hlin y).sin).sub
        (((h.hasDeriv y hy).const_mul q).mul (hlin y).cos) using 1
      ring
  obtain ⟨r, hr⟩ := hconst (fun y => Y' y * Real.cos (q * y) + q * Y y * Real.sin (q * y))
    fun y hy => by
      convert ((h.hasDeriv₂ y hy).mul (hlin y).cos).add
        (((h.hasDeriv y hy).const_mul q).mul (hlin y).sin) using 1
      ring
  have hE : EqOn (fun y => q * Y y)
      (fun y => r * Real.sin (q * y) - p * Real.cos (q * y)) (Icc 0 W) := by
    refine EqOn.of_subset_closure (s := Ioo 0 W) (fun y hy => ?_)
      (continuousOn_const.mul h.continuousOn) (by fun_prop) Ioo_subset_Icc_self
      (closure_Ioo hW.ne).ge
    rw [← hp y hy, ← hr y hy]
    linear_combination (-(q * Y y)) * Real.sin_sq_add_cos_sq (q * y)
  have hp0 : p = 0 := by
    have := hE ⟨le_rfl, hW.le⟩
    simpa [h0] using this
  refine ⟨r / q, fun y hy => ?_⟩
  have := hE hy
  simp only [hp0, zero_mul, sub_zero] at this
  change Y y = r / q * Real.sin (q * y)
  field_simp
  linarith

/-- **Quantization between Dirichlet walls.** For `W > 0`, the equation `Y'' = -q² Y` on `[0, W]`
has a solution that vanishes at both walls and is not identically zero if and only if
`q = n π / W` for a nonzero integer `n`. -/
theorem exists_dirichlet_mode_iff {W : ℝ} (hW : 0 < W) (q : ℝ) :
    (∃ Y Y' : ℝ → ℝ, IsTransverseSolution W q Y Y' ∧ Y 0 = 0 ∧ Y W = 0 ∧
      ∃ y ∈ Icc 0 W, Y y ≠ 0) ↔ ∃ n : ℤ, n ≠ 0 ∧ q = n * Real.pi / W := by
  constructor
  · rintro ⟨Y, Y', h, h0, hYW, y, hy, hne⟩
    have hq := dirichlet_mode_wavenumber_ne_zero h h0 hYW ⟨y, hy, hne⟩
    obtain ⟨a, ha⟩ := eqOn_sin_of_wall hq h h0
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hne (by simpa using ha hy)
    have hs : a * Real.sin (q * W) = 0 := (ha ⟨hW.le, le_rfl⟩).symm.trans hYW
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp hs).resolve_left ha0)
    refine ⟨n, ?_, by rw [hn, mul_div_cancel_right₀ _ hW.ne']⟩
    rintro rfl
    exact mul_ne_zero hq hW.ne' (by simpa using hn.symm)
  · rintro ⟨n, hn, rfl⟩
    have hq : (n : ℝ) * Real.pi / W ≠ 0 :=
      div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn) Real.pi_ne_zero) hW.ne'
    set q := (n : ℝ) * Real.pi / W with hqdef
    have hlin (y : ℝ) : HasDerivAt (fun y => q * y) q y := by
      simpa using (hasDerivAt_id y).const_mul q
    have hqW : q * W = n * Real.pi := div_mul_cancel₀ _ hW.ne'
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hn0 : 0 < |(n : ℝ)| := one_pos.trans_le hn1
    refine ⟨fun y => Real.sin (q * y), fun y => q * Real.cos (q * y),
      ⟨by fun_prop, fun y _ => ?_, fun y _ => ?_⟩, by simp, ?_, W / (2 * |(n : ℝ)|), ⟨?_, ?_⟩, ?_⟩
    · convert (hlin y).sin using 1
      ring
    · convert ((hlin y).cos).const_mul q using 1
      ring
    · change Real.sin (q * W) = 0
      rw [hqW, Real.sin_int_mul_pi]
    · positivity
    · exact div_le_self hW.le (by linarith)
    · change Real.sin (q * (W / (2 * |(n : ℝ)|))) ≠ 0
      have he : q * (W / (2 * |(n : ℝ)|)) = (n : ℝ) / |(n : ℝ)| * (Real.pi / 2) := by
        rw [← mul_div_assoc, hqW]
        field_simp
      rw [he]
      rcases abs_cases (n : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, div_self (Int.cast_ne_zero.mpr hn)]
        simp
      · rw [h, div_neg, div_self (Int.cast_ne_zero.mpr hn)]
        simp

/-! ## Concrete instances -/

/-- A supersonic instance below the static cutoff: `c = 1`, `v = 2`, `q = 1`, `ω = 0`. -/
example : (∃ k : ℝ, StripDispersion 1 2 1 0 k) ∧ ¬ ∃ k : ℝ, StripDispersion 1 0 1 0 k :=
  ⟨exists_real_axial_of_supersonic (by norm_num) 1 0, by
    rw [exists_real_axial_static_iff one_pos]
    norm_num⟩

/-- The sonic criterion is used at `c = v = q = 1`. -/
example : ¬ ∃ k : ℝ, StripDispersion 1 1 1 0 k :=
  (sonic_criterion_fails (by norm_num) one_ne_zero one_ne_zero).2

/-- The window contains `ω = 9/10` for `c = 1`, `v = 3/5`, `q = 1`. -/
example : (∃ k : ℝ, StripDispersion 1 (3 / 5) 1 (9 / 10) k) ∧
    ¬ ∃ k : ℝ, StripDispersion 1 0 1 (9 / 10) k :=
  (moving_not_static_iff one_ne_zero (by norm_num) 1 (9 / 10)).mpr (by norm_num)

/-- A supersonic window: for `c = 1`, `v = 2`, `q = 1` the frequency `ω = 1/2` lies in the window
of `moving_not_static_iff`. -/
example : (∃ k : ℝ, StripDispersion 1 2 1 (1 / 2) k) ∧ ¬ ∃ k : ℝ, StripDispersion 1 0 1 (1 / 2) k :=
  (moving_not_static_iff one_ne_zero (by norm_num) 1 (1 / 2)).mpr (by norm_num)

/-- The same supersonic parameters satisfy the conditions of `window_nonempty_iff`, and `ω = 1/2`
is an explicit element of the window. -/
example : ((2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0) ∧
    ((1 : ℝ) ^ 2 - 2 ^ 2) * 1 ^ 2 ≤ (1 / 2) ^ 2 ∧ (1 / 2 : ℝ) ^ 2 < 1 ^ 2 * 1 ^ 2 :=
  ⟨(window_nonempty_iff one_ne_zero 2 1).mp ⟨1 / 2, by norm_num, by norm_num⟩,
    by norm_num, by norm_num⟩

/-- The parabolic profile attains a zero least speed at `c = 1`, `u = 1 / √(6/5)`. -/
example : IsLeast {V : ℝ | ∫ y, (V - 1 / √(6 / 5) * parabola y) ^ 2 ∂unitSection = 1 ^ 2} 0 :=
  (parabola_isLeast_zero_iff zero_le_one _).mpr rfl

end SKEFTHawking.ShearedChannelReduction
