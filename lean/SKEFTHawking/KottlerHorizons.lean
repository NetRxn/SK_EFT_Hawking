import Mathlib

/-!
# Positive Kottler horizons

In geometric units, classify the positive zeros of the static metric coefficient.
The signed quantity used here is half the outward areal derivative of this coefficient.
Identifying it with generator nonaffinity requires a separately normalized generator
and a regular chart. Reversing a generator changes its signed nonaffinity.

Multiplication by the positive radius reduces the problem to a cubic. Its turning
point need not be a turning point of the original coefficient.
-/

noncomputable section

namespace SKEFTHawking.Kottler

/-- Cubic obtained by clearing the radial denominator. -/
def cubic (M Λ r : ℝ) : ℝ := r - 2 * M - Λ * r ^ 3 / 3

/-- Static coefficient in the convention where Schwarzschild has lapse `1 - 2M/r`. -/
def lapse (M Λ r : ℝ) : ℝ := cubic M Λ r / r

/-- Positive turning radius of the cubic for positive cosmological constant. -/
def critical (Λ : ℝ) : ℝ := 1 / Real.sqrt Λ

variable {M Λ r x y : ℝ}

theorem lapse_eq (M Λ : ℝ) (hr : 0 < r) :
    lapse M Λ r = 1 - 2 * M / r - Λ * r ^ 2 / 3 := by
  unfold lapse cubic
  field_simp

theorem lapse_zero_iff (hr : 0 < r) : lapse M Λ r = 0 ↔ cubic M Λ r = 0 := by
  simp [lapse, hr.ne']

theorem critical_pos (hΛ : 0 < Λ) : 0 < critical Λ := by
  unfold critical
  positivity

theorem critical_sq (hΛ : 0 < Λ) : Λ * critical Λ ^ 2 = 1 := by
  rw [critical, div_pow, Real.sq_sqrt hΛ.le]
  field_simp

theorem cubic_critical (M : ℝ) (hΛ : 0 < Λ) :
    cubic M Λ (critical Λ) = 2 * (critical Λ - 3 * M) / 3 := by
  unfold cubic
  linear_combination -critical Λ / 3 * critical_sq hΛ

private theorem threshold (hΛ : 0 < Λ) (M : ℝ) :
    1 - 9 * Λ * M ^ 2 = Λ * (critical Λ + 3 * M) * (critical Λ - 3 * M) := by
  linear_combination -critical_sq hΛ

private theorem difference (M x y : ℝ) (hΛ : 0 < Λ) :
    cubic M Λ y - cubic M Λ x =
      (y - x) * Λ * (3 * critical Λ ^ 2 - x ^ 2 - x * y - y ^ 2) / 3 := by
  unfold cubic
  linear_combination (x - y) * critical_sq hΛ

/-- Strict growth includes both endpoints of the compact inner interval. -/
theorem cubic_increasing (M : ℝ) (hΛ : 0 < Λ) :
    StrictMonoOn (cubic M Λ) (Set.Icc 0 (critical Λ)) := by
  intro x hx y hy hxy
  rw [← sub_pos, difference M x y hΛ]
  have hs : 0 < 3 * critical Λ ^ 2 - x ^ 2 - x * y - y ^ 2 := by
    nlinarith [sq_lt_sq₀ hx.1 hy.1 |>.mpr hxy, mul_le_mul_of_nonneg_right hxy.le hy.1,
      sq_le_sq₀ hy.1 (critical_pos hΛ).le |>.mpr hy.2]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hxy) hΛ) hs) (by norm_num)

/-- Strict decay on the entire unbounded outer interval. -/
theorem cubic_decreasing (M : ℝ) (hΛ : 0 < Λ) :
    StrictAntiOn (cubic M Λ) (Set.Ici (critical Λ)) := by
  intro x hx y _ hxy
  have hx' : critical Λ ≤ x := hx
  have hx0 := (critical_pos hΛ).le.trans hx'
  rw [← sub_neg, difference M x y hΛ]
  have hs : 3 * critical Λ ^ 2 - x ^ 2 - x * y - y ^ 2 < 0 := by
    nlinarith [(sq_lt_sq₀ hx0 (hx0.trans hxy.le)).mpr hxy,
      mul_le_mul_of_nonneg_left hxy.le hx0, (sq_le_sq₀ (critical_pos hΛ).le hx0).mpr hx']
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hxy) hΛ) hs) (by norm_num)

/-- The radial derivative at every positive radius, including either horizon. -/
theorem lapse_hasDerivAt (M Λ : ℝ) (hr : 0 < r) :
    HasDerivAt (lapse M Λ) (((1 - Λ * r ^ 2) * r - cubic M Λ r) / r ^ 2) r := by
  have hid := hasDerivAt_id' r
  have hp : HasDerivAt (cubic M Λ) (1 - Λ * r ^ 2) r := by
    unfold cubic
    convert (hid.sub_const (2 * M)).sub (((hid.pow 3).const_mul Λ).div_const 3) using 1
    ring
  change HasDerivAt (cubic M Λ / fun t ↦ t) _ _
  simpa only [mul_one] using hp.div hid hr.ne'

/-- Horizon slope in the fixed half-derivative convention. -/
theorem half_deriv_at_zero (hr : 0 < r) (hz : lapse M Λ r = 0) :
    deriv (lapse M Λ) r / 2 = (1 - Λ * r ^ 2) / (2 * r) := by
  rw [(lapse_hasDerivAt M Λ hr).deriv, (lapse_zero_iff hr).mp hz]
  field_simp
  ring

private theorem subcritical_roots (hM : 0 < M) (hΛ : 0 < Λ) (h : 9 * Λ * M ^ 2 < 1) :
    ∃ a b : ℝ, a ∈ Set.Ioo 0 (critical Λ) ∧ b ∈ Set.Ioo (critical Λ) (2 * critical Λ) ∧
      cubic M Λ a = 0 ∧ cubic M Λ b = 0 := by
  have hc := critical_pos hΛ
  have hp : 0 < cubic M Λ (critical Λ) := by
    have hd : 0 < critical Λ - 3 * M := by
      apply pos_of_mul_pos_right _ (show 0 ≤ Λ * (critical Λ + 3 * M) by positivity)
      rw [← threshold hΛ]
      linarith
    rw [cubic_critical M hΛ]
    positivity
  have h0 : cubic M Λ 0 < 0 := by unfold cubic; linarith
  have h2 : cubic M Λ (2 * critical Λ) < 0 := by
    unfold cubic
    have ht := congrArg (fun z ↦ z * critical Λ) (critical_sq hΛ)
    linarith
  have hcont : Continuous (cubic M Λ) := by unfold cubic; fun_prop
  obtain ⟨a, ha, hza⟩ := intermediate_value_Ioo hc.le hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨h0, hp⟩)
  obtain ⟨b, hb, hzb⟩ := intermediate_value_Ioo'
    (show critical Λ ≤ 2 * critical Λ by linarith) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨h2, hp⟩)
  exact ⟨a, b, ha, hb, hza, hzb⟩

/-- Two simple positive horizons. The static region is exactly the open interval between
them. The signs use the same outward radial convention at both horizons. -/
theorem subcritical (hM : 0 < M) (hΛ : 0 < Λ) (h : 9 * Λ * M ^ 2 < 1) :
    ∃ a b : ℝ, 0 < a ∧ a < critical Λ ∧ critical Λ < b ∧ b < 2 * critical Λ ∧
      (∀ r : ℝ, 0 < r → (lapse M Λ r = 0 ↔ r = a ∨ r = b)) ∧
      (∀ r : ℝ, 0 < r → (0 < lapse M Λ r ↔ a < r ∧ r < b)) ∧
      0 < deriv (lapse M Λ) a / 2 ∧ deriv (lapse M Λ) b / 2 < 0 := by
  obtain ⟨a, b, ⟨ha, hac⟩, ⟨hcb, hb⟩, hza, hzb⟩ := subcritical_roots hM hΛ h
  have hc := critical_pos hΛ
  have hb0 := hc.trans hcb
  have hi := cubic_increasing M hΛ
  have hd := cubic_decreasing M hΛ
  have hai : a ∈ Set.Icc 0 (critical Λ) := ⟨ha.le, hac.le⟩
  have hbi : b ∈ Set.Ici (critical Λ) := hcb.le
  refine ⟨a, b, ha, hac, hcb, hb, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [lapse_zero_iff hr]
    constructor
    · intro hz
      rcases le_total r (critical Λ) with hr' | hr'
      · exact .inl (hi.injOn ⟨hr.le, hr'⟩ hai (hz.trans hza.symm))
      · exact .inr (hd.injOn hr' hbi (hz.trans hzb.symm))
    · rintro (rfl | rfl)
      · exact hza
      · exact hzb
  · intro r hr
    rw [lapse, lt_div_iff₀ hr, zero_mul]
    rcases le_total r (critical Λ) with hr' | hr'
    · rw [← hza, hi.lt_iff_lt hai ⟨hr.le, hr'⟩, and_iff_left (hr'.trans_lt hcb)]
    · rw [← hzb, hd.lt_iff_gt hbi hr', and_iff_right (hac.trans_le hr')]
  · rw [half_deriv_at_zero ha ((lapse_zero_iff ha).mpr hza)]
    apply div_pos _ (by positivity)
    have hs := mul_lt_mul_of_pos_left ((sq_lt_sq₀ ha.le hc.le).mpr hac) hΛ
    linarith [critical_sq hΛ]
  · rw [half_deriv_at_zero hb0 ((lapse_zero_iff hb0).mpr hzb)]
    apply div_neg_of_neg_of_pos _ (by positivity)
    have hs := mul_lt_mul_of_pos_left ((sq_lt_sq₀ hc.le hb0.le).mpr hcb) hΛ
    linarith [critical_sq hΛ]

/-- Exact drop from the cubic maximum. The cofactor is positive at every positive radius. -/
theorem cubic_drop (M r : ℝ) (hΛ : 0 < Λ) :
    cubic M Λ (critical Λ) - cubic M Λ r =
      Λ * (r - critical Λ) ^ 2 * (r + 2 * critical Λ) / 3 := by
  rw [difference M r (critical Λ) hΛ]
  ring

/-- At equality the sole positive root is exactly double. Its radial derivative vanishes,
and the static coefficient is strictly negative at every other positive radius. -/
theorem extremal (hM : 0 < M) (hΛ : 0 < Λ) (h : 9 * Λ * M ^ 2 = 1) :
    critical Λ = 3 * M ∧
    (∀ r : ℝ, cubic M Λ r = -(Λ * (r - critical Λ) ^ 2 * (r + 2 * critical Λ) / 3)) ∧
    (∀ r : ℝ, 0 < r → (lapse M Λ r = 0 ↔ r = critical Λ)) ∧
    (∀ r : ℝ, 0 < r → r ≠ critical Λ → lapse M Λ r < 0) ∧
    deriv (lapse M Λ) (critical Λ) = 0 := by
  have hc := critical_pos hΛ
  have he : critical Λ = 3 * M := by
    have hp : 0 < Λ * (critical Λ + 3 * M) := by positivity
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left hp.ne'
    rw [← threshold hΛ, h, sub_self]
  have hz : cubic M Λ (critical Λ) = 0 := by rw [cubic_critical M hΛ, he]; ring
  have hf (r : ℝ) : cubic M Λ r = -(Λ * (r - critical Λ) ^ 2 * (r + 2 * critical Λ) / 3) := by
    rw [← cubic_drop M r hΛ, hz]
    ring
  have hn (r : ℝ) (hr : 0 < r) (hne : r ≠ critical Λ) : lapse M Λ r < 0 := by
    rw [lapse, hf]
    have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hr
  refine ⟨he, hf, ?_, hn, ?_⟩
  · intro r hr
    constructor
    · exact fun h0 ↦ by_contra fun hne ↦ (hn r hr hne).ne h0
    · rintro rfl
      exact (lapse_zero_iff hr).mpr hz
  · rw [(lapse_hasDerivAt M Λ hc).deriv, hz, critical_sq hΛ]
    simp

/-- Beyond the threshold the lapse is strictly negative, excluding every positive root. -/
theorem supercritical (hM : 0 < M) (hΛ : 0 < Λ) (h : 1 < 9 * Λ * M ^ 2)
    (hr : 0 < r) : lapse M Λ r < 0 := by
  have hc := critical_pos hΛ
  have he : critical Λ - 3 * M < 0 := by
    apply neg_of_mul_neg_right _ (show 0 ≤ Λ * (critical Λ + 3 * M) by positivity)
    rw [← threshold hΛ]
    linarith
  have hmax : cubic M Λ (critical Λ) < 0 := by rw [cubic_critical M hΛ]; linarith
  apply div_neg_of_neg_of_pos _ hr
  have hd : 0 ≤ cubic M Λ (critical Λ) - cubic M Λ r := by
    rw [cubic_drop M r hΛ]
    positivity
  linarith

/-- The separation of two distinct horizons controls the exact sum of their signed slopes. -/
theorem half_deriv_sum (hx : 0 < x) (hxy : x < y)
    (hzx : lapse M Λ x = 0) (hzy : lapse M Λ y = 0) :
    deriv (lapse M Λ) x / 2 + deriv (lapse M Λ) y / 2 =
      (x + y) * Λ * (y - x) ^ 2 / (6 * x * y) := by
  have hy := hx.trans hxy
  have hp := (lapse_zero_iff hx).mp hzx
  have hq := (lapse_zero_iff hy).mp hzy
  unfold cubic at hp hq
  have hs : Λ * (x ^ 2 + x * y + y ^ 2) = 3 := by
    apply mul_left_cancel₀ (sub_pos.mpr hxy).ne'
    linear_combination 3 * hp - 3 * hq
  rw [half_deriv_at_zero hx hzx, half_deriv_at_zero hy hzy]
  field_simp
  linear_combination -2 * (x + y) * hs

/-- For positive cosmological constant the inner half-derivative strictly exceeds
the negated outer half-derivative. Thus the opposite signs cannot cancel. -/
theorem half_deriv_comparison (hΛ : 0 < Λ) (hx : 0 < x) (hxy : x < y)
    (hzx : lapse M Λ x = 0) (hzy : lapse M Λ y = 0) :
    -(deriv (lapse M Λ) y / 2) < deriv (lapse M Λ) x / 2 := by
  rw [neg_lt_iff_pos_add, half_deriv_sum hx hxy hzx hzy]
  have hy := hx.trans hxy
  have hd := sub_pos.mpr hxy
  positivity

end SKEFTHawking.Kottler
