import SKEFTHawking.VestigialInflationNoGo
import Mathlib

/-!
# Slow-roll parameters on the whole positive branch

`VestigialInflationNoGo` evaluates the slow-roll parameter `η` of the potential
`V(τ) = f₀ (1 - τ²)(5τ² - 1)` at the hilltop `τ² = 3/5`. This module treats every point of the
branch `1/5 < τ² < 1`, where `V > 0`, with the same conventions: the canonical field is
`φ = M_φ τ`, `ε = (M_P²/2)(V_φ/V)²`, `η = M_P² V_φφ/V`, and `n_s = 1 - 6ε + 2η`.

* `V''/V = -12/(1 - τ²)`, which is below `-15` on the branch.
* `|η| < 1` holds somewhere on the branch exactly when `M_φ² > 15 M_P²`. The hilltop alone would
  ask for `30 M_P²`.
* `n_s < 1 - 55 (M_P/M_φ)²` on the branch, so `n_s ≥ 0.9565` needs
  `M_φ² > (55/0.0435) M_P²`. The hilltop coefficient is `60`, and it is not the optimum:
  at `τ² = 11/20` the coefficient is below `56`.

The potential is the function `VestigialEOS.rho_vest`. That function is `f + τ f'` and not the
energy density of the free energy `f` (see `CondensateThermodynamics`). The results here are
about the potential as defined. Nothing is stated about the number of e-folds.
-/

namespace SKEFTHawking.SlowRollBranch

open SKEFTHawking.VestigialEOS SKEFTHawking.VestigialInflationNoGo

/-! ## The potential and its derivatives -/

/-- The potential in closed form. -/
theorem potential_eq (P : InflationParams) (τ : ℝ) :
    potential P τ = P.f0 * (1 - τ ^ 2) * (5 * τ ^ 2 - 1) := rfl

/-- `potentialDerivTau` is the derivative of the potential. -/
theorem hasDerivAt_potential (P : InflationParams) (τ : ℝ) :
    HasDerivAt (potential P) (potentialDerivTau P τ) τ := by
  have hfun : potential P = fun τ => P.f0 * (6 * τ ^ 2 - 5 * τ ^ 4 - 1) := by
    funext τ
    rw [potential_eq]; ring
  rw [hfun]
  have h := ((((hasDerivAt_pow 2 τ).const_mul 6).sub
    ((hasDerivAt_pow 4 τ).const_mul 5)).sub_const 1).const_mul P.f0
  refine h.congr_deriv ?_
  norm_num [potentialDerivTau]; ring

/-- `potentialSecondDerivTau`, `V'' = f₀ (12 - 60τ²)`, is the derivative of
`potentialDerivTau`. -/
theorem hasDerivAt_potentialDerivTau (P : InflationParams) (τ : ℝ) :
    HasDerivAt (potentialDerivTau P) (potentialSecondDerivTau P τ) τ := by
  have hfun : potentialDerivTau P = fun τ => P.f0 * (12 * τ - 20 * τ ^ 3) := by
    funext τ
    rw [potentialDerivTau]; ring
  rw [hfun]
  have h := (((hasDerivAt_id τ).const_mul 12).sub
    ((hasDerivAt_pow 3 τ).const_mul 20)).const_mul P.f0
  refine h.congr_deriv ?_
  simp only [potentialSecondDerivTau, Nat.cast_ofNat, Nat.reduceSub]
  ring

/-- On the branch `1/5 < τ² < 1` the potential is positive. -/
theorem potential_pos (P : InflationParams) {τ : ℝ} (h5 : 1 / 5 < τ ^ 2) (h1 : τ ^ 2 < 1) :
    0 < potential P τ := by
  rw [potential_eq]
  exact mul_pos (mul_pos P.f0_pos (by linarith)) (by linarith)

/-- On the branch, `V''/V = -12/(1 - τ²)`. -/
theorem potentialSecondDerivTau_div_potential (P : InflationParams) {τ : ℝ}
    (h5 : 1 / 5 < τ ^ 2) (h1 : τ ^ 2 < 1) :
    potentialSecondDerivTau P τ / potential P τ = -12 / (1 - τ ^ 2) := by
  have ha : 1 - τ ^ 2 ≠ 0 := (sub_pos.mpr h1).ne'
  rw [div_eq_div_iff (potential_pos P h5 h1).ne' ha, potential_eq, potentialSecondDerivTau]
  ring

/-- On the branch, `V''/V < -15`. The bound is approached as `τ² → 1/5`. -/
theorem potentialSecondDerivTau_div_potential_lt (P : InflationParams) {τ : ℝ}
    (h5 : 1 / 5 < τ ^ 2) (h1 : τ ^ 2 < 1) :
    potentialSecondDerivTau P τ / potential P τ < -15 := by
  rw [potentialSecondDerivTau_div_potential P h5 h1, div_lt_iff₀ (by linarith)]
  linarith

/-! ## Slow-roll parameters at a general point -/

/-- Slow-roll `ε = (M_P²/2)(V_φ/V)²` at `τ`, for the canonical field `φ = M_φ τ`. -/
noncomputable def epsilonAt (P : InflationParams) (τ : ℝ) : ℝ :=
  (P.MPlRed / P.Mphi) ^ 2 / 2 * (potentialDerivTau P τ / potential P τ) ^ 2

/-- Slow-roll `η = M_P² V_φφ/V` at `τ`, for the canonical field `φ = M_φ τ`. -/
noncomputable def etaAt (P : InflationParams) (τ : ℝ) : ℝ :=
  (P.MPlRed / P.Mphi) ^ 2 * (potentialSecondDerivTau P τ / potential P τ)

/-- Scalar spectral index `n_s = 1 - 6ε + 2η` at `τ`, to first order in slow roll. -/
noncomputable def nSAt (P : InflationParams) (τ : ℝ) : ℝ :=
  1 - 6 * epsilonAt P τ + 2 * etaAt P τ

/-- At the hilltop, `nSAt` is the value `nSAtHilltop` of `VestigialInflationNoGo`. -/
theorem nSAt_hilltop (P : InflationParams) {τ : ℝ} (hτ : τ ^ 2 = tauHilltopSq) :
    nSAt P τ = nSAtHilltop P := by
  have hf := P.f0_pos.ne'
  rw [nSAt, epsilonAt, etaAt, potentialDerivTau_at_hilltop P τ hτ,
    potentialSecondDerivTau_at_hilltop P τ hτ, potential_at_hilltop P τ hτ, nSAtHilltop,
    etaAtHilltop]
  field_simp
  ring

/-- At every point of the branch, `|η| = 12 (M_P/M_φ)²/(1 - τ²)`. -/
theorem abs_etaAt (P : InflationParams) {τ : ℝ} (h5 : 1 / 5 < τ ^ 2) (h1 : τ ^ 2 < 1) :
    |etaAt P τ| = (P.MPlRed / P.Mphi) ^ 2 * (12 / (1 - τ ^ 2)) := by
  have ha : 0 < 1 - τ ^ 2 := by linarith
  rw [etaAt, potentialSecondDerivTau_div_potential P h5 h1, neg_div, mul_neg, abs_neg,
    abs_of_nonneg (by positivity)]

/-- At every point of the branch, `|η| > 15 (M_P/M_φ)²`. -/
theorem lt_abs_etaAt (P : InflationParams) {τ : ℝ} (h5 : 1 / 5 < τ ^ 2) (h1 : τ ^ 2 < 1) :
    15 * (P.MPlRed / P.Mphi) ^ 2 < |etaAt P τ| := by
  have hr : 0 < (P.MPlRed / P.Mphi) ^ 2 := pow_pos (div_pos P.MPlRed_pos P.Mphi_pos) 2
  have h : 15 < 12 / (1 - τ ^ 2) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  rw [abs_etaAt P h5 h1, mul_comm]
  exact mul_lt_mul_of_pos_left h hr

/-- `|η| < 1` holds at some point of the branch exactly when `M_φ² > 15 M_P²`. -/
theorem exists_abs_etaAt_lt_one_iff (P : InflationParams) :
    (∃ τ : ℝ, 1 / 5 < τ ^ 2 ∧ τ ^ 2 < 1 ∧ |etaAt P τ| < 1) ↔
      15 * P.MPlRed ^ 2 < P.Mphi ^ 2 := by
  have hM : 0 < P.Mphi ^ 2 := pow_pos P.Mphi_pos 2
  have hr : 0 < (P.MPlRed / P.Mphi) ^ 2 := pow_pos (div_pos P.MPlRed_pos P.Mphi_pos) 2
  have key : 15 * P.MPlRed ^ 2 < P.Mphi ^ 2 ↔ 15 * (P.MPlRed / P.Mphi) ^ 2 < 1 := by
    rw [div_pow, ← mul_div_assoc, div_lt_one hM]
  rw [key]
  constructor
  · rintro ⟨τ, h5, h1, h⟩
    exact (lt_abs_etaAt P h5 h1).trans h
  · intro h
    set r := (P.MPlRed / P.Mphi) ^ 2 with hrdef
    have hx : Real.sqrt (3 / 5 - 6 * r) ^ 2 = 3 / 5 - 6 * r := Real.sq_sqrt (by linarith)
    have h5 : 1 / 5 < Real.sqrt (3 / 5 - 6 * r) ^ 2 := by rw [hx]; linarith
    have h1 : Real.sqrt (3 / 5 - 6 * r) ^ 2 < 1 := by rw [hx]; linarith
    refine ⟨Real.sqrt (3 / 5 - 6 * r), h5, h1, ?_⟩
    rw [abs_etaAt P h5 h1, ← hrdef, hx, ← mul_div_assoc, div_lt_one (by linarith)]
    linarith

/-! ## The spectral index -/

/-- The spectral index on the branch in closed form, with `x = τ²`:
`n_s = 1 - (M_P/M_φ)² (24/(1 - x) + 48 x (3 - 5x)²/((1 - x)²(5x - 1)²))`. -/
theorem nSAt_eq (P : InflationParams) {τ : ℝ} (h5 : 1 / 5 < τ ^ 2) (h1 : τ ^ 2 < 1) :
    nSAt P τ = 1 - (P.MPlRed / P.Mphi) ^ 2 * (24 / (1 - τ ^ 2) +
      48 * τ ^ 2 * (3 - 5 * τ ^ 2) ^ 2 / ((1 - τ ^ 2) ^ 2 * (5 * τ ^ 2 - 1) ^ 2)) := by
  have ha : 0 < 1 - τ ^ 2 := by linarith
  have hb : 0 < 5 * τ ^ 2 - 1 := by linarith
  have hf := P.f0_pos
  have hd : (potentialDerivTau P τ / potential P τ) ^ 2 =
      16 * τ ^ 2 * (3 - 5 * τ ^ 2) ^ 2 / ((1 - τ ^ 2) ^ 2 * (5 * τ ^ 2 - 1) ^ 2) := by
    rw [potential_eq, potentialDerivTau, div_pow, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [nSAt, epsilonAt, etaAt, potentialSecondDerivTau_div_potential P h5 h1, hd]
  ring

/-- The `η` term alone gives `n_s < 1 - 30 (M_P/M_φ)²` at every point of the branch. The bound
`nSAt_lt` is sharper because it keeps `ε`. -/
theorem nSAt_lt_of_eta (P : InflationParams) {τ : ℝ} (h5 : 1 / 5 < τ ^ 2) (h1 : τ ^ 2 < 1) :
    nSAt P τ < 1 - 30 * (P.MPlRed / P.Mphi) ^ 2 := by
  have hr : 0 < (P.MPlRed / P.Mphi) ^ 2 := pow_pos (div_pos P.MPlRed_pos P.Mphi_pos) 2
  have hη : etaAt P τ < (P.MPlRed / P.Mphi) ^ 2 * (-15) :=
    mul_lt_mul_of_pos_left (potentialSecondDerivTau_div_potential_lt P h5 h1) hr
  have hε : 0 ≤ epsilonAt P τ := by unfold epsilonAt; positivity
  unfold nSAt
  linarith

/-- The polynomial inequality behind `nSAt_lt`. -/
theorem tilt_poly_pos {x : ℝ} (h5 : 1 / 5 < x) (h1 : x < 1) :
    55 * ((1 - x) ^ 2 * (5 * x - 1) ^ 2) <
      24 * ((1 - x) * (5 * x - 1) ^ 2) + 48 * x * (3 - 5 * x) ^ 2 := by
  nlinarith [sq_nonneg (x - 6 / 11), sq_nonneg ((x - 6 / 11) * (x - 1 / 5)),
    mul_pos (sub_pos.mpr h5) (sub_pos.mpr h1)]

/-- At every point of the branch, `n_s < 1 - 55 (M_P/M_φ)²`. -/
theorem nSAt_lt (P : InflationParams) {τ : ℝ} (h5 : 1 / 5 < τ ^ 2) (h1 : τ ^ 2 < 1) :
    nSAt P τ < 1 - 55 * (P.MPlRed / P.Mphi) ^ 2 := by
  have hr : 0 < (P.MPlRed / P.Mphi) ^ 2 := pow_pos (div_pos P.MPlRed_pos P.Mphi_pos) 2
  have ha : 0 < 1 - τ ^ 2 := by linarith
  have hb : 0 < 5 * τ ^ 2 - 1 := by linarith
  have h : 55 < 24 / (1 - τ ^ 2) +
      48 * τ ^ 2 * (3 - 5 * τ ^ 2) ^ 2 / ((1 - τ ^ 2) ^ 2 * (5 * τ ^ 2 - 1) ^ 2) := by
    have he : 24 / (1 - τ ^ 2) = 24 * ((1 - τ ^ 2) * (5 * τ ^ 2 - 1) ^ 2) /
        ((1 - τ ^ 2) ^ 2 * (5 * τ ^ 2 - 1) ^ 2) := by
      rw [div_eq_div_iff ha.ne' (by positivity)]; ring
    rw [he, ← add_div, lt_div_iff₀ (by positivity)]
    exact tilt_poly_pos h5 h1
  rw [nSAt_eq P h5 h1]
  linarith [mul_lt_mul_of_pos_left h hr]

/-- If `n_s ≥ 0.9565` at some point of the branch, then `M_φ² > (55/0.0435) M_P²`, which is more
than `1264 M_P²`. This covers the whole branch, while
`nSAtHilltop_planck_compatible_implies_super_Planckian` covers the hilltop. -/
theorem Mphi_sq_gt_of_nSAt_ge (P : InflationParams) {τ : ℝ} (h5 : 1 / 5 < τ ^ 2)
    (h1 : τ ^ 2 < 1) (hn : 0.9565 ≤ nSAt P τ) :
    55 / 0.0435 * P.MPlRed ^ 2 < P.Mphi ^ 2 := by
  have hM : 0 < P.Mphi ^ 2 := pow_pos P.Mphi_pos 2
  have h : 55 * (P.MPlRed / P.Mphi) ^ 2 < 0.0435 := by
    have := nSAt_lt P h5 h1
    norm_num at hn ⊢
    linarith
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ hM] at h
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]
  linarith

/-- The hilltop is not the optimum. At `τ² = 11/20` the spectral index exceeds
`1 - 56 (M_P/M_φ)²`, which is above the hilltop value `1 - 60 (M_P/M_φ)²`. -/
theorem nSAtHilltop_lt_nSAt (P : InflationParams) {τ : ℝ} (hτ : τ ^ 2 = 11 / 20) :
    1 - 56 * (P.MPlRed / P.Mphi) ^ 2 < nSAt P τ ∧ nSAtHilltop P < nSAt P τ := by
  have hr : 0 < (P.MPlRed / P.Mphi) ^ 2 := pow_pos (div_pos P.MPlRed_pos P.Mphi_pos) 2
  have h : 1 - 56 * (P.MPlRed / P.Mphi) ^ 2 < nSAt P τ := by
    rw [nSAt_eq P (by rw [hτ]; norm_num) (by rw [hτ]; norm_num), hτ]
    norm_num
    linarith
  refine ⟨h, ?_⟩
  rw [nSAtHilltop_eq]
  linarith

end SKEFTHawking.SlowRollBranch
