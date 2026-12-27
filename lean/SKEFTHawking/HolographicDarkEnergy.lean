import SKEFTHawking.DESIComparison
import Mathlib

/-!
# Holographic dark energy and the crossing of `w = -1`

The density of holographic dark energy is a power of a horizon size. This file treats two
choices of horizon used in fits to data, in a flat universe that also holds dust and radiation.

- **Future event horizon**, `ρ = C R^(-k)` (`Universe`). `k = 2` is Li's model
  (hep-th/0403127), and `k = 2 - Δ` is the Barrow form with exponent `Δ`. The Tsallis form with
  exponent `δ` has the same density law for `δ = 1 + Δ/2`. The equations are those of
  arXiv:2406.07446, equations (3) to (8). They are also the equations of arXiv:2506.03019
  (dust only) and of the original and Barrow models of arXiv:2412.09064.
- **Hubble length**, `ρ = B H^s` (`HubbleUniverse`), with `s = 4 - 2δ`. This is the Tsallis
  model of arXiv:2412.09064, section 2.4.1. By its equation (2.36), and here, `δ > 2` is
  phantom and `1 ≤ δ < 2` is quintessence. The sentence after that equation names the two
  cases the other way round.

## Results

- `Universe.density_conserved`: the equation of state is `w = -1 + (k/3)(1 - 1/(HR))`.
- `Universe.crossing_is_downward`, `Universe.phantom_forever`: for `k > 0`, `w` can cross `-1`
  only from above to below, and stays below afterwards. This is a machine-checked version of the
  constant-exponent case of arXiv:2607.26089, section 3.1.
  `Universe.crossing_is_upward_of_neg` shows that `k > 0` is needed.
- `Universe.not_quintomB`: such a model, given for all past times, cannot be at or below `-1` at
  the same times as a fit `w₀ + w_a (1 - a)` that was below `-1` in the past and is above `-1`
  today. The fits of this form to DESI DR2 combined with the cosmic microwave background, with
  or without supernovae, prefer that direction.
- `Universe.deriv_w_neg_of_isEventHorizon`: for `0 < k ≤ 2`, `w` falls at every time if `R` is the
  event horizon. For `k = 2` this follows from Li's formula. In general it combines the equations
  with the horizon condition of arXiv:2607.26089, equation (6).
- `Universe.deriv_w_neg`: for `k > 0` and any solution of the horizon equation, `w` falls whenever
  `k Ω ≤ 2` and `(3 - k) Ω ≤ 1`.
- `Universe.neg_one_lt_w_of_forever`: for `0 < k < 2` a universe that lasts forever has `w > -1`
  throughout. One that reaches `w = -1` ends at a finite scale factor, which is why the equations
  are imposed on an interval.
- `Witness.exists_crossing`: an explicit universe with `k = 2` in which the crossing occurs.
  `Witness.isEventHorizon` shows that its `R` is the event horizon.
- `HubbleUniverse.one_side`: with the Hubble length as horizon and `s ≤ 2`, `w` stays on one
  side of `-1`. `hubbleExample` is an explicit case.

## Scope

The theorems give the sign of a trend at given times. They give no goodness of fit, and a model
without the preferred trend can still fit the distances acceptably. The two parameters fitted to
the distances of a model need not equal its own `w(a)`. The theorems do not cover another
horizon, an exchange of energy with matter, or the gravity-thermodynamics models of
arXiv:2406.07446.
-/

namespace SKEFTHawking.HolographicDarkEnergy

open Set Real SKEFTHawking.DESIComparison

/-- A flat universe with dust, radiation and holographic dark energy, as functions of
`N = ln a` on an open interval `I`. Units have the reduced Planck mass equal to 1. The horizon
size `R` obeys `dR/dt = H R - 1`. The event horizon is the solution with `IsEventHorizon`. -/
structure Universe (k : ℝ) (I : Set ℝ) where
  /-- The interval of times is open. -/
  isOpen : IsOpen I
  /-- The interval of times has no gaps. -/
  ordConnected : I.OrdConnected
  /-- Hubble rate. -/
  H : ℝ → ℝ
  /-- Proper size of the horizon. -/
  R : ℝ → ℝ
  /-- Density of dust. -/
  dust : ℝ → ℝ
  /-- Density of radiation. -/
  rad : ℝ → ℝ
  /-- Coefficient of the holographic density. -/
  C : ℝ
  H_pos : ∀ N ∈ I, 0 < H N
  R_pos : ∀ N ∈ I, 0 < R N
  dust_pos : ∀ N ∈ I, 0 < dust N
  rad_nonneg : ∀ N ∈ I, 0 ≤ rad N
  C_pos : 0 < C
  friedmann : ∀ N ∈ I, 3 * H N ^ 2 = dust N + rad N + C * R N ^ (-k)
  horizon : ∀ N ∈ I, HasDerivAt R (R N - 1 / H N) N
  dust_conserved : ∀ N ∈ I, HasDerivAt dust (-3 * dust N) N
  rad_conserved : ∀ N ∈ I, HasDerivAt rad (-4 * rad N) N

namespace Universe

variable {k : ℝ} {I : Set ℝ} (U : Universe k I)

/-- Density of the holographic dark energy. -/
noncomputable def density (N : ℝ) : ℝ := U.C * U.R N ^ (-k)

/-- Horizon size in units of the Hubble length. -/
noncomputable def x (N : ℝ) : ℝ := U.H N * U.R N

/-- Equation of state of the dark energy; `density_conserved` derives it. -/
noncomputable def w (N : ℝ) : ℝ := -1 + k / 3 * (1 - 1 / U.x N)

/-- The horizon product is positive. -/
theorem x_pos (N : ℝ) (hN : N ∈ I) : 0 < U.x N := mul_pos (U.H_pos N hN) (U.R_pos N hN)

/-- The dark energy density is positive. -/
theorem density_pos (N : ℝ) (hN : N ∈ I) : 0 < U.density N :=
  mul_pos U.C_pos (rpow_pos_of_pos (U.R_pos N hN) _)

/-- Energy conservation holds with the equation of state `w`. -/
theorem density_conserved (N : ℝ) (hN : N ∈ I) :
    HasDerivAt U.density (-3 * (1 + U.w N) * U.density N) N := by
  have hR := U.R_pos N hN
  have hH := U.H_pos N hN
  have h := ((U.horizon N hN).rpow_const (p := -k) (Or.inl hR.ne')).const_mul U.C
  refine h.congr_deriv ?_
  rw [rpow_sub_one hR.ne']
  unfold w x density
  field_simp
  ring

/-- Rate of the horizon product, from the Friedmann equation. -/
theorem hasDerivAt_x (N : ℝ) (hN : N ∈ I) :
    HasDerivAt U.x (U.x N - 1 - (3 * U.dust N + 4 * U.rad N
      + k * (1 - 1 / U.x N) * U.density N) * U.x N / (6 * U.H N ^ 2)) N := by
  have hR := U.R_pos N hN
  have hH := U.H_pos N hN
  have hsq : ∀ M ∈ I, U.H M = √((U.dust M + U.rad M + U.density M) / 3) := fun M hM => by
    rw [show (U.dust M + U.rad M + U.density M) / 3 = U.H M ^ 2 by
      have := U.friedmann M hM; unfold density; linarith, sqrt_sq (U.H_pos M hM).le]
  have hE : (U.dust N + U.rad N + U.density N) / 3 = U.H N ^ 2 := by
    have := U.friedmann N hN; unfold density; linarith
  have hH' : HasDerivAt U.H ((-3 * U.dust N + -4 * U.rad N
      + -3 * (1 + U.w N) * U.density N) / 3 / (2 * U.H N)) N := by
    have h := ((((U.dust_conserved N hN).add (U.rad_conserved N hN)).add
      (U.density_conserved N hN)).div_const 3).sqrt (by
        simp only [Pi.add_apply]; rw [hE]; positivity)
    simp only [Pi.add_apply] at h
    rw [← hsq N hN] at h
    exact h.congr_of_eventuallyEq (Filter.eventually_of_mem (U.isOpen.mem_nhds hN) hsq)
  refine (hH'.mul (U.horizon N hN)).congr_deriv ?_
  unfold w x
  field_simp
  ring

/-- Rate of the equation of state in terms of the rate of the horizon product. -/
theorem hasDerivAt_w (N : ℝ) (hN : N ∈ I) :
    HasDerivAt U.w (k / 3 * (deriv U.x N / U.x N ^ 2)) N := by
  have hx := (U.x_pos N hN).ne'
  have hd := (U.hasDerivAt_x N hN).differentiableAt.hasDerivAt
  have h := ((hd.inv hx).const_sub 1).const_mul (k / 3)
  have h2 := h.const_add (-1)
  refine (h2.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun M => ?_)
  simp [w]

/-- `w = -1` exactly when the horizon equals the Hubble length. -/
theorem w_eq_neg_one_iff (hk : 0 < k) (N : ℝ) (hN : N ∈ I) : U.w N = -1 ↔ U.x N = 1 := by
  have hx := U.x_pos N hN
  unfold w
  constructor
  · intro h
    have : 1 - 1 / U.x N = 0 := by
      rcases mul_eq_zero.mp (show k / 3 * (1 - 1 / U.x N) = 0 by linarith) with h | h
      · linarith
      · exact h
    field_simp at this; linarith
  · intro h; rw [h]; norm_num

/-- `w < -1` exactly when the horizon is smaller than the Hubble length. -/
theorem w_lt_neg_one_iff (hk : 0 < k) (N : ℝ) (hN : N ∈ I) : U.w N < -1 ↔ U.x N < 1 := by
  have hx := U.x_pos N hN
  have hk3 : 0 < k / 3 := by positivity
  have h1 : 1 - 1 / U.x N < 0 ↔ U.x N < 1 := by
    rw [sub_neg, lt_div_iff₀ hx, one_mul]
  rw [← h1]
  unfold w
  constructor
  · intro h
    by_contra h2
    have := mul_nonneg hk3.le (not_lt.mp h2)
    linarith
  · intro h
    have := mul_neg_of_pos_of_neg hk3 h
    linarith

/-- At `x = 1` the horizon product falls for every exponent. -/
theorem deriv_x_neg_of_eq_one (N : ℝ) (hN : N ∈ I) (h : U.x N = 1) : deriv U.x N < 0 := by
  rw [(U.hasDerivAt_x N hN).deriv, h]
  have h1 := U.dust_pos N hN
  have h2 := U.rad_nonneg N hN
  have h3 := U.H_pos N hN
  have : 0 < (3 * U.dust N + 4 * U.rad N) / (6 * U.H N ^ 2) := by positivity
  norm_num
  simpa using this

/-- `w` falls wherever it equals `-1`. -/
theorem crossing_is_downward (hk : 0 < k) (N : ℝ) (hN : N ∈ I) (h : U.w N = -1) :
    deriv U.w N < 0 := by
  have h1 := (U.w_eq_neg_one_iff hk N hN).mp h
  have h2 := U.deriv_x_neg_of_eq_one N hN h1
  rw [(U.hasDerivAt_w N hN).deriv, h1]
  have : 0 < k / 3 := by positivity
  nlinarith

/-- For `k < 0` every crossing goes from below to above. -/
theorem crossing_is_upward_of_neg (hk : k < 0) (N : ℝ) (hN : N ∈ I) (h : U.x N = 1) :
    U.w N = -1 ∧ 0 < deriv U.w N := by
  refine ⟨by unfold w; rw [h]; norm_num, ?_⟩
  rw [(U.hasDerivAt_w N hN).deriv, h]
  have := U.deriv_x_neg_of_eq_one N hN h
  nlinarith

/-- Once the horizon is no larger than the Hubble length, it stays smaller. -/
theorem x_lt_one_of_le {N₁ N₂ : ℝ} (m₁ : N₁ ∈ I) (m₂ : N₂ ∈ I) (h : U.x N₁ ≤ 1)
    (hN : N₁ < N₂) : U.x N₂ < 1 := by
  have hI := U.ordConnected.out m₁ m₂
  have hd : ∀ N ∈ I, HasDerivAt U.x (deriv U.x N) N := fun N hN =>
    (U.hasDerivAt_x N hN).differentiableAt.hasDerivAt
  have hle : ∀ N ∈ Icc N₁ N₂, U.x N ≤ 1 := by
    refine image_le_of_deriv_right_lt_deriv_boundary
      (fun N hN => (hd N (hI hN)).continuousAt.continuousWithinAt)
      (fun N hN => (hd N (hI (Ico_subset_Icc_self hN))).hasDerivWithinAt) h
      (B := fun _ => 1) (B' := fun _ => 0)
      (fun N => hasDerivAt_const N 1) ?_
    intro N hN hN1
    exact U.deriv_x_neg_of_eq_one N (hI (Ico_subset_Icc_self hN)) hN1
  refine lt_of_le_of_ne (hle N₂ ⟨hN.le, le_rfl⟩) fun h1 => ?_
  have hneg := U.deriv_x_neg_of_eq_one N₂ m₂ h1
  have hs := (hasDerivAt_iff_tendsto_slope.mp (hd N₂ m₂)).mono_left
    (nhdsWithin_mono N₂ (show Iio N₂ ⊆ {N₂}ᶜ from fun y hy => (ne_of_lt hy)))
  refine absurd (ge_of_tendsto hs ?_) (not_le.mpr hneg)
  filter_upwards [Ioo_mem_nhdsLT hN] with y hy
  rw [slope_def_field, h1]
  exact div_nonneg_of_nonpos (by linarith [hle y ⟨hy.1.le, hy.2.le⟩]) (by linarith [hy.2])

/-- Once `w ≤ -1`, it is below `-1` at every later time. -/
theorem phantom_forever (hk : 0 < k) {N₁ N₂ : ℝ} (m₁ : N₁ ∈ I) (m₂ : N₂ ∈ I)
    (h : U.w N₁ ≤ -1) (hN : N₁ < N₂) :
    U.w N₂ < -1 := by
  rw [U.w_lt_neg_one_iff hk _ m₂]
  refine U.x_lt_one_of_le m₁ m₂ ?_ hN
  rcases h.lt_or_eq with h | h
  · exact ((U.w_lt_neg_one_iff hk _ m₁).mp h).le
  · exact ((U.w_eq_neg_one_iff hk _ m₁).mp h).le

/-- A fit that crosses `-1` in the direction DESI prefers disagrees with the model on the sign
of `1 + w` at some time. -/
theorem not_quintomB (hk : 0 < k) (hI : Iic 0 ⊆ I) (c : CPLCandidate) (hc : QuintomB c) :
    ¬ ∀ a, 0 < a → a ≤ 1 → (U.w (log a) ≤ -1 ↔ c.w a ≤ -1) := by
  intro h
  have hwa := quintomB_wa_neg c hc
  obtain ⟨h0, h1⟩ := hc
  have ha0 : 0 < 1 + (1 + c.w0) / c.wa := by
    rw [show 1 + (1 + c.w0) / c.wa = (1 + c.w0 + c.wa) / c.wa by
      have := hwa.ne; field_simp; ring]
    exact div_pos_of_neg_of_neg (by linarith) hwa
  have ha1 : 1 + (1 + c.w0) / c.wa < 1 := by
    have := div_neg_of_pos_of_neg (show 0 < 1 + c.w0 by linarith) hwa
    linarith
  have hpast : c.w (1 + (1 + c.w0) / c.wa) = -1 := by
    unfold CPLCandidate.w; have := hwa.ne; field_simp; ring
  have p := U.phantom_forever hk (hI (mem_Iic.mpr (log_neg ha0 ha1).le))
    (hI (mem_Iic.mpr le_rfl)) ((h _ ha0 ha1.le).mpr hpast.le) (log_neg ha0 ha1)
  have q := (h 1 one_pos le_rfl).mp (by rw [log_one]; exact p.le)
  rw [cpl_today] at q; linarith

/-- Fraction of the critical density in dark energy. -/
noncomputable def Ω (N : ℝ) : ℝ := U.density N / (3 * U.H N ^ 2)

/-- Fraction of the critical density in radiation. -/
noncomputable def ΩRad (N : ℝ) : ℝ := U.rad N / (3 * U.H N ^ 2)

/-- Logarithmic derivative of the horizon product. -/
theorem deriv_x_eq (N : ℝ) (hN : N ∈ I) : deriv U.x N = U.x N *
    (-(3 / 2) * (1 - U.Ω N) - U.ΩRad N / 2 + (1 - 1 / U.x N) * (1 - k * U.Ω N / 2)) := by
  have hx := (U.x_pos N hN).ne'
  have hH := (U.H_pos N hN).ne'
  have hf := U.friedmann N hN
  have hd : U.dust N = 3 * U.H N ^ 2 - U.rad N - U.density N := by unfold density; linarith
  rw [(U.hasDerivAt_x N hN).deriv, hd]
  unfold Ω ΩRad
  field_simp
  ring

/-- The logarithmic derivative of the horizon product. -/
noncomputable def rate (N : ℝ) : ℝ :=
  -(3 / 2) * (1 - U.Ω N) - U.ΩRad N / 2 + (1 - 1 / U.x N) * (1 - k * U.Ω N / 2)

private theorem Ω_mem (N : ℝ) (hN : N ∈ I) : 0 < U.Ω N ∧ U.Ω N < 1 := by
  have hH := U.H_pos N hN
  refine ⟨div_pos (U.density_pos N hN) (by positivity), ?_⟩
  unfold Ω; rw [div_lt_one (by positivity)]
  have := U.friedmann N hN; have := U.dust_pos N hN; have := U.rad_nonneg N hN
  unfold density; linarith

private theorem ΩRad_nonneg (N : ℝ) (hN : N ∈ I) : 0 ≤ U.ΩRad N :=
  div_nonneg (U.rad_nonneg N hN) (by have := U.H_pos N hN; positivity)

/-- `w` falls exactly when `rate` is negative. -/
theorem deriv_w_neg_iff (hk : 0 < k) (N : ℝ) (hN : N ∈ I) : deriv U.w N < 0 ↔ U.rate N < 0 := by
  have hx := U.x_pos N hN
  rw [(U.hasDerivAt_w N hN).deriv, U.deriv_x_eq N hN,
    show k / 3 * (U.x N * (-(3 / 2) * (1 - U.Ω N) - U.ΩRad N / 2 + (1 - 1 / U.x N) *
      (1 - k * U.Ω N / 2)) / U.x N ^ 2) = k / (3 * U.x N) * U.rate N by
      unfold rate; field_simp]
  have hp : 0 < k / (3 * U.x N) := by positivity
  exact ⟨fun h => by
    by_contra h1
    exact absurd (mul_nonneg hp.le (not_lt.mp h1)) (not_le.mpr h), mul_neg_of_pos_of_neg hp⟩

/-- `w` falls with time when `k Ω ≤ 2` and `(3 - k) Ω ≤ 1`, for every solution of the horizon
equation. In terms of `Δ = 2 - k` the second condition is `(1 + Δ) Ω ≤ 1`. -/
theorem deriv_w_neg (hk : 0 < k) (N : ℝ) (hN : N ∈ I) (hk2 : k * U.Ω N ≤ 2)
    (h : (3 - k) * U.Ω N ≤ 1) : deriv U.w N < 0 := by
  rw [U.deriv_w_neg_iff hk N hN]
  have hr := U.ΩRad_nonneg N hN
  have hO1 := (U.Ω_mem N hN).2
  have hy : 0 < 1 / U.x N := by have := U.x_pos N hN; positivity
  have hq : 0 ≤ 1 - k * U.Ω N / 2 := by linarith
  unfold rate
  rcases hq.eq_or_lt with hq | hq
  · rw [← hq]; nlinarith
  · nlinarith [mul_pos hy hq]

/-! ### The event horizon

For a given expansion history the solutions of the horizon equation differ by multiples of `a`.
The event horizon is the one whose comoving size `R / a` goes to zero. -/

/-- The comoving horizon size becomes arbitrarily small at late times in `I`, which has to
contain the whole future of the universe. -/
def IsEventHorizon : Prop := ∀ N₀ ∈ I, ∀ ε > 0, ∃ N ∈ I, N₀ ≤ N ∧ U.R N * exp (-N) < ε

private theorem hasDerivAt_density_div (f : ℝ → ℝ) (q N : ℝ) (hN : N ∈ I)
    (hf : HasDerivAt f (q * f N) N) : HasDerivAt (fun M => f M / (3 * U.H M ^ 2))
      ((q - 2 * (U.rate N - 1 + 1 / U.x N)) * (f N / (3 * U.H N ^ 2))) N := by
  have hR := U.R_pos N hN
  have hH := U.H_pos N hN
  have hx := U.x_pos N hN
  have hxd := U.hasDerivAt_x N hN
  have e : U.x N - 1 - (3 * U.dust N + 4 * U.rad N + k * (1 - 1 / U.x N) * U.density N) * U.x N /
      (6 * U.H N ^ 2) = U.x N * U.rate N := by
    rw [← hxd.deriv, U.deriv_x_eq N hN]; rfl
  rw [e] at hxd
  have hHd : HasDerivAt U.H (U.H N * (U.rate N - 1 + 1 / U.x N)) N := by
    refine ((hxd.div (U.horizon N hN) hR.ne').congr_of_eventuallyEq
      (Filter.eventually_of_mem (U.isOpen.mem_nhds hN) fun M hM => ?_)).congr_deriv ?_
    · have := (U.R_pos M hM).ne'
      simp only [Pi.div_apply, x]; field_simp
    · unfold x; field_simp; ring
  have h0 : 3 * U.H N ^ 2 ≠ 0 := by positivity
  refine (hf.div ((hHd.pow 2).const_mul 3) h0).congr_deriv ?_
  simp only [Pi.pow_apply]
  push_cast
  field_simp

/-- `rate` is differentiable, and it increases where it is not negative. -/
theorem hasDerivAt_rate (hk : 0 < k) (hk2 : k ≤ 2) (N : ℝ) (hN : N ∈ I) :
    HasDerivAt U.rate (deriv U.rate N) N ∧ (0 ≤ U.rate N → 0 < deriv U.rate N) := by
  have hx := U.x_pos N hN
  obtain ⟨hO, hO1⟩ := U.Ω_mem N hN
  have hr := U.ΩRad_nonneg N hN
  have hy : 0 < 1 / U.x N := by positivity
  have hq : 0 < 1 - k * U.Ω N / 2 := by nlinarith
  have h1 := U.hasDerivAt_density_div U.density (-3 * (1 + U.w N)) N hN (U.density_conserved N hN)
  have h2 := U.hasDerivAt_density_div U.rad (-4) N hN (U.rad_conserved N hN)
  have h3 := (U.hasDerivAt_x N hN).differentiableAt.hasDerivAt
  have hx' : deriv U.x N = U.x N * U.rate N := U.deriv_x_eq N hN
  rw [hx'] at h3
  have h4 := (h3.inv hx.ne').const_sub 1
  have h := (((h1.const_sub 1).const_mul (-(3 / 2))).sub (h2.div_const 2)).add
    (h4.mul (((h1.const_mul k).div_const 2).const_sub 1))
  have h' := h.congr_of_eventuallyEq (f₁ := U.rate) (Filter.Eventually.of_forall fun M => by
    simp [rate, Ω, ΩRad])
  refine ⟨h'.differentiableAt.hasDerivAt, fun h0 => ?_⟩
  rw [h'.deriv]
  change 0 < -(3 / 2) * -((-3 * (1 + U.w N) - 2 * (U.rate N - 1 + 1 / U.x N)) * U.Ω N)
    - (-4 - 2 * (U.rate N - 1 + 1 / U.x N)) * U.ΩRad N / 2
    + (-(-(U.x N * U.rate N) / U.x N ^ 2) * (1 - k * U.Ω N / 2)
      + (1 - (U.x N)⁻¹) * -(k * ((-3 * (1 + U.w N) - 2 * (U.rate N - 1 + 1 / U.x N)) * U.Ω N) / 2))
  have e1 : -3 * (1 + U.w N) - 2 * (U.rate N - 1 + 1 / U.x N) =
      (3 - k * (1 - 1 / U.x N)) * (1 - U.Ω N) + U.ΩRad N := by unfold w rate; ring
  have e2 : -(-(U.x N * U.rate N) / U.x N ^ 2) = U.rate N * (1 / U.x N) := by field_simp
  rw [e1, e2, inv_eq_one_div]
  generalize 1 / U.x N = y at *
  have a1 : 0 < 3 - k * (1 - y) := by nlinarith
  have a2 : 0 < (3 - k * (1 - y)) * (1 - U.Ω N) + U.ΩRad N := by
    have := mul_pos a1 (sub_pos.mpr hO1); linarith
  have a3 := mul_pos (mul_pos a1 a2) hO
  have a4 := mul_nonneg (show 0 ≤ 4 + 2 * (U.rate N - 1 + y) by linarith) hr
  have a5 := mul_nonneg (mul_nonneg h0 hy.le) hq.le
  linear_combination a3 / 2 + a4 / 2 + a5

/-- If `rate` is not negative at some time, it is at least a positive constant from some later
time on. -/
private theorem exists_rate_bound (hk : 0 < k) (hk2 : k ≤ 2) (N₀ : ℝ) (m₀ : N₀ ∈ I)
    (h0 : 0 ≤ U.rate N₀) : ∃ N₁ ∈ I, ∃ g > 0, ∀ N ∈ I, N₁ ≤ N → g ≤ U.rate N := by
  have hsub : ∀ N ∈ I, Icc N₀ N ⊆ I := fun N hN => U.ordConnected.out m₀ hN
  have hnn : ∀ N ∈ I, N₀ ≤ N → 0 ≤ U.rate N := fun N hN hle => by
    have h := image_le_of_deriv_right_lt_deriv_boundary (f := fun M => -U.rate M)
      (f' := fun M => -deriv U.rate M) (a := N₀) (b := N) (B := fun _ => 0) (B' := fun _ => 0)
      (fun M hM => (U.hasDerivAt_rate hk hk2 M
        (hsub N hN hM)).1.neg.continuousAt.continuousWithinAt)
      (fun M hM => (U.hasDerivAt_rate hk hk2 M
        (hsub N hN (Ico_subset_Icc_self hM))).1.neg.hasDerivWithinAt)
      (by simpa using h0) (fun M => hasDerivAt_const M 0) (fun M hM h1 => by
        have := (U.hasDerivAt_rate hk hk2 M (hsub N hN (Ico_subset_Icc_self hM))).2
          (by linarith)
        linarith) (right_mem_Icc.mpr hle)
    simpa using h
  have hmono : ∀ N ∈ I, N₀ ≤ N → StrictMonoOn U.rate (Icc N₀ N) := fun N hN hle => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun M hM =>
      (U.hasDerivAt_rate hk hk2 M (hsub N hN hM)).1.continuousAt.continuousWithinAt) fun M hM => ?_
    have hM' := interior_subset hM
    exact (U.hasDerivAt_rate hk hk2 M (hsub N hN hM')).2 (hnn M (hsub N hN hM') hM'.1)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp U.isOpen N₀ m₀
  have m₁ : N₀ + ε / 2 ∈ I := hb (by
    rw [Metric.mem_ball, dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  have h1 : N₀ < N₀ + ε / 2 := by linarith
  refine ⟨N₀ + ε / 2, m₁, U.rate (N₀ + ε / 2), h0.trans_lt
    (hmono _ m₁ h1.le ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1), fun N hN hle => ?_⟩
  exact (hmono N hN (h1.le.trans hle)).monotoneOn ⟨h1.le, hle⟩ ⟨h1.le.trans hle, le_rfl⟩ hle

/-- If `rate ≥ 0` at some time, the comoving size `R / a` keeps a positive lower bound, so `R` is
not the event horizon. -/
theorem not_isEventHorizon (hk : 0 < k) (hk2 : k ≤ 2) (N₀ : ℝ) (m₀ : N₀ ∈ I)
    (h0 : 0 ≤ U.rate N₀) : ¬ U.IsEventHorizon := by
  obtain ⟨N₁, m₁, g, hg, hb⟩ := U.exists_rate_bound hk hk2 N₀ m₀ h0
  have hx1 := U.x_pos N₁ m₁
  have hgrow : ∀ N ∈ I, N₁ ≤ N → U.x N₁ * exp (g * (N - N₁)) ≤ U.x N := fun N hN hle => by
    have hd : ∀ M ∈ I, HasDerivAt (fun M => U.x M * exp (-(g * (M - N₁))))
        (U.x M * (U.rate M - g) * exp (-(g * (M - N₁)))) M := fun M hM => by
      have h1 := (U.hasDerivAt_x M hM).differentiableAt.hasDerivAt
      rw [U.deriv_x_eq M hM] at h1
      refine (h1.mul ((((hasDerivAt_id' M).sub_const N₁).const_mul g).neg.exp)).congr_deriv ?_
      simp only [Pi.neg_apply]
      unfold rate; ring
    have hs : Icc N₁ N ⊆ I := U.ordConnected.out m₁ hN
    have h := monotoneOn_of_deriv_nonneg (convex_Icc N₁ N)
      (fun M hM => (hd M (hs hM)).continuousAt.continuousWithinAt)
      (fun M hM => (hd M (hs (interior_subset hM))).differentiableAt.differentiableWithinAt)
      (fun M hM => by
        have hM' := interior_subset hM
        rw [(hd M (hs hM')).deriv]
        exact mul_nonneg (mul_nonneg (U.x_pos M (hs hM')).le
          (sub_nonneg.mpr (hb M (hs hM') hM'.1))) (exp_pos _).le)
      (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    simp only [sub_self, mul_zero, neg_zero, exp_zero, mul_one] at h
    calc U.x N₁ * exp (g * (N - N₁)) ≤ U.x N * exp (-(g * (N - N₁))) * exp (g * (N - N₁)) := by
          gcongr
      _ = U.x N := by rw [mul_assoc, ← exp_add]; simp
  have hlow : ∀ N ∈ I, N₁ ≤ N →
      log (U.R N₁) - N₁ - 1 / (g * U.x N₁) ≤ log (U.R N) - N := fun N hN hle => by
    have hd : ∀ M ∈ I, HasDerivAt
        (fun M => log (U.R M) - M - 1 / (g * U.x N₁) * exp (-(g * (M - N₁))))
        (1 / U.x N₁ * exp (-(g * (M - N₁))) - 1 / U.x M) M := fun M hM => by
      have hR := U.R_pos M hM
      have hH := U.H_pos M hM
      refine ((((U.horizon M hM).log hR.ne').sub (hasDerivAt_id' M)).sub
        ((((hasDerivAt_id' M).sub_const N₁).const_mul g).neg.exp.const_mul
          (1 / (g * U.x N₁)))).congr_deriv ?_
      have e : 1 / U.x M = 1 / (U.H M * U.R M) := rfl
      rw [e]
      generalize exp (-(g * (M - N₁))) = q
      field_simp
      ring
    have hs : Icc N₁ N ⊆ I := U.ordConnected.out m₁ hN
    have h := monotoneOn_of_deriv_nonneg (convex_Icc N₁ N)
      (fun M hM => (hd M (hs hM)).continuousAt.continuousWithinAt)
      (fun M hM => (hd M (hs (interior_subset hM))).differentiableAt.differentiableWithinAt)
      (fun M hM => by
        have hM' := interior_subset hM
        rw [(hd M (hs hM')).deriv, sub_nonneg, exp_neg, one_div, one_div, ← mul_inv]
        exact inv_anti₀ (by positivity) (hgrow M (hs hM') hM'.1))
      (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    simp only [sub_self, mul_zero, neg_zero, exp_zero, mul_one] at h
    have : 0 < 1 / (g * U.x N₁) * exp (-(g * (N - N₁))) := by positivity
    linarith
  intro hE
  obtain ⟨N, hN, hle, hlt⟩ := hE N₁ m₁ _ (exp_pos (log (U.R N₁) - N₁ - 1 / (g * U.x N₁)))
  have h := exp_le_exp.mpr (hlow N hN hle)
  rw [sub_eq_add_neg (log (U.R N)), exp_add, exp_log (U.R_pos N hN)] at h
  exact absurd hlt (not_lt.mpr h)

/-- For `0 < k ≤ 2`, `w` falls at every time if `R` is the event horizon. -/
theorem deriv_w_neg_of_isEventHorizon (hk : 0 < k) (hk2 : k ≤ 2) (hE : U.IsEventHorizon)
    (N : ℝ) (hN : N ∈ I) : deriv U.w N < 0 := by
  rw [U.deriv_w_neg_iff hk N hN]
  by_contra h
  exact U.not_isEventHorizon hk hk2 N hN (not_lt.mp h) hE

/-- For `0 < k < 2` a universe that lasts forever has `w > -1` at every time. -/
theorem neg_one_lt_w_of_forever (hk : 0 < k) (hk2 : k < 2) (N₀ : ℝ) (hI : Ici N₀ ⊆ I) :
    -1 < U.w N₀ := by
  by_contra hw
  have m : ∀ N, N₀ ≤ N → N ∈ I := fun N hN => hI hN
  have hxle : ∀ N, N₀ + 1 ≤ N → U.x N < 1 := fun N hN =>
    (U.w_lt_neg_one_iff hk N (m N (by linarith))).mp
      (U.phantom_forever hk (m N₀ le_rfl) (m N (by linarith)) (not_lt.mp hw) (by linarith))
  set c := 1 - k / 2 with hc
  have hcp : 0 < c := by linarith
  -- `(1 - x) exp (-c N)` does not decrease
  have hder : ∀ N, N₀ ≤ N → HasDerivAt (fun N => (1 - U.x N) * exp (-c * N))
      ((-deriv U.x N - c * (1 - U.x N)) * exp (-c * N)) N := fun N hN => by
    have h1 := (U.hasDerivAt_x N (m N hN)).differentiableAt.hasDerivAt.const_sub 1
    have h2 := ((hasDerivAt_id N).const_mul (-c)).exp
    refine (h1.mul h2).congr_deriv ?_
    simp only [id]; ring
  have hmono : MonotoneOn (fun N => (1 - U.x N) * exp (-c * N)) (Ici (N₀ + 1)) := by
    have le : ∀ N ∈ Ici (N₀ + 1), N₀ ≤ N := fun N hN => by linarith [mem_Ici.mp hN]
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun N hN => (hder N (le N hN)).continuousAt.continuousWithinAt)
      (fun N hN => (hder N (le N (interior_subset hN))).differentiableAt.differentiableWithinAt)
      fun N hN => ?_
    have hm := m N (le N (interior_subset hN))
    rw [(hder N (le N (interior_subset hN))).deriv]
    rw [interior_Ici] at hN
    refine mul_nonneg ?_ (exp_pos _).le
    have hx := U.x_pos N hm
    have hx1 := hxle N hN.le
    have hr := U.ΩRad_nonneg N hm
    have hO1 := (U.Ω_mem N hm).2
    have e : deriv U.x N = U.x N * (-(3 / 2) * (1 - U.Ω N) - U.ΩRad N / 2)
        + (U.x N - 1) * (1 - k * U.Ω N / 2) := by
      rw [U.deriv_x_eq N hm]; field_simp
    rw [e]
    have a1 : 0 ≤ U.x N * (3 / 2 * (1 - U.Ω N) + U.ΩRad N / 2) :=
      mul_nonneg hx.le (by linarith)
    have a2 : 0 ≤ (1 - U.x N) * (k / 2 * (1 - U.Ω N)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    rw [hc]; nlinarith
  have hpos : 0 < (1 - U.x (N₀ + 1)) * exp (-c * (N₀ + 1)) :=
    mul_pos (by linarith [hxle _ le_rfl]) (exp_pos _)
  set A := (1 - U.x (N₀ + 1)) * exp (-c * (N₀ + 1)) with hA
  have ht : Filter.Tendsto (fun N => exp (-c * N)) Filter.atTop (nhds 0) := by
    refine tendsto_exp_atBot.comp ?_
    exact Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
  obtain ⟨N, hN1, hN2⟩ := ((ht.eventually (gt_mem_nhds hpos)).and
    (Filter.eventually_ge_atTop (N₀ + 1))).exists
  have h1 : A ≤ (1 - U.x N) * exp (-c * N) := hmono (mem_Ici.mpr le_rfl) hN2 hN2
  have h2 : (1 - U.x N) * exp (-c * N) ≤ 1 * exp (-c * N) :=
    mul_le_mul_of_nonneg_right (by linarith [U.x_pos N (m N (by linarith))]) (exp_pos _).le
  linarith

end Universe

/-- The Tsallis density `B L^(2δ - 4)` is the Barrow density `B L^(Δ - 2)` for `δ = 1 + Δ/2`. -/
theorem tsallis_eq_barrow (B L Δ : ℝ) :
    B * L ^ (2 * (1 + Δ / 2) - 4) = B * L ^ (Δ - 2) := by
  congr 2; ring

/-! ## The Hubble length as horizon -/

/-- A flat universe with dust, radiation and dark energy of density `B H^s`: the holographic
density with the Hubble length as horizon, where `s = 4 - 2δ` for the Tsallis exponent `δ`. -/
structure HubbleUniverse (s : ℝ) where
  /-- Hubble rate. -/
  H : ℝ → ℝ
  /-- Rate of change of `H` with `N = ln a`. -/
  H' : ℝ → ℝ
  /-- Density of dust. -/
  dust : ℝ → ℝ
  /-- Density of radiation. -/
  rad : ℝ → ℝ
  /-- Coefficient of the holographic density. -/
  B : ℝ
  H_pos : ∀ N, 0 < H N
  dust_pos : ∀ N, 0 < dust N
  rad_nonneg : ∀ N, 0 ≤ rad N
  B_pos : 0 < B
  friedmann : ∀ N, 3 * H N ^ 2 = dust N + rad N + B * H N ^ s
  hasDerivAt_H : ∀ N, HasDerivAt H (H' N) N
  dust_conserved : ∀ N, HasDerivAt dust (-3 * dust N) N
  rad_conserved : ∀ N, HasDerivAt rad (-4 * rad N) N

namespace HubbleUniverse

variable {s : ℝ} (U : HubbleUniverse s)

/-- Equation of state of the dark energy; `density_conserved` derives it. -/
noncomputable def w (N : ℝ) : ℝ := -1 - s * U.H' N / (3 * U.H N)

/-- Energy conservation holds with the equation of state `w`. -/
theorem density_conserved (N : ℝ) : HasDerivAt (fun M => U.B * U.H M ^ s)
    (-3 * (1 + U.w N) * (U.B * U.H N ^ s)) N := by
  have hH := U.H_pos N
  refine (((U.hasDerivAt_H N).rpow_const (p := s) (Or.inl hH.ne')).const_mul U.B).congr_deriv ?_
  rw [rpow_sub_one hH.ne']
  unfold w
  field_simp
  ring

/-- The Hubble rate falls if `s ≤ 2`. -/
theorem rate_neg (hs : s ≤ 2) (N : ℝ) : U.H' N < 0 := by
  have hH := U.H_pos N
  have hd := U.dust_pos N
  have hr := U.rad_nonneg N
  have hρ : 0 < U.B * U.H N ^ s := mul_pos U.B_pos (rpow_pos_of_pos hH _)
  have h1 := ((U.hasDerivAt_H N).pow 2).const_mul 3
  have h2 := ((U.dust_conserved N).add (U.rad_conserved N)).add (U.density_conserved N)
  have h3 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall U.friedmann))
  have hf := U.friedmann N
  have h4 : U.H' N * (6 * U.H N ^ 2 - s * (U.B * U.H N ^ s)) =
      -(3 * U.dust N + 4 * U.rad N) * U.H N := by
    unfold w at h3
    field_simp at h3
    push_cast at h3
    linear_combination h3
  have h5 : 0 < 6 * U.H N ^ 2 - s * (U.B * U.H N ^ s) := by nlinarith
  have h6 : -(3 * U.dust N + 4 * U.rad N) * U.H N < 0 := by
    nlinarith [mul_pos hd hH, mul_nonneg hr hH.le]
  by_contra h
  nlinarith [mul_nonneg (not_lt.mp h) h5.le]

/-- `w` is above `-1` at every time if `0 < s ≤ 2`. -/
theorem neg_one_lt_w (h0 : 0 < s) (hs : s ≤ 2) (N : ℝ) : -1 < U.w N := by
  have h := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h0 (U.rate_neg hs N))
    (show 0 < 3 * U.H N by have := U.H_pos N; positivity)
  unfold w; linarith

/-- `w` is below `-1` at every time if `s < 0`. -/
theorem w_lt_neg_one (h0 : s < 0) (N : ℝ) : U.w N < -1 := by
  have h := div_pos (mul_pos_of_neg_of_neg h0 (U.rate_neg (by linarith) N))
    (show 0 < 3 * U.H N by have := U.H_pos N; positivity)
  unfold w; linarith

/-- With the Hubble length as horizon and `s ≤ 2`, `w` stays on one side of `-1`. -/
theorem one_side (hs : s ≤ 2) :
    (∀ N, -1 < U.w N) ∨ (∀ N, U.w N = -1) ∨ (∀ N, U.w N < -1) := by
  rcases lt_trichotomy s 0 with h0 | h0 | h0
  · exact Or.inr (Or.inr (U.w_lt_neg_one h0))
  · exact Or.inr (Or.inl fun N => by simp [w, h0])
  · exact Or.inl (U.neg_one_lt_w h0 hs)

end HubbleUniverse

/-- An explicit example with `s = 1`. -/
noncomputable def hubbleExample : HubbleUniverse 1 where
  H N := (1 + √(1 + 36 * exp (-3 * N))) / 6
  H' N := 36 * (exp (-3 * N) * -3) / (2 * √(1 + 36 * exp (-3 * N))) / 6
  dust N := 3 * exp (-3 * N)
  rad _ := 0
  B := 1
  H_pos N := by positivity
  dust_pos N := by positivity
  rad_nonneg _ := le_rfl
  B_pos := one_pos
  friedmann N := by
    have h := sq_sqrt (show 0 ≤ 1 + 36 * exp (-3 * N) by positivity)
    rw [rpow_one]
    linear_combination h / 12
  hasDerivAt_H N := by
    have h := ((((hasDerivAt_id N).const_mul (-3)).exp.const_mul 36).const_add 1).sqrt
      (by positivity)
    simpa using (h.const_add 1).div_const 6
  dust_conserved N := by
    refine ((((hasDerivAt_id N).const_mul (-3)).exp).const_mul 3).congr_deriv ?_
    simp only [id]; ring
  rad_conserved N := by simpa using hasDerivAt_const N (0 : ℝ)

/-! ## A universe in which `w` crosses `-1`

For `k = 2` with dust only, the horizon product obeys an equation without `N`, and `F` is its
implicit solution for `C = 3/4`. -/

namespace Witness

/-- Minus the time at which the horizon product is `1/2 + exp t`. -/
noncomputable def F (t : ℝ) : ℝ :=
  t / 5 - log (1 + exp t) / 3 + 32 / 15 * log (5 / 2 + exp t)

/-- Rate of `F`. -/
theorem hasDerivAt_F (t : ℝ) : HasDerivAt F
    (2 * (1 / 2 + exp t) ^ 2 / ((1 + exp t) * (5 / 2 + exp t))) t := by
  have he := exp_pos t
  have h1 := ((hasDerivAt_exp t).const_add 1).log (by positivity)
  have h2 := ((hasDerivAt_exp t).const_add (5 / 2)).log (by positivity)
  refine ((((hasDerivAt_id t).div_const 5).sub (h1.div_const 3)).add
    (h2.const_mul (32 / 15))).congr_deriv ?_
  field_simp
  ring

/-- `F` increases. -/
theorem F_strictMono : StrictMono F := strictMono_of_deriv_pos fun t => by
  rw [(hasDerivAt_F t).deriv]; have := exp_pos t; positivity

/-- `F` takes every value. -/
theorem F_surjective : Function.Surjective F := by
  refine Continuous.surjective
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_F t).continuousAt) ?_ ?_
  · refine Filter.tendsto_atTop_mono (fun t => ?_)
      (Filter.tendsto_id.atTop_div_const (show (0 : ℝ) < 5 by norm_num))
    have he := exp_pos t
    have h1 : 0 ≤ log (1 + exp t) := log_nonneg (by linarith)
    have h2 : log (1 + exp t) ≤ log (5 / 2 + exp t) := log_le_log (by positivity) (by linarith)
    simp only [F, id]; linarith
  · refine Filter.tendsto_atBot_mono' _ ?_ (Filter.tendsto_atBot_add_const_right _
      (32 / 15 * log (7 / 2)) (Filter.tendsto_id.atBot_div_const (show (0 : ℝ) < 5 by norm_num)))
    filter_upwards [Filter.eventually_le_atBot 0] with t ht
    have he := exp_pos t
    have he1 : exp t ≤ 1 := exp_le_one_iff.mpr ht
    have h1 : 0 ≤ log (1 + exp t) := log_nonneg (by linarith)
    have h2 : log (5 / 2 + exp t) ≤ log (7 / 2) := log_le_log (by positivity) (by linarith)
    simp only [F, id]; linarith

/-- Inverse of `F`. -/
noncomputable def Finv : ℝ ≃o ℝ := (F_strictMono.orderIsoOfSurjective F F_surjective).symm

/-- `Finv` is a right inverse of `F`. -/
theorem F_Finv (y : ℝ) : F (Finv y) = y :=
  (F_strictMono.orderIsoOfSurjective F F_surjective).apply_symm_apply y

/-- Horizon product of the example. -/
noncomputable def X (N : ℝ) : ℝ := 1 / 2 + exp (Finv (-N))

/-- Lower bound on the horizon product of the example. -/
theorem X_gt (N : ℝ) : 1 / 2 < X N := by unfold X; linarith [exp_pos (Finv (-N))]

/-- Equation obeyed by the horizon product of the example. -/
theorem hasDerivAt_X (N : ℝ) :
    HasDerivAt X (-((X N ^ 2 - 1 / 4) * (X N + 2) / (2 * X N ^ 2))) N := by
  have he := exp_pos (Finv (-N))
  have h := HasDerivAt.of_local_left_inverse (f := F) (g := Finv) (a := -N)
    Finv.continuous.continuousAt (hasDerivAt_F _) (by positivity)
    (Filter.Eventually.of_forall F_Finv)
  have h2 := ((h.comp N (hasDerivAt_neg N)).exp).const_add (1 / 2)
  refine h2.congr_deriv ?_
  unfold X
  simp only [Function.comp]
  field_simp
  ring

/-- An explicit universe with `k = 2`, `C = 3/4` and dust only. -/
noncomputable def crossingUniverse : Universe 2 univ where
  isOpen := isOpen_univ
  ordConnected := ordConnected_univ
  H N := X N * exp (-(3 / 2) * N) / √(X N ^ 2 - 1 / 4)
  R N := √(X N ^ 2 - 1 / 4) * exp (3 / 2 * N)
  dust N := 3 * exp (-3 * N)
  rad _ := 0
  C := 3 / 4
  H_pos N _ := by
    have h := X_gt N
    have : 0 < X N ^ 2 - 1 / 4 := by nlinarith
    positivity
  R_pos N _ := by
    have h := X_gt N
    have : 0 < X N ^ 2 - 1 / 4 := by nlinarith
    positivity
  dust_pos N _ := by positivity
  rad_nonneg _ _ := le_rfl
  C_pos := by norm_num
  friedmann N _ := by
    have h := X_gt N
    have hs : 0 < X N ^ 2 - 1 / 4 := by nlinarith
    have h1 : exp (-(3 / 2) * N) ^ 2 = exp (-3 * N) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    have h2 : exp (3 / 2 * N) ^ 2 = (exp (-3 * N))⁻¹ := by
      rw [← exp_nat_mul, ← exp_neg]; congr 1; push_cast; ring
    have hp : 0 < √(X N ^ 2 - 1 / 4) * exp (3 / 2 * N) := by positivity
    rw [rpow_neg hp.le, rpow_two, div_pow, mul_pow, mul_pow, sq_sqrt hs.le, h1, h2]
    have hX : X N ^ 2 = (X N ^ 2 - 1 / 4) + 1 / 4 := by ring
    generalize X N ^ 2 - 1 / 4 = d at *
    rw [hX]
    field_simp
    ring
  horizon N _ := by
    have h := X_gt N
    have hs : 0 < X N ^ 2 - 1 / 4 := by nlinarith
    have hx : 0 < X N := by linarith
    have hq := sqrt_pos.mpr hs
    have hsq := sq_sqrt hs.le
    have h1 : exp (-(3 / 2) * N) = (exp (3 / 2 * N))⁻¹ := by rw [← exp_neg]; congr 1; ring
    have h2 := (((hasDerivAt_X N).pow 2).sub_const (1 / 4)).sqrt hs.ne'
    have h3 := ((hasDerivAt_id N).const_mul (3 / 2)).exp
    refine (h2.mul h3).congr_deriv ?_
    rw [h1]
    simp only [id, Pi.pow_apply]
    generalize √(X N ^ 2 - 1 / 4) = q at *
    rw [← hsq]
    field_simp
    push_cast
    ring
  dust_conserved N _ := by
    refine ((((hasDerivAt_id N).const_mul (-3)).exp).const_mul 3).congr_deriv ?_
    simp only [id]; ring
  rad_conserved N _ := by simpa using hasDerivAt_const N (0 : ℝ)

/-- The horizon product of the example is `X`. -/
theorem crossingUniverse_x (N : ℝ) : crossingUniverse.x N = X N := by
  have h := X_gt N
  have hs : 0 < √(X N ^ 2 - 1 / 4) := sqrt_pos.mpr (by nlinarith)
  have h1 : exp (-(3 / 2) * N) = (exp (3 / 2 * N))⁻¹ := by rw [← exp_neg]; congr 1; ring
  simp only [Universe.x, crossingUniverse]
  rw [h1]
  generalize √(X N ^ 2 - 1 / 4) = q at *
  field_simp

/-- The crossing of `phantom_forever` occurs: `w` is above `-1` first and below it later. -/
theorem exists_crossing : ∃ (U : Universe 2 univ) (N₁ N₂ : ℝ),
    N₁ < N₂ ∧ -1 < U.w N₁ ∧ U.w N₂ < -1 := by
  have hx : crossingUniverse.x (-F (log (1 / 2))) = 1 := by
    rw [crossingUniverse_x, X, neg_neg,
      show Finv (F (log (1 / 2))) = log (1 / 2) from F_strictMono.injective (F_Finv _),
      exp_log (by norm_num)]; norm_num
  refine ⟨crossingUniverse, -F (log (1 / 2)) - 1, -F (log (1 / 2)) + 1, by linarith, ?_, ?_⟩
  · by_contra h
    have := crossingUniverse.phantom_forever two_pos (mem_univ _) (mem_univ _)
      (not_lt.mp h)
      (show -F (log (1 / 2)) - 1 < -F (log (1 / 2)) by linarith)
    exact absurd ((crossingUniverse.w_eq_neg_one_iff two_pos _ (mem_univ _)).mpr hx) this.ne
  · exact crossingUniverse.phantom_forever two_pos (mem_univ _) (mem_univ _)
      ((crossingUniverse.w_eq_neg_one_iff two_pos _ (mem_univ _)).mpr hx).le (by linarith)

/-- In the example `R` is the event horizon. -/
theorem isEventHorizon : crossingUniverse.IsEventHorizon := by
  intro N₀ _ ε hε
  have hX : ∀ N, 0 < X N := fun N => by linarith [X_gt N]
  have hd : ∀ N, 0 < X N ^ 2 - 1 / 4 := fun N => by nlinarith [X_gt N]
  have hanti : Antitone X := antitone_of_deriv_nonpos
    (fun N => (hasDerivAt_X N).differentiableAt) fun N => by
      rw [(hasDerivAt_X N).deriv, neg_nonpos]
      have := hX N; have := hd N; positivity
  set c := 2 / X N₀ with hc
  have hcp : 0 < c := div_pos two_pos (hX N₀)
  -- `(R / a)²` falls at least as fast as `exp (-c N)`
  have hD : ∀ N, HasDerivAt (fun N => (X N ^ 2 - 1 / 4) * exp ((1 + c) * N))
      ((X N ^ 2 - 1 / 4) * (c - 2 / X N) * exp ((1 + c) * N)) N := fun N => by
    have h1 := ((hasDerivAt_X N).pow 2).sub_const (1 / 4)
    refine (h1.mul (((hasDerivAt_id' N).const_mul (1 + c)).exp)).congr_deriv ?_
    have := (hX N).ne'
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  have hle : ∀ N, N₀ ≤ N → (X N ^ 2 - 1 / 4) * exp ((1 + c) * N) ≤
      (X N₀ ^ 2 - 1 / 4) * exp ((1 + c) * N₀) := fun N hN =>
    antitoneOn_of_deriv_nonpos (convex_Ici N₀)
      (fun M _ => (hD M).continuousAt.continuousWithinAt)
      (fun M _ => (hD M).differentiableAt.differentiableWithinAt)
      (fun M hM => by
        rw [(hD M).deriv]
        have h1 : c ≤ 2 / X M :=
          div_le_div_of_nonneg_left two_pos.le (hX M) (hanti (interior_subset hM))
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hd M).le (by linarith)) (exp_pos _).le)
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hN) hN
  set A := (X N₀ ^ 2 - 1 / 4) * exp ((1 + c) * N₀) with hA
  have ht : Filter.Tendsto (fun N => A * exp (-c * N)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hcp))).const_mul A
  obtain ⟨N, h1, h2⟩ := ((ht.eventually (gt_mem_nhds (show 0 < ε ^ 2 by positivity))).and
    (Filter.eventually_ge_atTop N₀)).exists
  refine ⟨N, mem_univ _, h2, lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt ?_ h1)⟩
  have e : (crossingUniverse.R N * exp (-N)) ^ 2 =
      (X N ^ 2 - 1 / 4) * exp ((1 + c) * N) * exp (-c * N) := by
    simp only [crossingUniverse]
    rw [mul_pow, mul_pow, sq_sqrt (hd N).le, ← exp_nat_mul, ← exp_nat_mul, mul_assoc, mul_assoc,
      ← exp_add, ← exp_add]
    congr 2; push_cast; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (hle N h2) (exp_pos _).le

end Witness
end SKEFTHawking.HolographicDarkEnergy

