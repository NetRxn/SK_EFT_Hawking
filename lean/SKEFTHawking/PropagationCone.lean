import SKEFTHawking.GravitationalWaves
import Mathlib

/-!
# Propagation cones: what fixes a wave speed, and what a speed bound constrains

## Overview

Three exact statements about the leading two-derivative kernel of a wave
sector, `K(ω, k) = a ω² − b k² − m²`, and about the comparison of two such
sectors on one background.

1. **A static response does not fix a speed.** The zero-frequency response
   `K(0, k)⁻¹` does not contain `a`, so no function of it, at one momentum or
   at all momenta, returns the speed squared `b / a`
   (`no_speed_from_static_response`, `no_speed_from_static_response_function`).
   The statement concerns the response of the propagating field itself. A
   second static quantity, such as the susceptibility of the conjugate
   density, can supply `a`; one response function cannot.
2. **A boost symmetry does.** A linear dispersion ray `ω = v k` is carried to
   itself by a boost of invariant speed `c` exactly when `v² = c²`
   (`ray_boost_invariant_iff`), and the quadratic form `a ω² − b k²` is boost
   invariant exactly when `b = a c²` (`quadratic_boost_invariant_iff`).
3. **The comparison of two sectors is a ratio of four coefficients.** With a
   tensor action `G_T (∂ₜh)² − F_T (∇h)²` and a Maxwell action
   `Z_E E² − Z_B B²`, the squared speed ratio is
   `coneRatio = F_T Z_E / (G_T Z_B)`. It is unchanged by a common rescaling of
   time and by rescaling either field (`coneRatio_time_rescale`,
   `coneRatio_field_rescale`), equals one when both sectors are invariant under
   boosts of the same speed (`coneRatio_eq_one_of_common_cone`), and a
   two-sided speed bound confines it to the interval
   `[(1 − τ)², (1 + τ)²]` (`ligoSatisfied_iff_coneRatio_mem`).

## Scope

The boost statements characterise invariance under a boost of a given speed.
They do not show that a boost is the only symmetry that relates the kinetic
and gradient coefficients (`SupertranslationBound` treats one that is not a
boost), and `coneRatio_eq_one_of_common_cone` takes the boost invariance of
both quadratic actions as a hypothesis.

No coefficient is derived here. The module states which data determine a
propagation speed and which do not; it does not compute `a`, `b`, `F_T`,
`G_T`, `Z_E` or `Z_B` for any model.

## Conventions

- One space dimension suffices for the boost statements: a boost acts on the
  frequency and on the wave-number component along its direction.
- `β` is the boost velocity in units of the invariant speed `c`, with
  `0 < |β| < 1`.
-/

namespace SKEFTHawking.PropagationCone

open Real

/-! ## 1. A static response does not fix a speed -/

/-- Leading two-derivative kernel of a wave sector with kinetic coefficient
    `a`, gradient coefficient `b` and mass parameter `m`. -/
def kernel (a b m ω k : ℝ) : ℝ := a * ω ^ 2 - b * k ^ 2 - m ^ 2

/-- Squared characteristic speed of `kernel a b m`. -/
noncomputable def speedSq (a b : ℝ) : ℝ := b / a

/-- The massless kernel vanishes exactly on the cone `ω² = (b / a) k²`. -/
theorem kernel_massless_eq_zero_iff {a b ω k : ℝ} (ha : a ≠ 0) :
    kernel a b 0 ω k = 0 ↔ ω ^ 2 = speedSq a b * k ^ 2 := by
  unfold kernel speedSq
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    field_simp at h
    linarith

/-- The zero-frequency kernel does not contain the kinetic coefficient. -/
theorem kernel_static_indep (a a' b m k : ℝ) :
    kernel a b m 0 k = kernel a' b m 0 k := by
  simp [kernel]

/-- The static uniform response is `-1 / m²` for every `a` and `b`. -/
theorem static_response_eq (a b m : ℝ) :
    (kernel a b m 0 0)⁻¹ = -(m ^ 2)⁻¹ := by
  simp [kernel, inv_neg]

/-- No function of the static uniform response returns the speed squared,
    even on kernels with positive coefficients. -/
theorem no_speed_from_static_response :
    ¬ ∃ f : ℝ → ℝ, ∀ a b m : ℝ, 0 < a → 0 < b → 0 < m →
      speedSq a b = f ((kernel a b m 0 0)⁻¹) := by
  rintro ⟨f, hf⟩
  have h1 := hf 1 1 1 one_pos one_pos one_pos
  have h2 := hf 1 2 1 one_pos two_pos one_pos
  rw [static_response_eq] at h1 h2
  rw [← h2] at h1
  norm_num [speedSq] at h1

/-- No functional of the whole static response function `k ↦ K(0, k)⁻¹`
    returns the speed squared. The static function fixes `b` and `m` and
    leaves `a` free. -/
theorem no_speed_from_static_response_function :
    ¬ ∃ F : (ℝ → ℝ) → ℝ, ∀ a b m : ℝ, 0 < a → 0 < b → 0 < m →
      speedSq a b = F (fun k => (kernel a b m 0 k)⁻¹) := by
  rintro ⟨F, hF⟩
  have h1 := hF 1 1 1 one_pos one_pos one_pos
  have h2 := hF 2 1 1 two_pos one_pos one_pos
  have hfun : (fun k : ℝ => (kernel 1 1 1 0 k)⁻¹)
      = (fun k : ℝ => (kernel 2 1 1 0 k)⁻¹) := by
    funext k
    rw [kernel_static_indep 1 2 1 1 k]
  rw [hfun, ← h2] at h1
  norm_num [speedSq] at h1

/-- Every positive speed squared occurs at every static uniform response:
    for fixed `m` and `v > 0` there are positive coefficients whose kernel
    has static response `-1 / m²` and speed squared `v`. The static response
    does not depend on the coefficients (`static_response_eq`), so the
    content is that the speed is free at fixed static response. -/
theorem every_speed_at_fixed_static_response (m : ℝ) {v : ℝ} (hv : 0 < v) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (kernel a b m 0 0)⁻¹ = -(m ^ 2)⁻¹ ∧ speedSq a b = v :=
  ⟨1, v, one_pos, hv, static_response_eq 1 v m, by simp [speedSq]⟩

/-! ## 2. A boost symmetry fixes the speed -/

/-- Lorentz factor of a boost with velocity `β` in units of the invariant
    speed. -/
noncomputable def lorentzGamma (β : ℝ) : ℝ := (Real.sqrt (1 - β ^ 2))⁻¹

theorem lorentzGamma_pos {β : ℝ} (hβ : |β| < 1) : 0 < lorentzGamma β := by
  unfold lorentzGamma
  have h : β ^ 2 < 1 := by
    have := abs_lt.mp hβ
    nlinarith [this.1, this.2]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))

theorem lorentzGamma_sq {β : ℝ} (hβ : |β| < 1) :
    lorentzGamma β ^ 2 * (1 - β ^ 2) = 1 := by
  unfold lorentzGamma
  have h : 0 < 1 - β ^ 2 := by
    have := abs_lt.mp hβ
    nlinarith [this.1, this.2]
  rw [inv_pow, Real.sq_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

/-- Boosted frequency for invariant speed `c`. -/
noncomputable def boostω (c β ω k : ℝ) : ℝ := lorentzGamma β * (ω - β * c * k)

/-- Boosted wave number for invariant speed `c`. -/
noncomputable def boostk (c β ω k : ℝ) : ℝ := lorentzGamma β * (k - β * ω / c)

/-- A linear dispersion ray `ω = v k` is mapped to itself by a nontrivial
    boost of invariant speed `c` exactly when `v² = c²`. -/
theorem ray_boost_invariant_iff {c β v : ℝ} (hc : 0 < c) (hβ0 : β ≠ 0)
    (hβ : |β| < 1) :
    (∀ k : ℝ, boostω c β (v * k) k = v * boostk c β (v * k) k) ↔
      v ^ 2 = c ^ 2 := by
  have hγ := (lorentzGamma_pos hβ).ne'
  unfold boostω boostk
  constructor
  · intro h
    have h1 := h 1
    simp only [mul_one] at h1
    rw [show v * (lorentzGamma β * (1 - β * v / c))
        = lorentzGamma β * (v * (1 - β * v / c)) by ring] at h1
    have h2 : v - β * c = v * (1 - β * v / c) := mul_left_cancel₀ hγ h1
    field_simp at h2
    have h3 : β * (v ^ 2 - c ^ 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hβ0
    · linarith
  · intro h k
    have hc' := hc.ne'
    have : v * k - β * c * k = v * (k - β * (v * k) / c) := by
      field_simp
      linear_combination (k * β) * h
    rw [this]
    ring

/-- The quadratic form `a ω² − b k²` is invariant under a nontrivial boost
    of invariant speed `c` exactly when `b = a c²`. -/
theorem quadratic_boost_invariant_iff {a b c β : ℝ} (hc : 0 < c)
    (hβ0 : β ≠ 0) (hβ : |β| < 1) :
    (∀ ω k : ℝ, kernel a b 0 (boostω c β ω k) (boostk c β ω k)
        = kernel a b 0 ω k) ↔ b = a * c ^ 2 := by
  have hγ2 := lorentzGamma_sq hβ
  have hγ := (lorentzGamma_pos hβ).ne'
  have hc' := hc.ne'
  unfold kernel boostω boostk
  constructor
  · intro h
    have h11 := h 1 1
    have h1m := h 1 (-1)
    -- the difference of the two instances isolates the cross term
    have hdiff : lorentzGamma β ^ 2 * (β * (b / c - a * c)) = 0 := by
      have e1 : a * (lorentzGamma β * (1 - β * c * 1)) ^ 2
          - b * (lorentzGamma β * (1 - β * 1 / c)) ^ 2
          - (a * (lorentzGamma β * (1 - β * c * (-1))) ^ 2
          - b * (lorentzGamma β * (-1 - β * 1 / c)) ^ 2)
          = 4 * (lorentzGamma β ^ 2 * (β * (b / c - a * c))) := by
        field_simp
        ring
      have e2 : a * (lorentzGamma β * (1 - β * c * 1)) ^ 2
          - b * (lorentzGamma β * (1 - β * 1 / c)) ^ 2
          - (a * (lorentzGamma β * (1 - β * c * (-1))) ^ 2
          - b * (lorentzGamma β * (-1 - β * 1 / c)) ^ 2) = 0 := by
        linarith
      linarith
    have hγsq : lorentzGamma β ^ 2 ≠ 0 := pow_ne_zero 2 hγ
    have h5 : b / c - a * c = 0 := by
      rcases mul_eq_zero.mp hdiff with h | h
      · exact absurd h hγsq
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hβ0
        · exact h
    field_simp at h5
    linarith
  · intro h ω k
    subst h
    have : a * (lorentzGamma β * (ω - β * c * k)) ^ 2
        - a * c ^ 2 * (lorentzGamma β * (k - β * ω / c)) ^ 2 - 0 ^ 2
        = (lorentzGamma β ^ 2 * (1 - β ^ 2)) * (a * ω ^ 2 - a * c ^ 2 * k ^ 2) := by
      field_simp
      ring
    rw [this, hγ2]
    ring

/-- A boost-invariant quadratic form with nonzero kinetic coefficient has
    speed squared `c²`. -/
theorem speedSq_of_boost_invariant {a b c β : ℝ} (ha : a ≠ 0) (hc : 0 < c)
    (hβ0 : β ≠ 0) (hβ : |β| < 1)
    (h : ∀ ω k : ℝ, kernel a b 0 (boostω c β ω k) (boostk c β ω k)
        = kernel a b 0 ω k) :
    speedSq a b = c ^ 2 := by
  have hb := (quadratic_boost_invariant_iff hc hβ0 hβ).mp h
  unfold speedSq
  rw [hb]
  field_simp

/-! ## 3. Comparing two sectors on one background -/

/-- Squared ratio of the tensor characteristic speed to the photon
    characteristic speed, for a tensor action `G_T (∂ₜh)² − F_T (∇h)²` and a
    Maxwell action `Z_E E² − Z_B B²`. -/
noncomputable def coneRatio (F_T G_T Z_E Z_B : ℝ) : ℝ :=
  speedSq G_T F_T / speedSq Z_E Z_B

theorem coneRatio_eq {F_T G_T Z_E Z_B : ℝ} :
    coneRatio F_T G_T Z_E Z_B = F_T * Z_E / (G_T * Z_B) := by
  unfold coneRatio speedSq
  rw [div_div_div_eq]

/-- A common rescaling of the time coordinate by `s ≠ 0` rescales both
    kinetic coefficients by `s⁻²` and leaves the ratio unchanged. -/
theorem coneRatio_time_rescale {F_T G_T Z_E Z_B s : ℝ} (hs : s ≠ 0) :
    coneRatio F_T (G_T / s ^ 2) (Z_E / s ^ 2) Z_B
      = coneRatio F_T G_T Z_E Z_B := by
  rw [coneRatio_eq, coneRatio_eq]
  field_simp

/-- Rescaling the tensor field by `p ≠ 0` and the photon field by `q ≠ 0`
    rescales each sector's two coefficients together and leaves the ratio
    unchanged. -/
theorem coneRatio_field_rescale {F_T G_T Z_E Z_B p q : ℝ} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    coneRatio (p * F_T) (p * G_T) (q * Z_E) (q * Z_B)
      = coneRatio F_T G_T Z_E Z_B := by
  rw [coneRatio_eq, coneRatio_eq]
  field_simp

/-- If each sector is boost invariant with its own invariant speed, the
    ratio is the squared ratio of those speeds. -/
theorem coneRatio_of_cones {G_T Z_E cT cγ : ℝ} (hG : G_T ≠ 0) (hZ : Z_E ≠ 0)
    (hγ : cγ ≠ 0) :
    coneRatio (G_T * cT ^ 2) G_T Z_E (Z_E * cγ ^ 2) = (cT / cγ) ^ 2 := by
  rw [coneRatio_eq]
  field_simp

/-- Two sectors invariant under boosts of the same invariant speed have
    ratio exactly one. -/
theorem coneRatio_eq_one_of_common_cone {F_T G_T Z_E Z_B c β : ℝ}
    (hG : G_T ≠ 0) (hZ : Z_E ≠ 0) (hc : 0 < c) (hβ0 : β ≠ 0) (hβ : |β| < 1)
    (hT : ∀ ω k : ℝ, kernel G_T F_T 0 (boostω c β ω k) (boostk c β ω k)
        = kernel G_T F_T 0 ω k)
    (hP : ∀ ω k : ℝ, kernel Z_E Z_B 0 (boostω c β ω k) (boostk c β ω k)
        = kernel Z_E Z_B 0 ω k) :
    coneRatio F_T G_T Z_E Z_B = 1 := by
  unfold coneRatio
  rw [speedSq_of_boost_invariant hG hc hβ0 hβ hT,
    speedSq_of_boost_invariant hZ hc hβ0 hβ hP]
  exact div_self (pow_ne_zero 2 hc.ne')

/-- The GW170817 two-sided speed bound, applied to the speed ratio
    `√coneRatio`, confines the ratio of coefficients to
    `[(1 − τ)², (1 + τ)²]`. -/
theorem ligoSatisfied_iff_coneRatio_mem {F_T G_T Z_E Z_B : ℝ}
    (hr : 0 ≤ coneRatio F_T G_T Z_E Z_B) :
    GravitationalWaves.LigoSatisfied
        (Real.sqrt (coneRatio F_T G_T Z_E Z_B) - 1) ↔
      (1 - GravitationalWaves.tolGW170817) ^ 2 ≤ coneRatio F_T G_T Z_E Z_B ∧
      coneRatio F_T G_T Z_E Z_B ≤ (1 + GravitationalWaves.tolGW170817) ^ 2 :=
  GravitationalWaves.c_GW_match_iff_chi_close_to_one hr

/-! ## 4. The asymmetric GW170817 interval -/

/-- The GW170817 interval for the fractional speed difference between
    gravitational waves and light, `−3×10⁻¹⁵ ≤ δ ≤ 7×10⁻¹⁶`
    (Astrophys. J. Lett. 848, L13, Eq. (1)). `LigoSatisfied` is its
    symmetric relaxation. -/
def GW170817Interval (δ : ℝ) : Prop := -(3e-15 : ℝ) ≤ δ ∧ δ ≤ (7e-16 : ℝ)

theorem ligoSatisfied_of_GW170817Interval {δ : ℝ} (h : GW170817Interval δ) :
    GravitationalWaves.LigoSatisfied δ := by
  unfold GravitationalWaves.LigoSatisfied GravitationalWaves.tolGW170817
  rw [abs_le]
  obtain ⟨h1, h2⟩ := h
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- The asymmetric interval, applied to the speed ratio `√r`, confines `r` to
    `[(1 − 3×10⁻¹⁵)², (1 + 7×10⁻¹⁶)²]`. -/
theorem GW170817Interval_sqrt_iff {r : ℝ} :
    GW170817Interval (Real.sqrt r - 1) ↔
      (1 - (3e-15 : ℝ)) ^ 2 ≤ r ∧ r ≤ (1 + (7e-16 : ℝ)) ^ 2 := by
  unfold GW170817Interval
  rcases lt_or_ge r 0 with hneg | hr
  · rw [Real.sqrt_eq_zero_of_nonpos hneg.le]
    constructor
    · rintro ⟨h1, _⟩
      norm_num at h1
    · rintro ⟨h1, _⟩
      have : (0 : ℝ) < (1 - (3e-15 : ℝ)) ^ 2 := by norm_num
      linarith
  have hlo : (0 : ℝ) ≤ 1 - 3e-15 := by norm_num
  have hhi : (0 : ℝ) ≤ 1 + 7e-16 := by norm_num
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : 1 - (3e-15 : ℝ) ≤ Real.sqrt r := by linarith
    have h2' : Real.sqrt r ≤ 1 + (7e-16 : ℝ) := by linarith
    refine ⟨?_, ?_⟩
    · calc (1 - (3e-15 : ℝ)) ^ 2 ≤ Real.sqrt r ^ 2 := pow_le_pow_left₀ hlo h1' 2
        _ = r := Real.sq_sqrt hr
    · calc r = Real.sqrt r ^ 2 := (Real.sq_sqrt hr).symm
        _ ≤ (1 + (7e-16 : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg r) h2' 2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq hlo] at this
      linarith
    · have := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq hhi] at this
      linarith

/-- A squared speed above one is allowed only up to `(1 + 7×10⁻¹⁶)²`: the
    upper side of the interval is the one that bounds a faster tensor mode. -/
theorem GW170817Interval_upper {r : ℝ}
    (h : GW170817Interval (Real.sqrt r - 1)) : r - 1 ≤ 1.5e-15 := by
  have h2 := (GW170817Interval_sqrt_iff.mp h).2
  nlinarith


end SKEFTHawking.PropagationCone
