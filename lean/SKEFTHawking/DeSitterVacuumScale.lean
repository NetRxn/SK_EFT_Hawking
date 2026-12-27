/-
# The de Sitter temperature and the observed vacuum-energy scale

With `ħ = c = k_B = 1`, the local de Sitter temperature `T = H/π`
(`de_sitter_temperature_volovik`) can be compared with the scale `s` defined by
`ρ_vac = s⁴`. This module records what that comparison gives.

* **The relation is the flat Friedmann equation.**
  `ρ = 3π/(8G)·T²` holds exactly when `H² = (8πG/3)ρ`
  (`hubbleSquared_eq_iff_vacuumDensity`). It holds for every `H`, so it does not
  select a value of `ρ`. This is Eq. (22) of Volovik, arXiv:2312.02292v16.
* **It is not a `T⁴` law.** No constant `c` makes `c·T⁴` equal to that density
  at all `H > 0` (`not_exists_quartic_vacuum_law`). At a single temperature the two
  expressions agree only at `T² = 3π/(8G)`, which is the Planck scale
  (`quartic_eq_vacuumDensity_iff`).
* **The scales are far apart.** For a Hubble rate and an observed scale in the
  stated intervals, `10³⁰·T < s < 10³¹·T` (`scale_gap`). A prefactor that
  closes the gap must exceed `10³⁰` in the scale and `10¹²⁰` in the density.
* **The microwave background does not fill it either.** The photon energy density at
  the present temperature is below `10⁻⁴·s⁴` (`photon_density_lt`).

Measured inputs enter only as interval hypotheses, in eV. No theorem here derives a
physical magnitude. The intervals are wide on purpose:

| Quantity | Interval | Contains |
|---|---|---|
| Hubble rate `H` | `1.4e-33 … 1.6e-33` eV | 65.7 to 75 km/s/Mpc |
| Observed scale `s` | `2.2e-3 … 2.4e-3` eV | 2.3 meV |
| Newton constant `G` | at most `6.8e-57` eV⁻² | `1/(1.22e28 eV)²` |
| Background temperature | at most `2.35e-4` eV | 2.7255 K |
-/

import Mathlib
import SKEFTHawking.CosmologicalConstant
import SKEFTHawking.FLRWDynamics

namespace SKEFTHawking.DeSitterVacuumScale

open Real SKEFTHawking.FLRWDynamics

/-! ## 1. The density relation -/

/-- Vacuum density assigned to the de Sitter temperature `T` in a flat universe:
    `ρ = 3π/(8G)·T²` (arXiv:2312.02292v16, Eq. (22)). -/
noncomputable def vacuumDensity (G T : ℝ) : ℝ := 3 * π / (8 * G) * T ^ 2

/-- The temperature form of the density is the flat Friedmann equation. For every Hubble
    rate `H`, `H² = (8πG/3)ρ` holds exactly when `ρ = 3π/(8G)·(H/π)²`. -/
theorem hubbleSquared_eq_iff_vacuumDensity {G : ℝ} (hG : 0 < G) (H ρ a : ℝ) :
    hubbleSquared G ρ 0 a = H ^ 2 ↔
      ρ = vacuumDensity G (de_sitter_temperature_volovik H) := by
  have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
  rw [hubbleSquared_flat, vacuumDensity, de_sitter_temperature_volovik]
  constructor
  · intro h
    rw [div_pow, ← h]
    field_simp
  · intro h
    rw [h]
    field_simp

/-- At a nonzero temperature, `T⁴` equals the density only at `T² = 3π/(8G)`. -/
theorem quartic_eq_vacuumDensity_iff {T : ℝ} (hT : T ≠ 0) (G : ℝ) :
    T ^ 4 = vacuumDensity G T ↔ T ^ 2 = 3 * π / (8 * G) := by
  have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT
  rw [vacuumDensity, show T ^ 4 = T ^ 2 * T ^ 2 by ring]
  exact mul_left_inj' hT2

/-- No `T⁴` law reproduces the density: whatever the constant `c`, the two differ at
    some positive Hubble rate. -/
theorem not_exists_quartic_vacuum_law {G : ℝ} (hG : 0 < G) :
    ¬ ∃ c : ℝ, ∀ H : ℝ, 0 < H →
      vacuumDensity G (de_sitter_temperature_volovik H)
        = c * de_sitter_temperature_volovik H ^ 4 := by
  rintro ⟨c, hc⟩
  have hπ := pi_pos
  have h1 := hc π hπ
  have h2 := hc (2 * π) (by positivity)
  have hk : 0 < 3 * π / (8 * G) := by positivity
  have e1 : de_sitter_temperature_volovik π = 1 := by
    unfold de_sitter_temperature_volovik; field_simp
  have e2 : de_sitter_temperature_volovik (2 * π) = 2 := by
    unfold de_sitter_temperature_volovik; field_simp
  rw [e1, vacuumDensity] at h1
  rw [e2, vacuumDensity] at h2
  linarith

/-! ## 2. The size of the gap -/

/-- **The gap between the two scales is between 30 and 31 orders of magnitude.** -/
theorem scale_gap {H s : ℝ} (hH₁ : 1.4e-33 ≤ H) (hH₂ : H ≤ 1.6e-33)
    (hs₁ : 2.2e-3 ≤ s) (hs₂ : s ≤ 2.4e-3) :
    10 ^ 30 * de_sitter_temperature_volovik H < s ∧
      s < 10 ^ 31 * de_sitter_temperature_volovik H := by
  have hπ := pi_pos
  unfold de_sitter_temperature_volovik
  constructor
  · rw [← mul_div_assoc, div_lt_iff₀ hπ]
    nlinarith [pi_gt_three]
  · rw [← mul_div_assoc, lt_div_iff₀ hπ]
    nlinarith [pi_lt_d2]

/-- A prefactor that turns the de Sitter temperature into the observed scale exceeds
    `10³⁰`, so it is not of order one. -/
theorem scale_prefactor_gt {H s c : ℝ} (hH₁ : 1.4e-33 ≤ H) (hH₂ : H ≤ 1.6e-33)
    (hs₁ : 2.2e-3 ≤ s) (hs₂ : s ≤ 2.4e-3)
    (hc : s = c * de_sitter_temperature_volovik H) : (10 : ℝ) ^ 30 < c := by
  have hT : 0 < de_sitter_temperature_volovik H := T_dS_pos (by linarith)
  have h := (scale_gap hH₁ hH₂ hs₁ hs₂).1
  rw [hc] at h
  exact lt_of_mul_lt_mul_right h hT.le

/-- A prefactor that turns `T⁴` into the observed density `s⁴` exceeds `10¹²⁰`. -/
theorem density_prefactor_gt {H s c : ℝ} (hH₁ : 1.4e-33 ≤ H) (hH₂ : H ≤ 1.6e-33)
    (hs₁ : 2.2e-3 ≤ s) (hs₂ : s ≤ 2.4e-3)
    (hc : s ^ 4 = c * de_sitter_temperature_volovik H ^ 4) : (10 : ℝ) ^ 120 < c := by
  have hT : 0 < de_sitter_temperature_volovik H := T_dS_pos (by linarith)
  have hgap := (scale_gap hH₁ hH₂ hs₁ hs₂).1
  have h120 : (10 : ℝ) ^ 120 = (10 ^ 30) ^ 4 := by norm_num
  rw [h120]
  have hK : (0 : ℝ) < 10 ^ 30 := by norm_num
  generalize (10 : ℝ) ^ 30 = K at hgap hK ⊢
  have h := pow_lt_pow_left₀ hgap (mul_pos hK hT).le four_ne_zero
  rw [hc, mul_pow] at h
  exact lt_of_mul_lt_mul_right h (pow_nonneg hT.le 4)

/-- If `8K·g·t² < 9`, where `g` bounds `G` and `t` bounds `T`, then `K·T⁴` lies below the
    density `3π/(8G)·T²`. -/
theorem mul_quartic_lt_vacuumDensity {G g T t K : ℝ} (hG₀ : 0 < G) (hG : G ≤ g)
    (hT₀ : 0 < T) (hT : T ≤ t) (hK₀ : 0 < K) (hK : 8 * K * (g * t ^ 2) < 9) :
    K * T ^ 4 < vacuumDensity G T := by
  have hGT : G * T ^ 2 ≤ g * t ^ 2 :=
    mul_le_mul hG (pow_le_pow_left₀ hT₀.le hT 2) (sq_nonneg T) (hG₀.le.trans hG)
  have h : K * T ^ 2 < 3 * π / (8 * G) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hGT hK₀.le, pi_gt_three]
  rw [vacuumDensity, show K * T ^ 4 = K * T ^ 2 * T ^ 2 by ring]
  exact mul_lt_mul_of_pos_right h (sq_pos_of_pos hT₀)

/-- At the present Hubble rate, `T⁴` is less than `10⁻¹²²` of the density
    `3π/(8G)·T²`, so the two cannot be interchanged. -/
theorem quartic_lt_vacuumDensity {H G : ℝ} (hH₀ : 0 < H) (hH : H ≤ 1.6e-33)
    (hG₀ : 0 < G) (hG : G ≤ 6.8e-57) :
    1e122 * de_sitter_temperature_volovik H ^ 4
      < vacuumDensity G (de_sitter_temperature_volovik H) := by
  have hT : de_sitter_temperature_volovik H ≤ 5.4e-34 := by
    unfold de_sitter_temperature_volovik
    rw [div_le_iff₀ pi_pos]
    nlinarith [pi_gt_three]
  exact mul_quartic_lt_vacuumDensity hG₀ hG (T_dS_pos hH₀) hT (by norm_num) (by norm_num)

/-! ## 3. The microwave background -/

/-- Energy density of blackbody photons at temperature `T`: `(π²/15)·T⁴`. -/
noncomputable def photonDensity (T : ℝ) : ℝ := π ^ 2 / 15 * T ^ 4

/-- The photon density at the present background temperature is below `10⁻⁴` of the
    observed vacuum density. -/
theorem photon_density_lt {T s : ℝ} (hT₀ : 0 ≤ T) (hT : T ≤ 2.35e-4) (hs : 2.2e-3 ≤ s) :
    10 ^ 4 * photonDensity T < s ^ 4 := by
  have h1 : T ^ 4 ≤ (2.35e-4 : ℝ) ^ 4 := pow_le_pow_left₀ hT₀ hT 4
  have h2 : (2.2e-3 : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) hs 4
  have h3 : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
  have h4 : 0 ≤ T ^ 4 := by positivity
  unfold photonDensity
  calc 10 ^ 4 * (π ^ 2 / 15 * T ^ 4) ≤ 10 ^ 4 * (10 / 15 * (2.35e-4 : ℝ) ^ 4) := by gcongr
    _ < (2.2e-3 : ℝ) ^ 4 := by norm_num
    _ ≤ s ^ 4 := h2

end SKEFTHawking.DeSitterVacuumScale
