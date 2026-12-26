import SKEFTHawking.MagnetizedMoments

/-!
# Vacuum support inside the regular Melvin cap of issue 258

In the gauge matched at the seed, `t = ρ / ρ_seed`, `N = D`, the normalized circumference
is `t / N`, and the electric potential and angular shift vanish. All bounds below are over
the continuous cap and both signs of the canonical angular and axial momentum.
-/

noncomputable section

namespace SKEFTHawking.MagnetizedCore

def capLapse (x t : ℝ) : ℝ := (1 + x ^ 2 * t ^ 2) / (1 + x ^ 2)

def capPotential (x t : ℝ) : ℝ := x * (1 - t ^ 2) / (1 + x ^ 2 * t ^ 2)

/-- Minimum squared Killing energy, attained at zero radial momentum. -/
def capEnergySq (x κ L Z t : ℝ) : ℝ :=
  capLapse x t ^ 2 + Z ^ 2 + (capLapse x t ^ 2 * (L - κ * capPotential x t) / t) ^ 2

/-- Squaring the full mass-shell energy isolates its nonnegative radial term. -/
theorem cap_mass_shell {x t : ℝ} (ht : 0 < t) (κ L Z s : ℝ) :
    let N := capLapse x t
    killingEnergy N (t / N) N 0 0 (capPotential x t) κ L Z s ^ 2 =
      capEnergySq x κ L Z t + N ^ 2 * s ^ 2 := by
  have hn : 0 < capLapse x t := by unfold capLapse; positivity
  simp only [killingEnergy, lorentzFactor, zero_mul, mul_zero, sub_zero, mul_pow]
  rw [Real.sq_sqrt (by positivity)]
  unfold capEnergySq
  field_simp [hn.ne', ht.ne']
  ring

/-- For `0 < t ≤ 1` the minimum squared Killing energy exceeds its seed value `1 + L² + Z²` by
at least `2(1 - t)/5`, uniformly over the stated ranges of `x`, `κ` and `L` and for every `Z`. -/
theorem cap_energy_barrier {x κ L Z t : ℝ} (hx : |x| ≤ 1 / 60) (hκ : |κ| ≤ 3 / 2)
    (hL : 1 / 2 ≤ |L|) (ht : 0 < t) (ht₁ : t ≤ 1) :
    1 + L ^ 2 + Z ^ 2 + 2 / 5 * (1 - t) ≤ capEnergySq x κ L Z t := by
  let d := 1 - t
  have hd : 0 ≤ d := sub_nonneg.mpr ht₁
  have hd₁ : d ≤ 1 := by dsimp [d]; linarith
  have hx₂ : x ^ 2 ≤ 1 / 3600 := by nlinarith [sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2]
  have ht₂ : 0 ≤ 1 - t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (by linarith : 0 ≤ 1 + t)]
  have hdepth : 1 - t ^ 2 ≤ 2 * d := by dsimp [d]; nlinarith [sq_nonneg (1 - t)]
  have hden : 0 < 1 + x ^ 2 * t ^ 2 := by positivity
  have hn : 0 < capLapse x t := by unfold capLapse; positivity
  have hnlo : 1 - d / 1800 ≤ capLapse x t := by
    rw [capLapse, le_div_iff₀ (by positivity)]
    have hp := mul_le_mul hx₂ hdepth ht₂ (by norm_num : (0 : ℝ) ≤ 1 / 3600)
    nlinarith [mul_nonneg hd (sq_nonneg x)]
  have hn₂ : 1 - d / 900 ≤ capLapse x t ^ 2 := by nlinarith [sq_nonneg (capLapse x t - 1)]
  have hpot : |capPotential x t| ≤ d / 30 := by
    rw [capPotential, abs_div, abs_mul, abs_of_nonneg ht₂, abs_of_pos hden, div_le_iff₀ hden]
    have hp := mul_le_mul hx hdepth ht₂ (by norm_num : (0 : ℝ) ≤ 1 / 60)
    nlinarith [mul_nonneg hd (mul_nonneg (sq_nonneg x) (sq_nonneg t))]
  have hcharge : |κ * capPotential x t| ≤ |L| * (d / 10) := by
    rw [abs_mul]
    have hp := mul_le_mul hκ hpot (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    nlinarith [mul_le_mul_of_nonneg_right hL hd]
  have hmech : |L| * (1 - d / 10) ≤ |L - κ * capPotential x t| := by
    have h := abs_sub_le L (κ * capPotential x t) 0
    simp only [sub_zero] at h
    linarith
  have hprod := mul_le_mul hn₂ hmech (mul_nonneg (abs_nonneg _) (by linarith))
    (sq_nonneg (capLapse x t))
  have hang : |L| * (1 + (7 / 8) * d) ≤
      |capLapse x t ^ 2 * (L - κ * capPotential x t) / t| := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (capLapse x t)), abs_of_pos ht, le_div_iff₀ ht]
    have htd : t = 1 - d := by dsimp [d]; ring
    apply le_trans _ hprod
    rw [htd]
    nlinarith only [mul_nonneg (abs_nonneg L) (sq_nonneg d), mul_nonneg (abs_nonneg L) hd]
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ |L| * (1 + (7 / 8) * d)) hang
  have hL₂ : 1 / 4 ≤ L ^ 2 := by nlinarith [sq_abs L, mul_self_le_mul_self (by norm_num) hL]
  unfold capEnergySq
  simp only [← sq, mul_pow, sq_abs] at hsq
  change 1 + L ^ 2 + Z ^ 2 + 2 / 5 * d ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hL₂ hd, mul_nonneg (sq_nonneg L) (sq_nonneg d)]

/-- At the seed the finite-width cutoff is `Y - deficit / Y`. A positive deficit excludes
support at every radius for the indicated tangent and charge ranges. -/
theorem cap_cutoff_gap {x κ L Z t deficit : ℝ} (hx : |x| ≤ 1 / 60) (hκ : |κ| ≤ 3 / 2)
    (hL : 1 / 2 ≤ |L|) (ht : 0 < t) (ht₁ : t ≤ 1) (hdef : 0 < deficit) :
    Real.sqrt (1 + L ^ 2 + Z ^ 2) - deficit / Real.sqrt (1 + L ^ 2 + Z ^ 2) <
      Real.sqrt (capEnergySq x κ L Z t) := by
  have he := cap_energy_barrier (Z := Z) hx hκ hL ht ht₁
  have h := Real.sqrt_le_sqrt (show 1 + L ^ 2 + Z ^ 2 ≤ capEnergySq x κ L Z t by linarith)
  exact lt_of_lt_of_le (sub_lt_self _ (div_pos hdef (by positivity))) h

end SKEFTHawking.MagnetizedCore
