import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A distance-ratio test for matter-like expansion

In a flat universe the transverse comoving distance is `D_M(z) = ∫₀ᶻ dx/H(x)` and the Hubble
distance is `D_H(z) = 1/H(z)`. Their ratio needs neither the Hubble constant nor the sound
horizon, and surveys of baryon acoustic oscillations measure it.

## Main results

* `apRatio_ge`: a rate that grows at least as fast as a comparison rate has at least as large
  a ratio.
* `dust_bound`: if `H(z)/(1+z)^(3/2)` does not decrease, the ratio is at least
  `2((1+z)^(3/2) − (1+z))`. This covers every flat universe whose total equation of state is
  never negative, such as matter, radiation, and a vacuum that dilutes like matter.
* `coasting_bound`: if the expansion never accelerates, the ratio is at least
  `(1+z)·log(1+z)`.
* `dust_excluded_at_desi`: at `z = 0.934` the first bound exceeds the value DESI DR2 measures,
  `1.223 ± 0.019`, by more than 15 standard errors.

The measured value is from Table IV of arXiv:2503.14738. It enters as a number.
-/

noncomputable section
open Real Set intervalIntegral

namespace SKEFTHawking.AlcockPaczynskiBound

/-- The ratio `D_M/D_H` at redshift `z` in a flat universe with expansion rate `H`. -/
def apRatio (H : ℝ → ℝ) (z : ℝ) : ℝ := H z * ∫ x in (0)..z, 1 / H x

/-- A rate that grows at least as fast as `g` up to `z` has at least the ratio of `g`. -/
theorem apRatio_ge {H g : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z) (hH : ∀ x ∈ Icc 0 z, 0 < H x)
    (hHi : IntervalIntegrable (fun x => 1 / H x) MeasureTheory.volume 0 z)
    (hg : ∀ x ∈ Icc 0 z, 0 < g x) (hgc : ContinuousOn g (Icc 0 z))
    (h : ∀ x ∈ Icc 0 z, H x * g z ≤ H z * g x) : apRatio g z ≤ apRatio H z := by
  have hzz : z ∈ Icc 0 z := right_mem_Icc.2 hz
  unfold apRatio
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_on hz ?_ (hHi.const_mul _) fun x hx => ?_
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hz]
    exact continuousOn_const.mul (continuousOn_const.div hgc fun x hx => (hg x hx).ne')
  · rw [mul_one_div, mul_one_div, div_le_div_iff₀ (hg x hx) (hH x hx)]
    linarith [h x hx]

/-- The ratio for expansion driven by matter alone. -/
theorem apRatio_dust {z : ℝ} (hz : 0 ≤ z) :
    apRatio (fun x => (1 + x) ^ (3 / 2 : ℝ)) z = 2 * ((1 + z) ^ (3 / 2 : ℝ) - (1 + z)) := by
  have hp : 0 < 1 + z := by linarith
  have e : ∀ x ∈ uIcc 0 z, 1 / (1 + x) ^ (3 / 2 : ℝ) = (1 + x) ^ (-(3 / 2) : ℝ) := fun x hx => by
    rw [uIcc_of_le hz] at hx
    rw [rpow_neg (by linarith [hx.1]), one_div]
  have hi : ∫ x in (0)..z, 1 / (1 + x) ^ (3 / 2 : ℝ) = 2 * (1 - (1 + z) ^ (-(1 / 2) : ℝ)) := by
    rw [integral_congr e, integral_comp_add_left (fun y : ℝ => y ^ (-(3 / 2) : ℝ)) 1,
      integral_rpow (Or.inr ⟨by norm_num, by
        rw [uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
    norm_num
    ring
  rw [apRatio, hi]
  have : (1 + z) ^ (3 / 2 : ℝ) * (1 + z) ^ (-(1 / 2) : ℝ) = 1 + z := by
    rw [← rpow_add hp]; norm_num
  linear_combination (-2) * this

/-- The ratio for expansion at constant speed. -/
theorem apRatio_coasting {z : ℝ} (hz : 0 ≤ z) :
    apRatio (fun x => 1 + x) z = (1 + z) * log (1 + z) := by
  rw [apRatio, integral_comp_add_left (fun y : ℝ => 1 / y) 1, integral_one_div_of_pos
    (by norm_num) (by linarith)]
  norm_num

/-- **The ratio is smallest for matter, among rates that grow at least as fast.** -/
theorem dust_bound {H : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z) (hH : ∀ x ∈ Icc 0 z, 0 < H x)
    (hHi : IntervalIntegrable (fun x => 1 / H x) MeasureTheory.volume 0 z)
    (hw : MonotoneOn (fun x => H x / (1 + x) ^ (3 / 2 : ℝ)) (Icc 0 z)) :
    2 * ((1 + z) ^ (3 / 2 : ℝ) - (1 + z)) ≤ apRatio H z := by
  have hg : ∀ x ∈ Icc 0 z, 0 < (1 + x) ^ (3 / 2 : ℝ) := fun x hx =>
    rpow_pos_of_pos (by linarith [hx.1]) _
  rw [← apRatio_dust hz]
  refine apRatio_ge hz hH hHi hg ?_ fun x hx => ?_
  · exact (continuousOn_const.add continuousOn_id).rpow_const fun x hx => Or.inr (by norm_num)
  · have := hw hx (right_mem_Icc.2 hz) hx.2
    exact (div_le_div_iff₀ (hg x hx) (hg z (right_mem_Icc.2 hz))).1 this

/-- **The ratio of a universe that never accelerates is at least `(1+z)·log(1+z)`.** -/
theorem coasting_bound {H : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z) (hH : ∀ x ∈ Icc 0 z, 0 < H x)
    (hHi : IntervalIntegrable (fun x => 1 / H x) MeasureTheory.volume 0 z)
    (hw : MonotoneOn (fun x => H x / (1 + x)) (Icc 0 z)) :
    (1 + z) * log (1 + z) ≤ apRatio H z := by
  have hg : ∀ x ∈ Icc 0 z, 0 < 1 + x := fun x hx => by linarith [hx.1]
  rw [← apRatio_coasting hz]
  refine apRatio_ge hz hH hHi hg (continuousOn_const.add continuousOn_id) fun x hx => ?_
  exact (div_le_div_iff₀ (hg x hx) (hg z (right_mem_Icc.2 hz))).1
    (hw hx (right_mem_Icc.2 hz) hx.2)

/-- **Matter-like expansion misses the DESI DR2 ratio at `z = 0.934` by more than 15 standard
    errors.** -/
theorem dust_excluded_at_desi {H : ℝ → ℝ} (hH : ∀ x ∈ Icc 0 0.934, 0 < H x)
    (hHi : IntervalIntegrable (fun x => 1 / H x) MeasureTheory.volume 0 0.934)
    (hw : MonotoneOn (fun x => H x / (1 + x) ^ (3 / 2 : ℝ)) (Icc 0 0.934)) :
    1.223 + 15 * 0.019 < apRatio H 0.934 := by
  refine lt_of_lt_of_le ?_ (dust_bound (by norm_num) hH hHi hw)
  have e : ((1 : ℝ) + 0.934) ^ (3 / 2 : ℝ) = √(1.934 ^ 3) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  have : (2.689 : ℝ) < √(1.934 ^ 3) := lt_sqrt_of_sq_lt (by norm_num)
  rw [e]; norm_num at this ⊢; linarith

end SKEFTHawking.AlcockPaczynskiBound
