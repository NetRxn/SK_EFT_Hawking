/-
The rate function of the rare-event tails is LDP-compatible.

`linearResponseRateFunctionCentered_is_ldp_certified`: for `σ² > 0` the function
`linearResponseRateFunctionCentered β σ²`, which is `linearResponseRateFunction β σ²` shifted by the
constant `I(0)`, is a member of `LDPCompatibleSKEFT`: up to a constant it is the good rate function
of measures that satisfy the detailed fluctuation relation.

`fdt_rare_event_tail_is_ldp_certified`: away from the mean that the fluctuation-dissipation theorem
fixes, this function is strictly above `-β²σ²/8`. This is `fdt_rare_event_tail` after the shift:
`-β²σ²/8` is `-I(0)`.

Sources (from memory): A. Dembo and O. Zeitouni, Large Deviations Techniques and Applications,
2nd ed., Springer 1998; the Gallavotti-Cohen symmetry in the form of
`CrooksAnalogHawking.WFormGallavottiCohen`.
-/

import Mathlib
import SKEFTHawking.QuantumNetwork.FDTNoiseFloor
import SKEFTHawking.LDP.LDPCompatibleSKEFT

set_option autoImplicit false

namespace SKEFTHawking.QuantumNetwork

open SKEFTHawking.CrooksAnalogHawking SKEFTHawking.LDP

/-- The constant the centering removes: `I(0) = β²σ²/8` for the FDT-pinned
Gaussian rate function. Isolated as its own lemma because it is what makes the
floor in the bridge theorem a specific number rather than "some constant". -/
theorem linearResponseRateFunction_at_zero (β σ_sq : ℝ) (hσ : σ_sq ≠ 0) :
    linearResponseRateFunction β σ_sq 0 = β ^ 2 * σ_sq / 8 := by
  unfold linearResponseRateFunction
  field_simp
  ring

/-- **Half one of the consumption claim: the centered rate function is exactly what
I3's LDP layer certifies.**

The class `LDPCompatibleSKEFT` says that the function plus a constant is the rate
function of probability measures that satisfy the detailed fluctuation relation at
`β`. Here the measures are the laws of means of independent Gaussian works of mean
`β σ² / 2` and variance `σ²`. Positivity of `σ²` is necessary as well as
sufficient: see `ldpCompatibleSKEFT_centered_iff`.

The statement is separate from the tail bound below because it does not involve the
point `W`. -/
theorem linearResponseRateFunctionCentered_is_ldp_certified
    (β : ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    LDPCompatibleSKEFT β (linearResponseRateFunctionCentered β σ_sq) :=
  (ldpCompatibleSKEFT_centered_iff β hσ.ne').2 hσ

/-- **Half two, and the substantive one: D9's rare-event tail, transported.**

Off the FDT-pinned mean the centered rate function is bounded strictly below by
`-β²σ²/8`. This is `fdt_rare_event_tail` carried across the centering that makes
the function LDP-admissible, and it uses both hypotheses. -/
theorem fdt_rare_event_tail_is_ldp_certified
    {β σ_sq W : ℝ} (hσ : 0 < σ_sq) (hW : W ≠ β * σ_sq / 2) :
    -(β ^ 2 * σ_sq / 8) < linearResponseRateFunctionCentered β σ_sq W := by
  have htail : 0 < linearResponseRateFunction β σ_sq W := fdt_rare_event_tail hσ hW
  have hzero : linearResponseRateFunction β σ_sq 0 = β ^ 2 * σ_sq / 8 :=
    linearResponseRateFunction_at_zero β σ_sq (ne_of_gt hσ)
  unfold linearResponseRateFunctionCentered
  rw [hzero]
  linarith

/-- Non-vacuity, at an operating point where every number in the statement is
NONZERO.

⚠️ The witness was `β = 0, σ² = 1, W = 1`. There the FDT-pinned mean `βσ²/2` is
`0`, the centering constant `β²σ²/8` is `0`, and the floor is `0` — every
quantity the theorem is *about* vanished, and nothing distinguished it from
`0 < I(1)`. At `β = 2, σ² = 1, W = 0` the mean is `1`, so `W ≠ βσ²/2` is a real
side condition, and the floor is `-1/2`: a wrong centering constant breaks it. -/
theorem fdt_rare_event_tail_is_ldp_certified_witness :
    -((2 : ℝ) ^ 2 * (1 : ℝ) / 8) < linearResponseRateFunctionCentered 2 1 0 :=
  fdt_rare_event_tail_is_ldp_certified (by norm_num) (by norm_num)

/-- The certification half at the same nonzero operating point. -/
theorem linearResponseRateFunctionCentered_is_ldp_certified_witness :
    LDPCompatibleSKEFT 2 (linearResponseRateFunctionCentered 2 1) :=
  linearResponseRateFunctionCentered_is_ldp_certified 2 (by norm_num)

end SKEFTHawking.QuantumNetwork
