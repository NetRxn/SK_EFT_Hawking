import SKEFTHawking.IntegralBockstein
import SKEFTHawking.RP4BocksteinAssembly

namespace SKEFTHawking.RP4IntegralBockstein

open SKEFTHawking.IntegralBockstein
open SKEFTHawking.SingularCohomologyInt (redH)
open SKEFTHawking.RP4PointSet SKEFTHawking.RP4CohomologyLadder
open SKEFTHawking.RP4BocksteinAssembly SKEFTHawking.RP4CupLadder

/-- The canonical x² does lift: its explicit witness is the integral
Bockstein of x, not merely the vanishing of Sq1(x²). -/
theorem xpow_two_lift :
    redH (TopCat.of RP4) 2 (betaZ (TopCat.of RP4) 1 (xpow 1)) = xpow 2 := by
  rw [redH_betaZ, SingularBockstein.Sq1_on_H1, ← xpow_two_eq_cupH]

/-- The canonical x³ does not lift, because its obstruction reduces
to the already-verified nonzero x⁴. -/
theorem xpow_three_no_lift :
    ¬ ∃ y : IH (TopCat.of RP4) 3, redH (TopCat.of RP4) 3 y = xpow 3 := by
  rintro ⟨y, hy⟩
  have hz := Sq1_redH_zero (X := TopCat.of RP4) (n := 2) y
  rw [hy, Sq1_xpow_three] at hz
  exact xpow_ne_zero (by decide : 4 ≤ 4) hz

theorem betaZ_xpow_three_ne_zero :
    betaZ (TopCat.of RP4) 3 (xpow 3) ≠ 0 := by
  intro h
  exact xpow_three_no_lift ((betaZ_eq_zero_iff (xpow 3)).mp h)

end SKEFTHawking.RP4IntegralBockstein
