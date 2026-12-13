import SKEFTHawking.ChargeResolvedAnomaly
import SKEFTHawking.PinPlusKTPhaseDescent
import SKEFTHawking.PinPlusSpectralResponse
import SKEFTHawking.PinPlusZetaResponse

/-!
# What the signed spectrum would detect on two different carriers

Both lifts of the specified tower give the same sign on eight copies.
Each application below states its own identification hypothesis. Neither of those
identifications follows from the spectral sum. In particular the geometric evaluation
must descend for the actual tethered bordism relation at the stated regularity.
-/

namespace SKEFTHawking.SpectralResponseBridges

open PinPlusSpectralResponse ChargeResolvedAnomaly PinPlusKTPhaseDescent PinPlusZetaResponse
open PinPlusKTAssemblyResiduals PinPlusKTExtension

/-- The zeta expression agrees term by term with the tower used in the Abel calculation
in the absolute convergence region. The sign of the lowest eigenvalue fixes the lift. -/
theorem hasSum_signed_zeta (l : PinPlusSpectralResponse.Lift) {s : ℂ} (hs : 4 < s.re) :
    HasSum (fun n : ℕ ↦ (signedMultiplicity l n : ℂ) / (n + 2 : ℂ) ^ s)
      ((l.firstSign : ℂ) * zetaEta s) := by
  refine ((hasSum_zetaEta hs).mul_left (l.firstSign : ℂ)).congr_fun fun n ↦ ?_
  unfold signedMultiplicity PinPlusSpectralResponse.multiplicity
  push_cast
  ring

/-- At zero the continued value and Abel limit coincide for either lift. -/
theorem zeta_agrees_with_abel (l : PinPlusSpectralResponse.Lift) :
    (l.firstSign : ℂ) * zetaEta 0 = (abelEta l : ℂ) := by
  rw [zetaEta_zero, abelEta_eq]
  push_cast
  ring

/-- Given a match with the response of a single field, either lift forces the
same exact residue rule in the restricted additive singlet model. -/
theorem cancellation_of_spectral_match (w : ℚ → ZMod 16) (hp : Function.Periodic w 4)
    (ν : ℤ) (hw : w 1 = (ν : ZMod 16)) (l : PinPlusSpectralResponse.Lift)
    (hfield : AnomalyPhase.anomalyPhase ν = oneFieldPhase l) (N : ℕ) :
    ChargeResolvedAnomaly.index w N = 0 ↔ (N : ZMod 16) = 3 :=
  (cancellation_iff_eighth_power w hp ν hw).mpr
    (by rw [hfield, oneFieldPhase_pow_eight]) N

/-- A matching bordism invariant would distinguish eight copies from the empty
class. This uses the actual representative, independently of any field matching. -/
theorem nonSplit_of_spectral_match {k : WithTop ℕ∞} (P : SmoothPhase k)
    (l : PinPlusSpectralResponse.Lift) (hrp : P.eval rp4Rep = oneFieldPhase l) : KTNonSplit (residualProvK k) :=
  P.ktNonSplit (by rw [hrp, oneFieldPhase_pow_eight])

/-- The spectral value cannot come from the Brown grade alone if the evaluation
obeys the descent laws. -/
theorem spectral_match_excludes_brown {k : WithTop ℕ∞} (P : SmoothPhase k)
    (l : PinPlusSpectralResponse.Lift) (hrp : P.eval rp4Rep = oneFieldPhase l) (f : ZMod 8 → ℂ) :
    ¬ ∀ p : PinPlusKTPhaseDescent.Rep k, P.eval p =
      f (PinPlusCharPairData.charPairBrown (residualProvK k)
      (T2TangentialBordism.T2DataBordismGrp.mk
        (PinPlusCharPairData.pinPlusCharPairData (residualProvK k)) p)) := by
  intro hf
  have h := P.pow_eight_eq_one_of_brown f hf
  rw [hrp, oneFieldPhase_pow_eight] at h
  norm_num at h

end SKEFTHawking.SpectralResponseBridges
