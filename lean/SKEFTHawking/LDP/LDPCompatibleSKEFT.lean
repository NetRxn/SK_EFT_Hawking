import Mathlib
import SKEFTHawking.LDP.Varadhan
import SKEFTHawking.LDP.Contraction
import SKEFTHawking.LDP.Sanov
import SKEFTHawking.CrooksAnalogHawking.LDPLinearResponse

/-!
# Phase 6o Wave 3b.LDP-β.3: the class `LDPCompatibleSKEFT`

`LDPCompatibleSKEFT β I` collects the work-form symmetry `IsLDPRateFunction β I` and regularity
conditions on `I`, at fixed auxiliary functions. It says that `I` is continuous, that `I 0 = 0` and
that `I(w) - I(-w) = -β w`. It contains no measure and no large deviation bound, and it does not say
that `I` is the rate function of a family of measures. For `β ≠ 0` a differentiable member is not
one: see `IsLDPRateFunction.not_exists_rate_eq` in `SKEFTHawking.LDP.FluctuationSymmetry`.

The instance is `linearResponseRateFunctionCentered`, a Gaussian rate function minus its value at
`0`.

Statements about actual measures are elsewhere: the principle is `HasLDP`
(`SKEFTHawking.LDP.Principle`), Cramér's theorem is `hasLDP_cramer`
(`SKEFTHawking.LDP.CramerTheorem`), the symmetry for a rate function in the sense of `HasLDP` is
`HasLDP.gallavottiCohen` (`SKEFTHawking.LDP.FluctuationSymmetry`), and its case of measured work is
`workRate_symm` (`SKEFTHawking.LDP.MeasuredWorkSymmetry`).

## References

- Phase 6n Wave 2c.5c+ `IsLDPRateFunction` typeclass at
  `lean/SKEFTHawking/CrooksAnalogHawking/LDPLinearResponse.lean` §7.
- Phase 6n Wave 2a Glorioso-Liu axiomatic substrate.
- Appendix DR §2.D Wave 6n.LDP-β.
-/

noncomputable section

namespace SKEFTHawking.LDP

open SKEFTHawking.CrooksAnalogHawking

/-- The centered linear-response Gaussian function is continuous. -/
theorem linearResponseRateFunctionCentered_continuous
    (β σ_sq : ℝ) : Continuous (linearResponseRateFunctionCentered β σ_sq) := by
  unfold linearResponseRateFunctionCentered linearResponseRateFunction
  fun_prop

/-- The symmetry `IsLDPRateFunction β I` together with four regularity predicates on `I`.

The four `*Compatible` fields are evaluated at the zero function (and, for the contraction field, at
the same `I` twice). Given `ldpRateFn` they add only that `I` is continuous. None of them is a
statement about probabilities; in particular `cramerCompatible` uses the zero function in place of a
moment generating function, which it never is (`not_exists_mgf_eq_zero`). -/
class LDPCompatibleSKEFT (β : ℝ) (I : ℝ → ℝ) : Prop where
  ldpRateFn : IsLDPRateFunction β I
  cramerCompatible : IsCramerIIDUpperBound (fun _ => 0) I
  sanovCompatible : IsFiniteAlphabetSanov 2 (fun _ => 0) I
  contractionCompatible : IsContractionPrinciple I I (fun _ => 0)
  varadhanCompatible : IsVaradhanUpperBound I (fun _ => 0)

/-- The centered linear-response Gaussian function is a member of the class: it has the symmetry, is
continuous and vanishes at `0`. -/
instance linearResponseRateFunctionCentered_isLDPCompatibleSKEFT
    (β σ_sq : ℝ) [Fact (σ_sq ≠ 0)] :
    LDPCompatibleSKEFT β (linearResponseRateFunctionCentered β σ_sq) where
  ldpRateFn := inferInstance
  cramerCompatible :=
    ⟨linearResponseRateFunctionCentered_continuous β σ_sq,
     linearResponseRateFunctionCentered_zero β σ_sq,
     continuous_const,
     zero_le_one⟩
  sanovCompatible :=
    ⟨by norm_num,
     linearResponseRateFunctionCentered_continuous β σ_sq,
     linearResponseRateFunctionCentered_zero β σ_sq,
     continuous_const,
     rfl⟩
  contractionCompatible :=
    ⟨fun _ => le_refl _,
     linearResponseRateFunctionCentered_zero β σ_sq,
     linearResponseRateFunctionCentered_continuous β σ_sq,
     linearResponseRateFunctionCentered_continuous β σ_sq,
     continuous_const⟩
  varadhanCompatible :=
    ⟨linearResponseRateFunctionCentered_continuous β σ_sq,
     continuous_const,
     linearResponseRateFunctionCentered_zero β σ_sq,
     rfl⟩

/-- The same membership as a theorem, under the name used for the closure of the wave. -/
theorem wave_3b_ldp_overall_closure (β σ_sq : ℝ) [Fact (σ_sq ≠ 0)] :
    LDPCompatibleSKEFT β (linearResponseRateFunctionCentered β σ_sq) :=
  inferInstance

end SKEFTHawking.LDP
