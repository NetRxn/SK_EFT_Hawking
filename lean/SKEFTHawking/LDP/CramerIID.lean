import Mathlib

/-!
# A regularity predicate for a pair of functions

`IsCramerIIDUpperBound mgf I` says that `I` and `mgf` are continuous, `I 0 = 0` and `mgf 0 ≤ 1`. It
contains no random variable and no bound on a probability, and it does not say that `I` is the
Legendre transform of `log mgf`. No other module uses it. The name is
kept because a paper draft cites it.

The predicate neither implies nor follows from Cramér's theorem:

* the pair of zero functions satisfies it (`cramerIID_subGaussian_witness`), while the zero function
  is the moment generating function of no probability law (`not_exists_mgf_eq_zero`);
* the rate of a fair coin is `∞` outside `[0, 1]` and is not `0` at `0`.

Cramér's upper bound is `cramer_upper` and `cramer_limsup` in `SKEFTHawking.LDP.Principle`; the full
theorem is `hasLDP_cramer` in `SKEFTHawking.LDP.CramerTheorem`.
-/

noncomputable section

namespace SKEFTHawking.LDP

/-- `I` and `mgf` are continuous, `I 0 = 0` and `mgf 0 ≤ 1`. Despite the name, this is not a bound
on probabilities: for Cramér's upper bound see `cramer_upper` and `cramer_limsup`. -/
def IsCramerIIDUpperBound (mgf I : ℝ → ℝ) : Prop :=
  Continuous I ∧ I 0 = 0 ∧ Continuous mgf ∧ mgf 0 ≤ 1

/-- The pair of zero functions satisfies the predicate. It describes no random variable: see
`not_exists_mgf_eq_zero`. -/
theorem cramerIID_subGaussian_witness :
    IsCramerIIDUpperBound (fun _ => 0) (fun _ => 0) :=
  ⟨continuous_const, rfl, continuous_const, zero_le_one⟩

/-- The same statement, under the name used for the closure of the wave. -/
theorem wave_3b_ldp_alpha_1_cramerIID_closure :
    IsCramerIIDUpperBound (fun _ => 0) (fun _ => 0) :=
  cramerIID_subGaussian_witness

/-- The zero function is the moment generating function of no probability law, since a moment
generating function is `1` at `0`. So `IsCramerIIDUpperBound` holds for pairs that come from no
random variable. -/
theorem not_exists_mgf_eq_zero :
    ¬ ∃ ν : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure ν ∧
      ProbabilityTheory.mgf id ν = fun _ => 0 := by
  rintro ⟨ν, hν, h⟩
  have h0 := congr_fun h 0
  simp at h0

end SKEFTHawking.LDP
