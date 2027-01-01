/-
# Emission schemes: entropy functional and rate function

`AnalogHawkingEmissionScheme` bundles two work distributions with horizon detailed balance, an
entropy functional `σ` of the work and a function `I`. Two predicates are defined on it:

  - `monotonicityCompatibleEmission`: `0 ≤ σ(W)` for `W ≥ 0`;
  - `gcCompatibleEmission`: `I` has the Gallavotti-Cohen symmetry `I(-s) - I(s) = s`.

The bundle has no field that relates `σ` to `I`, so neither predicate implies the other
(`monotonicity_gc_independent`), and there is no biconditional between them. What is true is an
implication for measures: a large deviation principle together with the detailed fluctuation
relation forces the zeros of the rate function to lie at nonnegative entropy production, and bounds
the rate from below by `-s`. This is `SKEFTHawking.LDP.HasLDP.nonneg_of_rate_eq_zero` and
`SKEFTHawking.LDP.HasLDP.neg_le_rate` in `EntropyProductionSign.lean`, with the counterexample to
the converse, `SKEFTHawking.LDP.second_law_not_imp_symmetry`.

The schemes in this folder carry the zero distributions, so they say nothing about a measure.

References (cited from memory):
- G. Gallavotti and E. G. D. Cohen, Phys. Rev. Lett. 74, 2694 (1995)
- G. Falasco and M. Esposito, Rev. Mod. Phys. 97, 015002 (2025)
-/
import SKEFTHawking.CrooksAnalogHawking.HorizonDetailedBalance
import SKEFTHawking.CrooksAnalogHawking.GallavottiCohen

namespace SKEFTHawking.CrooksAnalogHawking

open SKEFTHawking.QuantumCrooks

/-- Data of an emission scheme: forward and reverse work distributions with horizon detailed
balance, the entropy functional `σ` of the work, and a real function `I` meant as the rate function
of the entropy production. The structure does not ask `I` to be the rate function of the
distributions, nor relate it to `σ`. -/
structure AnalogHawkingEmissionScheme where
  /-- Forward trajectory work distribution at the analog horizon. -/
  P_F : WorkDistribution
  /-- Reverse trajectory work distribution. -/
  P_R : WorkDistribution
  /-- Entropy-production functional along trajectories. -/
  σ : ℝ → ℝ
  /-- Horizon detailed-balance witness. -/
  satisfies_HDB : HorizonDetailedBalance P_F P_R σ
  /-- The function meant as rate function for entropy production. -/
  I : ℝ → ℝ

/-- The entropy functional is nonnegative on nonnegative work. This is a condition on the function
`σ` only. It is not derived from an effective action, and it does not involve `I`. -/
def monotonicityCompatibleEmission (S : AnalogHawkingEmissionScheme) : Prop :=
  ∀ W : ℝ, 0 ≤ W → 0 ≤ S.σ W

/-- The function `I` of the scheme has the Gallavotti-Cohen symmetry `I(-s) - I(s) = s`. -/
def gcCompatibleEmission (S : AnalogHawkingEmissionScheme) : Prop :=
  GallavottiCohenSymmetry S.I

/-- The scheme with zero distributions, zero entropy functional and zero `I`. It satisfies
`monotonicityCompatibleEmission` and not `gcCompatibleEmission`. -/
noncomputable def trivial_emission_scheme : AnalogHawkingEmissionScheme where
  P_F := WorkDistribution.zero
  P_R := WorkDistribution.zero
  σ := fun _ => 0
  satisfies_HDB := horizonDetailedBalance_zero (fun _ => 0)
  I := fun _ => 0

/-- The zero entropy functional is nonnegative. -/
theorem trivial_emission_scheme_monotonicityCompatible :
    monotonicityCompatibleEmission trivial_emission_scheme :=
  fun _ _ => le_rfl

/-- The function `I ≡ 0` does not have the Gallavotti-Cohen symmetry. -/
theorem trivial_emission_scheme_not_gcCompatible :
    ¬ gcCompatibleEmission trivial_emission_scheme := by
  intro h
  have h1 : (0 : ℝ) - 0 = 1 := h 1
  norm_num at h1

/-- On `trivial_emission_scheme` the first predicate holds and the second fails. -/
theorem stage2_3_partition_substantive :
    monotonicityCompatibleEmission trivial_emission_scheme ∧
    ¬ gcCompatibleEmission trivial_emission_scheme :=
  ⟨trivial_emission_scheme_monotonicityCompatible,
   trivial_emission_scheme_not_gcCompatible⟩

/-- **Neither predicate implies the other.** One scheme is monotone without the Gallavotti-Cohen
symmetry. Another has the symmetry, with the nonnegative function `max (-s) 0`, and the entropy
functional `σ(W) = -W`. So the equivalence of the two predicates is false in general. -/
theorem monotonicity_gc_independent :
    (∃ S, monotonicityCompatibleEmission S ∧ ¬ gcCompatibleEmission S) ∧
      ∃ S, gcCompatibleEmission S ∧ ¬ monotonicityCompatibleEmission S := by
  refine ⟨⟨_, stage2_3_partition_substantive⟩,
    { P_F := WorkDistribution.zero
      P_R := WorkDistribution.zero
      σ := fun W => -W
      satisfies_HDB := horizonDetailedBalance_zero _
      I := fun s => max (-s) 0 }, gallavottiCohen_max_witness, fun h => ?_⟩
  have h1 : (0 : ℝ) ≤ -1 := h 1 zero_le_one
  norm_num at h1

end SKEFTHawking.CrooksAnalogHawking
