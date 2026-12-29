/-
# Phase 6n Wave 2b (QCrooks-α) — Setup

The shared interface describes a work distribution by a nonnegative function of work.
A measurement scheme assigns forward and reverse distributions to each inverse temperature.
For finite Gibbs measurements, the unit-factor Crooks identity specializes the general
relation to experiments with equal initial and final partition functions.

References:
- Talkner-Hänggi 2007, J. Phys. A 40, F569, arXiv:0705.1252 (Tasaki-Crooks)
- Phase 6n DR Appendix §5 (G10-QCrooks-α track structure;
  Lit-Search/_Exploratory/Appendix- Re-assessment of Deferred Tracks for SK_EFT_Hawking Phase 6n+.md)
- temporary/working-docs/phase6n/wave_2b_QCrooks_stage1.md
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

namespace SKEFTHawking.QuantumCrooks

/-- A nonnegative function of work. For a finite experiment, `P W` is the sum of the
probabilities of all outcomes with work `W`. For a continuous model it can instead denote
a density. The structure alone imposes neither normalization nor a reference measure. -/
structure WorkDistribution where
  /-- The value at work `W` in the chosen convention. -/
  P : ℝ → ℝ
  /-- Non-negativity: `0 ≤ P W` for every work value. -/
  nonneg : ∀ W : ℝ, 0 ≤ P W

/-- The zero function has zero total mass. -/
noncomputable def WorkDistribution.zero : WorkDistribution where
  P := fun _ => 0
  nonneg := fun _ => le_refl 0

/-- Crooks identity with unit partition factor.

For a finite Gibbs two-point measurement of work, the general factor multiplying
`P_R(-W)` is `(Z₁ / Z₀) * exp(β * W)`. This predicate describes the equal-partition
case for that protocol. It also applies to abstract functions without a Gibbs model. -/
def IsCrooksRatio (P_F P_R : WorkDistribution) (β : ℝ) : Prop :=
  ∀ W : ℝ, P_F.P W = Real.exp (β * W) * P_R.P (-W)

/-- The zero functions satisfy the algebraic identity for every β.
This witness has zero total mass. -/
theorem isCrooksRatio_zero (β : ℝ) :
    IsCrooksRatio WorkDistribution.zero WorkDistribution.zero β := by
  intro W
  simp [WorkDistribution.zero]

/-- Reversing the roles preserves the unit-factor identity. For a general
Gibbs work relation, reversal also replaces the partition ratio by its reciprocal. -/
theorem IsCrooksRatio.symm {P_F P_R : WorkDistribution} {β : ℝ}
    (h : IsCrooksRatio P_F P_R β) : IsCrooksRatio P_R P_F β := by
  intro W
  -- Apply h at -W: P_F.P (-W) = exp(β · -W) · P_R.P (-(-W)) = exp(-β·W) · P_R.P W
  have h_neg : P_F.P (-W) = Real.exp (β * -W) * P_R.P W := by
    have := h (-W); rwa [neg_neg] at this
  -- Goal: P_R.P W = exp(β·W) · P_F.P (-W)
  rw [h_neg, ← mul_assoc]
  -- Goal: P_R.P W = (exp(β·W) · exp(-β·W)) · P_R.P W
  have hexp_one : Real.exp (β * W) * Real.exp (β * -W) = 1 := by
    rw [← Real.exp_add, show β * W + β * -W = 0 by ring, Real.exp_zero]
  rw [hexp_one, one_mul]

/-- The unit-factor identity is symmetric in the two functions. -/
theorem IsCrooksRatio.iff_symm {P_F P_R : WorkDistribution} {β : ℝ} :
    IsCrooksRatio P_F P_R β ↔ IsCrooksRatio P_R P_F β :=
  ⟨IsCrooksRatio.symm, IsCrooksRatio.symm⟩

/-- A family of forward and reverse work distributions indexed by inverse temperature.
A concrete protocol must supply the input states, dynamics and measurement rule. -/
structure MeasurementScheme where
  /-- Forward work distribution at inverse temperature `β`. -/
  forward : ℝ → WorkDistribution
  /-- Reverse work distribution at inverse temperature `β`. -/
  reverse : ℝ → WorkDistribution

/-- A scheme returning the zero function in both directions for every `β`. -/
noncomputable def MeasurementScheme.trivial : MeasurementScheme where
  forward := fun _ => WorkDistribution.zero
  reverse := fun _ => WorkDistribution.zero

end SKEFTHawking.QuantumCrooks
