/-
# The unit partition factor in the Tasaki–Crooks relation

For the forward experiment start in the Gibbs state of the initial Hamiltonian,
measure its energy, evolve by U and measure the final energy. The reverse experiment
starts in the final Gibbs state and evolves by U†. With W equal to final minus initial
energy, the ratio identity for the grouped work masses is

    P_F(W) = (Z₁ / Z₀) exp(β W) P_R(−W).

At nonzero β this factor is exp(β (W − ΔF)), with ΔF = −log(Z₁ / Z₀) / β.
The partition form remains meaningful at β = 0. Diagonality alone does not fix the
initial probabilities or imply the Gibbs identity.

References:
- Talkner-Hänggi, J. Phys. A 40, F569 (2007), arXiv:0705.1252
- Tasaki, "Jarzynski Relations for Quantum Systems and Some Applications,"
  cond-mat/0009244 (2000)
- Phase 6n DR Appendix §5.A item 1
-/
import SKEFTHawking.QuantumCrooks.Setup

namespace SKEFTHawking.QuantumCrooks

/-- Algebraic predicate requiring the unit-factor identity at every β.

For normalized finite Gibbs experiments with inverse evolution, this requires equal
partition functions at every β. The predicate alone supplies no Hamiltonians, unitary
or probability normalization. Existing zero and Gaussian witnesses use this algebraic
meaning. -/
def IsUnitFactorCrooksScheme (MS : MeasurementScheme) : Prop :=
  ∀ β : ℝ, IsCrooksRatio (MS.forward β) (MS.reverse β) β

/-- Compatibility name for the unit-factor identity. This condition alone does not
characterize two-point measurements. -/
def IsTasakiTPMScheme (MS : MeasurementScheme) : Prop :=
  IsUnitFactorCrooksScheme MS

/-- The zero scheme witnesses the algebraic predicate. Its mass vanishes,
so it cannot describe a normalized measurement protocol. -/
theorem trivialScheme_is_TPM : IsTasakiTPMScheme MeasurementScheme.trivial := by
  intro β
  exact isCrooksRatio_zero β

end SKEFTHawking.QuantumCrooks
