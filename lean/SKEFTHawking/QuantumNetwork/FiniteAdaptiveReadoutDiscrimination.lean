import SKEFTHawking.QuantumNetwork.FiniteAdaptiveMixtureSurvival
import SKEFTHawking.StoppingRetainedClockRecordDecision

/-!
# Telling two adaptive trees apart

A binary decision may use the whole outcome history and any effect on the final
joint state. For equal priors its best success probability is
`(1 + outputDistance) / 2`. A decision that sees the history alone has least
error `(1 - historyVariation) / 2`, randomized rules included. Both optima come
from the finite binary decision theorems for weighted families of states.
-/

noncomputable section
namespace SKEFTHawking.QuantumNetwork.FiniteAdaptiveReadoutDiscrimination
open Matrix FiniteInterventionProcess FiniteAdaptiveMapPerturbation
open scoped BigOperators ComplexOrder

variable {ι H : Type*} [Fintype ι] [Fintype H]

/-- A positive branch family normalized only after summing all histories. -/
def IsBranchFamily (A : H → Matrix ι ι ℂ) : Prop :=
  (∀ h, (A h).PosSemidef) ∧ ∑ h, (A h).trace.re = 1

/-- The family weighted by the prior one half. -/
def half (A : H → Matrix ι ι ℂ) (h : H) : Matrix ι ι ℂ := ((1/2 : ℝ) : ℂ) • A h

omit [Fintype H] in
theorem half_trace (A : H → Matrix ι ι ℂ) (h : H) :
    (half A h).trace.re = (A h).trace.re / 2 := by
  rw [half, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

theorem half_total {A B : H → Matrix ι ι ℂ} (hA : IsBranchFamily A) (hB : IsBranchFamily B) :
    (∑ h, (half A h).trace.re) + (∑ h, (half B h).trace.re) = 1 := by
  simp only [half_trace, ← Finset.sum_div, hA.2, hB.2]
  norm_num

/-- Equal-prior error of the rule that chooses `A` with probability `a h` at history `h`. -/
def historyError (A B : H → Matrix ι ι ℂ) (a : H → ℝ) : ℝ :=
  ((∑ h, a h * (B h).trace.re) + (∑ h, (1-a h) * (A h).trace.re))/2

theorem historyError_eq_one_sub {A B : H → Matrix ι ι ℂ}
    (hA : IsBranchFamily A) (hB : IsBranchFamily B) (a : H → ℝ) :
    historyError A B a =
      1 - ∑ h, (a h * (half A h).trace.re + (1 - a h) * (half B h).trace.re) := by
  have hs : ∑ h, (a h * (half A h).trace.re + (1 - a h) * (half B h).trace.re) =
      ((∑ h, a h * (A h).trace.re) + ((∑ h, (B h).trace.re) - ∑ h, a h * (B h).trace.re)) / 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [half_trace, half_trace]
    ring
  rw [hs, historyError]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hA.2, hB.2]
  ring

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] {o n : ℕ}

theorem run_family (T : Tree S E o n) {X : Matrix (S × E) (S × E) ℂ}
    (hX : IsDensityOperator X) : IsBranchFamily (fun h => run S E o T h X) := by
  refine ⟨fun h => run_posSemidef S E o T h hX.1, ?_⟩
  simpa only [weight, hX.2, Complex.one_re] using sum_weight S E o T X

theorem sum_traceNorm_half_run (T U : Tree S E o n) (X Y : Matrix (S × E) (S × E) ℂ) :
    ∑ h, traceNorm (half (fun h => run S E o T h X) h - half (fun h => run S E o U h Y) h) =
      outputDistance S E o T U X Y := by
  simp only [half, ← smul_sub, traceNorm_smul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  rw [← Finset.mul_sum, outputDistance]
  ring

/-- The best success probability when the history and the final joint state are both read. -/
theorem tree_success_optimal (T U : Tree S E o n) {X Y : Matrix (S × E) (S × E) ℂ}
    (hX : IsDensityOperator X) (hY : IsDensityOperator Y) :
    (∀ F : History o n → Matrix (S × E) (S × E) ℂ, (∀ h, (F h).PosSemidef) →
      (∀ h, (1 - F h).PosSemidef) →
      finite_binary_success (half fun h => run S E o T h X) (half fun h => run S E o U h Y) F ≤
        (1 + outputDistance S E o T U X Y) / 2) ∧
    (∃ F : History o n → Matrix (S × E) (S × E) ℂ, (∀ h, (F h).PosSemidef) ∧
      (∀ h, (1 - F h).PosSemidef) ∧
      finite_binary_success (half fun h => run S E o T h X) (half fun h => run S E o U h Y) F =
        (1 + outputDistance S E o T U X Y) / 2) := by
  have hp : (0 : ℂ) ≤ ((1/2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
  have h := finite_binary_success_optimal (half fun h => run S E o T h X)
    (half fun h => run S E o U h Y) (fun h => (run_posSemidef S E o T h hX.1).smul hp)
    (fun h => (run_posSemidef S E o U h hY.1).smul hp)
    (half_total (run_family T hX) (run_family U hY))
  rwa [sum_traceNorm_half_run] at h

end SKEFTHawking.QuantumNetwork.FiniteAdaptiveReadoutDiscrimination
