import SKEFTHawking.QuantumNetwork.FiniteAdaptiveReadoutDiscrimination
import SKEFTHawking.QuantumNetwork.FiniteBinaryOptimumStability

/-!
# Readout of adaptive trees under noise

Replacing both trees and both inputs changes the best success probability by at
most the mean of the two output distances. The layer bounds and the survival
bound then give explicit budgets. The same holds for a score read from the
history alone, with the history variation in place of the output distance.
-/

noncomputable section
namespace SKEFTHawking.QuantumNetwork.FiniteAdaptiveReadoutRobustness
open Matrix FiniteInterventionProcess FiniteAdaptiveMapPerturbation FiniteAdaptiveMixtureSurvival
open FiniteAdaptiveReadoutDiscrimination
open scoped BigOperators ComplexOrder

variable {ι H : Type*} [Fintype ι] [Fintype H]

/-- Variation of the trace-weight law of the histories. -/
def familyHistoryVariation (A B : H → Matrix ι ι ℂ) : ℝ :=
  (∑ h, |(A h).trace.re - (B h).trace.re|) / 2

/-- The least error of any rule, randomized or not, that reads the history alone. -/
theorem historyError_isLeast {A B : H → Matrix ι ι ℂ}
    (hA : IsBranchFamily A) (hB : IsBranchFamily B) :
    IsLeast {x : ℝ | ∃ a : H → ℝ, (∀ h, a h ∈ Set.Icc (0 : ℝ) 1) ∧
      historyError A B a = x} ((1 - familyHistoryVariation A B) / 2) := by
  have hv : (∑ h, |(half A h).trace.re - (half B h).trace.re|) = familyHistoryVariation A B := by
    simp only [half_trace, ← sub_div, abs_div, abs_two, ← Finset.sum_div, familyHistoryVariation]
  have ht := half_total hA hB
  constructor
  · obtain ⟨d, hd⟩ := (finite_binary_record_success_optimal (half A) (half B) ht).2
    refine ⟨fun h => if d h then 1 else 0, fun h => by dsimp only; split <;> norm_num, ?_⟩
    rw [historyError_eq_one_sub hA hB]
    have he : (∑ h, ((if d h then (1 : ℝ) else 0) * (half A h).trace.re +
        (1 - if d h then (1 : ℝ) else 0) * (half B h).trace.re)) =
        finite_binary_record_success (half A) (half B) d := by
      refine Finset.sum_congr rfl fun h _ => ?_
      cases d h <;> simp
    rw [he, hd, hv]
    ring
  · rintro x ⟨a, ha, rfl⟩
    have h := finite_binary_randomized_record_success_le (half A) (half B) ht a
      (fun h => (ha h).1) (fun h => (ha h).2)
    rw [hv] at h
    rw [historyError_eq_one_sub hA hB]
    linarith

/-- Any score in `[0,1]` read from the history moves by at most the history variation. -/
theorem classical_observable_difference {A B : H → Matrix ι ι ℂ}
    (hA : IsBranchFamily A) (hB : IsBranchFamily B)
    (a : H → ℝ) (ha : ∀ h, a h ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ h, a h * (A h).trace.re) - (∑ h, a h * (B h).trace.re)| ≤
      familyHistoryVariation A B := by
  have h₁ := (historyError_isLeast hA hB).2 ⟨a, ha, rfl⟩
  have h₂ := (historyError_isLeast hA hB).2
    ⟨fun h => 1 - a h, fun h => ⟨sub_nonneg.mpr (ha h).2, sub_le_self _ (ha h).1⟩, rfl⟩
  simp only [historyError, sub_mul, one_mul, Finset.sum_sub_distrib, hA.2, hB.2, sub_sub_cancel]
    at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] {o n : ℕ}

theorem tree_familyHistoryVariation (T U : Tree S E o n) (X Y : Matrix (S × E) (S × E) ℂ) :
    familyHistoryVariation (fun h => run S E o T h X) (fun h => run S E o U h Y) =
      historyVariation S E o T U X Y := rfl

theorem tree_history_isLeast (T U : Tree S E o n) {X Y : Matrix (S × E) (S × E) ℂ}
    (hX : IsDensityOperator X) (hY : IsDensityOperator Y) :
    IsLeast {x : ℝ | ∃ a : History o n → ℝ, (∀ h, a h ∈ Set.Icc (0 : ℝ) 1) ∧
      historyError (fun h => run S E o T h X) (fun h => run S E o U h Y) a = x}
      ((1 - historyVariation S E o T U X Y)/2) := by
  simpa only [tree_familyHistoryVariation] using
    historyError_isLeast (run_family T hX) (run_family U hY)

/-- The success probability of a fixed readout moves by at most the output distance. -/
theorem tree_effect_score_difference (T U : Tree S E o n) {X Y : Matrix (S × E) (S × E) ℂ}
    (hX : IsDensityOperator X) (hY : IsDensityOperator Y)
    (F : History o n → Matrix (S × E) (S × E) ℂ) (hF : ∀ h, IsBinaryPOVM (F h)) :
    |(∑ h, (F h * run S E o T h X).trace.re) - (∑ h, (F h * run S E o U h Y).trace.re)| ≤
      outputDistance S E o T U X Y := by
  have h := finite_effect_score_abs_le_half (fun h => run S E o T h X - run S E o U h Y) F
    (fun h => (run_hermitian S E o T h hX.1.isHermitian).sub
      (run_hermitian S E o U h hY.1.isHermitian)) (fun h => (hF h).1) (fun h => (hF h).2)
    (by simp only [Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib,
      (run_family T hX).2, (run_family U hY).2, sub_self])
  simpa only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib,
    Matrix.trace_mul_comm (run S E o _ _ _),
    outputDistance] using h

/-- Changing both trees and both inputs moves the optimum by at most the mean change. -/
theorem tree_optimum_stability (T T' U U' : Tree S E o n)
    (X X' Y Y' : Matrix (S × E) (S × E) ℂ) :
    |(1 + outputDistance S E o T U X Y) / 2 - (1 + outputDistance S E o T' U' X' Y') / 2| ≤
      (outputDistance S E o T T' X X' + outputDistance S E o U U' Y Y') / 2 := by
  have h := finite_binary_optimum_abs_sub_le (half fun h => run S E o T h X)
    (half fun h => run S E o U h Y) (half fun h => run S E o T' h X')
    (half fun h => run S E o U' h Y')
  rwa [Finset.sum_add_distrib, sum_traceNorm_half_run, sum_traceNorm_half_run,
    sum_traceNorm_half_run, sum_traceNorm_half_run] at h

/-- Budget from one error per layer of each tree. -/
theorem tree_optimum_layer_budget {T T' U U' : Tree S E o n} {es fs : List ℝ}
    (hT : PairedErrors S E o T T' es) (hU : PairedErrors S E o U U' fs)
    {X X' Y Y' : Matrix (S × E) (S × E) ℂ}
    (hX : IsDensityOperator X) (hX' : IsDensityOperator X')
    (hY : IsDensityOperator Y) (hY' : IsDensityOperator Y') :
    |(1 + outputDistance S E o T U X Y) / 2 - (1 + outputDistance S E o T' U' X' Y') / 2| ≤
      (min 1 (traceDist X X' + es.sum) + min 1 (traceDist Y Y' + fs.sum)) / 2 :=
  (tree_optimum_stability T T' U U' X X' Y Y').trans
    (div_le_div_of_nonneg_right (add_le_add (pairedErrors_capped S E o hT hX hX')
      (pairedErrors_capped S E o hU hY hY')) (by norm_num))

/-- Budget from independent evolution and readout noise at each layer. -/
theorem tree_optimum_survival_budget {T T' U U' : Tree S E o n} {rs ts : List NoiseRates}
    (hT : PairedMixture S E o T T' rs) (hU : PairedMixture S E o U U' ts)
    {X X' Y Y' : Matrix (S × E) (S × E) ℂ}
    (hX : IsDensityOperator X) (hX' : IsDensityOperator X')
    (hY : IsDensityOperator Y) (hY' : IsDensityOperator Y') :
    |(1 + outputDistance S E o T U X Y) / 2 - (1 + outputDistance S E o T' U' X' Y') / 2| ≤
      ((survival rs * traceDist X X' + 1 - survival rs) +
        (survival ts * traceDist Y Y' + 1 - survival ts)) / 2 :=
  (tree_optimum_stability T T' U U' X X' Y Y').trans
    (div_le_div_of_nonneg_right (add_le_add (pairedMixture_changed_input S E o hT hX hX')
      (pairedMixture_changed_input S E o hU hY hY')) (by norm_num))

/-- No readout tells an ideal tree from its noisy version better than survival allows. -/
theorem noisy_tree_success_le {T U : Tree S E o n} {rs : List NoiseRates}
    (h : PairedMixture S E o T U rs) {X : Matrix (S × E) (S × E) ℂ} (hX : IsDensityOperator X)
    (F : History o n → Matrix (S × E) (S × E) ℂ) (hF : ∀ h, (F h).PosSemidef)
    (hF' : ∀ h, (1 - F h).PosSemidef) :
    finite_binary_success (half fun h => run S E o T h X) (half fun h => run S E o U h X) F ≤
      1 - survival rs / 2 := by
  have h₁ := (tree_success_optimal T U hX hX).1 F hF hF'
  have h₂ := pairedMixture_identical_input S E o h hX
  linarith

/-- The noisy feedback family attains that limit at every depth. -/
theorem noisy_feedback_success_attained (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    ∃ F : History 2 (m+1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (∀ h, (F h).PosSemidef) ∧ (∀ h, (1 - F h).PosSemidef) ∧
      finite_binary_success (half fun h => run (Fin 2) (Fin 2) 2 (idealFeedback m) h correlatedInput)
        (half fun h => run (Fin 2) (Fin 2) 2 (noisyFeedback p hp hp1 m) h correlatedInput) F =
        1 - (1-p)^m / 2 := by
  obtain ⟨F, h₁, h₂, h₃⟩ := (tree_success_optimal (idealFeedback m) (noisyFeedback p hp hp1 m)
    correlatedInput_density correlatedInput_density).2
  refine ⟨F, h₁, h₂, h₃.trans ?_⟩
  rw [(noisyFeedback_exact p hp hp1 m).1]
  ring

/-- A history score moves by at most the input change plus the layer errors. -/
theorem tree_score_layer_budget {T T' : Tree S E o n} {es : List ℝ}
    (hT : PairedErrors S E o T T' es) {X X' : Matrix (S × E) (S × E) ℂ}
    (hX : IsDensityOperator X) (hX' : IsDensityOperator X')
    (a : History o n → ℝ) (ha : ∀ h, a h ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ h, a h * weight S E o T h X) - (∑ h, a h * weight S E o T' h X')| ≤
      min 1 (traceDist X X' + es.sum) :=
  (classical_observable_difference (run_family T hX) (run_family T' hX') a ha).trans
    (pairedErrors_history_capped S E o hT hX hX')

end SKEFTHawking.QuantumNetwork.FiniteAdaptiveReadoutRobustness
