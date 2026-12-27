import SKEFTHawking.FiniteStrategySchedule
import SKEFTHawking.FiniteQubitPauliProcess

/-! A qubit strategy with feedback. The first Pauli intervention is followed by a slice of
reset and dephasing chosen from its outcome, and then by a second Pauli intervention. The
state with weights `16/25` and `9/25` is left unchanged by the strategy exactly when the
two outcomes of `Z` choose slices with the same scalar on the centered retained sector, the
two outcomes of `X` choose slices with the same scalar on the dephased sector, and likewise
the two outcomes of `Y`. Feedback on the measured axis alone therefore keeps the state, and
feedback on the sign of an outcome does not unless the doses agree; a rule that acts only
after `Z+` is given as an instance. For a stationary feedback rule the reflected strategy
with a slice in the gap has a positive semidefinite kernel of chronological weights, and
with a slice of twice the duration the reconstructed space has dimension four. -/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace SKEFTHawking.FiniteQubitPauliHistory
open FinitePositiveKernel FiniteKMSGeometry FiniteDephasingSchedule FiniteHistoryEffects
open FiniteReflectedProcess FiniteStrategyReflection
open QuantumNetwork QuantumNetwork.FiniteInterventionProcess

/-- The entries of the action of a schedule on a qubit observable: the deviation of each
diagonal entry from the expectation is scaled by the scalar of the centered retained
sector and the off-diagonal entries are scaled by the scalar of the dephased sector. -/
theorem qubit_observable_apply (s : Schedule) (a b c d : ℂ) :
    observable qubitDephasing s !![a, b; c, d] =
      !![(16/25 * a + 9/25 * d) + (alpha s : ℂ) * (a - (16/25 * a + 9/25 * d)),
          (beta s : ℂ) * b;
        (beta s : ℂ) * c,
          (16/25 * a + 9/25 * d) + (alpha s : ℂ) * (d - (16/25 * a + 9/25 * d))] := by
  rw [observable, Dephasing.heisenberg_apply, expectation_apply, qubitRoot_rho]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitDephasing, diagonalDephasing, diagonalPart_apply, Matrix.trace_fin_two]

/-- The sum of the six Pauli branches on a qubit observable: the diagonal moves two thirds
of the way to the expectation and the off-diagonal entries are scaled by `8/25`. -/
theorem sum_pauliBranch_apply (a b c d : ℂ) :
    ∑ k, pauliBranch k !![a, b; c, d] =
      !![(2 * (16/25 * a + 9/25 * d) + a) / 3, 8/25 * b;
        8/25 * c, (2 * (16/25 * a + 9/25 * d) + d) / 3] := by
  simp only [Fin.sum_univ_six, pauliBranch, measurePrepare_apply, pauliEffect_weight]
  simp only [Root.Gamma_apply, qubitRoot_R, pauliEffect_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two]
  · ring
  · linear_combination (-(4/25) * b + (4/25) * c) * Complex.I_sq
  · linear_combination ((4/25) * b - (4/25) * c) * Complex.I_sq
  · ring

/-- The strategy with feedback: a Pauli intervention, then the slice chosen from its
outcome, then a second Pauli intervention. -/
def pauliStrategy (r : Fin 6 → Slice) : Tree (Fin 2) Unit 6 2 :=
  strategyTree pauliProcess fun a => Policy.cons (r a) fun _ => Policy.nil

/-- The effect of a history of the strategy: the branch of the first outcome applied to
the action of its slice on the effect of the second outcome. -/
theorem pauliStrategy_effect (r : Fin 6 → Slice) (a b : Fin 6) :
    effect (pauliStrategy r) ((a, b, ()) : History 6 2) =
      pauliBranch a (observable qubitDephasing [r a] (pauliEffect b)) := by
  refine (effect_strategyTree pauliProcess _ a _).trans ?_
  change pauliProcess.branch a (pauliProcess.gap (r a) (pauliProcess.branch b 1)) = _
  rw [pauliProcess_gap, pauliProcess_branch, pauliProcess_branch, pauliBranch_one]

/-- The sum over the first outcomes of the action of the chosen slice on the first effect:
the identity plus the differences of the sector scalars between the two signs of each
axis. -/
theorem sum_observable_pauliEffect (r : Fin 6 → Slice) :
    ∑ a, observable qubitDephasing [r a] (pauliEffect a) =
      !![1 + 3/25 * ((alpha [r 4] : ℂ) - alpha [r 5]),
          ((beta [r 0] : ℂ) - beta [r 1]) / 6 - Complex.I * ((beta [r 2] : ℂ) - beta [r 3]) / 6;
        ((beta [r 0] : ℂ) - beta [r 1]) / 6 + Complex.I * ((beta [r 2] : ℂ) - beta [r 3]) / 6,
          1 - 16/75 * ((alpha [r 4] : ℂ) - alpha [r 5])] := by
  simp only [Fin.sum_univ_six, pauliEffect_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, qubit_observable_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The strategy leaves the state unchanged exactly when the two outcomes of `Z` choose
slices with the same scalar on the centered retained sector, the two outcomes of `X`
choose slices with the same scalar on the dephased sector, and so do the two outcomes of
`Y`. -/
theorem pauliStrategy_stationary_iff (r : Fin 6 → Slice) :
    Stationary qubitRoot (pauliStrategy r) ↔
      alpha [r 4] = alpha [r 5] ∧ beta [r 0] = beta [r 1] ∧ beta [r 2] = beta [r 3] := by
  rw [pauliStrategy, stationary_strategyTree_one_iff]
  simp only [pauliProcess_branch, pauliProcess_gap, pauliBranch_one]
  rw [sum_observable_pauliEffect, sum_pauliBranch_apply]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.isValue, zero_ne_one,
      one_ne_zero, not_false_eq_true] at h00 h01 h10
    have ha : ((alpha [r 4] : ℂ) - alpha [r 5]) = 0 := by linear_combination 25 * h00
    have hx : ((beta [r 0] : ℂ) - beta [r 1]) = 0 := by
      linear_combination (75/8 : ℂ) * h01 + (75/8 : ℂ) * h10
    have hy : ((beta [r 2] : ℂ) - beta [r 3]) = 0 := by
      linear_combination (75/8 : ℂ) * Complex.I * h01 - (75/8 : ℂ) * Complex.I * h10 +
        ((beta [r 2] : ℂ) - beta [r 3]) * Complex.I_sq
    exact ⟨Complex.ofReal_injective (sub_eq_zero.mp ha),
      Complex.ofReal_injective (sub_eq_zero.mp hx), Complex.ofReal_injective (sub_eq_zero.mp hy)⟩
  · rintro ⟨ha, hx, hy⟩
    rw [ha, hx, hy]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- In terms of the rates: the strategy leaves the state unchanged exactly when the reset
doses after the two outcomes of `Z` agree, and the total doses of reset and dephasing
after the two outcomes of `X` agree, and likewise for `Y`. -/
theorem pauliStrategy_stationary_iff_dose (r : Fin 6 → Slice) :
    Stationary qubitRoot (pauliStrategy r) ↔
      (r 4).gamma * (r 4).duration = (r 5).gamma * (r 5).duration ∧
      ((r 0).gamma + (r 0).eta) * (r 0).duration =
        ((r 1).gamma + (r 1).eta) * (r 1).duration ∧
      ((r 2).gamma + (r 2).eta) * (r 2).duration =
        ((r 3).gamma + (r 3).eta) * (r 3).duration := by
  rw [pauliStrategy_stationary_iff]
  simp only [alpha_singleton, beta_singleton, Real.exp_eq_exp, neg_mul, neg_inj]

/-- Feedback that depends on the measured axis alone leaves the state unchanged. -/
theorem pauliStrategy_stationary_of_axis (r : Fin 6 → Slice)
    (hr : ∀ k, r (pauliOpposite k) = r k) : Stationary qubitRoot (pauliStrategy r) := by
  rw [pauliStrategy_stationary_iff]
  have h0 : r 1 = r 0 := hr 0
  have h2 : r 3 = r 2 := hr 2
  have h4 : r 5 = r 4 := hr 4
  rw [h0, h2, h4]
  exact ⟨rfl, rfl, rfl⟩

/-- Feedback on the sign of the `Z` outcome alone leaves the state unchanged exactly when
the two slices have the same scalar on the centered retained sector. -/
theorem pauliStrategy_stationary_update_iff (s t : Slice) :
    Stationary qubitRoot (pauliStrategy (Function.update (fun _ => s) 4 t)) ↔
      alpha [t] = alpha [s] := by
  rw [pauliStrategy_stationary_iff]
  simp [Function.update]

/-- A feedback rule on the sign that does not keep the state: one unit of reset and
dephasing rate for the time `log 2` after the outcome `Z+`, and a slice of zero duration
after every other outcome. -/
theorem pauliStrategy_not_stationary :
    ¬ Stationary qubitRoot (pauliStrategy
      (Function.update (fun _ => (⟨0, 0, 0, le_rfl, le_rfl, le_rfl⟩ : Slice)) 4 logTwoSlice)) := by
  rw [pauliStrategy_stationary_update_iff, logTwo_coefficients.1, alpha_singleton]
  norm_num

/-- The effect of seeing `Z+` twice: the effect of `Z+` scaled by `(16 + 9 α) / 75`, where
`α` is the scalar of the centered retained sector of the slice chosen after `Z+`. -/
theorem pauliStrategy_effect_zz (r : Fin 6 → Slice) :
    effect (pauliStrategy r) ((4, 4, ()) : History 6 2) =
      ((16 + 9 * (alpha [r 4] : ℂ)) / 75) • pauliEffect 4 := by
  rw [pauliStrategy_effect, pauliEffect_eq]
  simp only [Matrix.cons_val, qubit_observable_apply, pauliBranch, measurePrepare_apply,
    pauliEffect_weight]
  simp only [Root.Gamma_apply, qubitRoot_R, pauliEffect_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two]
  ring

section Kernel

variable (r : Fin 6 → Slice) (hr : Stationary qubitRoot (pauliStrategy r))

/-- The effects of the complete histories of the strategy span all observables. -/
theorem span_pauliStrategy :
    Submodule.span ℂ (Set.range (effect (pauliStrategy r))) = ⊤ :=
  span_effect_strategyTree pauliProcess _ span_pauliBranch_one

/-- For a stationary feedback rule the kernel of chronological weights of the reflected
strategy is positive semidefinite for every slice in the gap. -/
theorem pauliStrategy_kernel_posSemidef (c : Slice) :
    (sliceKernel qubitSignature ![16/25, 9/25] _ _ (pauliStrategy r) (by norm_num) hr
      c).PosSemidef :=
  sliceKernel_posSemidef _ _ _ _ _ _ _ c

/-- For a stationary feedback rule and a slice of twice the duration in the gap, the space
reconstructed from the chronological weights of the reflected strategy has dimension
four. -/
theorem finrank_pauliStrategy (c : Slice) :
    Module.finrank ℂ (Space
      (sliceKernel qubitSignature ![16/25, 9/25] _ _ (pauliStrategy r) (by norm_num) hr c.twice)
      (sliceKernel_posSemidef _ _ _ _ _ _ _ c.twice)) = 4 :=
  (finrank_sliceKernel qubitSignature ![16/25, 9/25] _ _ (pauliStrategy r) _ hr c
    (span_pauliStrategy r)).trans (by simp)

end Kernel

end SKEFTHawking.FiniteQubitPauliHistory
