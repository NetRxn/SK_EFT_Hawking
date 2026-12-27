import SKEFTHawking.QuantumNetwork.FiniteAdaptiveReadoutRobustness
import SKEFTHawking.StoppingRetainedClockRobustness

/-!
# Binary readout of two branch families

Two hypotheses each produce a family of unnormalized branch states indexed by an outcome
history. A readout rule assigns to every history an effect on the final state and decides
for the first hypothesis on that effect. With equal priors the error of a rule is
`(1 - advantage) / 2`, the advantage is at most the branch distance, and the bound is
attained, so the least error is `(1 - branchDistance) / 2`. Rules that read the history
alone are the scalar effects. A linear map applied to every branch moves the advantage to
the dual effects and, when it preserves positivity and the trace, does not increase the
branch distance. A rule whose advantage reaches the branch distance has the least error.
When the branch differences of a second pair are a nonnegative multiple `c` of those of the
first, the least error of the second pair is `(1 - c * branchDistance) / 2`. For two
adaptive trees the branch distance is the output distance. With a single history the error
is the binary error of one effect and the branch distance is the trace distance.

A rule may also apply an instrument to the final state and decide by a set of its outcomes.
Its error is that of the effects of the decision sets, so instruments with any number of
outcomes, the same number at every history, do not go below the same least error, and
instruments with two outcomes attain it.
-/

noncomputable section
namespace SKEFTHawking.QuantumNetwork.FiniteFamilyReadout
open Matrix FiniteInterventionProcess FiniteAdaptiveMapPerturbation
open FiniteAdaptiveReadoutDiscrimination FiniteAdaptiveReadoutRobustness
open scoped BigOperators ComplexOrder

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [Fintype H]

/-- Half the summed trace norm of the branch differences. -/
def branchDistance (A B : H → Matrix ι ι ℂ) : ℝ := (∑ h, traceNorm (A h - B h)) / 2

/-- The summed score of the effects `F` on the branch differences. -/
def advantage (A B F : H → Matrix ι ι ℂ) : ℝ := ∑ h, ((A h - B h) * F h).trace.re

/-- Equal-prior error of the rule that reads the effect `F h` at history `h` and decides
for `A` on it. -/
def readoutError (A B F : H → Matrix ι ι ℂ) : ℝ :=
  ((∑ h, (B h * F h).trace.re) + ∑ h, (A h * (1 - F h)).trace.re) / 2

/-- The branch distance is nonnegative. -/
theorem branchDistance_nonneg (A B : H → Matrix ι ι ℂ) : 0 ≤ branchDistance A B :=
  div_nonneg (Finset.sum_nonneg fun _ _ => traceNorm_nonneg _) zero_le_two

/-- The branch distance does not depend on the order of the two families. -/
theorem branchDistance_comm (A B : H → Matrix ι ι ℂ) :
    branchDistance A B = branchDistance B A := by
  have h (h : H) : traceNorm (A h - B h) = traceNorm (B h - A h) := by
    rw [← traceNorm_neg, neg_sub]
  simp only [branchDistance, h]

/-- A family is at branch distance zero from itself. -/
theorem branchDistance_self (A : H → Matrix ι ι ℂ) : branchDistance A A = 0 := by
  simp [branchDistance]

/-- The error is `(1 - advantage) / 2` once the traces of the first family sum to one. -/
theorem readoutError_eq {A : H → Matrix ι ι ℂ} (hA : ∑ h, (A h).trace.re = 1)
    (B F : H → Matrix ι ι ℂ) : readoutError A B F = (1 - advantage A B F) / 2 := by
  simp only [readoutError, advantage, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib, hA]
  ring

/-- When the branch differences are Hermitian and their traces sum to zero, the advantage
of any family of effects is at most the branch distance. -/
theorem abs_advantage_le {A B F : H → Matrix ι ι ℂ} (hZ : ∀ h, (A h - B h).IsHermitian)
    (ht : ∑ h, (A h - B h).trace.re = 0) (hF : ∀ h, IsBinaryPOVM (F h)) :
    |advantage A B F| ≤ branchDistance A B :=
  finite_effect_score_abs_le_half (fun h => A h - B h) F hZ (fun h => (hF h).1)
    (fun h => (hF h).2) ht

/-- When the branch differences are Hermitian and their traces sum to zero, some family of
effects attains the branch distance. -/
theorem exists_advantage_eq {A B : H → Matrix ι ι ℂ} (hZ : ∀ h, (A h - B h).IsHermitian)
    (ht : ∑ h, (A h - B h).trace.re = 0) :
    ∃ F : H → Matrix ι ι ℂ, (∀ h, IsBinaryPOVM (F h)) ∧
      advantage A B F = branchDistance A B := by
  obtain ⟨F, hF, hI, h⟩ := finite_effect_score_attains_half (fun h => A h - B h) hZ ht
  exact ⟨F, fun h => ⟨hF h, hI h⟩, h⟩

omit [DecidableEq ι] in
/-- The differences of two branch families are Hermitian. -/
theorem sub_isHermitian {A B : H → Matrix ι ι ℂ} (hA : IsBranchFamily A)
    (hB : IsBranchFamily B) (h : H) : (A h - B h).IsHermitian :=
  (hA.1 h).isHermitian.sub (hB.1 h).isHermitian

omit [DecidableEq ι] in
/-- The traces of the differences of two branch families sum to zero. -/
theorem sum_trace_sub {A B : H → Matrix ι ι ℂ} (hA : IsBranchFamily A)
    (hB : IsBranchFamily B) : ∑ h, (A h - B h).trace.re = 0 := by
  simp only [Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib, hA.2, hB.2, sub_self]

/-- When the branch differences are Hermitian, the traces of the first family sum to one
and the traces of the differences sum to zero, no rule has error below
`(1 - branchDistance) / 2`. -/
theorem readoutError_ge_of_isHermitian {A B F : H → Matrix ι ι ℂ}
    (hZ : ∀ h, (A h - B h).IsHermitian) (hA : ∑ h, (A h).trace.re = 1)
    (ht : ∑ h, (A h - B h).trace.re = 0) (hF : ∀ h, IsBinaryPOVM (F h)) :
    (1 - branchDistance A B) / 2 ≤ readoutError A B F := by
  have h := abs_advantage_le hZ ht hF
  rw [readoutError_eq hA]
  linarith [le_abs_self (advantage A B F)]

/-- Under the same three conditions, Hermitian differences, traces of the first family
summing to one and traces of the differences summing to zero, the least error over all
rules that read the history and the final state is `(1 - branchDistance) / 2`. -/
theorem readoutError_isLeast_of_isHermitian {A B : H → Matrix ι ι ℂ}
    (hZ : ∀ h, (A h - B h).IsHermitian) (hA : ∑ h, (A h).trace.re = 1)
    (ht : ∑ h, (A h - B h).trace.re = 0) :
    IsLeast {x : ℝ | ∃ F : H → Matrix ι ι ℂ, (∀ h, IsBinaryPOVM (F h)) ∧
      readoutError A B F = x} ((1 - branchDistance A B) / 2) := by
  constructor
  · obtain ⟨F, hF, h⟩ := exists_advantage_eq hZ ht
    exact ⟨F, hF, by rw [readoutError_eq hA, h]⟩
  · rintro x ⟨F, hF, rfl⟩
    exact readoutError_ge_of_isHermitian hZ hA ht hF

/-- For two branch families no rule has error below `(1 - branchDistance) / 2`. -/
theorem readoutError_ge {A B F : H → Matrix ι ι ℂ} (hA : IsBranchFamily A)
    (hB : IsBranchFamily B) (hF : ∀ h, IsBinaryPOVM (F h)) :
    (1 - branchDistance A B) / 2 ≤ readoutError A B F :=
  readoutError_ge_of_isHermitian (sub_isHermitian hA hB) hA.2 (sum_trace_sub hA hB) hF

/-- For two branch families the least error over all rules that read the history and the
final state is `(1 - branchDistance) / 2`. -/
theorem readoutError_isLeast {A B : H → Matrix ι ι ℂ} (hA : IsBranchFamily A)
    (hB : IsBranchFamily B) :
    IsLeast {x : ℝ | ∃ F : H → Matrix ι ι ℂ, (∀ h, IsBinaryPOVM (F h)) ∧
      readoutError A B F = x} ((1 - branchDistance A B) / 2) :=
  readoutError_isLeast_of_isHermitian (sub_isHermitian hA hB) hA.2 (sum_trace_sub hA hB)

/-- Two branch families are at branch distance at most one. -/
theorem branchDistance_le_one {A B : H → Matrix ι ι ℂ} (hA : IsBranchFamily A)
    (hB : IsBranchFamily B) : branchDistance A B ≤ 1 := by
  have h : ∑ h, traceNorm (A h - B h) ≤ ∑ h, ((A h).trace.re + (B h).trace.re) :=
    Finset.sum_le_sum fun h _ => by
      simpa only [traceNorm_posSemidef (hA.1 h), traceNorm_posSemidef (hB.1 h)] using
        traceNorm_sub_le (A h) (B h)
  rw [Finset.sum_add_distrib, hA.2, hB.2] at h
  unfold branchDistance
  linarith

/-- When the branch differences are Hermitian, the traces of the first family sum to one
and the traces of the differences sum to zero, a rule whose advantage reaches the branch
distance attains it and has the least error among all rules. -/
theorem isLeast_of_le_advantage {A B F : H → Matrix ι ι ℂ}
    (hZ : ∀ h, (A h - B h).IsHermitian) (hA : ∑ h, (A h).trace.re = 1)
    (ht : ∑ h, (A h - B h).trace.re = 0) (hF : ∀ h, IsBinaryPOVM (F h))
    (h : branchDistance A B ≤ advantage A B F) :
    advantage A B F = branchDistance A B ∧
      IsLeast {x : ℝ | ∃ G : H → Matrix ι ι ℂ, (∀ h, IsBinaryPOVM (G h)) ∧
        readoutError A B G = x} (readoutError A B F) := by
  have hle := (le_abs_self _).trans (abs_advantage_le hZ ht hF)
  have heq := le_antisymm hle h
  refine ⟨heq, ?_⟩
  rw [readoutError_eq hA, heq]
  exact readoutError_isLeast_of_isHermitian hZ hA ht

/-- Branch families that some rule tells apart without error are at branch distance one. -/
theorem branchDistance_eq_one_of_advantage {A B F : H → Matrix ι ι ℂ}
    (hA : IsBranchFamily A) (hB : IsBranchFamily B) (hF : ∀ h, IsBinaryPOVM (F h))
    (h : advantage A B F = 1) : branchDistance A B = 1 := by
  have hle := abs_advantage_le (sub_isHermitian hA hB) (sum_trace_sub hA hB) hF
  rw [h, abs_one] at hle
  exact le_antisymm (branchDistance_le_one hA hB) hle

/-- For two families whose traces sum to two in total, the error of a rule is one minus
the equal-prior success of the same rule on the two families at half weight. -/
theorem readoutError_eq_one_sub_success {A B : H → Matrix ι ι ℂ}
    (hAB : (∑ h, (A h).trace.re) + ∑ h, (B h).trace.re = 2) (F : H → Matrix ι ι ℂ) :
    readoutError A B F = 1 - finite_binary_success (half A) (half B) F := by
  simp only [readoutError, finite_binary_success, half, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
    Complex.sub_re, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- With a single history the error is the average error of the one effect. -/
theorem readoutError_unit (ρ σ E : Matrix ι ι ℂ) :
    readoutError (fun _ : Unit => ρ) (fun _ => σ) (fun _ => E) = povmAvgError ρ σ E := by
  simp [readoutError, povmAvgError, Matrix.trace_mul_comm E, Matrix.trace_mul_comm (1 - E)]

/-- With a single history the branch distance is the trace distance. -/
theorem branchDistance_unit (ρ σ : Matrix ι ι ℂ) :
    branchDistance (fun _ : Unit => ρ) (fun _ => σ) = traceDist ρ σ := by
  simp [branchDistance, traceDist]
  ring

/-- A rule that reads the history alone is the rule of scalar effects. -/
theorem readoutError_smul_one (A B : H → Matrix ι ι ℂ) (a : H → ℝ) :
    readoutError A B (fun h => (a h : ℂ) • (1 : Matrix ι ι ℂ)) = historyError A B a := by
  have h1 (h : H) : (1 : Matrix ι ι ℂ) - (a h : ℂ) • (1 : Matrix ι ι ℂ) =
      ((1 - a h : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  simp only [readoutError, historyError, h1, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- A rule that reads the history alone, with values in the unit interval, is one of the
rules that read the history and the final state. -/
theorem historyError_mem (A B : H → Matrix ι ι ℂ) {a : H → ℝ}
    (ha : ∀ h, a h ∈ Set.Icc (0 : ℝ) 1) :
    historyError A B a ∈ {x : ℝ | ∃ F : H → Matrix ι ι ℂ, (∀ h, IsBinaryPOVM (F h)) ∧
      readoutError A B F = x} :=
  ⟨fun h => (a h : ℂ) • 1, fun h => isBinaryPOVM_smul_one (ha h), readoutError_smul_one A B a⟩

/-- The history variation is at most the branch distance. -/
theorem familyHistoryVariation_le_branchDistance (A B : H → Matrix ι ι ℂ) :
    familyHistoryVariation A B ≤ branchDistance A B := by
  unfold familyHistoryVariation branchDistance
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => ?_) zero_le_two
  rw [← Complex.sub_re, ← Matrix.trace_sub, abs_le]
  constructor
  · have := re_trace_le_traceNorm (-(A h - B h))
    rw [traceNorm_neg, Matrix.trace_neg, Complex.neg_re] at this
    linarith
  · exact re_trace_le_traceNorm _

omit [DecidableEq ι] in
/-- Families with the same law of histories cannot be told apart by the history: every
rule that reads the history alone has error one half. -/
theorem historyError_of_same_law {A B : H → Matrix ι ι ℂ} (hA : ∑ h, (A h).trace.re = 1)
    (hlaw : ∀ h, (A h).trace.re = (B h).trace.re) (a : H → ℝ) :
    historyError A B a = 1 / 2 := by
  simp only [historyError, ← hlaw, ← Finset.sum_add_distrib, ← add_mul, add_sub_cancel,
    one_mul, hA]

omit [DecidableEq ι] in
/-- The advantage of one fixed effect read at every history depends only on the summed
states. -/
theorem advantage_const (A B : H → Matrix ι ι ℂ) (F : Matrix ι ι ℂ) :
    advantage A B (fun _ => F) = (((∑ h, A h) - ∑ h, B h) * F).trace.re := by
  simp only [advantage, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
    Finset.sum_sub_distrib]

/-- Families with the same summed state cannot be told apart by a rule that ignores the
history: every fixed effect has error one half. -/
theorem readoutError_const {A B : H → Matrix ι ι ℂ} (hA : ∑ h, (A h).trace.re = 1)
    (hsum : ∑ h, A h = ∑ h, B h) (F : Matrix ι ι ℂ) :
    readoutError A B (fun _ => F) = 1 / 2 := by
  rw [readoutError_eq hA, advantage_const, hsum, sub_self, Matrix.zero_mul, Matrix.trace_zero,
    Complex.zero_re, sub_zero]

/-- When the history variation equals the branch distance, a rule that reads the history
alone attains the least error of all rules. -/
theorem exists_history_rule_of_variation_eq {A B : H → Matrix ι ι ℂ} (hA : IsBranchFamily A)
    (hB : IsBranchFamily B) (hv : familyHistoryVariation A B = branchDistance A B) :
    ∃ a : H → ℝ, (∀ h, a h ∈ Set.Icc (0 : ℝ) 1) ∧
      historyError A B a = (1 - branchDistance A B) / 2 := by
  obtain ⟨a, ha, h⟩ := (historyError_isLeast hA hB).1
  exact ⟨a, ha, by rw [h, hv]⟩

section Instrument
variable {o : ℕ}

/-- The effects of a set of outcomes and of its complement sum to the identity. -/
theorem one_sub_eventEffect (I : FiniteInstrument ι o) (D : Finset (Fin o)) :
    1 - I.eventEffect D = I.eventEffect Dᶜ := by
  rw [sub_eq_iff_eq_add', ← I.normalized]
  exact (Finset.sum_add_sum_compl D _).symm

/-- Equal-prior error of the rule that applies the instrument `I h` to the final state at
history `h` and decides for `A` when the outcome lies in `D h`. -/
def instrumentError (A B : H → Matrix ι ι ℂ) (I : H → FiniteInstrument ι o)
    (D : H → Finset (Fin o)) : ℝ :=
  ((∑ h, ∑ a ∈ D h, (I h).weight a (B h)) + ∑ h, ∑ a ∈ (D h)ᶜ, (I h).weight a (A h)) / 2

/-- The error of a readout by instruments is the error of the effects of its decision
sets. -/
theorem instrumentError_eq_readoutError (A B : H → Matrix ι ι ℂ)
    (I : H → FiniteInstrument ι o) (D : H → Finset (Fin o)) :
    instrumentError A B I D = readoutError A B fun h => (I h).eventEffect (D h) := by
  simp only [instrumentError, readoutError, one_sub_eventEffect,
    FiniteInstrument.sum_weight_eq_eventEffect, binaryOutcomeProb,
    Matrix.trace_mul_comm (FiniteInstrument.eventEffect _ _)]

/-- For two branch families no readout by instruments, with any number of outcomes, the same
at every history, and any decision sets, has error below `(1 - branchDistance) / 2`. -/
theorem instrumentError_ge {A B : H → Matrix ι ι ℂ} (hA : IsBranchFamily A)
    (hB : IsBranchFamily B) (I : H → FiniteInstrument ι o) (D : H → Finset (Fin o)) :
    (1 - branchDistance A B) / 2 ≤ instrumentError A B I D := by
  rw [instrumentError_eq_readoutError]
  exact readoutError_ge hA hB fun h => (I h).eventEffect_binaryPOVM (D h)

/-- An instrument with two outcomes whose outcome `0` has the effect `E`: its Kraus
operators are the square roots of `E` and of `1 - E`. -/
def effectInstrument (E : Matrix ι ι ℂ) (hE : IsBinaryPOVM E) : FiniteInstrument ι 2 where
  count := 1
  operators a _ := if a = 0 then psdSqrt hE.1 else psdSqrt hE.2
  normalized := by
    simp [Fin.sum_univ_two, (psdSqrt_isHermitian _).eq, psdSqrt_mul_self]

/-- Every effect of a binary measurement is the effect of an outcome of an instrument. -/
theorem eventEffect_effectInstrument (E : Matrix ι ι ℂ) (hE : IsBinaryPOVM E) :
    (effectInstrument E hE).eventEffect {0} = E := by
  have h (k : Fin (effectInstrument E hE).count) :
      (effectInstrument E hE).operators 0 k = psdSqrt hE.1 := by simp [effectInstrument]
  have hc : (effectInstrument E hE).count = 1 := rfl
  simp only [FiniteInstrument.eventEffect, Finset.sum_singleton, h,
    (psdSqrt_isHermitian _).eq, psdSqrt_mul_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, hc, one_nsmul]

/-- Every rule of effects is a readout by instruments with the same error. -/
theorem instrumentError_effectInstrument (A B : H → Matrix ι ι ℂ) {F : H → Matrix ι ι ℂ}
    (hF : ∀ h, IsBinaryPOVM (F h)) :
    instrumentError A B (fun h => effectInstrument (F h) (hF h)) (fun _ => {0}) =
      readoutError A B F := by
  simp only [instrumentError_eq_readoutError, eventEffect_effectInstrument]

/-- For two branch families the least error over all readouts by instruments with two
outcomes, one of them deciding for the first family, is `(1 - branchDistance) / 2`. By
`instrumentError_ge` more outcomes do not lower it. -/
theorem instrumentError_isLeast {A B : H → Matrix ι ι ℂ} (hA : IsBranchFamily A)
    (hB : IsBranchFamily B) :
    IsLeast {x : ℝ | ∃ I : H → FiniteInstrument ι 2, instrumentError A B I (fun _ => {0}) = x}
      ((1 - branchDistance A B) / 2) := by
  constructor
  · obtain ⟨F, hF, h⟩ := (readoutError_isLeast hA hB).1
    exact ⟨fun k => effectInstrument (F k) (hF k),
      (instrumentError_effectInstrument A B hF).trans h⟩
  · rintro x ⟨I, rfl⟩
    exact instrumentError_ge hA hB I _

/-- A readout by instruments whose decision ignores the outcome, deciding for `A` on every
outcome at the histories in `C` and on none elsewhere, has the error of the rule that reads the
history alone. -/
theorem instrumentError_of_history [DecidableEq H] (A B : H → Matrix ι ι ℂ)
    (I : H → FiniteInstrument ι o) (C : Finset H) :
    instrumentError A B I (fun h => if h ∈ C then Finset.univ else ∅) =
      historyError A B fun h => if h ∈ C then 1 else 0 := by
  rw [instrumentError, historyError]
  congr 2 <;> refine Finset.sum_congr rfl fun h _ => ?_ <;>
    by_cases hh : h ∈ C <;> simp [hh, FiniteInstrument.sum_weight]

end Instrument

section Map

omit [DecidableEq ι] in
/-- A state map `Φ` with trace dual `Ψ`, in the convention
`tr (F * Φ X) = tr (Ψ F * X)` of a reversible pair, moves the advantage to the dual
effects. -/
theorem advantage_map (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hdual : ∀ F X, (F * Φ X).trace = (Ψ F * X).trace) (A B F : H → Matrix ι ι ℂ) :
    advantage (fun h => Φ (A h)) (fun h => Φ (B h)) F = advantage A B fun h => Ψ (F h) := by
  have h (X G : Matrix ι ι ℂ) : (Φ X * G).trace = (X * Ψ G).trace := by
    rw [Matrix.trace_mul_comm, hdual, Matrix.trace_mul_comm]
  simp only [advantage, ← map_sub, h]

/-- A linear map that preserves positivity and the trace does not increase the branch
distance of two families with Hermitian differences. -/
theorem branchDistance_map_le (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hpos : ∀ X, X.PosSemidef → (Φ X).PosSemidef) (htr : ∀ X, (Φ X).trace = X.trace)
    {A B : H → Matrix ι ι ℂ} (hZ : ∀ h, (A h - B h).IsHermitian) :
    branchDistance (fun h => Φ (A h)) (fun h => Φ (B h)) ≤ branchDistance A B := by
  unfold branchDistance
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => ?_) zero_le_two
  rw [← map_sub]
  exact traceNorm_map_le Φ hpos htr (hZ h)

omit [DecidableEq ι] in
/-- A map that preserves positivity and the trace sends branch families to branch
families. -/
theorem isBranchFamily_map (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hpos : ∀ X, X.PosSemidef → (Φ X).PosSemidef) (htr : ∀ X, (Φ X).trace = X.trace)
    {A : H → Matrix ι ι ℂ} (hA : IsBranchFamily A) : IsBranchFamily fun h => Φ (A h) :=
  ⟨fun h => hpos _ (hA.1 h), by simpa only [htr] using hA.2⟩

omit [DecidableEq ι] in
/-- A trace-preserving map keeps the law of histories, so it keeps the error of every rule
that reads the history alone. -/
theorem historyError_map (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (htr : ∀ X, (Φ X).trace = X.trace) (A B : H → Matrix ι ι ℂ) (a : H → ℝ) :
    historyError (fun h => Φ (A h)) (fun h => Φ (B h)) a = historyError A B a := by
  simp only [historyError, htr]

end Map

section Retained

/-- Scaling every branch difference by a nonnegative factor scales the branch distance. -/
theorem branchDistance_of_sub_eq_smul {A B A' B' : H → Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ h, A' h - B' h = (c : ℂ) • (A h - B h)) :
    branchDistance A' B' = c * branchDistance A B := by
  simp only [branchDistance, h, traceNorm_smul_nonneg hc, ← Finset.mul_sum, mul_div_assoc]

omit [DecidableEq ι] in
/-- Scaling every branch difference by a real factor scales the advantage of every rule. -/
theorem advantage_of_sub_eq_smul {A B A' B' : H → Matrix ι ι ℂ} {c : ℝ}
    (h : ∀ h, A' h - B' h = (c : ℂ) • (A h - B h)) (F : H → Matrix ι ι ℂ) :
    advantage A' B' F = c * advantage A B F := by
  simp only [advantage, h, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, ← Finset.mul_sum]

/-- The differences of `A` and `B` are Hermitian and their traces sum to zero. When every
branch difference of a second pair is `c` times that of `A` and `B`, with `0 ≤ c`, and the
traces of `A'` sum to one, the branch distance and the advantage of every rule scale by
`c` and the least error of the second pair is `(1 - c * branchDistance A B) / 2`. Neither
pair need be positive. -/
theorem isLeast_of_sub_eq_smul {A B A' B' : H → Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hZ : ∀ h, (A h - B h).IsHermitian) (ht : ∑ h, (A h - B h).trace.re = 0)
    (hA' : ∑ h, (A' h).trace.re = 1)
    (h : ∀ h, A' h - B' h = (c : ℂ) • (A h - B h)) :
    branchDistance A' B' = c * branchDistance A B ∧
      (∀ F, advantage A' B' F = c * advantage A B F) ∧
      IsLeast {x : ℝ | ∃ G : H → Matrix ι ι ℂ, (∀ h, IsBinaryPOVM (G h)) ∧
        readoutError A' B' G = x} ((1 - c * branchDistance A B) / 2) := by
  refine ⟨branchDistance_of_sub_eq_smul hc h, advantage_of_sub_eq_smul h, ?_⟩
  rw [← branchDistance_of_sub_eq_smul hc h]
  refine readoutError_isLeast_of_isHermitian (fun k => ?_) hA' ?_
  · rw [h k, Matrix.IsHermitian, Matrix.conjTranspose_smul, (hZ k).eq, Complex.star_def,
      Complex.conj_ofReal]
  · simp only [h, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← Finset.mul_sum,
      ht, mul_zero]

/-- Retained advantage. The rule `F` attains the branch distance of `A` and `B`. A second
pair of branch families has branch distance at most `c` times the first and gives `F`
exactly `c` times its advantage. Then the second branch distance is `c` times the first,
`F` has the least error among all rules for the second pair, and that error is
`(1 - c * branchDistance A B) / 2`. -/
theorem isLeast_of_retained_advantage {A B A' B' F : H → Matrix ι ι ℂ} {c : ℝ}
    (hA' : IsBranchFamily A') (hB' : IsBranchFamily B') (hF : ∀ h, IsBinaryPOVM (F h))
    (hopt : advantage A B F = branchDistance A B)
    (hle : branchDistance A' B' ≤ c * branchDistance A B)
    (hadv : advantage A' B' F = c * advantage A B F) :
    branchDistance A' B' = c * branchDistance A B ∧
      readoutError A' B' F = (1 - c * branchDistance A B) / 2 ∧
      IsLeast {x : ℝ | ∃ G : H → Matrix ι ι ℂ, (∀ h, IsBinaryPOVM (G h)) ∧
        readoutError A' B' G = x} ((1 - c * branchDistance A B) / 2) := by
  obtain ⟨h1, h2⟩ := isLeast_of_le_advantage (sub_isHermitian hA' hB') hA'.2
    (sum_trace_sub hA' hB') hF (by rw [hadv, hopt]; exact hle)
  have he : readoutError A' B' F = (1 - c * branchDistance A B) / 2 := by
    rw [readoutError_eq hA'.2, hadv, hopt]
  rw [hadv, hopt] at h1
  exact ⟨h1.symm, he, he ▸ h2⟩

end Retained

section Tree

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] {o n : ℕ}

/-- The branch distance of the families of two trees is their output distance. -/
theorem branchDistance_run (T U : Tree S E o n) (X Y : Matrix (S × E) (S × E) ℂ) :
    branchDistance (fun h => run S E o T h X) (fun h => run S E o U h Y) =
      outputDistance S E o T U X Y := rfl

/-- The least error of telling two trees apart when the history and the final joint state
are both read. -/
theorem tree_readoutError_isLeast (T U : Tree S E o n) {X Y : Matrix (S × E) (S × E) ℂ}
    (hX : IsDensityOperator X) (hY : IsDensityOperator Y) :
    IsLeast {x : ℝ | ∃ F : History o n → Matrix (S × E) (S × E) ℂ,
      (∀ h, IsBinaryPOVM (F h)) ∧
      readoutError (fun h => run S E o T h X) (fun h => run S E o U h Y) F = x}
      ((1 - outputDistance S E o T U X Y) / 2) :=
  readoutError_isLeast (run_family T hX) (run_family U hY)

end Tree

end SKEFTHawking.QuantumNetwork.FiniteFamilyReadout
