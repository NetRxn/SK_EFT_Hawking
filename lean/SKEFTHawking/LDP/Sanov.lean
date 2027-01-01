import SKEFTHawking.LDP.SanovTheorem

/-!
# Sanov's theorem on a finite alphabet: the predicate and the fair coin

`IsFiniteAlphabetSanov P I` says that the frequencies of the letters in words of `n` independent
letters of law `P`, on a finite alphabet, satisfy the large deviation principle `HasLDP` at speed
`n` with rate `I`. For a probability measure `P` this holds for the relative entropy with respect to
`P` (`wave_3b_ldp_alpha_2_sanov_closure`) and for no other function (`isFiniteAlphabetSanov_iff`).

The proof, by the method of types and a change of measure, is in `SKEFTHawking.LDP.SanovTheorem`.

## Sources

* I. N. Sanov, Mat. Sbornik 42 (84), 11 (1957).
* I. Csiszár, The method of types, IEEE Trans. Inform. Theory 44, 2505 (1998).
* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer 1998,
  Theorem 2.1.10.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SKEFTHawking.LDP

variable {A : Type*} [Fintype A] [MeasurableSpace A]

/-- The frequencies of the letters in a word of `n` independent letters of law `P` satisfy the large
deviation principle at speed `n` with rate `I`. -/
def IsFiniteAlphabetSanov (P : Measure A) (I : (A → ℝ) → ℝ≥0∞) : Prop :=
  HasLDP atTop (fun n : ℕ => (n : ℝ≥0)⁻¹) (empiricalLaw P) I

/-- **Sanov's theorem**: for every probability measure on a finite alphabet, the rate is the
relative entropy, which is `∞` at points that are not probability vectors or that charge a letter of
probability `0`. -/
theorem wave_3b_ldp_alpha_2_sanov_closure [MeasurableSingletonClass A] (P : Measure A)
    [IsProbabilityMeasure P] : IsFiniteAlphabetSanov P (relEntropyRate P) :=
  hasLDP_empiricalLaw P

/-- **The relative entropy is the only rate** in Sanov's theorem. -/
theorem isFiniteAlphabetSanov_iff [MeasurableSingletonClass A] {P : Measure A}
    [IsProbabilityMeasure P] {I : (A → ℝ) → ℝ≥0∞} :
    IsFiniteAlphabetSanov P I ↔ I = relEntropyRate P :=
  ⟨fun h => h.unique (hasLDP_empiricalLaw P), fun h => h ▸ hasLDP_empiricalLaw P⟩

/-- The weights `1/2`, `1/2` form a probability vector. -/
theorem half_mem_probVectors : (fun _ : Bool => (1 / 2 : ℝ)) ∈ probVectors Bool :=
  ⟨fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩

/-- The relative entropy with respect to a fair coin on the alphabet `Bool` is `log 2 - H(q true)`,
with `H` the binary entropy. -/
theorem relEntropyRate_fair_coin {q : Bool → ℝ} (hq : q ∈ probVectors Bool) :
    relEntropyRate (weightMeasure fun _ : Bool => 1 / 2) q =
      ENNReal.ofReal (Real.log 2 - Real.binEntropy (q true)) := by
  have hP (b : Bool) : (weightMeasure fun _ : Bool => 1 / 2).real {b} = 1 / 2 :=
    weightMeasure_real_singleton half_mem_probVectors b
  have hsum : q false = 1 - q true := by
    have := hq.2
    rw [Fintype.sum_bool] at this
    linarith
  have e (y : ℝ) : y * Real.log (y / (1 / 2)) = y * Real.log y + y * Real.log 2 := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [div_div_eq_mul_div, div_one, Real.log_mul hy two_ne_zero]; ring
  rw [relEntropyRate_of_mem hq fun b hb => by rw [hP] at hb; norm_num at hb]
  congr 1
  simp only [hP, Fintype.sum_bool, e, hsum, Real.binEntropy, Real.log_inv]
  ring

/-- **Example**: for a fair coin the rate is `log 2 - H(q true)` at probability vectors, which is
`log 2` at the two constant outcomes, and `∞` elsewhere. -/
theorem sanov_methodOfTypes_witness :
    IsFiniteAlphabetSanov (weightMeasure fun _ : Bool => 1 / 2) fun q =>
      open Classical in
      if q ∈ probVectors Bool then ENNReal.ofReal (Real.log 2 - Real.binEntropy (q true))
      else ∞ := by
  have hP := isProbabilityMeasure_weightMeasure half_mem_probVectors
  rw [isFiniteAlphabetSanov_iff]
  ext q
  split_ifs with hq
  · exact (relEntropyRate_fair_coin hq).symm
  · exact (ite_eq_right fun h => hq h.1).symm

end SKEFTHawking.LDP
