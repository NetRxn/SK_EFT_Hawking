import SKEFTHawking.QuantumNetwork.BinaryMemoryCalibration
import SKEFTHawking.QuantumNetwork.FidelityPureBound

/-!
# A memory test in which the readout errors cancel

Two histories end in a reset. In two groups the system is read out directly after the reset (means
`c₀`, `c₁`), in two further groups a continuation and a binary measurement come before the same
readout (means `m₀`, `m₁`). If one common channel continues both histories, then

`|m₁ - m₀| ≤ |c₁ - c₀|`,

whatever the readout errors are, because the readout acts on a difference of two populations as
multiplication by `1 - a - b`, on both sides of the inequality. No group with a trusted standard
state is needed.

* `common_channel_gap_le_reset_gap`: the bound, for the means `BinaryMemoryCalibration.nullMeans`.
  `identity_channel_gap_eq_reset_gap`: it is attained when nothing is done.
* `readout_relabel`, `blind_readout`: the cases `a + b > 1` and `a + b = 1`.
* `reset_gap_le_budget`, `six_group_reject_imp_four_group_reject`: the six-group budget is never
  smaller, and on the same data the four-group test rejects whenever the six-group test does.
* `four_group_false_positive`, `four_group_power`: error probabilities at finite sample size.
* `three_axis_gap_le`: arbitrary qubit reset states, compared along three axes. This bound is for
  exact means only, and no finite-sample test is proved for it.

What is tested is the conjunction of two assumptions: both histories see the same readout, and both
see the same continuation. A rejection does not say which of them fails. The statements are about
this mathematical model and make no claim about a device.
-/

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped BigOperators ComplexOrder

namespace SKEFTHawking.QuantumNetwork.FourGroupMemoryTest

open BinaryMemorySampling BinaryMemoryCalibration

/-! ## The bound for exact means -/

/-- The readout acts on a difference of populations as multiplication by `1 - a - b`. -/
theorem readout_sub_readout (a b x y : ℝ) :
    readout a b x - readout a b y = (1 - a - b) * (x - y) := by
  unfold readout
  ring

/-- Readout errors with `a + b > 1` are those of a readout with the two labels exchanged, whose
errors `1 - a` and `1 - b` have a sum below one. Gaps are unchanged by the exchange, so this case
needs no separate test. -/
theorem readout_relabel (a b x : ℝ) : readout (1 - a) (1 - b) x = 1 - readout a b x := by
  unfold readout
  ring

private theorem abs_prob_gap_le {k : ℕ} {ρ₀ ρ₁ E : Matrix (Fin 2) (Fin 2) ℂ}
    {K : Fin k → Matrix (Fin 2) (Fin 2) ℂ} (h₀ : IsDensityOperator ρ₀)
    (h₁ : IsDensityOperator ρ₁) (hK : IsKrausChannel K) (hE : IsBinaryPOVM E) :
    |binaryOutcomeProb E (krausMap K ρ₁) - binaryOutcomeProb E (krausMap K ρ₀)|
      ≤ traceDist ρ₁ ρ₀ :=
  (abs_binaryOutcomeProb_sub_le_traceDist hE (krausMap_isDensityOperator hK h₁)
    (krausMap_isDensityOperator hK h₀)).trans
    (traceDist_krausMap_le hK h₁.1.isHermitian h₀.1.isHermitian)

/-- **A common channel cannot enlarge the observed reset gap.** With the means of
`BinaryMemoryCalibration.nullMeans` (groups 2 and 3 after the reset, groups 4 and 5 after the
common channel `K` and the binary measurement `E`), the final gap is at most the reset gap. No
condition on the readout errors `a` and `b` is used, and they need not be known: only that they are
the same in all four groups. The reset states are assumed to be diagonal in the readout basis; see
`three_axis_gap_le` for arbitrary qubit states. That both histories have the same readout and the
same continuation is the assumption being tested. -/
theorem common_channel_gap_le_reset_gap {k : ℕ} (a b : ℝ) {r₀ r₁ : ℝ}
    {K : Fin k → Matrix (Fin 2) (Fin 2) ℂ} {E : Matrix (Fin 2) (Fin 2) ℂ}
    (hr₀ : r₀ ∈ Set.Icc (0 : ℝ) 1) (hr₁ : r₁ ∈ Set.Icc (0 : ℝ) 1)
    (hK : IsKrausChannel K) (hE : IsBinaryPOVM E) :
    |nullMeans a b r₀ r₁ K E 5 - nullMeans a b r₀ r₁ K E 4|
      ≤ |nullMeans a b r₀ r₁ K E 3 - nullMeans a b r₀ r₁ K E 2| := by
  have h := abs_prob_gap_le (binaryDiagonalState_density hr₀) (binaryDiagonalState_density hr₁)
    hK hE
  rw [binaryDiagonalState_traceDist] at h
  change |readout a b _ - readout a b _| ≤ |readout a b r₁ - readout a b r₀|
  rw [readout_sub_readout, readout_sub_readout, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- The channel that does nothing, as a family with one Kraus operator: `idKrausPad` of
`NamedChannels.lean` without padding. -/
noncomputable def idKraus : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := idKrausPad 0 2

/-- The channel that does nothing is a normalized Kraus channel. -/
theorem isKrausChannel_idKraus : IsKrausChannel idKraus := isKrausChannel_idKrausPad 0 2

/-- **The bound is attained**: if nothing happens between the reset and the readout, the final
means are the reset means. So no smaller bound in terms of the two reset means holds for all common
channels. -/
theorem identity_channel_gap_eq_reset_gap (a b r₀ r₁ : ℝ) :
    |nullMeans a b r₀ r₁ idKraus binaryOneEffect 5 -
        nullMeans a b r₀ r₁ idKraus binaryOneEffect 4|
      = |nullMeans a b r₀ r₁ idKraus binaryOneEffect 3 -
        nullMeans a b r₀ r₁ idKraus binaryOneEffect 2| := by
  have h (r : ℝ) : binaryOutcomeProb binaryOneEffect (krausMap idKraus (binaryDiagonalState r))
      = r := by
    rw [show krausMap idKraus (binaryDiagonalState r) = binaryDiagonalState r from
      krausMap_idKrausPad 0 2 _, binaryOneEffect_probability]
  change |readout a b _ - readout a b _| = |readout a b r₁ - readout a b r₀|
  rw [h, h]

/-- A readout with `a + b = 1` gives the mean `a` for every population `x`. -/
theorem readout_of_add_eq_one {a b : ℝ} (hab : a + b = 1) (x : ℝ) : readout a b x = a := by
  unfold readout
  linear_combination (-x) * hab

/-- **A readout with `a + b = 1` is blind**: all four means equal `a`, whatever the states, the
channel and the measurement are. The bound then reads `0 ≤ 0`, it holds, and the test cannot detect
anything. -/
theorem blind_readout {k : ℕ} {a b : ℝ} (hab : a + b = 1) (r₀ r₁ : ℝ)
    (K : Fin k → Matrix (Fin 2) (Fin 2) ℂ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    nullMeans a b r₀ r₁ K E 2 = a ∧ nullMeans a b r₀ r₁ K E 3 = a ∧
      nullMeans a b r₀ r₁ K E 4 = a ∧ nullMeans a b r₀ r₁ K E 5 = a :=
  ⟨readout_of_add_eq_one hab _, readout_of_add_eq_one hab _, readout_of_add_eq_one hab _,
    readout_of_add_eq_one hab _⟩

/-! ## Comparison with the six-group budget -/

/-- **The six-group budget is never smaller than the reset gap.** For all estimates `f` of the
calibration and reset means (groups 0 to 3) that are within `s` of them, the budget of
`BinaryMemoryCalibration.physical_budget` is at least the exact reset gap. The two final groups do
not enter, so the matrices `K` and `E` are arbitrary. The proof applies `physical_budget` to the
channel that does nothing. -/
theorem reset_gap_le_budget {k : ℕ} {a b r₀ r₁ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hr₀ : r₀ ∈ Set.Icc (0 : ℝ) 1) (hr₁ : r₁ ∈ Set.Icc (0 : ℝ) 1)
    (K : Fin k → Matrix (Fin 2) (Fin 2) ℂ) (E : Matrix (Fin 2) (Fin 2) ℂ) {f s : Fin 6 → ℝ}
    (hc : ∀ i : Fin 6, (i : ℕ) < 4 → |f i - nullMeans a b r₀ r₁ K E i| ≤ s i) :
    |readout a b r₁ - readout a b r₀| ≤ budget f s := by
  have hsame : ∀ i : Fin 6, (i : ℕ) < 4 → nullMeans a b r₀ r₁ K E i =
      nullMeans a b r₀ r₁ idKraus binaryOneEffect i := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [nullMeans]
  -- exact values in the two final groups, which the budget does not use
  let f' : Fin 6 → ℝ := fun i =>
    if (i : ℕ) < 4 then f i else nullMeans a b r₀ r₁ idKraus binaryOneEffect i
  let s' : Fin 6 → ℝ := fun i => if (i : ℕ) < 4 then s i else 0
  have hc' : ∀ i, |f' i - nullMeans a b r₀ r₁ idKraus binaryOneEffect i| ≤ s' i := by
    intro i
    by_cases hi : (i : ℕ) < 4
    · simp only [f', s', ite_eq_left hi]
      rw [← hsame i hi]
      exact hc i hi
    · simp only [f', s', ite_eq_right hi]
      rw [sub_self, abs_zero]
  have hbudget : budget f' s' = budget f s := by simp [budget, f', s']
  have h := physical_budget ha hb hr₀ hr₁ isKrausChannel_idKraus binaryOneEffect_isBinaryPOVM
    f' s' hc'
  rw [hbudget, abs_sub_comm, identity_channel_gap_eq_reset_gap] at h
  exact h

/-- **On the same data the four-group test rejects whenever the six-group test does.** Here `f` are
the six observed frequencies and `s` the six radii, and the hypothesis `h` is the rejection
condition of `BinaryMemoryCalibration.calibratedRejection`. -/
theorem six_group_reject_imp_four_group_reject {f s : Fin 6 → ℝ}
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i, 0 ≤ s i)
    (h : budget f s + s 4 + s 5 < |f 4 - f 5|) :
    |f 3 - f 2| + (s 2 + s 3 + s 4 + s 5) < |f 5 - f 4| := by
  have hgap : |f 4 - f 5| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hf 4).1, (hf 5).2], by linarith [(hf 4).2, (hf 5).1]⟩
  have hu : 0 ≤ upper (f 1) (s 1) :=
    le_min zero_le_one (add_nonneg (hf 1).1 (hs 1))
  have hmax : 0 ≤ max (upper (f 0) (s 0)) (upper (f 1) (s 1)) := hu.trans (le_max_right _ _)
  have hB : budget f s < 1 := by linarith [hs 4, hs 5]
  have hA0 : 0 ≤ resetUpper (f 2) (s 2) (upper (f 1) (s 1)) :=
    le_min zero_le_one (add_nonneg (add_nonneg (hf 2).1 (hs 2)) hu)
  have hA1 : 0 ≤ resetUpper (f 3) (s 3) (upper (f 1) (s 1)) :=
    le_min zero_le_one (add_nonneg (add_nonneg (hf 3).1 (hs 3)) hu)
  have hsum : f 2 + s 2 + (f 3 + s 3) ≤ budget f s := by
    unfold budget at hB ⊢
    rcases min_choice 1 (resetUpper (f 2) (s 2) (upper (f 1) (s 1)) +
      resetUpper (f 3) (s 3) (upper (f 1) (s 1))) with h1 | h1
    · rw [h1] at hB
      linarith
    · rw [h1] at hB ⊢
      have h2 : f 2 + s 2 ≤ resetUpper (f 2) (s 2) (upper (f 1) (s 1)) := by
        rcases min_choice 1 (f 2 + s 2 + upper (f 1) (s 1)) with h3 | h3
        · have : resetUpper (f 2) (s 2) (upper (f 1) (s 1)) = 1 := h3
          linarith
        · have : resetUpper (f 2) (s 2) (upper (f 1) (s 1)) = _ := h3
          linarith
      have h4 : f 3 + s 3 ≤ resetUpper (f 3) (s 3) (upper (f 1) (s 1)) := by
        rcases min_choice 1 (f 3 + s 3 + upper (f 1) (s 1)) with h3 | h3
        · have : resetUpper (f 3) (s 3) (upper (f 1) (s 1)) = 1 := h3
          linarith
        · have : resetUpper (f 3) (s 3) (upper (f 1) (s 1)) = _ := h3
          linarith
      linarith
  have habs : |f 3 - f 2| ≤ f 2 + f 3 :=
    abs_le.mpr ⟨by linarith [(hf 3).1], by linarith [(hf 2).1]⟩
  rw [abs_sub_comm (f 5) (f 4)]
  linarith

/-- Three numerical comparisons at the exact means and with zero radii, for errors `(a, b)` and
reset populations `(r₀, r₁)`. The six-group budget is `0.1392`, `0.188` and `0.39`; the reset gap is
`0`, `0.0096` and `0`. -/
theorem budget_reset_gap_table {k : ℕ} (K : Fin k → Matrix (Fin 2) (Fin 2) ℂ)
    (E : Matrix (Fin 2) (Fin 2) ℂ) :
    (budget (nullMeans (1 / 50) (1 / 50) (1 / 100) (1 / 100) K E) 0 = 87 / 625 ∧
      |readout (1 / 50) (1 / 50) (1 / 100) - readout (1 / 50) (1 / 50) (1 / 100)| = (0 : ℝ)) ∧
    (budget (nullMeans (1 / 100) (3 / 100) (1 / 50) (3 / 100) K E) 0 = 47 / 250 ∧
      |readout (1 / 100) (3 / 100) (3 / 100) - readout (1 / 100) (3 / 100) (1 / 50)|
        = (6 / 625 : ℝ)) ∧
    (budget (nullMeans (1 / 20) (1 / 20) (1 / 20) (1 / 20) K E) 0 = 39 / 100 ∧
      |readout (1 / 20) (1 / 20) (1 / 20) - readout (1 / 20) (1 / 20) (1 / 20)| = (0 : ℝ)) := by
  have hb (a b r₀ r₁ : ℝ) : budget (nullMeans a b r₀ r₁ K E) 0 =
      min 1 (min 1 (readout a b r₀ + 0 + min 1 (b + 0)) +
        min 1 (readout a b r₁ + 0 + min 1 (b + 0))) + 2 * max (min 1 (a + 0)) (min 1 (b + 0)) := rfl
  refine ⟨⟨?_, by simp⟩, ⟨?_, ?_⟩, ⟨?_, by simp⟩⟩
  · rw [hb]; norm_num [readout]
  · rw [hb]; norm_num [readout]
  · norm_num [readout]
  · rw [hb]; norm_num [readout]

/-! ## Finite samples -/

section Sampling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The four groups of the test among the six groups of `BinaryMemoryCalibration`: the two reset
groups and the two final groups. -/
def fourIndex : Fin 4 → Fin 6 := ![2, 3, 4, 5]

/-- Rejection: the observed final gap exceeds the observed reset gap by more than the four radii.
Groups 0 and 1 are the reset groups of the two histories, groups 2 and 3 the final groups. -/
def fourGroupRejection {n : Fin 4 → ℕ} {q : Fin 4 → ℝ}
    (T : ∀ i, BoundedTrials μ (n i) (q i)) (s : Fin 4 → ℝ) : Set Ω :=
  {ω | |(T 1).empirical ω - (T 0).empirical ω| + (s 0 + s 1 + s 2 + s 3) <
    |(T 3).empirical ω - (T 2).empirical ω|}

private theorem measure_union_tails_le {n : Fin 4 → ℕ} {q s : Fin 4 → ℝ}
    (T : ∀ i, BoundedTrials μ (n i) (q i)) (hs : ∀ i, 0 < s i) :
    μ.real (⋃ i, {ω | s i < |(T i).empirical ω - q i|})
      ≤ ∑ i, 2 * Real.exp (-2 * n i * (s i) ^ 2) :=
  (measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun i _ => (T i).empirical_tail (hs i))

omit [IsProbabilityMeasure μ] in
private theorem not_mem_tails {n : Fin 4 → ℕ} {q s : Fin 4 → ℝ}
    {T : ∀ i, BoundedTrials μ (n i) (q i)} {ω : Ω}
    (h : ω ∉ ⋃ i, {ω | s i < |(T i).empirical ω - q i|}) (i : Fin 4) :
    -(s i) ≤ (T i).empirical ω - q i ∧ (T i).empirical ω - q i ≤ s i := by
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at h
  exact abs_le.mp (h i)

/-- False-positive bound for any four means whose final gap is at most their reset gap. The groups
may be dependent on each other; only the trials inside one group are independent. -/
theorem false_positive_of_gap_le {n : Fin 4 → ℕ} {q s : Fin 4 → ℝ}
    (T : ∀ i, BoundedTrials μ (n i) (q i)) (hs : ∀ i, 0 < s i)
    (hnull : |q 3 - q 2| ≤ |q 1 - q 0|) :
    μ.real (fourGroupRejection T s) ≤ ∑ i, 2 * Real.exp (-2 * n i * (s i) ^ 2) := by
  refine (measureReal_mono (μ := μ) ?_).trans (measure_union_tails_le T hs)
  intro ω hω
  by_contra hc
  have h := not_mem_tails hc
  have hr : |q 1 - q 0| ≤ |(T 1).empirical ω - (T 0).empirical ω| + (s 0 + s 1) := by
    have h1 := neg_abs_le ((T 1).empirical ω - (T 0).empirical ω)
    have h2 := le_abs_self ((T 1).empirical ω - (T 0).empirical ω)
    exact abs_le.mpr ⟨by linarith [(h 0).1, (h 1).2], by linarith [(h 0).2, (h 1).1]⟩
  have hf : |(T 3).empirical ω - (T 2).empirical ω| ≤ |q 3 - q 2| + (s 2 + s 3) := by
    have h1 := neg_abs_le (q 3 - q 2)
    have h2 := le_abs_self (q 3 - q 2)
    exact abs_le.mpr ⟨by linarith [(h 2).2, (h 3).1], by linarith [(h 2).1, (h 3).2]⟩
  have hω' : |(T 1).empirical ω - (T 0).empirical ω| + (s 0 + s 1 + s 2 + s 3) <
    |(T 3).empirical ω - (T 2).empirical ω| := hω
  linarith

/-- **False-positive bound of the four-group test.** If one common channel `K` and one binary
measurement `E` follow both reset states, and the readout errors are the same in the four groups,
then the test rejects with probability at most the sum of the four two-sided Hoeffding bounds. The
readout errors enter neither the threshold nor the bound. The reset states are assumed diagonal in
the readout basis. -/
theorem four_group_false_positive {k : ℕ} {a b r₀ r₁ : ℝ}
    {K : Fin k → Matrix (Fin 2) (Fin 2) ℂ} {E : Matrix (Fin 2) (Fin 2) ℂ}
    (hr₀ : r₀ ∈ Set.Icc (0 : ℝ) 1) (hr₁ : r₁ ∈ Set.Icc (0 : ℝ) 1)
    (hK : IsKrausChannel K) (hE : IsBinaryPOVM E) {n : Fin 4 → ℕ} {s : Fin 4 → ℝ}
    (T : ∀ i, BoundedTrials μ (n i) (nullMeans a b r₀ r₁ K E (fourIndex i)))
    (hs : ∀ i, 0 < s i) :
    μ.real (fourGroupRejection T s) ≤ ∑ i, 2 * Real.exp (-2 * n i * (s i) ^ 2) :=
  false_positive_of_gap_le T hs (common_channel_gap_le_reset_gap a b hr₀ hr₁ hK hE)

/-- The bound of `four_group_false_positive` in the dyadic form used for exact certificates: with
`j i ≤ 2 n i (s i)²` the false-positive probability is at most `∑ i, 2 / 2 ^ j i`. -/
theorem four_group_false_positive_dyadic {k : ℕ} {a b r₀ r₁ : ℝ}
    {K : Fin k → Matrix (Fin 2) (Fin 2) ℂ} {E : Matrix (Fin 2) (Fin 2) ℂ}
    (hr₀ : r₀ ∈ Set.Icc (0 : ℝ) 1) (hr₁ : r₁ ∈ Set.Icc (0 : ℝ) 1)
    (hK : IsKrausChannel K) (hE : IsBinaryPOVM E) {n : Fin 4 → ℕ} {s : Fin 4 → ℝ}
    (T : ∀ i, BoundedTrials μ (n i) (nullMeans a b r₀ r₁ K E (fourIndex i)))
    (hs : ∀ i, 0 < s i) (j : Fin 4 → ℕ) (hj : ∀ i, (j i : ℝ) ≤ 2 * n i * (s i) ^ 2) :
    μ.real (fourGroupRejection T s) ≤ ∑ i, 2 / (2 : ℝ) ^ j i :=
  (four_group_false_positive hr₀ hr₁ hK hE T hs).trans
    (Finset.sum_le_sum fun i _ => by
      simpa only [neg_mul] using exp_tail_dyadic (j i) (hj i))

/-- **Power of the four-group test.** A final gap that exceeds the reset gap by more than twice the
sum of the radii is detected, except with the probability of the four tails. -/
theorem four_group_power {n : Fin 4 → ℕ} {q s : Fin 4 → ℝ}
    (T : ∀ i, BoundedTrials μ (n i) (q i)) (hs : ∀ i, 0 < s i)
    (hgap : |q 1 - q 0| + 2 * (s 0 + s 1 + s 2 + s 3) < |q 3 - q 2|) :
    1 - ∑ i, 2 * Real.exp (-2 * n i * (s i) ^ 2) ≤ μ.real (fourGroupRejection T s) := by
  have hcover : (Set.univ : Set Ω) ⊆
      fourGroupRejection T s ∪ ⋃ i, {ω | s i < |(T i).empirical ω - q i|} := by
    intro ω _
    by_cases hc : ω ∈ ⋃ i, {ω | s i < |(T i).empirical ω - q i|}
    · exact Or.inr hc
    left
    have h := not_mem_tails hc
    have hr : |(T 1).empirical ω - (T 0).empirical ω| ≤ |q 1 - q 0| + (s 0 + s 1) := by
      have h1 := neg_abs_le (q 1 - q 0)
      have h2 := le_abs_self (q 1 - q 0)
      exact abs_le.mpr ⟨by linarith [(h 0).2, (h 1).1], by linarith [(h 0).1, (h 1).2]⟩
    have hf : |q 3 - q 2| ≤ |(T 3).empirical ω - (T 2).empirical ω| + (s 2 + s 3) := by
      have h1 := neg_abs_le ((T 3).empirical ω - (T 2).empirical ω)
      have h2 := le_abs_self ((T 3).empirical ω - (T 2).empirical ω)
      exact abs_le.mpr ⟨by linarith [(h 2).1, (h 3).2], by linarith [(h 2).2, (h 3).1]⟩
    change |(T 1).empirical ω - (T 0).empirical ω| + (s 0 + s 1 + s 2 + s 3) <
      |(T 3).empirical ω - (T 2).empirical ω|
    linarith
  have h1 := (measureReal_mono (μ := μ) hcover).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h1
  linarith [measure_union_tails_le T hs]

/-- **The four-group test is at least as powerful as the six-group test on the same runs**: its
rejection probability, for any law of the six groups, is at least that of
`BinaryMemoryCalibration.calibratedRejection` with the same radii. -/
theorem six_group_rejection_le_four_group {n : Fin 6 → ℕ} {q s : Fin 6 → ℝ}
    (T : ∀ i, BoundedTrials μ (n i) (q i)) (hs : ∀ i, 0 ≤ s i) :
    μ.real (calibratedRejection T s) ≤
      μ.real (fourGroupRejection (fun i => T (fourIndex i)) (fun i => s (fourIndex i))) := by
  have hae : ∀ᵐ ω ∂μ, ∀ i, (T i).empirical ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    have hn : (0 : ℝ) < n i := by exact_mod_cast (T i).positive
    filter_upwards [ae_all_iff.mpr (T i).bounded] with ω hω
    refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (hω j).1) hn.le, ?_⟩
    rw [BoundedTrials.empirical, div_le_one hn]
    refine (Finset.sum_le_sum fun j _ => (hω j).2).trans ?_
    simp
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hae] with ω hω hr
  exact six_group_reject_imp_four_group_reject hω hs hr

/-- The retained-environment model of `BinaryMemoryCalibration` is detected by the four-group test
with probability at least `127/128`, and there is a law of binary trials with its means. So the
four-group test is not one that never rejects. The exponent of each of the four tails is `-10`. -/
theorem model_four_group_witness :
    ∃ ν : Measure ((Σ i, Fin (modelSizes i)) → Bool), IsProbabilityMeasure ν ∧
      ∃ T : ∀ i, BoundedTrials ν (modelSizes i) (modelMeans i),
        (127 / 128 : ℝ) ≤ ν.real
          (fourGroupRejection (fun i => T (fourIndex i)) (fun i => modelRadii (fourIndex i))) := by
  obtain ⟨ν, hν, T, _, _⟩ := model_binary_witness
  refine ⟨ν, hν, T, ?_⟩
  have h := four_group_power (fun i => T (fourIndex i)) (s := fun i => modelRadii (fourIndex i))
    (fun i => model_design.2.1 _) (by
      rw [model_means_exact]
      change |(131 / 1024 : ℝ) - 1 / 256| + 2 * (1 / 128 + 1 / 128 + 1 / 64 + 1 / 64) <
        |643 / 2048 - 1 / 256|
      norm_num [abs_of_pos])
  have hsum : ∑ i : Fin 4, 2 * Real.exp (-2 * (modelSizes (fourIndex i) : ℝ) *
      modelRadii (fourIndex i) ^ 2) ≤ ∑ _i : Fin 4, 2 / (2 : ℝ) ^ 10 :=
    Finset.sum_le_sum fun i _ => by
      simpa only [neg_mul] using exp_tail_dyadic 10 (by
        exact_mod_cast model_design.2.2.1 (fourIndex i))
  have hval : ∑ _i : Fin 4, 2 / (2 : ℝ) ^ 10 = 1 / 128 := by norm_num
  linarith

/-- For all group sizes and all means in the unit interval there is a law of binary trials for
four independent groups. -/
theorem exists_four_trials {n : Fin 4 → ℕ} (hn : ∀ i, 0 < n i) {q : Fin 4 → ℝ}
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω), IsProbabilityMeasure ν ∧
      Nonempty (∀ i, BoundedTrials ν (n i) (q i)) := by
  -- the first two of the six groups of `sixTrials` are not used
  let N : Fin 6 → ℕ := ![1, 1, n 0, n 1, n 2, n 3]
  let p : Fin 6 → unitInterval := ![0, 0, ⟨q 0, hq 0⟩, ⟨q 1, hq 1⟩, ⟨q 2, hq 2⟩, ⟨q 3, hq 3⟩]
  have hN : ∀ i, 0 < N i := by
    intro i
    fin_cases i
    · exact one_pos
    · exact one_pos
    · exact hn 0
    · exact hn 1
    · exact hn 2
    · exact hn 3
  exact ⟨(Σ i, Fin (N i)) → Bool, inferInstance, sixLaw N p, inferInstance, ⟨fun
    | 0 => sixTrials N hN p 2
    | 1 => sixTrials N hN p 3
    | 2 => sixTrials N hN p 4
    | 3 => sixTrials N hN p 5⟩⟩

/-- **The hypotheses of `four_group_false_positive` can be met** for every choice of the physical
parameters and of the four group sizes: there is a law of binary trials with the null means. -/
theorem exists_null_trials {k : ℕ} {a b r₀ r₁ : ℝ}
    {K : Fin k → Matrix (Fin 2) (Fin 2) ℂ} {E : Matrix (Fin 2) (Fin 2) ℂ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hr₀ : r₀ ∈ Set.Icc (0 : ℝ) 1) (hr₁ : r₁ ∈ Set.Icc (0 : ℝ) 1)
    (hK : IsKrausChannel K) (hE : IsBinaryPOVM E) {n : Fin 4 → ℕ} (hn : ∀ i, 0 < n i) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω), IsProbabilityMeasure ν ∧
      Nonempty (∀ i, BoundedTrials ν (n i) (nullMeans a b r₀ r₁ K E (fourIndex i))) := by
  have h (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) := readout_mem ha hb
    (binaryOutcomeProb_mem_Icc hE
      (krausMap_isDensityOperator hK (binaryDiagonalState_density hr)))
  refine exists_four_trials hn fun i => ?_
  fin_cases i
  · exact readout_mem ha hb hr₀
  · exact readout_mem ha hb hr₁
  · exact h r₀ hr₀
  · exact h r₁ hr₁

/-- First row of the table, `a = b = 1/50` and `r₀ = r₁ = 1/100`, with a memory effect of five
percentage points in the last group. The six-group budget `87/625` is larger than the effect, and
the four-group test with 200000 trials per group and radii `1/200` detects it with probability at
least `127/128`. -/
theorem row_one_power
    (T : ∀ i, BoundedTrials μ 200000 ((![37 / 1250, 37 / 1250, 37 / 1250, 199 / 2500] :
      Fin 4 → ℝ) i)) :
    (127 / 128 : ℝ) ≤ μ.real (fourGroupRejection T fun _ => 1 / 200) := by
  have h := four_group_power T (s := fun _ => 1 / 200) (fun _ => by norm_num) (by
    change |(37 / 1250 : ℝ) - 37 / 1250| + 2 * (1 / 200 + 1 / 200 + 1 / 200 + 1 / 200) <
      |199 / 2500 - 37 / 1250|
    norm_num [abs_of_pos])
  have he : 2 * Real.exp (-10) ≤ 2 / (2 : ℝ) ^ 10 := exp_tail_dyadic 10 (by norm_num)
  have hx : (-2 * ((200000 : ℕ) : ℝ) * (1 / 200) ^ 2) = -10 := by norm_num
  simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h he ⊢
  linarith

/-- **The trials of `row_one_power` exist**, and the effect in them is smaller than the six-group
budget: the last mean exceeds the others by `1/20`, which is below the budget `87/625` of the first
row of `budget_reset_gap_table`, and the four-group test detects it with probability at least
`127/128`. -/
theorem exists_row_one_power :
    (199 / 2500 - 37 / 1250 : ℝ) = 1 / 20 ∧ (1 / 20 : ℝ) < 87 / 625 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω), IsProbabilityMeasure ν ∧
        ∃ T : ∀ i, BoundedTrials ν 200000 ((![37 / 1250, 37 / 1250, 37 / 1250, 199 / 2500] :
          Fin 4 → ℝ) i),
          (127 / 128 : ℝ) ≤ ν.real (fourGroupRejection T fun _ => 1 / 200) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  obtain ⟨Ω, hΩ, ν, hν, ⟨T⟩⟩ := exists_four_trials (n := fun _ => 200000) (fun _ => by norm_num)
    (q := ![37 / 1250, 37 / 1250, 37 / 1250, 199 / 2500]) fun i => by
      fin_cases i <;> norm_num
  exact ⟨Ω, hΩ, ν, hν, T, row_one_power T⟩

end Sampling

/-! ## Arbitrary qubit reset states, three axes -/

open SKEFTHawking.Topological

/-- `R` is a rotation that turns the axis `i` of the Bloch ball into the readout axis. -/
def IsAxisRotation (i : Fin 3) (R : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Rᴴ * R = 1 ∧ R * blochPauli (Pi.single i 1) * Rᴴ = blochPauli (Pi.single 2 1)

/-- Observed mean after the rotation `R` and the readout with errors `a` and `b`. -/
noncomputable def axisMean (a b : ℝ) (R ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  readout a b (binaryOutcomeProb binaryOneEffect (R * ρ * Rᴴ))

/-- After an ideal rotation of the axis `i`, the probability of a one is `(1 - u i) / 2` for the
Bloch vector `u`. -/
theorem axis_probability {i : Fin 3} {R : Matrix (Fin 2) (Fin 2) ℂ} (hR : IsAxisRotation i R)
    (u : Fin 3 → ℝ) :
    binaryOutcomeProb binaryOneEffect (R * blochState u * Rᴴ) = (1 - u i) / 2 := by
  have hR' : R * Rᴴ = 1 := mul_eq_one_comm.mp hR.1
  have hE : binaryOneEffect = R * ((1 / 2 : ℂ) • (1 - blochPauli (Pi.single i 1))) * Rᴴ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR',
      hR.2]
    ext p q
    fin_cases p <;> fin_cases q <;> norm_num [binaryOneEffect, blochPauli]
  have ht : (binaryOneEffect * (R * blochState u * Rᴴ)).trace
      = ((1 / 2 : ℂ) • (1 - blochPauli (Pi.single i 1)) * blochState u).trace := by
    rw [hE]
    set M := (1 / 2 : ℂ) • (1 - blochPauli (Pi.single i 1))
    rw [show R * M * Rᴴ * (R * blochState u * Rᴴ) = R * (M * ((Rᴴ * R) * blochState u) * Rᴴ) by
      simp only [Matrix.mul_assoc], hR.1, Matrix.one_mul, Matrix.trace_mul_comm R,
      Matrix.mul_assoc, hR.1, Matrix.mul_one]
  rw [binaryOutcomeProb, ht]
  fin_cases i <;>
    simp [blochState, blochPauli, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- **Three-axis bound for exact means, for arbitrary qubit reset states.** Take the difference of
the means of the two reset states along three axes, each with an ideal rotation `R i` before the
same readout. If one common channel `K` and one binary measurement `E` continue both histories, the
final gap is at most the Euclidean length of the three differences. The reset states need not be
diagonal, and the readout errors need not be known. All quantities are exact means: no test for
finite samples is proved for this version. That the three rotations are ideal is an assumption: an
error of a rotation changes the differences and is not covered. -/
theorem three_axis_gap_le {k : ℕ} (a b : ℝ) {ρ₀ ρ₁ E : Matrix (Fin 2) (Fin 2) ℂ}
    {K : Fin k → Matrix (Fin 2) (Fin 2) ℂ} {R : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (h₀ : IsDensityOperator ρ₀) (h₁ : IsDensityOperator ρ₁) (hR : ∀ i, IsAxisRotation i (R i))
    (hK : IsKrausChannel K) (hE : IsBinaryPOVM E) :
    |readout a b (binaryOutcomeProb E (krausMap K ρ₁)) -
        readout a b (binaryOutcomeProb E (krausMap K ρ₀))|
      ≤ √((axisMean a b (R 0) ρ₁ - axisMean a b (R 0) ρ₀) ^ 2 +
          (axisMean a b (R 1) ρ₁ - axisMean a b (R 1) ρ₀) ^ 2 +
          (axisMean a b (R 2) ρ₁ - axisMean a b (R 2) ρ₀) ^ 2) := by
  have h := abs_prob_gap_le h₀ h₁ hK hE
  obtain ⟨u, _, rfl⟩ := exists_eq_blochState h₀
  obtain ⟨v, _, rfl⟩ := exists_eq_blochState h₁
  rw [traceDist_blochState] at h
  have hsq : (axisMean a b (R 0) (blochState v) - axisMean a b (R 0) (blochState u)) ^ 2 +
      (axisMean a b (R 1) (blochState v) - axisMean a b (R 1) (blochState u)) ^ 2 +
      (axisMean a b (R 2) (blochState v) - axisMean a b (R 2) (blochState u)) ^ 2
      = ((1 - a - b) / 2) ^ 2 * dNormSq (v - u) := by
    simp only [axisMean, readout_sub_readout, axis_probability (hR _), dNormSq, Pi.sub_apply]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, readout_sub_readout, abs_mul, abs_div,
    abs_two]
  calc |1 - a - b| * _ ≤ |1 - a - b| * (√(dNormSq (v - u)) / 2) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

/-- Ideal rotations for the three axes: the Hadamard gate, the Hadamard gate after the inverse
phase gate, and the identity. -/
noncomputable def axisRotation : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![((√2)⁻¹ : ℂ) • !![1, 1; 1, -1], ((√2)⁻¹ : ℂ) • !![1, -Complex.I; 1, Complex.I], 1]

/-- The rotations assumed in `three_axis_gap_le` exist. -/
theorem isAxisRotation_axisRotation (i : Fin 3) : IsAxisRotation i (axisRotation i) := by
  have hs : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hc : (starRingEnd ℂ) ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  have key (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 3) (h1 : Mᴴ * M = (2 : ℂ) • 1)
      (h2 : M * blochPauli (Pi.single i 1) * Mᴴ = (2 : ℂ) • blochPauli (Pi.single 2 1)) :
      IsAxisRotation i ((((√2 : ℝ) : ℂ)⁻¹) • M) := by
    constructor
    · rw [Matrix.conjTranspose_smul, Complex.star_def, hc, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hs, h1, smul_smul]
      norm_num
    · rw [Matrix.conjTranspose_smul, Complex.star_def, hc, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hs, h2, smul_smul]
      norm_num
  fin_cases i
  · refine key _ 0 ?_ ?_ <;> ext p q <;> fin_cases p <;> fin_cases q <;>
      norm_num [blochPauli, Matrix.mul_apply, Fin.sum_univ_two]
  · refine key _ 1 ?_ ?_ <;> ext p q <;> fin_cases p <;> fin_cases q <;>
      norm_num [blochPauli, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [IsAxisRotation, axisRotation]

end SKEFTHawking.QuantumNetwork.FourGroupMemoryTest
