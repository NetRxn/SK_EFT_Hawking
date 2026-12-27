/-
The published recursion and threshold for the concatenated Steane code.

Source: Aliferis–Gottesman–Preskill, arXiv:quant-ph/0504218v3 (Quantum Inf.
Comput. 6, 97–165). Equation numbers below are the source's.

* Eq. (16): `ε⁽ᵏ⁾ ≤ A (ε⁽ᵏ⁻¹⁾)² + B (ε⁽ᵏ⁻¹⁾)³`, with `A` malignant pairs and
  `B` triples of locations.
* Eqs. (17)–(19): for `ε ≤ 1/A'` with `A' ≥ A + B/A'` the cubic term is absorbed,
  `ε⁽ᵏ⁾ ≤ A' (ε⁽ᵏ⁻¹⁾)²` (`cubic_absorb`).
* CNOT extended rectangle of the Steane code: 575 locations,
  `A = 35,235` (stated after eq. 32), `B = C(575, 3) = 31,519,775` (eq. 30),
  `A' ≈ 36,108`; `36108` is the least integer that absorbs
  (`steane_cubic_absorb`, `steane_cubic_absorb_sharp`).
* Eqs. (33)–(35), ancilla acceptance: the recursion bounds the joint
  probability of failure and acceptance of all ancillas; conditioning on
  acceptance divides by the acceptance probability. The source uses eight
  ancilla blocks *prepared independently*, each rejected with probability at
  most `C ε` with `C = 50`, giving the factor `(1 − C/A')⁻⁸` and
  `A'' ≈ 36,511`. Without independence the union bound gives the factor
  `(1 − 8C/A')⁻¹` and `36,513`. Both integers are least possible.
* Eq. (36) prints `ε₀ ≥ 2.739 × 10⁻⁵`. `1/36511 = 2.73890… × 10⁻⁵` lies below
  `2.739 × 10⁻⁵` (`steanePublishedThreshold_lt`), so the certificate proved
  here is `1/36511 > 2.73 × 10⁻⁵`, the value of the source's abstract.

`steaneAGPThreshold = 1/35235` of `AGP/Threshold.lean` is the inverse of the
pair count alone. It is the threshold of the pair-only recursion and is not the
published bound; `steanePublishedThreshold = 1/36511` is.

External inputs, not proved here: the count `A = 35,235`; that the CNOT
rectangle dominates the other rectangle types; that a good rectangle simulates
correctly; `C = 50` and the number eight of ancilla blocks.
-/

import Mathlib
import SKEFTHawking.FaultTolerance.LocalStochastic

set_option autoImplicit false

namespace SKEFTHawking.FaultTolerance.AGP

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## 1. Absorbing the cubic term (eqs. 16–19) -/

/-- **Absorption.** If `A + B/A' ≤ A'` and `p ≤ 1/A'`, the cubic recursion step
is bounded by the quadratic step with `A'`. -/
theorem cubic_absorb {A B A' p : ℝ} (hB : 0 ≤ B)
    (hpA : p ≤ 1 / A') (habs : A + B / A' ≤ A') :
    A * p ^ 2 + B * p ^ 3 ≤ A' * p ^ 2 := by
  have h1 : B * p ≤ B / A' := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hpA hB
  calc A * p ^ 2 + B * p ^ 3 = (A + B * p) * p ^ 2 := by ring
    _ ≤ A' * p ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg p)

/-- Below `1/A'` the quadratic step does not increase the rate, so the rate
stays below `1/A'`. -/
theorem quad_step_le_self {A' p : ℝ} (hA' : 0 < A') (hp : 0 ≤ p) (hpA : p ≤ 1 / A') :
    A' * p ^ 2 ≤ p := by
  have h : p * A' ≤ 1 := (le_div_iff₀ hA').mp hpA
  calc A' * p ^ 2 = (p * A') * p := by ring
    _ ≤ 1 * p := mul_le_mul_of_nonneg_right h hp
    _ = p := one_mul p

/-- The number of triples of locations in the 575-location CNOT rectangle
(eq. 30). -/
theorem steane_triple_count : (575 : ℕ).choose 3 = 31519775 := by
  decide +kernel

/-- `36108` absorbs the cubic term for the Steane CNOT rectangle. -/
theorem steane_cubic_absorb : (35235 : ℝ) + 31519775 / 36108 ≤ 36108 := by
  norm_num

/-- `36107` does not: `36108` is the least integer `A'`. -/
theorem steane_cubic_absorb_sharp : (36107 : ℝ) < 35235 + 31519775 / 36107 := by
  norm_num

/-- The Steane recursion step with the cubic term, absorbed (eq. 32). -/
theorem steane_cubic_step {p : ℝ} (hpA : p ≤ 1 / 36108) :
    35235 * p ^ 2 + 31519775 * p ^ 3 ≤ 36108 * p ^ 2 :=
  cubic_absorb (by norm_num) hpA steane_cubic_absorb

/-! ## 2. Ancilla acceptance (eqs. 33–35)

Two bounds on the probability that all `n` ancilla blocks are accepted, given
that each is rejected with probability at most `c`: the product bound, which
needs the acceptance events to be independent, and the union bound, which does
not.
-/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Independent blocks.** If the acceptance events are independent and each
block is accepted with probability at least `a`, all `n` are accepted with
probability at least `a ^ n`. -/
theorem accept_all_ge_of_indep {n : ℕ} {μ : Measure Ω} (acc : Fin n → Set Ω)
    (hind : iIndepSet acc μ) {a : ℝ≥0∞} (h : ∀ i, a ≤ μ (acc i)) :
    a ^ n ≤ μ (⋂ i, acc i) := by
  have hprod : μ (⋂ i, acc i) = ∏ i, μ (acc i) :=
    iIndep.meas_iInter hind
      (fun i => MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
  rw [hprod]
  calc a ^ n = ∏ _i : Fin n, a := by simp
    _ ≤ ∏ i, μ (acc i) := by
        gcongr with i
        exact h i

/-- **No independence.** If each block is rejected with probability at most
`c`, all `n` are accepted with probability at least `1 - n c`. -/
theorem accept_all_ge_union {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (acc : Fin n → Set Ω) (hmeas : ∀ i, MeasurableSet (acc i)) {c : ℝ≥0∞}
    (h : ∀ i, μ (acc i)ᶜ ≤ c) :
    1 - (n : ℝ≥0∞) * c ≤ μ (⋂ i, acc i) := by
  have hcompl : μ (⋂ i, acc i)ᶜ ≤ (n : ℝ≥0∞) * c := by
    rw [Set.compl_iInter]
    calc μ (⋃ i, (acc i)ᶜ) ≤ ∑ i, μ (acc i)ᶜ := measure_iUnion_fintype_le μ _
      _ ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => h i
      _ = (n : ℝ≥0∞) * c := by simp
  have hm : MeasurableSet (⋂ i, acc i) := MeasurableSet.iInter hmeas
  have h1 : μ (⋂ i, acc i) = 1 - μ (⋂ i, acc i)ᶜ := by
    have := prob_compl_eq_one_sub (μ := μ) hm.compl
    rwa [compl_compl] at this
  rw [h1]
  exact tsub_le_tsub_left hcompl 1

/-- **Conditioning on acceptance.** If failure and acceptance occur jointly
with probability at most `J` and acceptance has probability at least `a`, the
failure probability conditioned on acceptance is at most `J / a`. -/
theorem cond_fail_le {μ : Measure Ω} {failed acc : Set Ω} (hacc : MeasurableSet acc)
    {J a : ℝ≥0∞} (hJ : μ (acc ∩ failed) ≤ J) (ha : a ≤ μ acc) :
    μ[failed | acc] ≤ J / a := by
  rw [cond_apply hacc, div_eq_mul_inv, mul_comm]
  exact mul_le_mul' hJ (ENNReal.inv_le_inv.mpr ha)

/-- **Conditioned failure with independent acceptance events.** A joint bound
`J` on failure with acceptance of all `n` blocks, independent acceptance events
and per-block rejection probability at most `c` give conditional failure
probability at most `J / (1 - c) ^ n`. -/
theorem conditioned_failure_le_of_indep {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (acc : Fin n → Set Ω) (hmeas : ∀ i, MeasurableSet (acc i)) (hind : iIndepSet acc μ)
    {failed : Set Ω} {J c : ℝ≥0∞} (hJ : μ ((⋂ i, acc i) ∩ failed) ≤ J)
    (hrej : ∀ i, μ (acc i)ᶜ ≤ c) :
    μ[failed | ⋂ i, acc i] ≤ J / (1 - c) ^ n := by
  refine cond_fail_le (MeasurableSet.iInter hmeas) hJ
    (accept_all_ge_of_indep acc hind fun i => ?_)
  have h1 : μ (acc i) = 1 - μ (acc i)ᶜ := by
    have := prob_compl_eq_one_sub (μ := μ) (hmeas i).compl
    rwa [compl_compl] at this
  rw [h1]
  exact tsub_le_tsub_left (hrej i) 1

/-- **Conditioned failure without independence.** The same with the union
bound: conditional failure probability at most `J / (1 - n c)`. -/
theorem conditioned_failure_le_union {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (acc : Fin n → Set Ω) (hmeas : ∀ i, MeasurableSet (acc i))
    {failed : Set Ω} {J c : ℝ≥0∞} (hJ : μ ((⋂ i, acc i) ∩ failed) ≤ J)
    (hrej : ∀ i, μ (acc i)ᶜ ≤ c) :
    μ[failed | ⋂ i, acc i] ≤ J / (1 - (n : ℝ≥0∞) * c) :=
  cond_fail_le (MeasurableSet.iInter hmeas) hJ (accept_all_ge_union acc hmeas hrej)

/-- The real-number form of the conditioned step: a joint bound `A' p²`, an
acceptance probability at least `a > 0`, and `A' ≤ A'' a` give `A'' p²`. -/
theorem conditioned_step_le {J acc a A' A'' p : ℝ} (hA'' : 0 ≤ A'') (ha : 0 < a)
    (hacc : a ≤ acc) (hJ : J ≤ A' * p ^ 2) (hA : A' ≤ A'' * a) :
    J / acc ≤ A'' * p ^ 2 := by
  have hacc0 : 0 < acc := ha.trans_le hacc
  rw [div_le_iff₀ hacc0]
  calc J ≤ A' * p ^ 2 := hJ
    _ ≤ (A'' * a) * p ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg p)
    _ ≤ (A'' * acc) * p ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hacc hA'') (sq_nonneg p)
    _ = A'' * p ^ 2 * acc := by ring

/-- The source's acceptance factor: eight independently prepared blocks, each
rejected with probability at most `50/36108`. `36511` is enough. -/
theorem steane_acceptance_indep : (36108 : ℝ) ≤ 36511 * (1 - 50 / 36108) ^ 8 := by
  norm_num

/-- `36510` is not enough: `36511` is the least integer `A''` under
independence. -/
theorem steane_acceptance_indep_sharp :
    (36510 : ℝ) * (1 - 50 / 36108) ^ 8 < 36108 := by
  norm_num

/-- Without independence the union bound over the eight blocks gives `36513`. -/
theorem steane_acceptance_union : (36108 : ℝ) ≤ 36513 * (1 - 8 * 50 / 36108) := by
  norm_num

/-- `36512` is not enough: `36513` is the least integer under the union bound. -/
theorem steane_acceptance_union_sharp :
    (36512 : ℝ) * (1 - 8 * 50 / 36108) < 36108 := by
  norm_num

/-! ## 3. The published threshold (eq. 36) -/

/-- The published threshold of the concatenated Steane code: `1/A''` with
`A'' = 36511`, from the recursion with the cubic term and the acceptance
factor for eight independently prepared ancilla blocks. -/
noncomputable def steanePublishedThreshold : ℝ := 1 / 36511

/-- The threshold when the eight ancilla blocks are not assumed independent. -/
noncomputable def steaneUnionBoundThreshold : ℝ := 1 / 36513

/-- The published bound: `1/36511 > 2.73 × 10⁻⁵`. -/
theorem steanePublishedThreshold_gt : steanePublishedThreshold > 2.73e-5 := by
  unfold steanePublishedThreshold
  norm_num

/-- `1/36511` is below `2.739 × 10⁻⁵`, the value printed in eq. (36): that
value is rounded up and is not a lower bound on `1/36511`. -/
theorem steanePublishedThreshold_lt : steanePublishedThreshold < 2.739e-5 := by
  unfold steanePublishedThreshold
  norm_num

/-- The union-bound threshold also exceeds `2.73 × 10⁻⁵`. -/
theorem steaneUnionBoundThreshold_gt : steaneUnionBoundThreshold > 2.73e-5 := by
  unfold steaneUnionBoundThreshold
  norm_num

/-- The published threshold is below the inverse pair count `1/35235`, which is
the threshold of the pair-only recursion. -/
theorem steanePublishedThreshold_lt_pairOnly :
    steanePublishedThreshold < steaneAGPThreshold := by
  unfold steanePublishedThreshold steaneAGPThreshold agpThreshold
  show (1 : ℝ) / 36511 < 1 / ((35235 : ℕ) : ℝ)
  norm_num

/-! ## 4. The recursion with both corrections -/

/-- **The published recursion, closed.** Let `e L` be the level-`L` failure rate
conditioned on acceptance. Suppose that whenever `e L ≤ 1/A'` the next level
satisfies the recursion with the cubic term divided by an acceptance
probability `(1 − C e L)ⁿ`, that `A'` absorbs the cubic term, and that `A''`
absorbs the acceptance factor. Then for a physical rate `e 0 ≤ 1/A''`,
`A'' e L ≤ (A'' e 0) ^ 2 ^ L`.

`hstep` is a hypothesis on a sequence of real numbers: it is eq. (33)–(34) of
the source taken as given. `conditioned_failure_le_of_indep` and
`conditioned_failure_le_union` derive its right-hand side for one level from a
joint bound and per-block rejection bounds on a probability space. -/
theorem published_recursion_double_exp
    {A B C A' A'' : ℝ} {n : ℕ} (e : ℕ → ℝ)
    (hA' : 0 < A') (hB : 0 ≤ B) (hC : 0 ≤ C) (hCA : C / A' < 1)
    (habs : A + B / A' ≤ A') (hacc : A' ≤ A'' * (1 - C / A') ^ n)
    (he : ∀ L, 0 ≤ e L) (h0 : e 0 ≤ 1 / A'')
    (hstep : ∀ L, e L ≤ 1 / A' →
      e (L + 1) ≤ (A * e L ^ 2 + B * e L ^ 3) / (1 - C * e L) ^ n) :
    ∀ L, A'' * e L ≤ (A'' * e 0) ^ 2 ^ L := by
  have hbase0 : 0 < 1 - C / A' := by linarith
  have hfac0 : 0 < (1 - C / A') ^ n := pow_pos hbase0 n
  have hfac1 : (1 - C / A') ^ n ≤ 1 :=
    pow_le_one₀ hbase0.le (by linarith [div_nonneg hC hA'.le])
  have hA'' : 0 < A'' := by
    by_contra hneg
    have h1 : A'' * (1 - C / A') ^ n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hfac0.le
    linarith
  have hAA : A' ≤ A'' :=
    hacc.trans (by simpa using mul_le_mul_of_nonneg_left hfac1 hA''.le)
  have hinv : 1 / A'' ≤ 1 / A' := one_div_le_one_div_of_le hA' hAA
  have hquad : ∀ L, e L ≤ 1 / A'' → e (L + 1) ≤ A'' * e L ^ 2 := by
    intro L hL
    have hLA : e L ≤ 1 / A' := hL.trans hinv
    have hCe : C * e L ≤ C / A' := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hLA hC
    have hbase : 0 < 1 - C / A' := by linarith
    have hpow : (1 - C / A') ^ n ≤ (1 - C * e L) ^ n :=
      pow_le_pow_left₀ hbase.le (by linarith) n
    have hpos : 0 < (1 - C / A') ^ n := pow_pos hbase n
    have hJ : A * e L ^ 2 + B * e L ^ 3 ≤ A' * e L ^ 2 :=
      cubic_absorb hB hLA habs
    exact (hstep L hLA).trans (conditioned_step_le hA''.le hpos hpow hJ hacc)
  have hinvariant : ∀ L, e L ≤ 1 / A'' := by
    intro L
    induction L with
    | zero => exact h0
    | succ L ih =>
      exact (hquad L ih).trans ((quad_step_le_self hA'' (he L) ih).trans ih)
  exact agp_double_exp_bound A'' e hA''.le he (fun L => hquad L (hinvariant L))

/-- **The published Steane threshold statement.** With `A = 35235`,
`B = 31519775`, `C = 50` and eight independent ancilla blocks, a rate sequence
obeying the source's recursion and starting at most at `1/36511` satisfies
`36511 · e L ≤ (36511 · e 0) ^ 2 ^ L`. -/
theorem steane_published_recursion (e : ℕ → ℝ) (he : ∀ L, 0 ≤ e L)
    (h0 : e 0 ≤ steanePublishedThreshold)
    (hstep : ∀ L, e L ≤ 1 / 36108 →
      e (L + 1) ≤ (35235 * e L ^ 2 + 31519775 * e L ^ 3) / (1 - 50 * e L) ^ 8) :
    ∀ L, 36511 * e L ≤ (36511 * e 0) ^ 2 ^ L :=
  published_recursion_double_exp (A := 35235) (B := 31519775) (C := 50)
    (A' := 36108) (A'' := 36511) (n := 8) e (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) steane_cubic_absorb steane_acceptance_indep he h0 hstep

/-- **The Steane recursion without independence of the ancilla blocks.** With
the union bound over the eight blocks the acceptance probability is at least
`1 − 8 · 50 · e L`, and the same closed bound holds with `36513` below
`1/36513`. -/
theorem steane_published_recursion_union (e : ℕ → ℝ) (he : ∀ L, 0 ≤ e L)
    (h0 : e 0 ≤ steaneUnionBoundThreshold)
    (hstep : ∀ L, e L ≤ 1 / 36108 →
      e (L + 1) ≤ (35235 * e L ^ 2 + 31519775 * e L ^ 3) / (1 - 8 * 50 * e L)) :
    ∀ L, 36513 * e L ≤ (36513 * e 0) ^ 2 ^ L := by
  refine published_recursion_double_exp (A := 35235) (B := 31519775) (C := 8 * 50)
    (A' := 36108) (A'' := 36513) (n := 1) e (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) steane_cubic_absorb ?_ he h0 ?_
  · simpa using steane_acceptance_union
  · simpa using hstep

/-! ## 5. From local stochastic noise to the closed bound

The level-reduction theorem gives the recursion with pairs and triples for a
failure probability, with no post-selection, and absorption closes it. The
source's count `35,235` is of pairs that cause failure together with acceptance
of all ancillas, and its rates are conditioned on acceptance; the theorem below
uses the same two counts as hypotheses on the witnessing sets and does not model
acceptance. It is not a statement of the source.
-/

/-- The cubic recursion sequence is dominated by the quadratic sequence with
`A'`, and stays below `1/A'`, when `A'` absorbs and `ε₀ ≤ 1/A'`. -/
theorem agpCubicSeq_le_agpLevelSequence (A B : ℕ) {A' : ℝ} (ε₀ : NNReal)
    (hA' : 0 < A') (habs : (A : ℝ) + (B : ℝ) / A' ≤ A') (h0 : (ε₀ : ℝ) ≤ 1 / A') :
    ∀ L, (agpCubicSeq A B ε₀ L : ℝ) ≤ agpLevelSequence A' (ε₀ : ℝ) L ∧
      agpLevelSequence A' (ε₀ : ℝ) L ≤ 1 / A' := by
  intro L
  induction L with
  | zero => exact ⟨le_rfl, h0⟩
  | succ L ih =>
    obtain ⟨hle, hbd⟩ := ih
    have hc0 : (0 : ℝ) ≤ agpCubicSeq A B ε₀ L := NNReal.coe_nonneg _
    have hs0 : 0 ≤ agpLevelSequence A' (ε₀ : ℝ) L :=
      agpLevelSequence_nonneg A' ε₀ hA'.le (NNReal.coe_nonneg _) L
    refine ⟨?_, ?_⟩
    · rw [agpCubicSeq_succ, agpLevelSequence_succ]
      push_cast
      calc (A : ℝ) * (agpCubicSeq A B ε₀ L : ℝ) ^ 2
            + (B : ℝ) * (agpCubicSeq A B ε₀ L : ℝ) ^ 3
          ≤ A' * (agpCubicSeq A B ε₀ L : ℝ) ^ 2 :=
            cubic_absorb (Nat.cast_nonneg B) (hle.trans hbd) habs
        _ ≤ A' * agpLevelSequence A' (ε₀ : ℝ) L ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hle 2) hA'.le
    · rw [agpLevelSequence_succ]
      exact (quad_step_le_self hA' hs0 hbd).trans hbd

/-- **Threshold from local stochastic noise, with pairs and triples.** Local
stochastic noise at rate `ε₀ ≤ 1/36108` on the physical locations, and the
pair-and-triple structure with the Steane counts at every level, give
`36108 · P[level-L rectangle fails] ≤ (36108 · ε₀) ^ 2 ^ L`. This is the recursion
without post-selection at those counts; the source's recursion, conditioned on
ancilla acceptance, is `steane_published_recursion`. -/
theorem steane_localStoch_failure_double_exp
    {μ : Measure Ω} {Loc : ℕ → Type*} [∀ L, DecidableEq (Loc L)]
    (fail : ∀ L, Loc L → Set Ω)
    (pairs triples : ∀ L, Loc (L + 1) → Finset (Finset (Loc L)))
    (ε₀ : NNReal)
    (hbase : LocalStoch μ (fail 0) (ε₀ : ℝ≥0∞))
    (hpairs : ∀ L j, ∀ S ∈ pairs L j, S.card = 2)
    (htriples : ∀ L j, ∀ S ∈ triples L j, S.card = 3)
    (hA : ∀ L j, (pairs L j).card ≤ 35235) (hB : ∀ L j, (triples L j).card ≤ 31519775)
    (hstruct : ∀ L j, fail (L + 1) j ⊆
      (⋃ S ∈ pairs L j, ⋂ i ∈ S, fail L i) ∪ ⋃ S ∈ triples L j, ⋂ i ∈ S, fail L i)
    (hdisj : ∀ L j j', j ≠ j' → ∀ S ∈ pairs L j ∪ triples L j,
      ∀ S' ∈ pairs L j' ∪ triples L j', Disjoint S S')
    (hbelow : (ε₀ : ℝ) ≤ 1 / 36108) :
    ∀ L i, (36108 : ℝ) * (μ (fail L i)).toReal ≤ ((36108 : ℝ) * (ε₀ : ℝ)) ^ 2 ^ L := by
  intro L i
  have hbound := levelFailure_le_agpCubicSeq fail pairs triples 35235 31519775 ε₀
    hbase hpairs htriples hA hB hstruct hdisj L i
  have htoReal : (μ (fail L i)).toReal ≤ (agpCubicSeq 35235 31519775 ε₀ L : ℝ) :=
    ENNReal.toReal_le_coe_of_le_coe hbound
  have hdom := (agpCubicSeq_le_agpLevelSequence 35235 31519775 (A' := 36108) ε₀
    (by norm_num) (by norm_num) hbelow L).1
  calc (36108 : ℝ) * (μ (fail L i)).toReal
      ≤ 36108 * agpLevelSequence 36108 (ε₀ : ℝ) L :=
        mul_le_mul_of_nonneg_left (htoReal.trans hdom) (by norm_num)
    _ ≤ ((36108 : ℝ) * (ε₀ : ℝ)) ^ 2 ^ L :=
        agpLevelSequence_double_exp_bound 36108 (ε₀ : ℝ) (by norm_num)
          (NNReal.coe_nonneg _) L

end SKEFTHawking.FaultTolerance.AGP
