/-
Level reduction for local stochastic noise.

A family of failure events is *local stochastic* at rate `p` when every finite
set `R` of locations fails jointly with probability at most `p ^ R.card`. No
independence is assumed. This is Definition 12 of Gottesman's review
(arXiv:0904.2557), whose Theorem 9 is level reduction for it. The threshold
theorems of Aliferis–Gottesman–Preskill (arXiv:quant-ph/0504218, Theorems 1–3)
are stated for *independent* stochastic noise; their §11.1 remarks that the
proof works when each fault path with `r` faulty locations has probability at
most `ε^r`. The theorems here derive the recursion of that paper (eq. 16) from
the weaker `p ^ r` hypothesis.

Level reduction: if every level-`(L+1)` rectangle fails only when all members
of one of its witnessing sets of level-`L` constituents fail, the witnessing
sets of distinct rectangles are disjoint, and the level-`L` failures are local
stochastic at rate `p`, then the level-`(L+1)` failures are local stochastic at
rate `∑ S, p ^ S.card`, the sum over the witnessing sets of one rectangle. With
at most `A` pairs and at most `B` triples as witnessing sets this is the
recursion `A p² + B p³`.

Scope of the disjointness hypothesis. `localStoch_levelReduction` and the
theorems over levels take one fixed assignment of witnessing sets with the sets
of distinct rectangles disjoint. That holds for rectangles built from disjoint
blocks of constituents. It does not hold for the extended rectangles of a
circuit, where adjacent ones share an error-correction block; the published
proofs handle the overlap by truncating one of two overlapping rectangles, and
which one is truncated depends on the fault path. `localStoch_levelReduction_local`
is the form for that situation: the witnessing sets may be chosen separately for
each finite set `R` of rectangles, and need be disjoint only within `R`. That a
concrete circuit's rectangles admit such a choice with the published counts is
not proved here.

No-go theorems (`localStoch_not_submul`, `pairwise_at_base_not_sufficient`,
`copied_conclusion_fails`, `copied_not_localStoch`) show that the pairwise hypothesis of
`levelFailure_le_agpSeq` is neither implied by local stochastic noise nor
sufficient at level 0 alone:

* `localStoch_not_submul`: a local stochastic model in which the joint failure
  probability of any two distinct locations exceeds the product of their
  marginals;
* `pairwise_at_base_not_sufficient`: a model with the base rate, the pair
  structure at every level and pairwise sub-multiplicativity at level 0, in
  which all level-1 rectangles fail together and the failure probability stays
  at `1/4` at every level `≥ 1`, above the pair recursion's value.

External inputs, not proved here: that a concrete circuit's rectangles satisfy
the structure hypothesis with the published counts, and that a good rectangle
simulates correctly.
-/

import Mathlib
import SKEFTHawking.FaultTolerance.ConcatenatedComposition

set_option autoImplicit false

namespace SKEFTHawking.FaultTolerance

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {ι κ : Type*}

/-! ## 1. Local stochastic noise -/

/-- **Local stochastic noise at rate `p`**: every finite set of locations fails
jointly with probability at most `p ^ (number of locations)`. -/
def LocalStoch (μ : Measure Ω) (fail : ι → Set Ω) (p : ℝ≥0∞) : Prop :=
  ∀ R : Finset ι, μ (⋂ i ∈ R, fail i) ≤ p ^ R.card

/-- A single location fails with probability at most `p`. -/
theorem LocalStoch.measure_le {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0∞}
    (h : LocalStoch μ fail p) (i : ι) : μ (fail i) ≤ p := by
  simpa using h {i}

/-- Two distinct locations fail jointly with probability at most `p ^ 2`. -/
theorem LocalStoch.measure_inter_le {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0∞}
    (h : LocalStoch μ fail p) {i j : ι} (hij : i ≠ j) :
    μ (fail i ∩ fail j) ≤ p ^ 2 := by
  classical
  have := h {i, j}
  rwa [Finset.set_biInter_insert, Finset.set_biInter_singleton,
    Finset.card_pair hij] at this

/-- The rate can be raised. -/
theorem LocalStoch.mono {μ : Measure Ω} {fail : ι → Set Ω} {p q : ℝ≥0∞}
    (h : LocalStoch μ fail p) (hpq : p ≤ q) : LocalStoch μ fail q :=
  fun R => (h R).trans (pow_le_pow_left' hpq _)

/-! ## 2. Level reduction -/

/-- The induction behind level reduction, carrying a set `T` of constituents
already required to fail. -/
theorem localStoch_levelReduction_aux [DecidableEq ι]
    {μ : Measure Ω} {fail : ι → Set Ω} {fail' : κ → Set Ω} {p q : ℝ≥0∞}
    (W : κ → Finset (Finset ι))
    (hloc : LocalStoch μ fail p)
    (hstruct : ∀ j, fail' j ⊆ ⋃ S ∈ W j, ⋂ i ∈ S, fail i)
    (hdisj : ∀ j j', j ≠ j' → ∀ S ∈ W j, ∀ S' ∈ W j', Disjoint S S')
    (hsum : ∀ j, ∑ S ∈ W j, p ^ S.card ≤ q)
    (R : Finset κ) :
    ∀ T : Finset ι, (∀ j ∈ R, ∀ S ∈ W j, Disjoint T S) →
      μ ((⋂ i ∈ T, fail i) ∩ ⋂ j ∈ R, fail' j) ≤ p ^ T.card * q ^ R.card := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    intro T _
    simpa using hloc T
  | insert j R hj ih =>
    intro T hT
    have hsub : (⋂ i ∈ T, fail i) ∩ ⋂ k ∈ insert j R, fail' k
        ⊆ ⋃ S ∈ W j, ((⋂ i ∈ T ∪ S, fail i) ∩ ⋂ k ∈ R, fail' k) := by
      intro ω hω
      rw [Finset.set_biInter_insert] at hω
      obtain ⟨hωT, hωj, hωR⟩ := hω
      have hω' := hstruct j hωj
      simp only [Set.mem_iUnion, Set.mem_iInter, exists_prop] at hω' hωT
      obtain ⟨S, hS, hSf⟩ := hω'
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨S, hS, ?_, hωR⟩
      simp only [Set.mem_iInter]
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hωT i hi
      · exact hSf i hi
    calc μ ((⋂ i ∈ T, fail i) ∩ ⋂ k ∈ insert j R, fail' k)
        ≤ μ (⋃ S ∈ W j, ((⋂ i ∈ T ∪ S, fail i) ∩ ⋂ k ∈ R, fail' k)) :=
          measure_mono hsub
      _ ≤ ∑ S ∈ W j, μ ((⋂ i ∈ T ∪ S, fail i) ∩ ⋂ k ∈ R, fail' k) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ S ∈ W j, p ^ (T ∪ S).card * q ^ R.card := by
          refine Finset.sum_le_sum fun S hS => ih (T ∪ S) ?_
          intro k hk S' hS'
          refine Finset.disjoint_union_left.mpr
            ⟨hT k (Finset.mem_insert_of_mem hk) S' hS', ?_⟩
          exact hdisj j k (fun h => hj (h ▸ hk)) S hS S' hS'
      _ = ∑ S ∈ W j, p ^ T.card * q ^ R.card * p ^ S.card := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.card_union_of_disjoint (hT j (Finset.mem_insert_self j R) S hS),
            pow_add]
          ring
      _ = p ^ T.card * q ^ R.card * ∑ S ∈ W j, p ^ S.card := by
          rw [Finset.mul_sum]
      _ ≤ p ^ T.card * q ^ R.card * q := by
          gcongr
          exact hsum j
      _ = p ^ T.card * q ^ (insert j R).card := by
          rw [Finset.card_insert_of_notMem hj, pow_succ, mul_assoc]

/-- **Level reduction for local stochastic noise.** If each rectangle `j` fails
only when all members of some witnessing set `S ∈ W j` of constituents fail,
witnessing sets of distinct rectangles are disjoint, and the constituents are
local stochastic at rate `p`, then the rectangles are local stochastic at any
rate `q` bounding `∑ S ∈ W j, p ^ S.card`. No independence is used. -/
theorem localStoch_levelReduction
    {μ : Measure Ω} {fail : ι → Set Ω} {fail' : κ → Set Ω} {p q : ℝ≥0∞}
    (W : κ → Finset (Finset ι))
    (hloc : LocalStoch μ fail p)
    (hstruct : ∀ j, fail' j ⊆ ⋃ S ∈ W j, ⋂ i ∈ S, fail i)
    (hdisj : ∀ j j', j ≠ j' → ∀ S ∈ W j, ∀ S' ∈ W j', Disjoint S S')
    (hsum : ∀ j, ∑ S ∈ W j, p ^ S.card ≤ q) :
    LocalStoch μ fail' q := by
  classical
  intro R
  have h := localStoch_levelReduction_aux W hloc hstruct hdisj hsum R ∅
    (fun _ _ _ _ => Finset.disjoint_empty_left _)
  simpa using h

/-- **Level reduction with witnessing sets chosen per set of rectangles.** For
each finite set `R` of rectangles there is an assignment of witnessing sets,
valid for the joint failure of `R` and disjoint across distinct members of `R`.
This is the form that allows overlapping rectangles, where the choice depends
on which rectangles are considered together. -/
theorem localStoch_levelReduction_local
    {μ : Measure Ω} {fail : ι → Set Ω} {fail' : κ → Set Ω} {p q : ℝ≥0∞}
    (hloc : LocalStoch μ fail p)
    (h : ∀ R : Finset κ, ∃ W : κ → Finset (Finset ι),
      ((⋂ j ∈ R, fail' j) ⊆ ⋂ j ∈ R, ⋃ S ∈ W j, ⋂ i ∈ S, fail i) ∧
      (∀ j ∈ R, ∀ j' ∈ R, j ≠ j' → ∀ S ∈ W j, ∀ S' ∈ W j', Disjoint S S') ∧
      (∀ j ∈ R, ∑ S ∈ W j, p ^ S.card ≤ q)) :
    LocalStoch μ fail' q := by
  classical
  intro R
  obtain ⟨W, hsub, hdisj, hsum⟩ := h R
  -- Apply the fixed-assignment theorem to the rectangles of `R` only.
  have hred : LocalStoch μ (fun j : R => ⋃ S ∈ W j, ⋂ i ∈ S, fail i) q :=
    localStoch_levelReduction (fun j : R => W j) hloc (fun _ => subset_rfl)
      (fun j j' hjj' S hS S' hS' =>
        hdisj j j.2 j' j'.2 (fun e => hjj' (Subtype.ext e)) S hS S' hS')
      (fun j => hsum j j.2)
  have hR := hred Finset.univ
  have hset : (⋂ j ∈ (Finset.univ : Finset R), ⋃ S ∈ W j, ⋂ i ∈ S, fail i)
      = ⋂ j ∈ R, ⋃ S ∈ W j, ⋂ i ∈ S, fail i := by
    ext ω
    simp only [Finset.mem_univ, Set.iInter_true, Set.mem_iInter, Subtype.forall]
  rw [hset] at hR
  calc μ (⋂ j ∈ R, fail' j) ≤ μ (⋂ j ∈ R, ⋃ S ∈ W j, ⋂ i ∈ S, fail i) :=
        measure_mono hsub
    _ ≤ q ^ (Finset.univ : Finset R).card := hR
    _ = q ^ R.card := by simp

/-- The weight of a witnessing family made of at most `A` pairs and at most `B`
triples is at most `A p² + B p³`. -/
theorem sum_pow_card_pairs_triples_le [DecidableEq ι]
    (P Q : Finset (Finset ι)) (A B : ℕ) (p : ℝ≥0∞)
    (hP : ∀ S ∈ P, S.card = 2) (hQ : ∀ S ∈ Q, S.card = 3)
    (hA : P.card ≤ A) (hB : Q.card ≤ B) :
    ∑ S ∈ P ∪ Q, p ^ S.card ≤ (A : ℝ≥0∞) * p ^ 2 + (B : ℝ≥0∞) * p ^ 3 := by
  have hPQ : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun S hSP hSQ => ?_
    have h2 := hP S hSP
    have h3 := hQ S hSQ
    omega
  rw [Finset.sum_union hPQ]
  have h1 : ∑ S ∈ P, p ^ S.card = (P.card : ℝ≥0∞) * p ^ 2 := by
    rw [Finset.sum_congr rfl (fun S hS => by rw [hP S hS]), Finset.sum_const,
      nsmul_eq_mul]
  have h2 : ∑ S ∈ Q, p ^ S.card = (Q.card : ℝ≥0∞) * p ^ 3 := by
    rw [Finset.sum_congr rfl (fun S hS => by rw [hQ S hS]), Finset.sum_const,
      nsmul_eq_mul]
  rw [h1, h2]
  have hA' : (P.card : ℝ≥0∞) ≤ (A : ℝ≥0∞) := by exact_mod_cast hA
  have hB' : (Q.card : ℝ≥0∞) ≤ (B : ℝ≥0∞) := by exact_mod_cast hB
  gcongr

/-- **Level reduction with the two published failure routes.** A rectangle
fails only if all members of a malignant pair fail, or all members of a triple
fail; there are at most `A` pairs and at most `B` triples per rectangle; the
constituent sets of distinct rectangles are disjoint. Then local stochastic
noise at rate `p` on the constituents gives local stochastic noise at rate
`A p² + B p³` on the rectangles. -/
theorem localStoch_levelReduction_pairs_triples [DecidableEq ι]
    {μ : Measure Ω} {fail : ι → Set Ω} {fail' : κ → Set Ω} {p : ℝ≥0∞}
    (pairs triples : κ → Finset (Finset ι)) (A B : ℕ)
    (hloc : LocalStoch μ fail p)
    (hpairs : ∀ j, ∀ S ∈ pairs j, S.card = 2)
    (htriples : ∀ j, ∀ S ∈ triples j, S.card = 3)
    (hA : ∀ j, (pairs j).card ≤ A) (hB : ∀ j, (triples j).card ≤ B)
    (hstruct : ∀ j, fail' j ⊆
      (⋃ S ∈ pairs j, ⋂ i ∈ S, fail i) ∪ ⋃ S ∈ triples j, ⋂ i ∈ S, fail i)
    (hdisj : ∀ j j', j ≠ j' → ∀ S ∈ pairs j ∪ triples j,
      ∀ S' ∈ pairs j' ∪ triples j', Disjoint S S') :
    LocalStoch μ fail' ((A : ℝ≥0∞) * p ^ 2 + (B : ℝ≥0∞) * p ^ 3) := by
  refine localStoch_levelReduction (fun j => pairs j ∪ triples j) hloc ?_ hdisj ?_
  · intro j
    refine (hstruct j).trans ?_
    rw [Finset.set_biUnion_union]
  · intro j
    exact sum_pow_card_pairs_triples_le (pairs j) (triples j) A B p
      (hpairs j) (htriples j) (hA j) (hB j)

/-! ## 3. The recursion over levels -/

/-- The published level recursion with the cubic term, valued in `ℝ≥0`:
`s (L+1) = A · s L ² + B · s L ³`. -/
def agpCubicSeq (A B : ℕ) (ε₀ : NNReal) : ℕ → NNReal
  | 0 => ε₀
  | L + 1 => A * (agpCubicSeq A B ε₀ L) ^ 2 + B * (agpCubicSeq A B ε₀ L) ^ 3

@[simp] theorem agpCubicSeq_zero (A B : ℕ) (ε₀ : NNReal) :
    agpCubicSeq A B ε₀ 0 = ε₀ := rfl

@[simp] theorem agpCubicSeq_succ (A B : ℕ) (ε₀ : NNReal) (L : ℕ) :
    agpCubicSeq A B ε₀ (L + 1)
      = A * (agpCubicSeq A B ε₀ L) ^ 2 + B * (agpCubicSeq A B ε₀ L) ^ 3 := rfl

/-- With no triples the cubic recursion is the pair recursion `agpSeq`. -/
theorem agpCubicSeq_zero_triples (A : ℕ) (ε₀ : NNReal) (L : ℕ) :
    agpCubicSeq A 0 ε₀ L = agpSeq (A : NNReal) ε₀ L := by
  induction L with
  | zero => rfl
  | succ L ih => simp [ih]

/-- **Local stochastic noise at every level.** Local stochastic noise at rate
`ε₀` on the physical locations, with the pair-and-triple structure at every
level, gives local stochastic noise at rate `agpCubicSeq A B ε₀ L` on the
level-`L` rectangles. The only probabilistic hypothesis is the one at level 0. -/
theorem localStoch_level
    {μ : Measure Ω} {Loc : ℕ → Type*} [∀ L, DecidableEq (Loc L)]
    (fail : ∀ L, Loc L → Set Ω)
    (pairs triples : ∀ L, Loc (L + 1) → Finset (Finset (Loc L)))
    (A B : ℕ) (ε₀ : NNReal)
    (hbase : LocalStoch μ (fail 0) (ε₀ : ℝ≥0∞))
    (hpairs : ∀ L j, ∀ S ∈ pairs L j, S.card = 2)
    (htriples : ∀ L j, ∀ S ∈ triples L j, S.card = 3)
    (hA : ∀ L j, (pairs L j).card ≤ A) (hB : ∀ L j, (triples L j).card ≤ B)
    (hstruct : ∀ L j, fail (L + 1) j ⊆
      (⋃ S ∈ pairs L j, ⋂ i ∈ S, fail L i) ∪ ⋃ S ∈ triples L j, ⋂ i ∈ S, fail L i)
    (hdisj : ∀ L j j', j ≠ j' → ∀ S ∈ pairs L j ∪ triples L j,
      ∀ S' ∈ pairs L j' ∪ triples L j', Disjoint S S') :
    ∀ L, LocalStoch μ (fail L) ((agpCubicSeq A B ε₀ L : NNReal) : ℝ≥0∞) := by
  intro L
  induction L with
  | zero => simpa using hbase
  | succ L ih =>
    have h := localStoch_levelReduction_pairs_triples (pairs L) (triples L) A B ih
      (hpairs L) (htriples L) (hA L) (hB L) (hstruct L) (hdisj L)
    rw [agpCubicSeq_succ]
    push_cast
    exact h

/-- **Each level-`L` rectangle fails with probability at most the recursion's
value**, from local stochastic noise at level 0 alone. -/
theorem levelFailure_le_agpCubicSeq
    {μ : Measure Ω} {Loc : ℕ → Type*} [∀ L, DecidableEq (Loc L)]
    (fail : ∀ L, Loc L → Set Ω)
    (pairs triples : ∀ L, Loc (L + 1) → Finset (Finset (Loc L)))
    (A B : ℕ) (ε₀ : NNReal)
    (hbase : LocalStoch μ (fail 0) (ε₀ : ℝ≥0∞))
    (hpairs : ∀ L j, ∀ S ∈ pairs L j, S.card = 2)
    (htriples : ∀ L j, ∀ S ∈ triples L j, S.card = 3)
    (hA : ∀ L j, (pairs L j).card ≤ A) (hB : ∀ L j, (triples L j).card ≤ B)
    (hstruct : ∀ L j, fail (L + 1) j ⊆
      (⋃ S ∈ pairs L j, ⋂ i ∈ S, fail L i) ∪ ⋃ S ∈ triples L j, ⋂ i ∈ S, fail L i)
    (hdisj : ∀ L j j', j ≠ j' → ∀ S ∈ pairs L j ∪ triples L j,
      ∀ S' ∈ pairs L j' ∪ triples L j', Disjoint S S') :
    ∀ L i, μ (fail L i) ≤ ((agpCubicSeq A B ε₀ L : NNReal) : ℝ≥0∞) :=
  fun L i => (localStoch_level fail pairs triples A B ε₀ hbase hpairs htriples hA hB
    hstruct hdisj L).measure_le i

/-! ## 3a. The pair-only recursion under a hypothesis both models supply

`levelFailure_le_agpSeq` assumes that malignant pairs are sub-multiplicative at
every level. The form below assumes only that each malignant pair fails jointly
with probability at most the square of the current rate. Sub-multiplicativity
with the rate bound implies it, and so does local stochastic noise at each
level for pairs of distinct constituents (`LocalStoch.measure_inter_le`).
-/

/-- **The pair-only recursion from a joint-failure bound on malignant pairs.** -/
theorem levelFailure_le_agpSeq_of_pairBound
    {μ : Measure Ω} {Loc : ℕ → Type*}
    (fail : ∀ L, Loc L → Set Ω)
    (malignant : ∀ L, Loc (L + 1) → Finset (Loc L × Loc L))
    (A : ℕ) (ε₀ : NNReal)
    (hbase : ∀ i, μ (fail 0 i) ≤ (ε₀ : ℝ≥0∞))
    (hcard : ∀ L j, (malignant L j).card ≤ A)
    (hstruct : ∀ L j,
      fail (L + 1) j ⊆ ⋃ p ∈ malignant L j, fail L p.1 ∩ fail L p.2)
    (hpair : ∀ L j, ∀ p ∈ malignant L j,
      μ (fail L p.1 ∩ fail L p.2)
        ≤ (((agpSeq (A : NNReal) ε₀ L : NNReal) : ℝ≥0∞)) ^ 2) :
    ∀ L, ∀ i, μ (fail L i) ≤ ((agpSeq (A : NNReal) ε₀ L : NNReal) : ℝ≥0∞) := by
  intro L
  induction L with
  | zero => simpa using hbase
  | succ L _ =>
    intro j
    refine le_trans (measure_mono (hstruct L j)) ?_
    refine le_trans (measure_malignant_union_le (fail L) (malignant L j) (hpair L j)) ?_
    refine le_trans (agp_bound_mono_card _ (hcard L j)) ?_
    rw [agpSeq_succ]
    push_cast
    exact le_rfl

/-! ## 4. No-go: local stochastic noise does not give sub-multiplicativity

All `N` locations fail together with probability `q`, and otherwise none fails.
-/

/-- The two-point model: outcome `true` (every location fails) with probability
`q`, outcome `false` (none fails) with probability `1 - q`. -/
noncomputable def allOrNothing (q : ℝ≥0∞) : Measure Bool :=
  q • Measure.dirac true + (1 - q) • Measure.dirac false

theorem allOrNothing_true (q : ℝ≥0∞) : allOrNothing q {true} = q := by
  simp [allOrNothing]

theorem allOrNothing_univ {q : ℝ≥0∞} (hq : q ≤ 1) : allOrNothing q Set.univ = 1 := by
  simp [allOrNothing, add_tsub_cancel_of_le hq]

/-- The all-or-nothing model with `q = p ^ N` is local stochastic at rate `p`
on `N` locations. -/
theorem allOrNothing_localStoch (N : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1) :
    LocalStoch (allOrNothing (p ^ N)) (fun _ : Fin N => ({true} : Set Bool)) p := by
  intro R
  rcases R.eq_empty_or_nonempty with rfl | hR
  · calc allOrNothing (p ^ N) (⋂ i ∈ (∅ : Finset (Fin N)), ({true} : Set Bool))
        ≤ allOrNothing (p ^ N) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := allOrNothing_univ (pow_le_one' hp N)
      _ = p ^ (∅ : Finset (Fin N)).card := by simp
  · have hset : (⋂ i ∈ R, ({true} : Set Bool)) = {true} := by
      obtain ⟨i, hi⟩ := hR
      ext ω
      simp only [Set.mem_iInter, Set.mem_singleton_iff]
      exact ⟨fun h => h i hi, fun h _ _ => h⟩
    rw [hset, allOrNothing_true]
    exact pow_le_pow_right_of_le_one' hp (by simpa using R.card_le_univ)

/-- **Local stochastic noise does not supply sub-multiplicativity.** For
`0 < p < 1` and `N ≥ 2` locations, the all-or-nothing model is local stochastic
at rate `p`, and the joint failure probability of any two distinct locations is
strictly larger than the product of their marginals. In this model all failure
events coincide: the locations fail together or not at all. -/
theorem localStoch_not_submul (N : ℕ) (hN : 2 ≤ N) {p : ℝ≥0∞} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∃ fail : Fin N → Set Bool,
      LocalStoch (allOrNothing (p ^ N)) fail p ∧
      (∃ i j : Fin N, i ≠ j) ∧
      ∀ i j : Fin N, i ≠ j →
        allOrNothing (p ^ N) (fail i) * allOrNothing (p ^ N) (fail j)
          < allOrNothing (p ^ N) (fail i ∩ fail j) := by
  refine ⟨fun _ => {true}, allOrNothing_localStoch N hp1.le,
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩, fun _ _ _ => ?_⟩
  simp only [Set.inter_self, allOrNothing_true]
  have hq0 : p ^ N ≠ 0 := pow_ne_zero N hp0.ne'
  have hq1 : p ^ N < 1 := pow_lt_one' hp1 (by omega)
  have hqt : p ^ N ≠ ⊤ := (hq1.trans ENNReal.one_lt_top).ne
  have h := ENNReal.mul_lt_mul_left hq0 hqt hq1
  rwa [one_mul] at h

/-! ## 5. No-go: the pairwise hypothesis at level 0 is not sufficient

Two fair independent bits. The level-0 location `(j, a)` fails when bit `a` is
set, whatever `j` is, so the two rectangles `j = false, true` carry copies of
the same noise pattern. Every rectangle's malignant pair is its own two
locations. All level-1 rectangles then fail on the same event, both bits set.
-/

/-- The uniform measure on two bits. -/
noncomputable def twoBits : Measure (Bool × Bool) :=
  (4 : ℝ≥0∞)⁻¹ • (Measure.dirac (true, true) + Measure.dirac (true, false)
    + Measure.dirac (false, true) + Measure.dirac (false, false))

/-- Failure events of the copied-pattern model: at level 0 location `(j, a)`
fails when bit `a` is set; at every higher level each rectangle fails when both
bits are set. -/
def copiedFail : ∀ _L : ℕ, Bool × Bool → Set (Bool × Bool)
  | 0, (_, false) => {ω | ω.1 = true}
  | 0, (_, true) => {ω | ω.2 = true}
  | _ + 1, _ => {(true, true)}

/-- Each rectangle `(j, a)` has the single malignant pair `(j, false), (j, true)`. -/
def copiedMalignant (_L : ℕ) (i : Bool × Bool) :
    Finset ((Bool × Bool) × (Bool × Bool)) :=
  {((i.1, false), (i.1, true))}

theorem copiedFail_zero_inter (j : Bool) :
    copiedFail 0 (j, false) ∩ copiedFail 0 (j, true) = {(true, true)} := by
  ext ⟨a, b⟩
  simp [copiedFail]

theorem twoBits_both : twoBits {(true, true)} = 4⁻¹ := by
  simp [twoBits]

theorem twoBits_first : twoBits {ω | ω.1 = true} = 2⁻¹ := by
  have : (4 : ℝ≥0∞)⁻¹ * 2 = 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  simp [twoBits, Set.indicator, ← this]
  rw [mul_two]

theorem twoBits_second : twoBits {ω | ω.2 = true} = 2⁻¹ := by
  have : (4 : ℝ≥0∞)⁻¹ * 2 = 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  simp [twoBits, Set.indicator, ← this]
  rw [mul_two]

/-- The pair recursion at `A = 1`, `ε₀ = 1/2` is at most `1/4` from level 1 on. -/
theorem agpSeq_one_half_succ_le (L : ℕ) : agpSeq 1 2⁻¹ (L + 1) ≤ 4⁻¹ := by
  induction L with
  | zero =>
    rw [agpSeq_succ, agpSeq_zero, one_mul]
    exact le_of_eq (by norm_num)
  | succ L ih =>
    rw [agpSeq_succ, one_mul]
    calc agpSeq 1 2⁻¹ (L + 1) ^ 2 ≤ (4⁻¹ : NNReal) ^ 2 := pow_le_pow_left' ih 2
      _ ≤ 4⁻¹ := by rw [← NNReal.coe_le_coe]; push_cast; norm_num

/-- The pair recursion at `A = 1`, `ε₀ = 1/2` is below `1/4` from level 2 on. -/
theorem agpSeq_one_half_succ_succ_lt (L : ℕ) : agpSeq 1 2⁻¹ (L + 2) < 4⁻¹ := by
  rw [agpSeq_succ, one_mul]
  calc agpSeq 1 2⁻¹ (L + 1) ^ 2 ≤ (4⁻¹ : NNReal) ^ 2 :=
        pow_le_pow_left' (agpSeq_one_half_succ_le L) 2
    _ < 4⁻¹ := by norm_num

/-- **The pairwise hypothesis at level 0 does not give the recursion.** The
copied-pattern model has base rate `1/2`, one malignant pair per rectangle,
the pair structure at every level (with equality), and sub-multiplicative
malignant pairs at level 0. All level-1 rectangles fail on the same event, and
every rectangle at every level `L ≥ 1` fails with probability `1/4`, which
exceeds the pair recursion's value `agpSeq 1 (1/2) L` for every `L ≥ 2`. -/
theorem pairwise_at_base_not_sufficient :
    (∀ i, twoBits (copiedFail 0 i) ≤ ((2⁻¹ : NNReal) : ℝ≥0∞)) ∧
    (∀ L j, (copiedMalignant L j).card ≤ 1) ∧
    (∀ L j, copiedFail (L + 1) j
      = ⋃ p ∈ copiedMalignant L j, copiedFail L p.1 ∩ copiedFail L p.2) ∧
    (∀ j, ∀ p ∈ copiedMalignant 0 j,
      twoBits (copiedFail 0 p.1 ∩ copiedFail 0 p.2)
        ≤ twoBits (copiedFail 0 p.1) * twoBits (copiedFail 0 p.2)) ∧
    (∀ i i', copiedFail 1 i = copiedFail 1 i') ∧
    (∀ L i, twoBits (copiedFail (L + 1) i) = 4⁻¹) ∧
    (∀ L i, ((agpSeq 1 2⁻¹ (L + 2) : NNReal) : ℝ≥0∞)
      < twoBits (copiedFail (L + 2) i)) := by
  have hhalf : ((2⁻¹ : NNReal) : ℝ≥0∞) = 2⁻¹ := by
    rw [ENNReal.coe_inv (by norm_num)]; rfl
  have hquarter : ((4⁻¹ : NNReal) : ℝ≥0∞) = 4⁻¹ := by
    rw [ENNReal.coe_inv (by norm_num)]; rfl
  have hprod : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, a⟩
    cases a
    · exact le_of_eq (by rw [hhalf]; exact twoBits_first)
    · exact le_of_eq (by rw [hhalf]; exact twoBits_second)
  · intro L j
    simp [copiedMalignant]
  · rintro L ⟨j, a⟩
    simp only [copiedMalignant, Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    cases L with
    | zero => exact (copiedFail_zero_inter j).symm
    | succ L => simp [copiedFail]
  · rintro ⟨j, a⟩ p hp
    simp only [copiedMalignant, Finset.mem_singleton] at hp
    subst hp
    rw [copiedFail_zero_inter]
    show twoBits {(true, true)} ≤ twoBits {ω | ω.1 = true} * twoBits {ω | ω.2 = true}
    rw [twoBits_both, twoBits_first, twoBits_second, hprod]
  · rintro ⟨j, a⟩ ⟨j', a'⟩
    rfl
  · rintro L ⟨j, a⟩
    exact twoBits_both
  · rintro L ⟨j, a⟩
    show _ < twoBits {(true, true)}
    rw [twoBits_both, ← hquarter]
    exact ENNReal.coe_lt_coe.mpr (agpSeq_one_half_succ_succ_lt L)

/-- The conclusion of `levelFailure_le_agpSeq` fails for the copied-pattern
model, whose base rate `1/2` is below the pair-only threshold `1/A = 1`: the
sub-multiplicativity hypothesis at levels `≥ 1` cannot be dropped. -/
theorem copied_conclusion_fails :
    ¬ ∀ L i, twoBits (copiedFail L i) ≤ ((agpSeq 1 2⁻¹ L : NNReal) : ℝ≥0∞) := by
  intro h
  exact absurd (h 2 (false, false))
    (not_le.mpr (pairwise_at_base_not_sufficient.2.2.2.2.2.2 0 (false, false)))

/-- The level-0 failures of the copied-pattern model are not local stochastic
at their base rate `1/2`: the two copies of a location fail together. -/
theorem copied_not_localStoch : ¬ LocalStoch twoBits (copiedFail 0) 2⁻¹ := by
  intro h
  have h2 := h.measure_inter_le (i := (false, false)) (j := (true, false)) (by decide)
  have hset : copiedFail 0 (false, false) ∩ copiedFail 0 (true, false)
      = {ω | ω.1 = true} := Set.inter_self _
  rw [hset, twoBits_first] at h2
  have hlt : ((2 : ℝ≥0∞)⁻¹) ^ 2 < 2⁻¹ := by
    rw [← ENNReal.inv_pow]
    exact ENNReal.inv_lt_inv.mpr (by norm_num)
  exact absurd h2 (not_le.mpr hlt)

end SKEFTHawking.FaultTolerance
