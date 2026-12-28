/-
A noise threshold for minimum-weight matching on a graph, by counting closed paths.

Setting. Faults are the edges of a graph, and a set of faults is seen through its
boundary, the vertices it meets an odd number of times (`incidence`). The decoder
returns a smallest set of edges with the same boundary. The edge `e` is faulty with
local stochastic noise at rate `m e * p`, where the multiplicity `m e` is the number
of places at which something can go wrong and cause `e` (`WeightedLocalStoch`,
`LocalStoch.weighted_of_classes`).

Result. Suppose that next to any edge at a vertex there are at most `k` others there,
with multiplicities that sum to at most `S`. Then `p₀ = 1/(4kS)` is a threshold
(`measure_matchingFailure_le`): if every harmful set without boundary has at least `d`
edges, a wrong outcome has probability at most a constant times the number of edges
times `(p/p₀)^(d/2)`.

Method. A wrong outcome leaves a harmful set without boundary, and a smallest harmful
part of it is a cycle: no proper part of it lacks a boundary (`IsMinimalCycle`). At
least half of the cycle is faulty. The cycles through an edge are counted by walking:
from each vertex the walk goes on along one of the other edges there, and it cannot
close before the cycle is complete (`sum_prod_minimalCycle_le`). With the weight
`1 + m k/S` for each edge the choices at a vertex sum to at most `2k`, which gives
`(4kS p)^(1/2)` for each edge of the cycle.

`BoundedDegreeThreshold` counts connected sets instead and applies to every check
matrix. The count of paths needs columns with exactly two ends. If some faults had one
end, a minimal harmful set could be an open path between two of them, which a walk from
an inner edge does not cover.

Sources. The path count for the toric code goes back to Dennis, Kitaev, Landahl and
Preskill (arXiv:quant-ph/0110143), for independent noise.
-/

import SKEFTHawking.FaultTolerance.BoundedDegreeThreshold

namespace SKEFTHawking.FaultTolerance

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

/-! ### Minimal zero-syndrome sets -/

section Circuit

variable {η ρ : Type*} [Fintype η] [DecidableEq η]

/-- The indicator vector of a set. -/
def indVec (K : Finset η) : η → ZMod 2 := fun e => if e ∈ K then 1 else 0

omit [Fintype η] in
theorem indVec_union {U K : Finset η} (h : Disjoint U K) :
    indVec (U ∪ K) = indVec U + indVec K := by
  funext e
  by_cases h1 : e ∈ U
  · simp [indVec, h1, disjoint_left.1 h h1]
  · simp [indVec, h1]

omit [Fintype η] in
theorem indVec_singleton (e : η) : indVec {e} = Pi.single e 1 := by
  funext x
  by_cases h : x = e <;> simp [indVec, h]

/-- A nonempty set of columns that sum to zero, no proper nonempty subset of which
does. -/
def IsMinimalCycle (H : Matrix ρ η (ZMod 2)) (K : Finset η) : Prop :=
  K.Nonempty ∧ H *ᵥ indVec K = 0 ∧ ∀ U ⊆ K, U.Nonempty → H *ᵥ indVec U = 0 → U = K

theorem restr_eq_indVec {c : η → ZMod 2} {K : Finset η} (hK : K ⊆ binSupp c) :
    restr K c = indVec K := by
  funext e
  by_cases he : e ∈ K
  · have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    simp [restr, indVec, he, h1 _ (mem_binSupp.1 (hK he))]
  · simp [restr, indVec, he]

/-- A zero-syndrome vector outside `W` contains a minimal cycle outside `W`. -/
theorem exists_isMinimalCycle {H : Matrix ρ η (ZMod 2)} {W : Submodule (ZMod 2) (η → ZMod 2)}
    {c : η → ZMod 2} (hc : H *ᵥ c = 0) (hW : c ∉ W) :
    ∃ K ⊆ binSupp c, IsMinimalCycle H K ∧ indVec K ∉ W := by
  classical
  have hself : indVec (binSupp c) = c := by
    rw [← restr_eq_indVec Subset.rfl]
    funext i
    by_cases h : c i = 0 <;> simp [restr, h]
  obtain ⟨K, hK, hmin⟩ := exists_min_image
    ((binSupp c).powerset.filter fun K => H *ᵥ indVec K = 0 ∧ indVec K ∉ W) card
    ⟨binSupp c, by simp [hself, hc, hW]⟩
  simp only [mem_filter, mem_powerset] at hK hmin
  obtain ⟨hKc, hK0, hKW⟩ := hK
  refine ⟨K, hKc, ⟨?_, hK0, fun U hUK hU hU0 => ?_⟩, hKW⟩
  · rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hKW (by convert W.zero_mem; funext e; simp [indVec])
  by_contra hne
  have hsplit : indVec K = indVec U + indVec (K \ U) := by
    rw [← indVec_union disjoint_sdiff, union_sdiff_of_subset hUK]
  have h2 : H *ᵥ indVec (K \ U) = 0 := by
    rwa [hsplit, mulVec_add, hU0, zero_add] at hK0
  have hlt : U.card < K.card := card_lt_card (hUK.ssubset_of_ne hne)
  have hpos := hU.card_pos
  have hsd := card_sdiff_of_subset hUK
  by_cases hUW : indVec U ∈ W
  · have := hmin (K \ U) ⟨sdiff_subset.trans hKc, h2,
      fun h => hKW (hsplit ▸ W.add_mem hUW h)⟩
    omega
  · have := hmin U ⟨hUK.trans hKc, hU0, hUW⟩
    omega

/-- If a smallest correction `c` of the error `e` leaves a residual outside `W`,
then `e` occupies at least half of some minimal cycle outside `W`. -/
theorem exists_half_minimalCycle {H : Matrix ρ η (ZMod 2)}
    {W : Submodule (ZMod 2) (η → ZMod 2)} {e c : η → ZMod 2} (hsyn : H *ᵥ c = H *ᵥ e)
    (hmin : ∀ c', H *ᵥ c' = H *ᵥ e → (binSupp c).card ≤ (binSupp c').card) (hW : e + c ∉ W) :
    ∃ K, IsMinimalCycle H K ∧ indVec K ∉ W ∧ K.card ≤ 2 * (binSupp e ∩ K).card := by
  classical
  have h0 : H *ᵥ (e + c) = 0 := by
    rw [mulVec_add, hsyn]
    exact funext fun r => CharTwo.add_self_eq_zero _
  obtain ⟨K, hKc, hK, hKW⟩ := exists_isMinimalCycle h0 hW
  -- a minimum-weight decoder that answers `c` to the syndrome of `e`
  obtain ⟨D₀, hD₀⟩ := exists_isMinWeightDecoder H
  have hD : IsMinWeightDecoder H (Function.update D₀ (H *ᵥ e) c) := fun x => by
    by_cases hx : H *ᵥ x = H *ᵥ e
    · rw [hx, Function.update_self]
      exact ⟨hsyn, hmin x hx⟩
    · rw [Function.update_of_ne hx]
      exact hD₀ x
  have hle := card_correction_le hD e (K := K) (by
    rw [Function.update_self, restr_eq_indVec hKc]; exact hK.2.1)
  rw [Function.update_self] at hle
  have hcover : K ⊆ (binSupp e ∩ K) ∪ (binSupp c ∩ K) := fun i hi => by
    have hne := mem_binSupp.1 (hKc hi)
    rw [mem_union, mem_inter, mem_inter, mem_binSupp, mem_binSupp]
    by_contra hcon
    push Not at hcon
    have h1 : e i = 0 := by by_contra h; exact hcon.1 h hi
    have h2 : c i = 0 := by by_contra h; exact hcon.2 h hi
    exact hne (by simp [h1, h2])
  have := (card_le_card hcover).trans (card_union_le _ _)
  exact ⟨K, hK, hKW, by omega⟩

end Circuit

/-! ### Cycles in a graph -/

section Graph

variable {η V : Type*} [Fintype η] [DecidableEq η] [DecidableEq V]

/-- The incidence matrix of the graph whose edge `e` joins `s e` and `t e`. Several
edges may join the same vertices; the column of a loop is zero. -/
def incidence (s t : η → V) : Matrix V η (ZMod 2) := fun v e =>
  (if s e = v then 1 else 0) + if t e = v then 1 else 0

/-- The edges at `v` other than `e`. -/
def otherEdges (s t : η → V) (e : η) (v : V) : Finset η :=
  univ.filter fun e' => e' ≠ e ∧ (s e' = v ∨ t e' = v)

theorem incidence_mulVec_singleton (s t : η → V) (e : η) :
    incidence s t *ᵥ indVec {e} = Pi.single (s e) 1 + Pi.single (t e) 1 := by
  rw [indVec_singleton, mulVec_single_one]
  funext v
  simp [incidence, Pi.single_apply, eq_comm]

/-- **Counting cycles by walking.** Let a set `U` of edges have the two ends `v₀`
and `v`, the edge `e ∈ U` being at `v`. A minimal cycle that contains `U` and is
larger must leave `v` by an edge outside `U`. So if the weights of the edges at a
vertex other than a given one sum to at most `A`, the minimal cycles with `n` more
edges than `U`, weighted by the product over these edges, sum to at most `A ^ n`. -/
theorem sum_prod_minimalCycle_le {s t : η → V} {w : η → ℝ≥0} {A : ℝ≥0}
    (hA : ∀ e v, (s e = v ∨ t e = v) → ∑ e' ∈ otherEdges s t e v, w e' ≤ A) (n : ℕ) :
    ∀ (U : Finset η) (e : η) (v₀ v : V), e ∈ U → (s e = v ∨ t e = v) →
      incidence s t *ᵥ indVec U = Pi.single v₀ 1 + Pi.single v 1 →
      ∀ F : Finset (Finset η),
        (∀ K ∈ F, IsMinimalCycle (incidence s t) K ∧ U ⊆ K ∧ K.card = U.card + n) →
        ∑ K ∈ F, ∏ x ∈ K \ U, w x ≤ A ^ n := by
  classical
  induction n with
  | zero =>
    intro U e v₀ v _ _ _ F hF
    have h1 : ∀ K ∈ F, K = U := fun K hK =>
      (eq_of_subset_of_card_le (hF K hK).2.1 (hF K hK).2.2.le).symm
    calc ∑ K ∈ F, ∏ x ∈ K \ U, w x ≤ ∑ K ∈ {U}, ∏ x ∈ K \ U, w x :=
          sum_le_sum_of_subset fun K hK => mem_singleton.2 (h1 K hK)
      _ = A ^ 0 := by simp
  | succ n ih =>
    intro U e v₀ v heU hev hU F hF
    -- the next edge
    have hstep : ∀ K ∈ F, ∃ e' ∈ otherEdges s t e v, e' ∈ K ∧ e' ∉ U ∧ s e' ≠ t e' := by
      intro K hK
      obtain ⟨⟨-, hK0, hKmin⟩, hUK, hcard⟩ := hF K hK
      have hne : v₀ ≠ v := by
        rintro rfl
        have h1 : U = K := hKmin U hUK ⟨e, heU⟩ (by
          rw [hU]; exact funext fun r => CharTwo.add_self_eq_zero _)
        rw [h1] at hcard; omega
      have h1 : (incidence s t *ᵥ indVec (K \ U)) v ≠ 0 := by
        have h2 : incidence s t *ᵥ indVec (K \ U) = incidence s t *ᵥ indVec U := by
          have h3 : indVec K = indVec U + indVec (K \ U) := by
            rw [← indVec_union disjoint_sdiff, union_sdiff_of_subset hUK]
          rw [h3, mulVec_add] at hK0
          exact funext fun r => (CharTwo.add_eq_zero.1 (congrFun hK0 r)).symm
        rw [h2, hU]
        simp [hne.symm]
      obtain ⟨e', -, he'⟩ := exists_ne_zero_of_sum_ne_zero h1
      have h2 := left_ne_zero_of_mul he'
      have h3 : e' ∈ K \ U := by
        by_contra h; exact right_ne_zero_of_mul he' (by simp [indVec, h])
      rw [mem_sdiff] at h3
      refine ⟨e', ?_, h3.1, h3.2, fun h => h2 ?_⟩
      · simp only [otherEdges, mem_filter, mem_univ, true_and]
        refine ⟨fun h => h3.2 (h ▸ heU), ?_⟩
        by_contra hcon
        push Not at hcon
        exact h2 (by simp [incidence, hcon.1, hcon.2])
      · simp only [incidence, h]; exact CharTwo.add_self_eq_zero _
    let G : η → Finset (Finset η) := fun e' => F.filter fun K => e' ∈ K ∧ e' ∉ U ∧ s e' ≠ t e'
    have hprod : ∀ e' ∈ otherEdges s t e v,
        ∑ K ∈ G e', ∏ x ∈ K \ U, w x ≤ w e' * A ^ n := by
      intro e' he'
      by_cases hU' : e' ∉ U ∧ s e' ≠ t e'
      swap
      · have : G e' = ∅ := filter_eq_empty_iff.2 fun K _ h => hU' h.2
        rw [this, sum_empty]; exact zero_le
      obtain ⟨he'U, hloop⟩ := hU'
      have hinc := (mem_filter.1 he').2.2
      have hsplit : ∀ K ∈ G e', ∏ x ∈ K \ U, w x = w e' * ∏ x ∈ K \ insert e' U, w x := by
        intro K hK
        have h1 : e' ∈ K \ U := mem_sdiff.2 ⟨(mem_filter.1 hK).2.1, he'U⟩
        rw [← mul_prod_erase _ _ h1]
        congr 2
        ext x; simp only [mem_erase, mem_sdiff, mem_insert]; tauto
      rw [sum_congr rfl hsplit, ← mul_sum]
      gcongr
      -- the walk goes on from the other end of `e'`
      obtain ⟨v', hv', hsum⟩ : ∃ v', (s e' = v' ∨ t e' = v') ∧
          incidence s t *ᵥ indVec {e'} = Pi.single v 1 + Pi.single v' 1 := by
        rw [incidence_mulVec_singleton]
        rcases hinc with h | h
        · exact ⟨t e', Or.inr rfl, by rw [h]⟩
        · exact ⟨s e', Or.inl rfl, by rw [h, add_comm]⟩
      refine ih (insert e' U) e' v₀ v' (mem_insert_self _ _) hv' ?_ _ fun K hK => ?_
      · rw [insert_eq, indVec_union (disjoint_singleton_left.2 he'U), mulVec_add, hsum, hU]
        funext r
        simp only [Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero ((Pi.single v 1 : V → ZMod 2) r)
      · obtain ⟨hK1, hK2, -, -⟩ := mem_filter.1 hK
        obtain ⟨h1, h2, h3⟩ := hF K hK1
        refine ⟨h1, insert_subset hK2 h2, ?_⟩
        rw [card_insert_of_notMem he'U, h3]; omega
    calc ∑ K ∈ F, ∏ x ∈ K \ U, w x
        ≤ ∑ K ∈ F, ∑ e' ∈ otherEdges s t e v with e' ∈ K ∧ e' ∉ U ∧ s e' ≠ t e',
            ∏ x ∈ K \ U, w x := sum_le_sum fun K hK => by
          obtain ⟨e', h1, h2⟩ := hstep K hK
          exact single_le_sum (f := fun _ => ∏ x ∈ K \ U, w x) (fun _ _ => zero_le)
            (mem_filter.2 ⟨h1, h2⟩)
      _ = ∑ e' ∈ otherEdges s t e v, ∑ K ∈ G e', ∏ x ∈ K \ U, w x :=
          sum_comm' fun K e' => by simp only [G, mem_filter]; tauto
      _ ≤ ∑ e' ∈ otherEdges s t e v, w e' * A ^ n := sum_le_sum hprod
      _ ≤ A ^ (n + 1) := by
          rw [← sum_mul, pow_succ, mul_comm]
          gcongr
          exact hA e v hev

/-- The minimal cycles of size `m` through the edge `e`, weighted by the product
over their edges, sum to at most `w e * A ^ (m - 1)`. -/
theorem sum_prod_minimalCycle_through_le {s t : η → V} {w : η → ℝ≥0} {A : ℝ≥0}
    (hA : ∀ e v, (s e = v ∨ t e = v) → ∑ e' ∈ otherEdges s t e v, w e' ≤ A) (e : η) {m : ℕ}
    {F : Finset (Finset η)}
    (hF : ∀ K ∈ F, IsMinimalCycle (incidence s t) K ∧ e ∈ K ∧ K.card = m) :
    ∑ K ∈ F, ∏ x ∈ K, w x ≤ w e * A ^ (m - 1) := by
  have h1 : ∀ K ∈ F, ∏ x ∈ K, w x = w e * ∏ x ∈ K \ {e}, w x := fun K hK => by
    rw [sdiff_singleton_eq_erase, mul_prod_erase _ _ (hF K hK).2.1]
  rw [sum_congr rfl h1, ← mul_sum]
  gcongr
  refine sum_prod_minimalCycle_le hA (m - 1) {e} e (s e) (t e) (mem_singleton_self e)
    (Or.inr rfl) (incidence_mulVec_singleton s t e) F fun K hK => ?_
  obtain ⟨h2, h3, h4⟩ := hF K hK
  refine ⟨h2, singleton_subset_iff.2 h3, ?_⟩
  have := card_pos.2 ⟨e, h3⟩
  rw [card_singleton]; omega

end Graph

/-! ### Noise on classes of faults -/

section Noise

variable {Ω η : Type*} [MeasurableSpace Ω]

/-- Local stochastic noise with a rate for each event: the events of a finite set
`R` occur together with probability at most the product of their rates. -/
def WeightedLocalStoch (μ : Measure Ω) (F : η → Set Ω) (q : η → ℝ≥0∞) : Prop :=
  ∀ R : Finset η, μ (⋂ e ∈ R, F e) ≤ ∏ e ∈ R, q e

/-- **Noise on classes.** Let the locations `κ` fail with local stochastic noise at
rate `p`, and let a failed location `l` cause the class `cls ω l`, or none. If only
the locations in `g e` can cause the class `e`, the events "some failed location
causes `e`" are local stochastic with the rates `(g e).card * p`. The sets `g e` may
overlap: one location causes one class at a time, so different classes need
different failed locations. -/
theorem LocalStoch.weighted_of_classes {κ : Type*} {μ : Measure Ω} {fail : κ → Set Ω}
    {p : ℝ≥0∞} (h : LocalStoch μ fail p) (cls : Ω → κ → Option η) {g : η → Finset κ}
    (hg : ∀ ω l e, ω ∈ fail l → cls ω l = some e → l ∈ g e) :
    WeightedLocalStoch μ (fun e => {ω | ∃ l, ω ∈ fail l ∧ cls ω l = some e})
      fun e => (g e).card * p := by
  classical
  intro R
  let I := (R.pi g).filter fun c => Function.Injective fun y : R => c y.1 y.2
  have hsub : (⋂ e ∈ R, {ω | ∃ l, ω ∈ fail l ∧ cls ω l = some e}) ⊆
      ⋃ c ∈ I, ⋂ x ∈ R.attach.image (fun y => c y.1 y.2), fail x := by
    intro ω hω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hω
    choose c hc hcls using hω
    simp only [Set.mem_iUnion, Set.mem_iInter]
    refine ⟨c, mem_filter.2 ⟨mem_pi.2 fun e he => hg ω _ e (hc e he) (hcls e he),
      fun y z hyz => ?_⟩, fun x hx => ?_⟩
    · have h1 := hcls y.1 y.2
      have h2 := hcls z.1 z.2
      simp only at hyz
      rw [hyz, h2] at h1
      exact Subtype.ext (Option.some.inj h1).symm
    · obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      exact hc _ _
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ (p ^ R.card) fun c hc => ?_).trans ?_
  · exact (h _).trans_eq (by rw [card_image_of_injective _ (mem_filter.1 hc).2, card_attach])
  · rw [prod_mul_distrib, prod_const, nsmul_eq_mul]
    gcongr
    refine le_trans (Nat.cast_le.2 (card_filter_le _ _)) ?_
    rw [card_pi]; push_cast; exact le_rfl

end Noise

/-! ### Threshold for matching -/

section Threshold

variable {η V : Type*} [Fintype η] [DecidableEq η] [DecidableEq V]

/-- The rate `1 / (4kS)`: a threshold for matching on a graph where next to any
edge at a vertex there are at most `k` others, with multiplicities that sum to at
most `S`. -/
noncomputable def matchingThreshold (k S : ℕ) : ℝ := 1 / (4 * k * S)

theorem matchingThreshold_pos {k S : ℕ} (hk : 1 ≤ k) (hS : 1 ≤ S) :
    0 < matchingThreshold k S := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (0 : ℝ) < S := by exact_mod_cast hS
  unfold matchingThreshold; positivity

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype η] [DecidableEq η] in
/-- The probability that the events of at least half of the set `K` occur, for
rates `m e * (k / S) * σ²` with `σ ≤ 1`. -/
theorem WeightedLocalStoch.measure_half_le {μ : Measure Ω} {F : η → Set Ω} {a : η → ℝ≥0}
    {σ : ℝ≥0} (hσ : σ ≤ 1) (h : WeightedLocalStoch μ F fun e => (a e * σ ^ 2 : ℝ≥0))
    (K : Finset η) :
    μ (⋃ R ∈ K.powerset.filter fun R => K.card ≤ 2 * R.card, ⋂ e ∈ R, F e) ≤
      (σ ^ K.card * ∏ e ∈ K, (1 + a e) : ℝ≥0) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ R ∈ K.powerset.filter fun R => K.card ≤ 2 * R.card, μ (⋂ e ∈ R, F e)
      ≤ ∑ R ∈ K.powerset.filter fun R => K.card ≤ 2 * R.card,
          ((σ ^ K.card * ∏ e ∈ R, a e : ℝ≥0) : ℝ≥0∞) := sum_le_sum fun R hR => by
        refine (h R).trans ?_
        rw [← ENNReal.ofNNReal_finsetProd, ENNReal.coe_le_coe, prod_mul_distrib, prod_const,
          mul_comm, ← pow_mul]
        gcongr ?_ * _
        exact pow_le_pow_of_le_one zero_le hσ (mem_filter.1 hR).2
    _ ≤ ∑ R ∈ K.powerset, ((σ ^ K.card * ∏ e ∈ R, a e : ℝ≥0) : ℝ≥0∞) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [← ENNReal.ofNNReal_finsetSum, ← mul_sum, prod_one_add]

/-- **Threshold for matching.** The faults are the edges of a graph and the
syndrome of a set of faults is its boundary. Next to any edge at a vertex there are
at most `k` others there, with multiplicities `m` that sum to at most `S`. The
fault `e` occurs with local stochastic noise at rate `m e * p`, and every
zero-syndrome vector outside `W` has weight at least `d`. If `p < p₀ = 1/(4kS)`, a
smallest correction leaves a residual outside `W` with probability at most
`N (S + kM)/(2kS) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`, where `N` is the number of
edges and `M` bounds `m`. -/
theorem measure_matchingFailure_le {s t : η → V} {W : Submodule (ZMod 2) (η → ZMod 2)}
    {d k S M : ℕ} (hk : 1 ≤ k) (hS : 1 ≤ S) {m : η → ℕ} (hM : ∀ e, m e ≤ M)
    (hdeg : ∀ e v, (s e = v ∨ t e = v) → (otherEdges s t e v).card ≤ k)
    (hload : ∀ e v, (s e = v ∨ t e = v) → ∑ e' ∈ otherEdges s t e v, m e' ≤ S)
    (hd : ∀ x : η → ZMod 2, incidence s t *ᵥ x = 0 → x ∉ W → d ≤ (binSupp x).card)
    {μ : Measure Ω} {F : η → Set Ω} {p : ℝ≥0}
    (hF : WeightedLocalStoch μ F fun e => (m e : ℝ≥0∞) * p)
    (hp : (p : ℝ) < matchingThreshold k S)
    {e c : Ω → η → ZMod 2} (he : ∀ ω i, e ω i ≠ 0 → ω ∈ F i)
    (hsyn : ∀ ω, incidence s t *ᵥ c ω = incidence s t *ᵥ e ω)
    (hmin : ∀ ω c', incidence s t *ᵥ c' = incidence s t *ᵥ e ω →
      (binSupp (c ω)).card ≤ (binSupp c').card) :
    μ {ω | e ω + c ω ∉ W} ≤
      ENNReal.ofReal (Fintype.card η * ((S + k * M) / (2 * k * S)) *
        (√(p / matchingThreshold k S) ^ d / (1 - √(p / matchingThreshold k S)))) := by
  classical
  have hk0 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hS0 : (S : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : S ≠ 0)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hp0 := matchingThreshold_pos hk hS
  -- the rates are `a e * σ²`
  set σ : ℝ≥0 := NNReal.sqrt (S / k * p) with hσdef
  let a : η → ℝ≥0 := fun e => m e * (k / S)
  set x : ℝ := √(p / matchingThreshold k S) with hx
  have hxσ : x = 2 * k * σ := by
    rw [hσdef, Real.coe_sqrt, hx, matchingThreshold, div_div_eq_mul_div, div_one]
    push_cast
    rw [show (p : ℝ) * (4 * k * S) = (2 * k) ^ 2 * (S / k * p) by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x < 1 := by
    rw [hx, Real.sqrt_lt' one_pos, one_pow, div_lt_one hp0]; exact hp
  have hσ1 : σ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : (σ : ℝ) ≤ 1 := by nlinarith [σ.coe_nonneg]
    exact_mod_cast h2
  have hrate : ∀ e, (m e : ℝ≥0∞) * p = (a e * σ ^ 2 : ℝ≥0) := fun e => by
    have h1 : (m e : ℝ≥0) * p = a e * σ ^ 2 := by
      rw [hσdef, NNReal.sq_sqrt]; simp only [a]; field_simp
    rw [← h1]; push_cast; rfl
  have hF' : WeightedLocalStoch μ F fun e => (a e * σ ^ 2 : ℝ≥0) := fun R => by
    simpa only [hrate] using hF R
  -- the edges next to an edge weigh at most `2k`
  have hA : ∀ e v, (s e = v ∨ t e = v) →
      ∑ e' ∈ otherEdges s t e v, (1 + a e') ≤ (2 * k : ℝ≥0) := by
    intro e v hev
    rw [sum_add_distrib, sum_const, nsmul_one, two_mul]
    refine add_le_add (by exact_mod_cast hdeg e v hev) ?_
    simp only [a]
    rw [← sum_mul]
    calc (∑ e' ∈ otherEdges s t e v, (m e' : ℝ≥0)) * (k / S) ≤ S * (k / S) := by
          gcongr; exact_mod_cast hload e v hev
      _ = k := by field_simp
  let fam : η → ℕ → Finset (Finset η) := fun e₀ n =>
    univ.filter fun K => IsMinimalCycle (incidence s t) K ∧ e₀ ∈ K ∧ K.card = n
  let bad : Finset η → Set Ω := fun K =>
    ⋃ R ∈ K.powerset.filter fun R => K.card ≤ 2 * R.card, ⋂ e ∈ R, F e
  let I : Finset ℕ := (Ico d (Fintype.card η + 1)).filter (1 ≤ ·)
  have hsub : {ω | e ω + c ω ∉ W} ⊆
      ⋃ e₀ ∈ (univ : Finset η), ⋃ n ∈ I, ⋃ K ∈ fam e₀ n, bad K := by
    intro ω hω
    obtain ⟨K, hK, hKW, hhalf⟩ := exists_half_minimalCycle (hsyn ω) (hmin ω) hω
    obtain ⟨e₀, he₀⟩ := hK.1
    have hsupp : binSupp (indVec K) = K := by ext i; simp [indVec]
    have hdK : d ≤ K.card := hsupp ▸ hd _ hK.2.1 hKW
    simp only [bad, Set.mem_iUnion]
    refine ⟨e₀, mem_univ _, K.card, ?_, K, ?_, binSupp (e ω) ∩ K, ?_, ?_⟩
    · have := card_le_univ K
      have := card_pos.2 ⟨e₀, he₀⟩
      simp only [I, mem_filter, mem_Ico]; omega
    · simp [fam, he₀, hK]
    · exact mem_filter.2 ⟨mem_powerset.2 inter_subset_right, hhalf⟩
    · simp only [Set.mem_iInter]
      exact fun i hi => he ω i (mem_binSupp.1 (mem_inter.1 hi).1)
  have hterm : ∀ e₀, ∀ n ∈ I, μ (⋃ K ∈ fam e₀ n, bad K) ≤
      ENNReal.ofReal ((S + k * M) / (2 * k * S) * x ^ n) := by
    intro e₀ n hn
    have hn1 : 1 ≤ n := (mem_filter.1 hn).2
    calc _ ≤ ∑ K ∈ fam e₀ n, μ (bad K) := measure_biUnion_finset_le _ _
      _ ≤ ∑ K ∈ fam e₀ n, ((σ ^ n * ∏ e ∈ K, (1 + a e) : ℝ≥0) : ℝ≥0∞) :=
          sum_le_sum fun K hK => by
            have hcard : K.card = n := (mem_filter.1 hK).2.2.2
            simpa only [bad, hcard] using hF'.measure_half_le hσ1 K
      _ = ((σ ^ n * ∑ K ∈ fam e₀ n, ∏ e ∈ K, (1 + a e) : ℝ≥0) : ℝ≥0∞) := by
          rw [mul_sum, ENNReal.ofNNReal_finsetSum]
      _ ≤ ((σ ^ n * ((1 + a e₀) * (2 * k) ^ (n - 1)) : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_le_coe]
          gcongr
          exact sum_prod_minimalCycle_through_le hA e₀ fun K hK => (mem_filter.1 hK).2
      _ ≤ _ := by
          rw [← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (m e₀ : ℝ) ≤ M := by exact_mod_cast hM e₀
          have h2 : x ^ n = σ ^ n * ((2 * k) ^ (n - 1) * (2 * k)) := by
            rw [hxσ, ← pow_succ, Nat.sub_add_cancel hn1, ← mul_pow]; congr 1; ring
          simp only [a]
          push_cast
          rw [h2]
          calc (σ : ℝ) ^ n * ((1 + m e₀ * (k / S)) * (2 * k) ^ (n - 1))
              ≤ σ ^ n * ((1 + M * (k / S)) * (2 * k) ^ (n - 1)) := by gcongr
            _ = _ := by field_simp
  have hC : (0 : ℝ) ≤ (S + k * M) / (2 * k * S) := by positivity
  have hsum : ∑ n ∈ I, (S + k * M) / (2 * k * S) * x ^ n ≤
      (S + k * M) / (2 * k * S) * (x ^ d / (1 - x)) := by
    rw [← mul_sum]
    gcongr
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => pow_nonneg hx0 _).trans
      (geom_sum_Ico_le_of_lt_one hx0 hx1)
  calc μ {ω | e ω + c ω ∉ W}
      ≤ ∑ e₀ : η, ∑ n ∈ I, μ (⋃ K ∈ fam e₀ n, bad K) :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
          (sum_le_sum fun v _ => measure_biUnion_finset_le _ _))
    _ ≤ ∑ _e₀ : η, ∑ n ∈ I, ENNReal.ofReal ((S + k * M) / (2 * k * S) * x ^ n) :=
        sum_le_sum fun e₀ _ => sum_le_sum fun n hn => hterm e₀ n hn
    _ ≤ ∑ _e₀ : η, ENNReal.ofReal ((S + k * M) / (2 * k * S) * (x ^ d / (1 - x))) :=
        sum_le_sum fun e₀ _ => by
          rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg hC (pow_nonneg hx0 _)]
          exact ENNReal.ofReal_le_ofReal hsum
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc]

end Threshold

end SKEFTHawking.FaultTolerance
