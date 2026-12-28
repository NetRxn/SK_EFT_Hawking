import SKEFTHawking.BeliefPropagationProbability
import SKEFTHawking.BeliefPropagationTriangle

/-!
# Belief propagation on factor graphs with a cycle

`bp_converges_on_forest` shows that on a finite forest the parallel sum-product
sweep reaches its fixed point after finitely many steps, for all real factors
and all initial messages. This module proves the converse. If the incidence
graph has a cycle, there are nonnegative scope-local binary factors with
positive partition function, and positive initial messages, for which some
normalized variable belief equals `2/3` at arbitrarily late sweeps and `1/2` at
arbitrarily late sweeps (`exists_never_settles`). So convergence of all
normalized beliefs, for all such factors and initial messages, holds exactly on
forests (`acyclic_iff_beliefs_converge`, `acyclic_iff_beliefs_settle`). Three
pair factors on a triangle have no four-cycle and still give such an example
(`fourCycleFree_never_settles`).

## Construction

Each factor on a chosen simple cycle requires its two cycle neighbours to
agree; every other factor is constant. One directed edge of the cycle starts
with the message `(2, 1)` (value at `true`, value at `false`) and all other
messages start at `(1, 1)`. Each sweep moves the ratio `2` one edge along the
cycle, whatever is attached to it.

On a single loop this is the example of Mooij and Kappen, "Sufficient conditions
for convergence of the Sum-Product Algorithm", IEEE Trans. Inf. Theory 53, 4422
(2007), arXiv:cs/0504030, Sec. IV-E.1 at `ε = 0`, where they note that the
messages rotate around the loop. This module embeds it in an arbitrary finite
graph with a cycle.

## Scope

The factors on the cycle take the value `0`, and nothing is proved here for
strictly positive factors. The zeros matter: in the same example Mooij and
Kappen show convergence on a single loop as soon as one factor has `ε > 0`. The
theorem is about the worst case over factors, not about any given model on the
graph. Updates are parallel and undamped.
-/

namespace SKEFTHawking.BeliefPropagation
namespace CycleRotation

open Finset Probability

variable {ν α : Type*}

/-- A simple cycle of the incidence graph, written as a periodic sequence. -/
structure CycleSeq (G : FactorGraph ν α) where
  len : ℕ
  three_le : 3 ≤ len
  c : ℕ → ν ⊕ α
  eq_iff : ∀ i j, c i = c j ↔ i % len = j % len
  adj : ∀ i, (incidenceGraph G).Adj (c i) (c (i + 1))

theorem exists_cycleSeq {G : FactorGraph ν α} (h : ¬ IsAcyclicFactorGraph G) :
    Nonempty (CycleSeq G) := by
  unfold IsAcyclicFactorGraph SimpleGraph.IsAcyclic at h
  push Not at h
  obtain ⟨u, p, hp⟩ := h
  have hl := hp.three_le_length
  refine ⟨⟨p.length, hl, fun i => p.getVert (i % p.length), ?_, ?_⟩⟩
  · intro i j
    refine ⟨fun h => ?_, fun h => by simp only [h]⟩
    have hi := Nat.mod_lt i (by omega : 0 < p.length)
    have hj := Nat.mod_lt j (by omega : 0 < p.length)
    exact hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h
  · intro i
    have hi := Nat.mod_lt i (by omega : 0 < p.length)
    have hs := p.adj_getVert_succ hi
    by_cases hc : i % p.length + 1 < p.length
    · have : (i + 1) % p.length = i % p.length + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p.length), Nat.mod_eq_of_lt hc]
      simpa only [this] using hs
    · have he : i % p.length + 1 = p.length := by omega
      have : (i + 1) % p.length = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p.length), he, Nat.mod_self]
      rw [he, p.getVert_length] at hs
      simpa only [this, p.getVert_zero] using hs

namespace CycleSeq

variable {G : FactorGraph ν α} (C : CycleSeq G)

theorem ne_add_two (i : ℕ) : C.c i ≠ C.c (i + 2) := by
  intro h
  have h3 := C.three_le
  have h' : i ≡ i + 2 [MOD C.len] := (C.eq_iff _ _).1 h
  have := (Nat.modEq_iff_dvd' (by omega)).1 h'
  have := Nat.le_of_dvd (by omega) this
  omega

theorem succ_inj {i j : ℕ} : C.c (i + 1) = C.c (j + 1) ↔ C.c i = C.c j := by
  rw [C.eq_iff, C.eq_iff]
  exact ⟨fun h => Nat.ModEq.add_right_cancel' 1 h, fun h => Nat.ModEq.add_right 1 h⟩

theorem add_len (i : ℕ) : C.c (i + C.len) = C.c i := by
  rw [C.eq_iff, Nat.add_mod_right]

/-- Every position has a predecessor of the form used by the updates. -/
theorem exists_pred (i : ℕ) : ∃ j, C.c (j + 1) = C.c i := by
  refine ⟨i + C.len - 1, ?_⟩
  have := C.three_le
  rw [show i + C.len - 1 + 1 = i + C.len by omega, C.add_len]

end CycleSeq

/-- Ratio of the two entries of a binary message. -/
noncomputable def ratio (g : Bool → ℝ) : ℝ := g true / g false

theorem ratio_eq_one {g : Bool → ℝ} (h : g true = g false) (h0 : 0 < g false) :
    ratio g = 1 := by
  rw [ratio, h, div_self h0.ne']

variable [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α]

/-- The factors on the cycle ask their two cycle neighbours to agree. Every
other factor is constant. -/
noncomputable def cycleWeight {G : FactorGraph ν α} (C : CycleSeq G)
    (a : α) (y : ν → Bool) : ℝ := by
  classical
  exact if ∀ i u w, C.c i = Sum.inl u → C.c (i + 1) = Sum.inr a →
    C.c (i + 2) = Sum.inl w → y u = y w then 1 else 0

section weight
variable {G : FactorGraph ν α} (C : CycleSeq G)

omit [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α] in
theorem cycleWeight_nonneg (a : α) (y : ν → Bool) : 0 ≤ cycleWeight C a y := by
  unfold cycleWeight; split_ifs <;> norm_num

omit [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α] in
theorem cycleWeight_const (a : α) (b : Bool) : cycleWeight C a (fun _ => b) = 1 := by
  simp [cycleWeight]

omit [Fintype α] [DecidableEq ν] [DecidableEq α] in
theorem cycleWeight_scopeLocal : ScopeLocal G (cycleWeight C) := by
  intro a y z h
  unfold cycleWeight
  congr 1
  refine propext (forall_congr' fun i => forall_congr' fun u => forall_congr' fun w => ?_)
  refine imp_congr_right fun h0 => imp_congr_right fun h1 => imp_congr_right fun h2 => ?_
  have e1 := C.adj i
  have e2 := (C.adj (i + 1)).symm
  rw [h0, h1, incidenceGraph_inl_inr_adj] at e1
  rw [show i + 1 + 1 = i + 2 from rfl, h2, h1, incidenceGraph_inl_inr_adj] at e2
  rw [h u (by simpa [factorScope] using e1), h w (by simpa [factorScope] using e2)]

omit [DecidableEq ν] [DecidableEq α] in
theorem cycleWeight_partition_pos : 0 < partition (cycleWeight C) := by
  classical
  unfold partition
  refine Finset.sum_pos' (fun y _ => prod_nonneg fun a _ => cycleWeight_nonneg C a y)
    ⟨fun _ => true, mem_univ _, ?_⟩
  simp [jointWeight, cycleWeight_const]

omit [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α] in
theorem cycleWeight_on {i : ℕ} {u w : ν} {a : α} (h0 : C.c i = Sum.inl u)
    (h1 : C.c (i + 1) = Sum.inr a) (h2 : C.c (i + 2) = Sum.inl w) (y : ν → Bool) :
    cycleWeight C a y = if y u = y w then 1 else 0 := by
  unfold cycleWeight
  congr 1
  refine propext ⟨fun h => h i u w h0 h1 h2, fun h j u' w' k0 k1 k2 => ?_⟩
  have e : C.c j = C.c i := C.succ_inj.1 (k1.trans h1.symm)
  have e2 : C.c (j + 2) = C.c (i + 2) := C.succ_inj.2 (C.succ_inj.2 e)
  have hu : u' = u := Sum.inl_injective (k0.symm.trans (e.trans h0))
  have hw : w' = w := Sum.inl_injective (k2.symm.trans (e2.trans h2))
  rw [hu, hw, h]

omit [Fintype ν] [Fintype α] [DecidableEq α] in
/-- The weight does not read `v` when `v` is not a cycle neighbour of `a`. -/
theorem cycleWeight_update {a : α} {v : ν}
    (h : ∀ i, ¬ (C.c i = Sum.inl v ∧ C.c (i + 1) = Sum.inr a) ∧
      ¬ (C.c i = Sum.inr a ∧ C.c (i + 1) = Sum.inl v)) (y : ν → Bool) (b : Bool) :
    cycleWeight C a (Function.update y v b) = cycleWeight C a y := by
  unfold cycleWeight
  congr 1
  refine propext (forall_congr' fun i => forall_congr' fun u => forall_congr' fun w => ?_)
  refine imp_congr_right fun h0 => imp_congr_right fun h1 => imp_congr_right fun h2 => ?_
  have hu : u ≠ v := fun e => (h i).1 ⟨e ▸ h0, h1⟩
  have hw : w ≠ v := fun e => (h (i + 1)).2 ⟨h1, e ▸ h2⟩
  rw [Function.update_of_ne hu, Function.update_of_ne hw]

end weight

/-- All entries of both message families are positive. -/
def Pos {G : FactorGraph ν α} (m : BPMessages ν α G Bool) : Prop :=
  (∀ v a x, 0 < m.varToFactor v a x) ∧ ∀ a v x, 0 < m.factorToVar a v x

section updates
variable {G : FactorGraph ν α} (C : CycleSeq G)

theorem pos_update {m : BPMessages ν α G Bool} (hm : Pos m) :
    Pos (bpUpdate m (cycleWeight C)) := by
  refine ⟨fun v a x => prod_pos fun b _ => hm.2 b v x, fun a v x => ?_⟩
  refine Finset.sum_pos' (fun y _ => mul_nonneg (cycleWeight_nonneg C a y)
    (prod_nonneg fun u _ => (hm.1 u a _).le)) ⟨fun _ => x, by simp, ?_⟩
  rw [cycleWeight_const, one_mul]
  exact prod_pos fun u _ => hm.1 u a _

omit [Fintype α] [DecidableEq α] in
/-- A factor sends a constant message to every variable that is not its cycle
neighbour. -/
theorem factor_const (m : BPMessages ν α G Bool) {a : α} {v : ν}
    (h : ∀ i, ¬ (C.c i = Sum.inl v ∧ C.c (i + 1) = Sum.inr a) ∧
      ¬ (C.c i = Sum.inr a ∧ C.c (i + 1) = Sum.inl v)) :
    bpFactorUpdate m (cycleWeight C) a v true = bpFactorUpdate m (cycleWeight C) a v false := by
  unfold bpFactorUpdate
  refine Finset.sum_nbij' (fun y => Function.update y v false)
    (fun y => Function.update y v true) ?_ ?_ ?_ ?_ ?_
  · intro y _; simp
  · intro y _; simp
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy; simp [← hy]
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy; simp [← hy]
  · intro y _
    rw [cycleWeight_update C h]
    congr 1
    refine prod_congr rfl fun u hu => ?_
    simp only [otherVars, mem_filter, mem_univ, true_and] at hu
    rw [Function.update_of_ne hu.1]

/-- A factor that asks `s` and `v` to agree passes on the ratio it gets from
`s`. -/
theorem factor_pass {m : BPMessages ν α G Bool} (hm : Pos m) {a : α} {s v : ν}
    (hsv : s ≠ v) (hinc : G.incidence a s = true)
    (hw : ∀ y, cycleWeight C a y = if y s = y v then 1 else 0) :
    ratio (bpFactorUpdate m (cycleWeight C) a v) = ratio (m.varToFactor s a) := by
  have hs : s ∈ otherVars G a v := by simp [otherVars, hsv, hinc]
  have hcross : bpFactorUpdate m (cycleWeight C) a v true * m.varToFactor s a false =
      bpFactorUpdate m (cycleWeight C) a v false * m.varToFactor s a true := by
    unfold bpFactorUpdate
    rw [sum_mul, sum_mul]
    let φ : Bool → (ν → Bool) → ν → Bool := fun b y =>
      Function.update (Function.update y s (!y s)) v b
    have φs : ∀ b y, φ b y s = !y s := fun b y => by simp [φ, Function.update_of_ne hsv]
    have φv : ∀ b y, φ b y v = b := fun b y => by simp [φ]
    have φo : ∀ b y u, u ≠ s → u ≠ v → φ b y u = y u := fun b y u h1 h2 => by
      simp [φ, Function.update_of_ne h1, Function.update_of_ne h2]
    have inv : ∀ b b' y, y v = b' → φ b' (φ b y) = y := by
      intro b b' y hy
      funext u
      by_cases h2 : u = v
      · rw [h2, φv, hy]
      by_cases h1 : u = s
      · rw [h1, φs, φs, Bool.not_not]
      rw [φo _ _ _ h1 h2, φo _ _ _ h1 h2]
    refine Finset.sum_nbij' (φ false) (φ true) ?_ ?_ ?_ ?_ ?_
    · intro y _; simp [φv]
    · intro y _; simp [φv]
    · intro y hy; exact inv _ _ _ (by simpa using hy)
    · intro y hy; exact inv _ _ _ (by simpa using hy)
    · intro y hy
      have hy : y v = true := by simpa using hy
      rw [hw, hw, φs, φv, hy, ← mul_prod_erase _ _ hs, ← mul_prod_erase _ _ hs, φs]
      have hrest : ∏ u ∈ (otherVars G a v).erase s, m.varToFactor u a (φ false y u) =
          ∏ u ∈ (otherVars G a v).erase s, m.varToFactor u a (y u) := by
        refine prod_congr rfl fun u hu => ?_
        simp only [otherVars, mem_erase, mem_filter, mem_univ, true_and] at hu
        rw [φo _ _ _ hu.1 hu.2.1]
      rw [hrest]
      cases y s
      · simp
      · simp; ring
  have h1 := (pos_update C hm).2 a v false
  have h2 := hm.1 s a false
  change 0 < bpFactorUpdate m (cycleWeight C) a v false at h1
  rw [ratio, ratio, div_eq_div_iff h1.ne' h2.ne', hcross, mul_comm]

/-- A product of positive messages has the ratio of the one non-constant
message. -/
theorem prod_ratio {ι : Type*} [DecidableEq ι] {S : Finset ι} {g : ι → Bool → ℝ} {a : ι} (ha : a ∈ S)
    (h : ∀ b ∈ S, b ≠ a → ratio (g b) = 1) :
    ratio (fun x => ∏ b ∈ S, g b x) = ratio (g a) := by
  unfold ratio at *
  rw [← prod_div_distrib]
  exact prod_eq_single_of_mem a ha h

end updates

/-- The message along the directed edge from `x` to `y`. -/
def msg {G : FactorGraph ν α} (m : BPMessages ν α G Bool) : ν ⊕ α → ν ⊕ α → Bool → ℝ
  | Sum.inl v, Sum.inr a => m.varToFactor v a
  | Sum.inr a, Sum.inl v => m.factorToVar a v
  | _, _ => fun _ => 1

/-- What the sweeps preserve: along the cycle the ratios `ρ` have moved `n`
steps, against the cycle all ratios are one, and so are those of the factor
messages off the cycle. -/
structure Rotated {G : FactorGraph ν α} (C : CycleSeq G) (n : ℕ)
    (m : BPMessages ν α G Bool) : Prop where
  pos : Pos m
  fwd : ∀ i, ratio (msg m (C.c (i + n)) (C.c (i + n + 1))) = if i % C.len = 0 then 2 else 1
  bwd : ∀ i, ratio (msg m (C.c (i + 1)) (C.c i)) = 1
  off : ∀ a v, (∀ i, ¬ (C.c i = Sum.inl v ∧ C.c (i + 1) = Sum.inr a) ∧
      ¬ (C.c i = Sum.inr a ∧ C.c (i + 1) = Sum.inl v)) → ratio (m.factorToVar a v) = 1

section step
variable {G : FactorGraph ν α} (C : CycleSeq G)

omit [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α] in
theorem alternates (i : ℕ) :
    (∃ v a, C.c i = Sum.inl v ∧ C.c (i + 1) = Sum.inr a ∧ G.incidence a v = true) ∨
    ∃ a v, C.c i = Sum.inr a ∧ C.c (i + 1) = Sum.inl v ∧ G.incidence a v = true := by
  have h := C.adj i
  unfold incidenceGraph at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨v, a, h1, h2, h3⟩ | ⟨v, a, h1, h2, h3⟩
  · exact Or.inl ⟨v, a, h1, h2, h3⟩
  · exact Or.inr ⟨a, v, h2, h1, h3⟩

omit [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α] in
/-- A factor message at the cycle variable `C.c (i+1)` from a factor that is
neither of its cycle neighbours is off the cycle. -/
theorem off_of_ne {i : ℕ} {v : ν} (hv : C.c (i + 1) = Sum.inl v) {b : α}
    (h0 : C.c i ≠ Sum.inr b) (h2 : C.c (i + 2) ≠ Sum.inr b) (j : ℕ) :
    ¬ (C.c j = Sum.inl v ∧ C.c (j + 1) = Sum.inr b) ∧
      ¬ (C.c j = Sum.inr b ∧ C.c (j + 1) = Sum.inl v) := by
  refine ⟨fun ⟨k0, k1⟩ => h2 ?_, fun ⟨k0, k1⟩ => h0 ?_⟩
  · rw [← k1]; exact C.succ_inj.2 (hv.trans k0.symm)
  · rw [← k0]; exact C.succ_inj.1 (hv.trans k1.symm)

/-- One sweep moves a ratio one step along the cycle. -/
theorem step_fwd {n : ℕ} {m : BPMessages ν α G Bool} (h : Rotated C n m) (i : ℕ) :
    ratio (msg (bpUpdate m (cycleWeight C)) (C.c (i + 1)) (C.c (i + 2))) =
      ratio (msg m (C.c i) (C.c (i + 1))) := by
  rcases alternates C i with ⟨u, a, h0, h1, hi⟩ | ⟨a, v, h0, h1, hi⟩
  · rcases alternates C (i + 1) with ⟨v, a', k0, _, _⟩ | ⟨a', w, k0, k1, ki⟩
    · rw [h1] at k0; exact absurd k0 (by simp)
    obtain rfl : a = a' := Sum.inr_injective (h1.symm.trans k0)
    have k1 : C.c (i + 2) = Sum.inl w := k1
    have huw : u ≠ w := fun e => C.ne_add_two i (by rw [h0, k1, e])
    rw [h0, h1, k1]
    exact factor_pass C h.pos huw hi (cycleWeight_on C h0 h1 k1)
  · rcases alternates C (i + 1) with ⟨v', a', k0, k1, ki⟩ | ⟨a', w, k0, _, _⟩
    · obtain rfl : v = v' := Sum.inl_injective (h1.symm.trans k0)
      have k1 : C.c (i + 2) = Sum.inr a' := k1
      have haa : a ≠ a' := fun e => C.ne_add_two i (by rw [h0, k1, e])
      rw [h0, h1, k1]
      refine prod_ratio (g := fun b => m.factorToVar b v) (S := otherFactors G v a')
        (by simp [otherFactors, haa, hi]) fun b hb hba => h.off b v ?_
      simp only [otherFactors, mem_filter, mem_univ, true_and] at hb
      exact off_of_ne C h1 (by rw [h0]; exact fun e => hba (Sum.inr_injective e).symm)
        (by rw [k1]; exact fun e => hb.1 (Sum.inr_injective e).symm)
    · rw [h1] at k0; exact absurd k0 (by simp)

/-- One sweep moves a ratio one step against the cycle. -/
theorem step_bwd {n : ℕ} {m : BPMessages ν α G Bool} (h : Rotated C n m) (i : ℕ) :
    ratio (msg (bpUpdate m (cycleWeight C)) (C.c (i + 1)) (C.c i)) =
      ratio (msg m (C.c (i + 2)) (C.c (i + 1))) := by
  rcases alternates C i with ⟨u, a, h0, h1, hi⟩ | ⟨a, v, h0, h1, hi⟩
  · rcases alternates C (i + 1) with ⟨v, a', k0, _, _⟩ | ⟨a', w, k0, k1, ki⟩
    · rw [h1] at k0; exact absurd k0 (by simp)
    obtain rfl : a = a' := Sum.inr_injective (h1.symm.trans k0)
    have k1 : C.c (i + 2) = Sum.inl w := k1
    have huw : w ≠ u := fun e => C.ne_add_two i (by rw [h0, k1, e])
    rw [h0, h1, k1]
    refine factor_pass C h.pos huw ki fun y => ?_
    rw [cycleWeight_on C h0 h1 k1]; simp only [eq_comm]
  · rcases alternates C (i + 1) with ⟨v', a', k0, k1, ki⟩ | ⟨a', w, k0, _, _⟩
    · obtain rfl : v = v' := Sum.inl_injective (h1.symm.trans k0)
      have k1 : C.c (i + 2) = Sum.inr a' := k1
      have haa : a' ≠ a := fun e => C.ne_add_two i (by rw [h0, k1, e])
      rw [h0, h1, k1]
      refine prod_ratio (g := fun b => m.factorToVar b v) (S := otherFactors G v a)
        (by simp [otherFactors, haa, ki]) fun b hb hba => h.off b v ?_
      simp only [otherFactors, mem_filter, mem_univ, true_and] at hb
      exact off_of_ne C h1 (by rw [h0]; exact fun e => hb.1 (Sum.inr_injective e).symm)
        (by rw [k1]; exact fun e => hba (Sum.inr_injective e).symm)
    · rw [h1] at k0; exact absurd k0 (by simp)

theorem Rotated.step {n : ℕ} {m : BPMessages ν α G Bool} (h : Rotated C n m) :
    Rotated C (n + 1) (bpUpdate m (cycleWeight C)) where
  pos := pos_update C h.pos
  fwd i := (step_fwd C h (i + n)).trans (h.fwd i)
  bwd i := (step_bwd C h i).trans (h.bwd (i + 1))
  off a v hav := ratio_eq_one (factor_const C m hav) ((pos_update C h.pos).2 a v false)

/-- All messages are one, except that the first edge of the cycle carries
`(2, 1)`. -/
noncomputable def start : BPMessages ν α G Bool where
  varToFactor v a x := if C.c 0 = Sum.inl v ∧ C.c 1 = Sum.inr a ∧ x = true then 2 else 1
  factorToVar a v x := if C.c 0 = Sum.inr a ∧ C.c 1 = Sum.inl v ∧ x = true then 2 else 1

omit [Fintype ν] [Fintype α] in
theorem ratio_start (x y : ν ⊕ α) (hxy : (incidenceGraph G).Adj x y) :
    ratio (msg (start C) x y) = if C.c 0 = x ∧ C.c 1 = y then 2 else 1 := by
  rcases x with v | a <;> rcases y with w | b
  · simp [incidenceGraph, SimpleGraph.fromRel_adj] at hxy
  · by_cases h : C.c 0 = Sum.inl v ∧ C.c 1 = Sum.inr b
    · simp [msg, start, ratio, h]
    · simp [msg, start, ratio, h]
  · by_cases h : C.c 0 = Sum.inr a ∧ C.c 1 = Sum.inl w
    · simp [msg, start, ratio, h]
    · simp [msg, start, ratio, h]
  · simp [incidenceGraph, SimpleGraph.fromRel_adj] at hxy

omit [Fintype ν] [Fintype α] in
theorem rotated_start : Rotated C 0 (start C) where
  pos := by
    constructor <;> intro _ _ _ <;> simp only [start] <;> split_ifs <;> norm_num
  fwd i := by
    rw [Nat.add_zero, ratio_start C _ _ (C.adj i)]
    have h0 : C.c 0 = C.c i ↔ i % C.len = 0 := by rw [C.eq_iff, Nat.zero_mod, eq_comm]
    have h1 : C.c 1 = C.c (i + 1) ↔ C.c 0 = C.c i := C.succ_inj
    simp only [h1, and_self, h0]
  bwd i := by
    rw [ratio_start C _ _ (C.adj i).symm, ite_eq_right]
    rintro ⟨h0, h1⟩
    have h2 : C.c 0 = C.c 2 := h0.trans (C.succ_inj.2 h1.symm)
    exact C.ne_add_two 0 h2
  off a v h := by
    have h' : ¬ (C.c 0 = Sum.inr a ∧ C.c 1 = Sum.inl v) := (h 0).2
    simp [start, ratio, h']

theorem rotated_iterate (n : ℕ) :
    Rotated C n ((fun m => bpUpdate m (cycleWeight C))^[n] (start C)) := by
  induction n with
  | zero => exact rotated_start C
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.step C

/-- The normalized belief at state `true`. -/
noncomputable def beliefTrue (m : BPMessages ν α G Bool) (v : ν) : ℝ :=
  variableBelief m v true / ∑ x, variableBelief m v x

omit [Fintype ν] in
/-- At a cycle variable the belief ratio is the ratio arriving along the
cycle. -/
theorem belief_ratio {n : ℕ} {m : BPMessages ν α G Bool} (h : Rotated C n m) {k : ℕ}
    {a : α} {v : ν} (h0 : C.c k = Sum.inr a) (h1 : C.c (k + 1) = Sum.inl v) :
    ratio (variableBelief m v) = ratio (msg m (C.c k) (C.c (k + 1))) := by
  have hi : G.incidence a v = true := by
    have := (C.adj k).symm
    rwa [h0, h1, incidenceGraph_inl_inr_adj] at this
  rw [h0, h1]
  refine prod_ratio (g := fun b => m.factorToVar b v) (S := incidentFactors G v)
    (by simp [incidentFactors, hi]) fun b hb hba => ?_
  by_cases h2 : C.c (k + 2) = Sum.inr b
  · have := h.bwd (k + 1)
    rwa [show k + 1 + 1 = k + 2 from rfl, h2, h1] at this
  · exact h.off b v (off_of_ne C h1 (by rw [h0]; exact fun e => hba (Sum.inr_injective e).symm) h2)

omit [Fintype ν] [DecidableEq ν] in
theorem beliefTrue_eq {m : BPMessages ν α G Bool} (hm : Pos m) (v : ν) :
    beliefTrue m v = ratio (variableBelief m v) / (ratio (variableBelief m v) + 1) := by
  have h : ∀ x, 0 < variableBelief m v x := fun x => prod_pos fun b _ => hm.2 b v x
  have ht := h true
  have hf := h false
  unfold beliefTrue ratio
  rw [Fintype.sum_bool]
  field_simp

end step

/-- With nonnegative factors, a positive partition function and positive initial
messages, the belief normalizer is positive at every sweep, on any graph. So the
normalized beliefs below are never quotients by zero. -/
theorem belief_normalizer_pos {G : FactorGraph ν α} (f : α → (ν → Bool) → ℝ) (m : BPMessages ν α G Bool)
    (hn : ∀ a y, 0 ≤ f a y) (hZ : 0 < partition f)
    (hm : Pos m) (n : ℕ) (v : ν) :
    0 < ∑ x, variableBelief ((fun m' => bpUpdate m' f)^[n] m) v x := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, ∀ a, 0 < f a y := by
    by_contra h
    push Not at h
    refine absurd hZ (not_lt.2 (le_of_eq ?_))
    unfold partition jointWeight
    refine sum_eq_zero fun y _ => ?_
    obtain ⟨a, ha⟩ := h y
    exact prod_eq_zero (mem_univ a) (le_antisymm ha (hn a y))
  have key : ∀ n, (∀ v a x, 0 ≤ ((fun m' => bpUpdate m' f)^[n] m).varToFactor v a x) ∧
      (∀ a v x, 0 ≤ ((fun m' => bpUpdate m' f)^[n] m).factorToVar a v x) ∧
      (∀ v a, 0 < ((fun m' => bpUpdate m' f)^[n] m).varToFactor v a (y v)) ∧
      (∀ a v, 0 < ((fun m' => bpUpdate m' f)^[n] m).factorToVar a v (y v)) := by
    intro n
    induction n with
    | zero => exact ⟨fun v a x => (hm.1 v a x).le, fun a v x => (hm.2 a v x).le,
        fun v a => hm.1 v a _, fun a v => hm.2 a v _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3, h4⟩ := ih
      refine ⟨fun v a x => prod_nonneg fun b _ => h2 b v x,
        fun a v x => sum_nonneg fun z _ => mul_nonneg (hn a z) (prod_nonneg fun u _ => h1 u a _),
        fun v a => prod_pos fun b _ => h4 b v, fun a v => ?_⟩
      exact sum_pos' (fun z _ => mul_nonneg (hn a z) (prod_nonneg fun u _ => h1 u a _))
        ⟨y, by simp, mul_pos (hy a) (prod_pos fun u _ => h3 u a)⟩
  obtain ⟨-, h2, -, h4⟩ := key n
  exact sum_pos' (fun x _ => prod_nonneg fun b _ => h2 b v x)
    ⟨y v, mem_univ _, prod_pos fun b _ => h4 b v⟩

/-- **On every factor graph with a cycle, belief propagation can fail to
settle.** There are nonnegative scope-local binary factors with positive
partition function, positive initial messages and a variable whose normalized
belief takes the values `2/3` and `1/2` at arbitrarily late sweeps. -/
theorem exists_never_settles {G : FactorGraph ν α} (hG : ¬ IsAcyclicFactorGraph G) :
    ∃ (f : α → (ν → Bool) → ℝ) (m : BPMessages ν α G Bool) (v : ν),
      ScopeLocal G f ∧ (∀ a y, 0 ≤ f a y) ∧ 0 < partition f ∧ Pos m ∧
      ∀ N, (∃ n ≥ N, beliefTrue ((fun m' => bpUpdate m' f)^[n] m) v = 2 / 3) ∧
        ∃ n ≥ N, beliefTrue ((fun m' => bpUpdate m' f)^[n] m) v = 1 / 2 := by
  obtain ⟨C⟩ := exists_cycleSeq hG
  have h3 := C.three_le
  obtain ⟨k, a, v, h0, h1⟩ : ∃ k a v, C.c k = Sum.inr a ∧ C.c (k + 1) = Sum.inl v := by
    rcases alternates C 0 with ⟨u, a, _, h1, _⟩ | ⟨a, v, h0, h1, _⟩
    · rcases alternates C 1 with ⟨v, a', k0, _, _⟩ | ⟨a', w, k0, k1, _⟩
      · rw [show 0 + 1 = 1 from rfl, k0] at h1; exact absurd h1 (by simp)
      · exact ⟨1, a', w, k0, k1⟩
    · exact ⟨0, a, v, h0, h1⟩
  have key : ∀ n i, (i + n) % C.len = k % C.len →
      beliefTrue ((fun m' => bpUpdate m' (cycleWeight C))^[n] (start C)) v =
        (if i % C.len = 0 then 2 else 1) / ((if i % C.len = 0 then 2 else 1) + 1) := by
    intro n i hi
    have hr := rotated_iterate C n
    have e : C.c (i + n) = C.c k := (C.eq_iff _ _).2 hi
    have e' : C.c (i + n + 1) = C.c (k + 1) := C.succ_inj.2 e
    rw [beliefTrue_eq hr.pos, belief_ratio C hr h0 h1, ← e, ← e', hr.fwd i]
  refine ⟨cycleWeight C, start C, v, cycleWeight_scopeLocal C, cycleWeight_nonneg C,
    cycleWeight_partition_pos C, (rotated_start C).pos, fun N => ⟨?_, ?_⟩⟩
  · refine ⟨k + C.len * N, by nlinarith, ?_⟩
    rw [key _ 0 (by rw [Nat.zero_add, Nat.add_mul_mod_self_left])]
    norm_num
  · refine ⟨k + C.len * N + 1, by nlinarith, ?_⟩
    rw [key _ (C.len - 1) (by
      rw [show C.len - 1 + (k + C.len * N + 1) = k + C.len * (N + 1) by
        rw [Nat.mul_succ]; omega, Nat.add_mul_mod_self_left])]
    rw [ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    norm_num

/-- **Finite settling characterizes forests.** The incidence graph is acyclic
exactly when, for all nonnegative scope-local binary factors with positive
partition function and all positive initial messages, every normalized variable
belief is eventually constant. -/
theorem acyclic_iff_beliefs_settle (G : FactorGraph ν α) :
    IsAcyclicFactorGraph G ↔
      ∀ (f : α → (ν → Bool) → ℝ) (m : BPMessages ν α G Bool),
        ScopeLocal G f → (∀ a y, 0 ≤ f a y) → 0 < partition f → Pos m →
        ∀ v, ∃ N, ∀ n ≥ N, beliefTrue ((fun m' => bpUpdate m' f)^[n] m) v =
          beliefTrue ((fun m' => bpUpdate m' f)^[N] m) v := by
  constructor
  · intro hG f m _ _ _ _ v
    exact ⟨_, fun n hn => by rw [(bp_converges_on_forest G hG f m).1 n hn]⟩
  · intro h
    by_contra hG
    obtain ⟨f, m, v, hl, hn, hZ, hm, hN⟩ := exists_never_settles hG
    obtain ⟨N, hs⟩ := h f m hl hn hZ hm v
    obtain ⟨⟨n₁, h₁, e₁⟩, n₂, h₂, e₂⟩ := hN N
    have := (hs n₁ h₁).trans (hs n₂ h₂).symm
    rw [e₁, e₂] at this
    norm_num at this

/-- **Convergence of all beliefs characterizes forests.** The incidence graph
is acyclic exactly when, for all nonnegative scope-local binary factors with
positive partition function and all positive initial messages, every normalized
variable belief converges. The forest direction uses none of these conditions
on the factors and messages. -/
theorem acyclic_iff_beliefs_converge (G : FactorGraph ν α) :
    IsAcyclicFactorGraph G ↔
      ∀ (f : α → (ν → Bool) → ℝ) (m : BPMessages ν α G Bool),
        ScopeLocal G f → (∀ a y, 0 ≤ f a y) → 0 < partition f → Pos m →
        ∀ v, ∃ L, Filter.Tendsto
          (fun n => beliefTrue ((fun m' => bpUpdate m' f)^[n] m) v) Filter.atTop (nhds L) := by
  constructor
  · intro hG f m hl hn hZ hm v
    obtain ⟨N, hN⟩ := (acyclic_iff_beliefs_settle G).1 hG f m hl hn hZ hm v
    exact ⟨_, tendsto_atTop_of_eventually_const hN⟩
  · intro h
    by_contra hG
    obtain ⟨f, m, v, hl, hn, hZ, hm, hN⟩ := exists_never_settles hG
    obtain ⟨L, hL⟩ := h f m hl hn hZ hm v
    have e₁ : (2 / 3 : ℝ) = L := tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds hL
      (Filter.frequently_atTop.2 fun N => (hN N).1.imp fun _ hn => ⟨hn.1, hn.2.symm⟩)
    have e₂ : (1 / 2 : ℝ) = L := tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds hL
      (Filter.frequently_atTop.2 fun N => (hN N).2.imp fun _ hn => ⟨hn.1, hn.2.symm⟩)
    rw [← e₂] at e₁
    norm_num at e₁

/-- Three pair factors on the three edges of a triangle are four-cycle-free. -/
theorem triangle_fourCycleFree : IsFourCycleFreeFactorGraph BinaryTriangle.graph := by
  unfold IsFourCycleFreeFactorGraph BinaryTriangle.graph BinaryTriangle.endpoints
  decide

/-- The incidence graph of the triangle is a six-cycle, so it is not a forest. -/
theorem triangle_not_acyclic : ¬ IsAcyclicFactorGraph BinaryTriangle.graph := by
  intro h
  have e : ∀ v a, BinaryTriangle.graph.incidence a v = true →
      (incidenceGraph BinaryTriangle.graph).Adj (Sum.inl v) (Sum.inr a) :=
    fun v a hv => (incidenceGraph_inl_inr_adj _ v a).2 hv
  have e00 := e 0 0 (by decide)
  have e10 := e 1 0 (by decide)
  have e11 := e 1 1 (by decide)
  have e21 := e 2 1 (by decide)
  have e22 := e 2 2 (by decide)
  have e02 := e 0 2 (by decide)
  refine h (.cons e00 (.cons e10.symm (.cons e11 (.cons e21.symm (.cons e22 (.cons e02.symm .nil)))))) ?_
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  simp

/-- **A vanishing four-cycle count does not make belief propagation settle.**
On the triangle there are nonnegative scope-local binary factors with positive
partition function, and positive initial messages, for which some normalized
variable belief never converges. -/
theorem fourCycleFree_never_settles :
    IsFourCycleFreeFactorGraph BinaryTriangle.graph ∧
    ∃ (f : Fin 3 → (Fin 3 → Bool) → ℝ) (m : BPMessages (Fin 3) (Fin 3) BinaryTriangle.graph Bool)
      (v : Fin 3),
      ScopeLocal BinaryTriangle.graph f ∧ (∀ a y, 0 ≤ f a y) ∧ 0 < partition f ∧ Pos m ∧
      ∀ N, (∃ n ≥ N, beliefTrue ((fun m' => bpUpdate m' f)^[n] m) v = 2 / 3) ∧
        ∃ n ≥ N, beliefTrue ((fun m' => bpUpdate m' f)^[n] m) v = 1 / 2 :=
  ⟨triangle_fourCycleFree, exists_never_settles triangle_not_acyclic⟩

end CycleRotation
end SKEFTHawking.BeliefPropagation
