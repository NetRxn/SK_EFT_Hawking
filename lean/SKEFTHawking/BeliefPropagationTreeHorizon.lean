import SKEFTHawking.BeliefPropagationProbability

/-!
# The exact number of sweeps on a forest, counted on incident endpoints

A message bundle stores a message for every variable and factor pair, incident
or not. `fiveNodePath_not_fixed_at_four` shows that the nonincident messages can
settle one sweep after the diameter. Here only incident messages are compared.

Let `D` be the largest distance between two vertices in one component of the
incidence graph (`maxDist`), which is the diameter for a tree. For a finite
forest:

* after `D` sweeps the incident messages do not depend on the initial bundle,
  so they are fixed from then on (`incident_agree_of_maxDist_le`,
  `incident_fixed_of_maxDist_le`), for every finite alphabet and all real factors;
* for one nonnegative local binary model with one positive start, each of the
  first `D` sweeps changes a normalized incident message (`copy_not_settled`).

So `D` is the least number of sweeps that suffices for every model
(`incident_horizon_isLeast`, `incident_horizon_isLeast_diam`). These two compare
unnormalized messages; `copy_not_settled` shows that normalizing does not lower
the count.

One sweep is one parallel update of both message families. The count is a worst
case: a particular model can settle earlier. The upper bound is standard for
trees; the point here is the exact count for the repository's `bpUpdate`.
-/

namespace SKEFTHawking.BeliefPropagation

open Probability

/-! ## Distances in a forest -/

/-- In a forest, if stepping from `z` to its neighbour `x` moves away from `w`,
so does stepping from `x` to any other neighbour `y`. -/
theorem dist_succ_of_dist_succ {U : Type*} {T : SimpleGraph U} (hT : T.IsAcyclic)
    {x y z w : U} (hzx : T.Adj z x) (hxy : T.Adj x y) (hzy : z ≠ y)
    (h : T.dist x w = T.dist z w + 1) : T.dist y w = T.dist x w + 1 := by
  classical
  have hr : T.Reachable x w := SimpleGraph.Reachable.of_dist_ne_zero (by omega)
  obtain ⟨p, hp⟩ := (hzx.reachable.trans hr).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hxy.symm.reachable.trans hr).exists_walk_length_eq_dist
  have hup : T.dist y w ≤ T.dist x w + 1 := by
    obtain ⟨r, hr'⟩ := hr.exists_walk_length_eq_dist
    simpa [hr'] using SimpleGraph.dist_le (SimpleGraph.Walk.cons hxy.symm r)
  by_contra hne
  have hle : q.length ≤ T.dist x w := by omega
  have hpath : (SimpleGraph.Walk.cons hzx.symm p).IsPath :=
    SimpleGraph.Walk.isPath_of_length_eq_dist _ (by simp [hp, h])
  have hx : x ∉ q.support := by
    intro hx
    have h1 := SimpleGraph.dist_le (q.dropUntil x hx)
    have h2 := congrArg SimpleGraph.Walk.length (q.take_spec hx)
    rw [SimpleGraph.Walk.length_append] at h2
    have h3 : (q.takeUntil x hx).length ≠ 0 := fun h0 =>
      hxy.ne' (SimpleGraph.Walk.eq_of_length_eq_zero h0)
    omega
  have hq' : (SimpleGraph.Walk.cons hxy q).IsPath :=
    (SimpleGraph.Walk.isPath_of_length_eq_dist q hq).cons hx
  have he := congrArg (fun r : T.Path x w => r.1.snd)
    ((hT.subsingleton_path x w).elim ⟨_, hpath⟩ ⟨_, hq'⟩)
  exact hzy (by simpa using he)

/-- A vertex at positive distance has a neighbour one step closer. -/
theorem exists_adj_dist_succ {U : Type*} {T : SimpleGraph U} {x w : U}
    (h : T.dist x w ≠ 0) : ∃ z, T.Adj z x ∧ T.dist x w = T.dist z w + 1 := by
  obtain ⟨p, hp⟩ := (SimpleGraph.Reachable.of_dist_ne_zero h).exists_walk_length_eq_dist
  cases p with
  | nil => simp at h
  | @cons _ z _ hxz p =>
    refine ⟨z, hxz.symm, le_antisymm ?_ ?_⟩
    · obtain ⟨r, hr⟩ := p.reachable.exists_walk_length_eq_dist
      simpa [hr] using SimpleGraph.dist_le (SimpleGraph.Walk.cons hxz r)
    · have := SimpleGraph.dist_le p
      rw [SimpleGraph.Walk.length_cons] at hp
      omega

/-- The largest distance between two vertices of one component. Distances
between components are zero in Mathlib, so they do not contribute. -/
noncomputable def maxDist {U : Type*} [Fintype U] (T : SimpleGraph U) : ℕ :=
  Finset.univ.sup fun p : U × U => T.dist p.1 p.2

theorem dist_le_maxDist {U : Type*} [Fintype U] (T : SimpleGraph U) (x y : U) :
    T.dist x y ≤ maxDist T :=
  Finset.le_sup (f := fun p : U × U => T.dist p.1 p.2) (Finset.mem_univ (x, y))

theorem exists_dist_eq_maxDist {U : Type*} [Fintype U] (T : SimpleGraph U)
    (h : maxDist T ≠ 0) : ∃ x y, T.dist x y = maxDist T := by
  have hne : (Finset.univ : Finset (U × U)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact h (by rw [maxDist, he, Finset.sup_empty]; rfl)
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup _ hne fun p : U × U => T.dist p.1 p.2
  exact ⟨p.1, p.2, hp.symm⟩

/-- For a connected graph this is Mathlib's diameter. -/
theorem maxDist_eq_diam {U : Type*} [Fintype U] {T : SimpleGraph U} (h : T.Connected) :
    maxDist T = T.diam := by
  have : Nonempty U := h.nonempty
  apply le_antisymm
  · exact Finset.sup_le fun p _ =>
      SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp h)
  · obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
    exact hxy ▸ dist_le_maxDist T x y

/-! ## Incident messages -/

/-- Two bundles agree on every incident message, in both directions. -/
def AgreeOnIncident {ν α X : Type*} {G : FactorGraph ν α}
    (m m' : BPMessages ν α G X) : Prop :=
  (∀ v a, G.incidence a v = true → m.varToFactor v a = m'.varToFactor v a) ∧
    ∀ a v, G.incidence a v = true → m.factorToVar a v = m'.factorToVar a v

/-- The bundle after `n` sweeps of the repository's update. -/
noncomputable def sweeps {ν α X : Type*} [Fintype ν] [Fintype α] [Fintype X]
    [DecidableEq ν] [DecidableEq α] [DecidableEq X] {G : FactorGraph ν α}
    (f : α → (ν → X) → ℝ) (n : ℕ) (m : BPMessages ν α G X) : BPMessages ν α G X :=
  (fun m' => bpUpdate m' f)^[n] m

section upper

variable {ν α X : Type*} [Fintype ν] [Fintype α] [Fintype X]
  [DecidableEq ν] [DecidableEq α] [DecidableEq X] {G : FactorGraph ν α}

theorem sweeps_succ (f : α → (ν → X) → ℝ) (n : ℕ) (m : BPMessages ν α G X) :
    sweeps f (n + 1) m = bpUpdate (sweeps f n m) f :=
  Function.iterate_succ_apply' _ _ _

theorem sweeps_add (f : α → (ν → X) → ℝ) (k n : ℕ) (m : BPMessages ν α G X) :
    sweeps f (k + n) m = sweeps f k (sweeps f n m) :=
  Function.iterate_add_apply _ _ _ _

/-- A message is independent of the start after `n` sweeps when no vertex behind
its source is farther than `n` from its target. -/
theorem message_agree_of_dist_le (hG : IsAcyclicFactorGraph G) (f : α → (ν → X) → ℝ)
    (m m' : BPMessages ν α G X) (n : ℕ) :
    (∀ v a, G.incidence a v = true →
      (∀ w, (incidenceGraph G).dist (Sum.inr a) w = (incidenceGraph G).dist (Sum.inl v) w + 1 →
        (incidenceGraph G).dist (Sum.inr a) w ≤ n) →
      (sweeps f n m).varToFactor v a = (sweeps f n m').varToFactor v a) ∧
    ∀ a v, G.incidence a v = true →
      (∀ w, (incidenceGraph G).dist (Sum.inl v) w = (incidenceGraph G).dist (Sum.inr a) w + 1 →
        (incidenceGraph G).dist (Sum.inl v) w ≤ n) →
      (sweeps f n m).factorToVar a v = (sweeps f n m').factorToVar a v := by
  have adj : ∀ {v a}, G.incidence a v = true →
      (incidenceGraph G).Adj (Sum.inl v) (Sum.inr a) :=
    fun h => (incidenceGraph_inl_inr_adj G _ _).mpr h
  induction n with
  | zero =>
    constructor
    · intro v a h hw
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr (adj h).symm
      have := hw (Sum.inl v) (by rw [h1, SimpleGraph.dist_self])
      omega
    · intro a v h hw
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr (adj h)
      have := hw (Sum.inr a) (by rw [h1, SimpleGraph.dist_self])
      omega
  | succ n ih =>
    simp only [sweeps_succ]
    constructor
    · intro v a h hw
      funext x
      change ∏ b ∈ otherFactors G v a, _ = ∏ b ∈ otherFactors G v a, _
      refine Finset.prod_congr rfl fun b hb => ?_
      simp only [otherFactors, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine congrFun (ih.2 b v hb.2 fun w hd => ?_) x
      have hs := dist_succ_of_dist_succ hG (adj hb.2).symm (adj h)
        (by simpa using hb.1) hd
      have := hw w hs
      omega
    · intro a v h hw
      funext x
      change ∑ y ∈ _, _ = ∑ y ∈ _, _
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun u hu => ?_
      simp only [otherVars, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine congrFun (ih.1 u a hu.2 fun w hd => ?_) (y u)
      have hs := dist_succ_of_dist_succ hG (adj hu.2) (adj h).symm
        (by simpa using hu.1) hd
      have := hw w hs
      omega

/-- **Upper bound.** On a finite forest, after at least `maxDist` sweeps the
incident messages are the same whatever the initial bundle was, for every finite
alphabet and all real factors. -/
theorem incident_agree_of_maxDist_le (hG : IsAcyclicFactorGraph G)
    (f : α → (ν → X) → ℝ) (m m' : BPMessages ν α G X) {n : ℕ}
    (hn : maxDist (incidenceGraph G) ≤ n) :
    AgreeOnIncident (sweeps f n m) (sweeps f n m') :=
  ⟨fun v a h => (message_agree_of_dist_le hG f m m' n).1 v a h
      fun w _ => (dist_le_maxDist _ _ w).trans hn,
    fun a v h => (message_agree_of_dist_le hG f m m' n).2 a v h
      fun w _ => (dist_le_maxDist _ _ w).trans hn⟩

/-- From `maxDist` sweeps on, the incident messages no longer change. -/
theorem incident_fixed_of_maxDist_le (hG : IsAcyclicFactorGraph G)
    (f : α → (ν → X) → ℝ) (m : BPMessages ν α G X) {n : ℕ}
    (hn : maxDist (incidenceGraph G) ≤ n) :
    AgreeOnIncident (sweeps f (n + 1) m) (sweeps f n m) := by
  rw [sweeps_add f n 1 m]
  exact incident_agree_of_maxDist_le hG f _ m hn

/-- Agreement of consecutive bundles on incident messages persists. -/
theorem incident_fixed_persists (f : α → (ν → X) → ℝ) (m : BPMessages ν α G X) {n : ℕ}
    (h : AgreeOnIncident (sweeps f (n + 1) m) (sweeps f n m)) {k : ℕ} (hk : n ≤ k) :
    AgreeOnIncident (sweeps f (k + 1) m) (sweeps f k m) := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    have he : sweeps f (k + 1 + 1) m = sweeps f (k + 1) m := by
      rw [sweeps_succ f (k + 1), bpUpdate_congr_incident G f _ _ ih.1 ih.2, ← sweeps_succ]
    rw [he]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end upper

/-! ## A model that needs every sweep -/

section lower

variable {ν α : Type*} [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α]

/-- Number of complete assignments that are `true` on the scope of `a`. -/
def copyCount (G : FactorGraph ν α) (a : α) : ℕ :=
  ((Finset.univ : Finset (ν → Bool)).filter
    fun y => ∀ u, G.incidence a u = true → y u = true).card

/-- Every factor asks the variables in its scope to be equal. The constant
divides out the assignments outside the scope. -/
noncomputable def copyWeight (G : FactorGraph ν α) (a : α) (y : ν → Bool) : ℝ :=
  if ∀ u w, G.incidence a u = true → G.incidence a w = true → y u = y w
  then 1 / (copyCount G a : ℝ) else 0

/-- Every message starts at `(2, 1)`. -/
def copyStart (G : FactorGraph ν α) : BPMessages ν α G Bool where
  varToFactor _ _ x := if x then 2 else 1
  factorToVar _ _ x := if x then 2 else 1

omit [Fintype α] [DecidableEq α] in
theorem copyCount_pos (G : FactorGraph ν α) (a : α) : 0 < copyCount G a :=
  Finset.card_pos.mpr ⟨fun _ => true, by simp⟩

omit [Fintype α] [DecidableEq α] in
theorem copyCount_eq (G : FactorGraph ν α) (a : α) (x : Bool) :
    ((Finset.univ : Finset (ν → Bool)).filter
      fun y => ∀ u, G.incidence a u = true → y u = x).card = copyCount G a := by
  cases x
  · refine Finset.card_bij' (fun y _ u => !y u) (fun y _ u => !y u) ?_ ?_ ?_ ?_ <;>
      intro y hy <;> simp_all
  · rfl

omit [Fintype α] [DecidableEq α] in
theorem copyWeight_nonneg (G : FactorGraph ν α) (a : α) (y : ν → Bool) :
    0 ≤ copyWeight G a y := by
  unfold copyWeight; split_ifs <;> positivity

omit [Fintype α] [DecidableEq α] in
theorem copyWeight_scopeLocal (G : FactorGraph ν α) : ScopeLocal G (copyWeight G) := by
  intro a y z h
  unfold copyWeight
  congr 1
  refine propext (forall_congr' fun u => forall_congr' fun w => ?_)
  refine imp_congr_right fun hu => imp_congr_right fun hw => ?_
  rw [h u (by simp [factorScope, hu]), h w (by simp [factorScope, hw])]

omit [DecidableEq α] in
theorem copyWeight_partition_pos (G : FactorGraph ν α) : 0 < partition (copyWeight G) := by
  unfold partition
  refine Finset.sum_pos' (fun y _ => Finset.prod_nonneg fun a _ => copyWeight_nonneg G a y)
    ⟨fun _ => true, by simp, ?_⟩
  refine Finset.prod_pos fun a _ => ?_
  have := copyCount_pos G a
  simp only [copyWeight, implies_true, ite_true]
  positivity

omit [Fintype α] [DecidableEq α] in
/-- On an incident message a copy factor multiplies the incoming messages. -/
theorem copy_factorUpdate {G : FactorGraph ν α} (m : BPMessages ν α G Bool) {a : α} {v : ν}
    (h : G.incidence a v = true) (x : Bool) :
    bpFactorUpdate m (copyWeight G) a v x = ∏ u ∈ otherVars G a v, m.varToFactor u a x := by
  have hc : (copyCount G a : ℝ) ≠ 0 := by exact_mod_cast (copyCount_pos G a).ne'
  have hterm : ∀ y ∈ (Finset.univ : Finset (ν → Bool)).filter (fun y => y v = x),
      copyWeight G a y * ∏ u ∈ otherVars G a v, m.varToFactor u a (y u) =
        if ∀ u, G.incidence a u = true → y u = x then
          1 / (copyCount G a : ℝ) * ∏ u ∈ otherVars G a v, m.varToFactor u a x else 0 := by
    intro y hy
    have hy : y v = x := by simpa using hy
    by_cases hx : ∀ u, G.incidence a u = true → y u = x
    · rw [ite_eq_left hx, copyWeight, ite_eq_left fun u w hu hw => (hx u hu).trans (hx w hw).symm]
      congr 1
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [hx u (Finset.mem_filter.mp hu).2.2]
    · rw [ite_eq_right hx, copyWeight,
        ite_eq_right fun hall => hx fun u hu => (hall u v hu h).trans hy, zero_mul]
  unfold bpFactorUpdate
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter]
  have he : (Finset.univ : Finset (ν → Bool)).filter
      (fun y => y v = x ∧ ∀ u, G.incidence a u = true → y u = x) =
      Finset.univ.filter fun y => ∀ u, G.incidence a u = true → y u = x :=
    Finset.filter_congr fun y _ => ⟨And.right, fun hy => ⟨hy v h, hy⟩⟩
  rw [he, Finset.sum_const, copyCount_eq, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hc,
    one_mul]

/-- Incident messages that are one at `x` stay one at `x`. -/
theorem copy_one {G : FactorGraph ν α} (x : Bool) (m : BPMessages ν α G Bool)
    (hm : (∀ v a, m.varToFactor v a x = 1) ∧ ∀ a v, m.factorToVar a v x = 1) (n : ℕ) :
    (∀ v a, G.incidence a v = true → (sweeps (copyWeight G) n m).varToFactor v a x = 1) ∧
      ∀ a v, G.incidence a v = true → (sweeps (copyWeight G) n m).factorToVar a v x = 1 := by
  induction n with
  | zero => exact ⟨fun v a _ => hm.1 v a, fun a v _ => hm.2 a v⟩
  | succ n ih =>
    simp only [sweeps_succ]
    refine ⟨fun v a _ => ?_, fun a v h => ?_⟩
    · exact Finset.prod_eq_one fun b hb => ih.2 b v (Finset.mem_filter.mp hb).2.2
    · exact (copy_factorUpdate _ h x).trans
        (Finset.prod_eq_one fun u hu => ih.1 u a (Finset.mem_filter.mp hu).2.2)

private theorem two_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {g : ι → ℝ} {i : ι}
    (hi : i ∈ s) (h2 : 2 ≤ g i) (h1 : ∀ j ∈ s, 1 ≤ g j) : 2 ≤ ∏ j ∈ s, g j := by
  rw [← Finset.mul_prod_erase s g hi]
  have : (1 : ℝ) ≤ ∏ j ∈ s.erase i, g j :=
    Finset.one_le_prod₀ fun j hj => h1 j (Finset.mem_of_mem_erase hj)
  nlinarith

/-- Messages at `true` are at least one, and at least two as long as some vertex
behind the source is farther than `n` from the target. -/
theorem copy_lower (G : FactorGraph ν α) (n : ℕ) :
    (∀ v a, G.incidence a v = true →
      1 ≤ (sweeps (copyWeight G) n (copyStart G)).varToFactor v a true ∧
      ∀ w, (incidenceGraph G).dist (Sum.inr a) w = (incidenceGraph G).dist (Sum.inl v) w + 1 →
        n < (incidenceGraph G).dist (Sum.inr a) w →
        2 ≤ (sweeps (copyWeight G) n (copyStart G)).varToFactor v a true) ∧
    ∀ a v, G.incidence a v = true →
      1 ≤ (sweeps (copyWeight G) n (copyStart G)).factorToVar a v true ∧
      ∀ w, (incidenceGraph G).dist (Sum.inl v) w = (incidenceGraph G).dist (Sum.inr a) w + 1 →
        n < (incidenceGraph G).dist (Sum.inl v) w →
        2 ≤ (sweeps (copyWeight G) n (copyStart G)).factorToVar a v true := by
  induction n with
  | zero => constructor <;> intro _ _ _ <;> simp [sweeps, copyStart]
  | succ n ih =>
    simp only [sweeps_succ]
    constructor
    · intro v a h
      have hone : ∀ b ∈ otherFactors G v a,
          1 ≤ (sweeps (copyWeight G) n (copyStart G)).factorToVar b v true :=
        fun b hb => (ih.2 b v (Finset.mem_filter.mp hb).2.2).1
      refine ⟨Finset.one_le_prod₀ hone, fun w hd hn => ?_⟩
      obtain ⟨z, hz, hzd⟩ := exists_adj_dist_succ
        (T := incidenceGraph G) (x := Sum.inl v) (w := w) (by omega)
      rcases z with u | b
      · simp [incidenceGraph, SimpleGraph.fromRel_adj] at hz
      have hb := (incidenceGraph_inl_inr_adj G v b).mp hz.symm
      have hba : b ≠ a := by rintro rfl; omega
      exact two_le_prod (i := b) (by simp [otherFactors, hb, hba])
        ((ih.2 b v hb).2 w hzd (by omega)) hone
    · intro a v h
      have hone : ∀ u ∈ otherVars G a v,
          1 ≤ (sweeps (copyWeight G) n (copyStart G)).varToFactor u a true :=
        fun u hu => (ih.1 u a (Finset.mem_filter.mp hu).2.2).1
      change 1 ≤ bpFactorUpdate _ _ _ _ _ ∧ ∀ w, _ → _ → 2 ≤ bpFactorUpdate _ _ _ _ _
      rw [copy_factorUpdate _ h]
      refine ⟨Finset.one_le_prod₀ hone, fun w hd hn => ?_⟩
      obtain ⟨z, hz, hzd⟩ := exists_adj_dist_succ
        (T := incidenceGraph G) (x := Sum.inr a) (w := w) (by omega)
      rcases z with u | b
      · have hu := (incidenceGraph_inl_inr_adj G u a).mp hz
        have huv : u ≠ v := by rintro rfl; omega
        exact two_le_prod (i := u) (by simp [otherVars, hu, huv])
          ((ih.1 u a hu).2 w hzd (by omega)) hone
      · simp [incidenceGraph, SimpleGraph.fromRel_adj] at hz

/-- If `n < maxDist`, sweep `n + 1` of the copy model changes an incident message. -/
theorem copy_not_agree {G : FactorGraph ν α} (hG : IsAcyclicFactorGraph G) {n : ℕ}
    (hn : n < maxDist (incidenceGraph G)) :
    ¬ AgreeOnIncident (sweeps (copyWeight G) (n + 1) (copyStart G))
      (sweeps (copyWeight G) n (copyStart G)) := by
  intro h
  obtain ⟨D, hD⟩ : ∃ D, maxDist (incidenceGraph G) = D + 1 :=
    ⟨maxDist (incidenceGraph G) - 1, by omega⟩
  have hfix := incident_fixed_persists _ _ h (k := D) (by omega)
  let ones : BPMessages ν α G Bool := ⟨fun _ _ _ => 1, fun _ _ _ => 1⟩
  have hones := copy_one (G := G) true ones ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (D + 1)
  have hlim := incident_agree_of_maxDist_le hG (copyWeight G) (copyStart G) ones hD.le
  obtain ⟨y, w, hyw⟩ := exists_dist_eq_maxDist (incidenceGraph G)
    (by rw [hD]; exact Nat.succ_ne_zero D)
  obtain ⟨x, hx, hxd⟩ := exists_adj_dist_succ
    (T := incidenceGraph G) (x := y) (w := w) (by omega)
  have hlow := copy_lower G D
  rcases y with v | a <;> rcases x with u | b
  · simp [incidenceGraph, SimpleGraph.fromRel_adj] at hx
  · have hi := (incidenceGraph_inl_inr_adj G v b).mp hx.symm
    have h2 := (hlow.2 b v hi).2 w hxd (by omega)
    rw [← hfix.2 b v hi, hlim.2 b v hi, hones.2 b v hi] at h2
    norm_num at h2
  · have hi := (incidenceGraph_inl_inr_adj G u a).mp hx
    have h2 := (hlow.1 u a hi).2 w hxd (by omega)
    rw [← hfix.1 u a hi, hlim.1 u a hi, hones.1 u a hi] at h2
    norm_num at h2
  · simp [incidenceGraph, SimpleGraph.fromRel_adj] at hx

/-- A binary message divided by its sum, at state `true`. -/
noncomputable def normalizedTrue (g : Bool → ℝ) : ℝ := g true / ∑ x, g x

private theorem eq_of_normalizedTrue_eq {g h : Bool → ℝ} (hg : g false = 1) (hh : h false = 1)
    (pg : 1 ≤ g true) (ph : 1 ≤ h true) (e : normalizedTrue g = normalizedTrue h) : g = h := by
  unfold normalizedTrue at e
  rw [Fintype.sum_bool, Fintype.sum_bool, hg, hh, div_eq_div_iff (by linarith) (by linarith)] at e
  funext x
  cases x
  · rw [hg, hh]
  · linarith

/-- **Lower bound.** On every finite forest one nonnegative local binary model
with positive partition function and one positive start has a *normalized*
incident message changed by each of the first `maxDist` sweeps. -/
theorem copy_not_settled {G : FactorGraph ν α} (hG : IsAcyclicFactorGraph G) {n : ℕ}
    (hn : n < maxDist (incidenceGraph G)) :
    ∃ v a, G.incidence a v = true ∧
      (normalizedTrue ((sweeps (copyWeight G) (n + 1) (copyStart G)).varToFactor v a) ≠
          normalizedTrue ((sweeps (copyWeight G) n (copyStart G)).varToFactor v a) ∨
        normalizedTrue ((sweeps (copyWeight G) (n + 1) (copyStart G)).factorToVar a v) ≠
          normalizedTrue ((sweeps (copyWeight G) n (copyStart G)).factorToVar a v)) := by
  by_contra hall
  push Not at hall
  have hs : (∀ v a, (copyStart G).varToFactor v a false = 1) ∧
      ∀ a v, (copyStart G).factorToVar a v false = 1 := by simp [copyStart]
  have f1 := copy_one (G := G) false _ hs (n + 1)
  have f0 := copy_one (G := G) false _ hs n
  have l1 := copy_lower G (n + 1)
  have l0 := copy_lower G n
  exact copy_not_agree hG hn
    ⟨fun v a h => eq_of_normalizedTrue_eq (f1.1 v a h) (f0.1 v a h) (l1.1 v a h).1
        (l0.1 v a h).1 (hall v a h).1,
      fun a v h => eq_of_normalizedTrue_eq (f1.2 a v h) (f0.2 a v h) (l1.2 a v h).1
        (l0.2 a v h).1 (hall v a h).2⟩

/-- **Exact sweep count on a forest.** `maxDist` is the least number of sweeps
after which the incident messages are fixed for every nonnegative local binary
model with positive partition function and every positive start. By
`incident_fixed_of_maxDist_le` it also suffices for every finite alphabet, all
real factors and all starts. -/
theorem incident_horizon_isLeast {G : FactorGraph ν α} (hG : IsAcyclicFactorGraph G) :
    IsLeast {n : ℕ | ∀ (f : α → (ν → Bool) → ℝ) (m : BPMessages ν α G Bool),
        ScopeLocal G f → (∀ a y, 0 ≤ f a y) → 0 < partition f →
        (∀ v a x, 0 < m.varToFactor v a x) → (∀ a v x, 0 < m.factorToVar a v x) →
        AgreeOnIncident (sweeps f (n + 1) m) (sweeps f n m)}
      (maxDist (incidenceGraph G)) := by
  refine ⟨fun f m _ _ _ _ _ => incident_fixed_of_maxDist_le hG f m le_rfl, fun n hn => ?_⟩
  by_contra hlt
  refine copy_not_agree hG (not_le.mp hlt)
    (hn _ _ (copyWeight_scopeLocal G) (copyWeight_nonneg G) (copyWeight_partition_pos G) ?_ ?_) <;>
  · intro _ _ x
    cases x <;> simp [copyStart]

/-- **Exact sweep count on a tree: the diameter of the incidence graph.** A
single vertex has diameter zero and no incident message. -/
theorem incident_horizon_isLeast_diam {G : FactorGraph ν α} (hG : IsTreeFactorGraph G) :
    IsLeast {n : ℕ | ∀ (f : α → (ν → Bool) → ℝ) (m : BPMessages ν α G Bool),
        ScopeLocal G f → (∀ a y, 0 ≤ f a y) → 0 < partition f →
        (∀ v a x, 0 < m.varToFactor v a x) → (∀ a v x, 0 < m.factorToVar a v x) →
        AgreeOnIncident (sweeps f (n + 1) m) (sweeps f n m)}
      (incidenceGraph G).diam := by
  rw [← maxDist_eq_diam hG.connected]
  exact incident_horizon_isLeast hG.isAcyclic

end lower

/-! ## Controls -/

/-- A factor graph without incidences needs no sweep. -/
theorem maxDist_of_no_incidence {ν α : Type*} [Fintype ν] [Fintype α] {G : FactorGraph ν α}
    (h : ∀ a v, G.incidence a v = false) : maxDist (incidenceGraph G) = 0 := by
  by_contra hne
  obtain ⟨x, w, hw⟩ := exists_dist_eq_maxDist _ hne
  obtain ⟨z, hz, _⟩ := exists_adj_dist_succ (T := incidenceGraph G) (x := x) (w := w)
    (by rw [hw]; exact hne)
  rcases z with v | a <;> rcases x with u | b
  · simp [incidenceGraph, SimpleGraph.fromRel_adj] at hz
  · simpa [h] using (incidenceGraph_inl_inr_adj G v b).mp hz
  · simpa [h] using (incidenceGraph_inl_inr_adj G u a).mp hz.symm
  · simp [incidenceGraph, SimpleGraph.fromRel_adj] at hz

/-- The five-node path has largest distance four. By `incident_horizon_isLeast`,
four is the least number of sweeps that suffices for its incident messages in
every model, while `fiveNodePath_not_fixed_at_four` shows that its full bundle,
with nonincident messages, can need more than four. -/
theorem fiveNodePath_maxDist : maxDist (incidenceGraph fiveNodePath) = 4 := by
  have h1 : (incidenceGraph fiveNodePath).Adj (Sum.inl 0) (Sum.inr 0) :=
    (incidenceGraph_inl_inr_adj _ _ _).mpr (by decide)
  have h2 : (incidenceGraph fiveNodePath).Adj (Sum.inr 0) (Sum.inl 1) :=
    ((incidenceGraph_inl_inr_adj _ _ _).mpr (by decide)).symm
  have h3 : (incidenceGraph fiveNodePath).Adj (Sum.inl 1) (Sum.inr 1) :=
    (incidenceGraph_inl_inr_adj _ _ _).mpr (by decide)
  have h4 : (incidenceGraph fiveNodePath).Adj (Sum.inr 1) (Sum.inl 2) :=
    ((incidenceGraph_inl_inr_adj _ _ _).mpr (by decide)).symm
  let p : (incidenceGraph fiveNodePath).Walk (Sum.inl 0) (Sum.inl 2) :=
    .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
  have hp : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [p]
  obtain ⟨q, hq, hl⟩ := p.reachable.exists_path_of_dist
  have he := congrArg (fun r : (incidenceGraph fiveNodePath).Path _ _ => r.1.length)
    ((fiveNodePath_acyclic.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q, hq⟩)
  have h4 : (4 : ℕ) = q.length := he
  refine le_antisymm (Finset.sup_le fun x _ => ?_) ?_
  · by_cases h0 : (incidenceGraph fiveNodePath).dist x.1 x.2 = 0
    · omega
    obtain ⟨r, hr, hrl⟩ := (SimpleGraph.Reachable.of_dist_ne_zero h0).exists_path_of_dist
    have := hr.length_lt
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  · rw [h4, hl]
    exact dist_le_maxDist _ _ _

end SKEFTHawking.BeliefPropagation
