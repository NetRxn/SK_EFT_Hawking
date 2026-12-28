import SKEFTHawking.BeliefPropagationCertified
import SKEFTHawking.BeliefPropagationCycle

/-!
# Certified marginals for the repository's belief-propagation update

`BeliefPropagationCertified` works with half log-odds. This module transfers its result to the
parallel update `bpUpdate` on `FactorGraph`: one factor for each vertex field and one for each
edge of a finite simple graph.

`bpUpdate_belief_certified`: if `|J| ≤ b`, all degrees are at most `D + 1` and
`α = D tanh b < 1`, then from every positive start the normalized belief after `n + 1` sweeps is
within `tanh (b (D + 1) α ^ (g - 1))`, plus a term that vanishes like `α ^ (n / 2)`, of the true
normalized marginal. Here `g` is the length before which no walk from the vertex closes a cycle.

`bpUpdate_belief_tendsto` states the limit and the bound in terms of the radius of a cycle-free ball.

The coefficient of the vanishing term depends on the model and the start, not on the sweep or the
vertex, and is not computed here; `belief_propagation_certified` has an explicit rate.

Two sweeps of `bpUpdate` make one step in half log-odds, because it refreshes both message families
at once.
-/

open Finset Real

noncomputable section

namespace SKEFTHawking.BeliefPropagation.Ising

open Probability CycleRotation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One factor per vertex and one per edge. Unordered pairs that are not edges touch nothing. -/
def isingGraph : FactorGraph V (V ⊕ Sym2 V) where
  incidence
    | .inl w, v => decide (v = w)
    | .inr e, v => decide (e ∈ G.edgeSet ∧ v ∈ e)

/-- The interaction on an unordered pair. -/
def pairEnergy (J : V → V → ℝ) (y : V → Bool) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => (J i j + J j i) / 2 * (spin (y i) * spin (y j)), fun i j => by ring⟩

/-- Field factors and pair factors. -/
def isingFactor (J : V → V → ℝ) (θ : V → ℝ) : V ⊕ Sym2 V → (V → Bool) → ℝ
  | .inl w, y => exp (θ w * spin (y w))
  | .inr e, y => exp (pairEnergy J y e)

variable {G} {J : V → V → ℝ} {θ : V → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem isingFactor_pos (a : V ⊕ Sym2 V) (y : V → Bool) : 0 < isingFactor J θ a y := by
  cases a <;> exact exp_pos _

/-- The factors only read the vertices they touch. -/
theorem isingFactor_scopeLocal (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) :
    ScopeLocal (isingGraph G) (isingFactor J θ) := by
  intro a y z h
  cases a with
  | inl w => simp only [isingFactor]; rw [h w (by simp [factorScope, isingGraph])]
  | inr e =>
    induction e using Sym2.ind with
    | _ i j =>
      simp only [isingFactor, pairEnergy, Sym2.lift_mk]
      by_cases ha : G.Adj i j
      · rw [h i (by simp [factorScope, isingGraph, ha]), h j (by simp [factorScope, isingGraph, ha])]
      · have h1 : J i j = 0 := by by_contra h0; exact ha (hJ i j h0)
        have h2 : J j i = 0 := by by_contra h0; exact ha (hJ j i h0).symm
        simp [h1, h2]

omit [DecidableEq V] in
/-- The sum over ordered pairs is twice the sum over unordered pairs. -/
theorem sum_pairEnergy (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0) (y : V → Bool) :
    (∑ i, ∑ j, J i j * (spin (y i) * spin (y j))) / 2 = ∑ e : Sym2 V, pairEnergy J y e := by
  classical
  rw [div_eq_iff two_ne_zero, sum_mul, ← sum_product', univ_product_univ,
    ← sum_fiberwise univ (fun p : V × V => s(p.1, p.2))]
  refine sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ i j =>
    simp only [pairEnergy, Sym2.lift_mk]
    by_cases hij : i = j
    · subst hij
      rw [show (univ.filter fun p : V × V => s(p.1, p.2) = s(i, i)) = {(i, i)} by
        ext ⟨a, b⟩; simp]
      simp [hd]
    · rw [show (univ.filter fun p : V × V => s(p.1, p.2) = s(i, j)) = {(i, j), (j, i)} by
        ext ⟨a, b⟩; simp, sum_pair (by simp [hij]), hs j i]
      ring

omit [DecidableEq V] in
/-- The product of all factors is the Boltzmann weight. -/
theorem jointWeight_eq (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0) (y : V → Bool) :
    jointWeight (isingFactor J θ) y = weight J θ y := by
  rw [jointWeight, Fintype.prod_sum_type, weight, sum_pairEnergy hs hd, exp_add, exp_sum, exp_sum,
    mul_comm]
  rfl

/-- The true marginals of the factor graph and of the Ising model agree. -/
theorem normalizedMarginal_eq (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0) (v : V)
    (x : Bool) : normalizedMarginal (isingFactor J θ) v x = prob J θ v x := by
  rw [normalizedMarginal, marginalWeight, partition, prob, pinned, total]
  congr 1
  · exact sum_congr (by ext; simp) fun y _ => jointWeight_eq hs hd y
  · exact sum_congr (by ext; simp) fun y _ => jointWeight_eq hs hd y

/-! ## Messages as half log-odds -/

/-- Half the log-ratio of a positive table. -/
def halfLog (f : Bool → ℝ) : ℝ := (log (f true) - log (f false)) / 2

theorem halfLog_mul {c : ℝ} (hc : 0 < c) {f : Bool → ℝ} (hf : ∀ x, 0 < f x) :
    halfLog (fun x => c * f x) = halfLog f := by
  rw [halfLog, halfLog, log_mul hc.ne' (hf _).ne', log_mul hc.ne' (hf _).ne']; ring

theorem halfLog_prod {ι : Type*} (S : Finset ι) {f : ι → Bool → ℝ} (hf : ∀ i x, 0 < f i x) :
    halfLog (fun x => ∏ i ∈ S, f i x) = ∑ i ∈ S, halfLog (f i) := by
  simp only [halfLog]
  rw [log_prod fun i _ => (hf i _).ne', log_prod fun i _ => (hf i _).ne', ← sum_sub_distrib,
    sum_div]

/-- A normalized positive table in terms of its half log-ratio. -/
theorem normalized_true {f : Bool → ℝ} (hf : ∀ x, 0 < f x) :
    f true / ∑ x, f x = (1 + tanh (halfLog f)) / 2 := by
  have h1 : exp (halfLog f) * exp (halfLog f) = f true / f false := by
    rw [← exp_add, halfLog, add_halves, exp_sub, exp_log (hf _), exp_log (hf _)]
  have h2 := exp_pos (halfLog f)
  have hq := hf false
  rw [Fintype.sum_bool, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  set e := exp (halfLog f)
  have h3 : e * e * f false = f true := by rw [h1]; field_simp
  rw [← h3]; field_simp; ring

/-- Configurations with prescribed spins at `v` and `u` are equally many for all prescriptions. -/
theorem card_two_spins (v u : V) (huv : u ≠ v) (x t : Bool) :
    #{y : V → Bool | y v = x ∧ y u = t} = #{y : V → Bool | y v = true ∧ y u = true} := by
  refine card_bij' (fun y _ => Function.update (Function.update y v true) u true)
    (fun y _ => Function.update (Function.update y v x) u t) ?_ ?_ ?_ ?_
  · intro y _; simp [huv.symm]
  · intro y _; simp [huv.symm]
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    ext w; by_cases h1 : w = u
    · subst h1; simp [hy.2]
    · by_cases h2 : w = v
      · subst h2; simp [h1, hy.1]
      · simp [h1, h2]
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    ext w; by_cases h1 : w = u
    · subst h1; simp [hy.2]
    · by_cases h2 : w = v
      · subst h2; simp [h1, hy.1]
      · simp [h1, h2]

theorem card_one_spin (v : V) (x : Bool) :
    #{y : V → Bool | y v = x} = #{y : V → Bool | y v = true} := by
  refine card_bij' (fun y _ => Function.update y v true) (fun y _ => Function.update y v x)
    (by simp) (by simp) ?_ ?_ <;>
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    ext w; by_cases h1 : w = v
    · subst h1; simp [hy]
    · simp [h1]

/-- A field factor always sends its field. -/
theorem halfLog_field (m : BPMessages V (V ⊕ Sym2 V) (isingGraph G) Bool) (v : V) :
    halfLog (bpFactorUpdate m (isingFactor J θ) (.inl v) v) = θ v := by
  have ho : otherVars (isingGraph G) (.inl v) v = ∅ := by
    ext u; simp [otherVars, isingGraph]
  have h (x : Bool) : bpFactorUpdate m (isingFactor J θ) (.inl v) v x =
      (#{y : V → Bool | y v = true} : ℝ) * exp (θ v * spin x) := by
    rw [bpFactorUpdate, ho, ← card_one_spin v x, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    rw [prod_empty, mul_one, isingFactor, (mem_filter.1 hy).2]
  have hc : (0 : ℝ) < #{y : V → Bool | y v = true} :=
    Nat.cast_pos.2 (card_pos.2 ⟨fun _ => true, by simp⟩)
  rw [show bpFactorUpdate m (isingFactor J θ) (.inl v) v = _ from funext h,
    halfLog_mul hc fun _ => exp_pos _, halfLog, log_exp, log_exp]
  simp

/-- An edge factor applies the scalar message map. -/
theorem halfLog_edge (hs : ∀ i j, J i j = J j i)
    {m : BPMessages V (V ⊕ Sym2 V) (isingGraph G) Bool} (hm : Pos m) {v u : V} (h : G.Adj v u) :
    halfLog (bpFactorUpdate m (isingFactor J θ) (.inr s(v, u)) v) =
      msg (J v u) (halfLog (m.varToFactor u (.inr s(v, u)))) := by
  have huv : u ≠ v := h.ne'
  have ho : otherVars (isingGraph G) (.inr s(v, u)) v = {u} := by
    ext w; simp [otherVars, isingGraph, h]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2 h1
      · exact h2
    · rintro rfl; exact ⟨huv, .inr rfl⟩
  set μ := m.varToFactor u (.inr s(v, u))
  set c : ℝ := (#{y : V → Bool | y v = true ∧ y u = true} : ℝ)
  have hc : 0 < c := Nat.cast_pos.2 (card_pos.2 ⟨fun _ => true, by simp⟩)
  have hx (x : Bool) : bpFactorUpdate m (isingFactor J θ) (.inr s(v, u)) v x =
      c * (exp (J v u * spin x) * μ true + exp (-(J v u * spin x)) * μ false) := by
    rw [bpFactorUpdate, ho, ← sum_fiberwise _ (fun y : V → Bool => y u), Fintype.sum_bool, mul_add]
    have hf (t : Bool) : (∑ y ∈ (univ.filter fun y : V → Bool => y v = x) with y u = t,
        isingFactor J θ (.inr s(v, u)) y * ∏ w ∈ {u}, m.varToFactor w (.inr s(v, u)) (y w)) =
        c * (exp (J v u * (spin x * spin t)) * μ t) := by
      rw [filter_filter, show c = (#{y : V → Bool | y v = x ∧ y u = t} : ℝ) by
        rw [card_two_spins v u huv x t], ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨h1, h2⟩ := (mem_filter.1 hy).2
      rw [prod_singleton, isingFactor, pairEnergy, Sym2.lift_mk]
      dsimp only
      rw [h1, h2, hs u v, add_self_div_two]
    rw [hf, hf]; simp
  have hp (x : Bool) : 0 < exp (J v u * spin x) * μ true + exp (-(J v u * spin x)) * μ false :=
    add_pos (mul_pos (exp_pos _) (hm.1 _ _ _)) (mul_pos (exp_pos _) (hm.1 _ _ _))
  rw [show bpFactorUpdate m (isingFactor J θ) (.inr s(v, u)) v = _ from funext hx,
    halfLog_mul hc hp, halfLog]
  have := log_two_state (hm.1 u (.inr s(v, u)) true) (hm.1 u (.inr s(v, u)) false) (J v u)
  simp only [spin_true, spin_false, mul_one, mul_neg, neg_neg]
  rw [this, halfLog]; ring

/-- Positive messages stay positive. -/
theorem pos_bpUpdate {m : BPMessages V (V ⊕ Sym2 V) (isingGraph G) Bool} (hm : Pos m) :
    Pos (bpUpdate m (isingFactor J θ)) :=
  ⟨fun v _ x => prod_pos fun b _ => hm.2 b v x, fun a _ x =>
    sum_pos (fun y _ => mul_pos (isingFactor_pos a y) (prod_pos fun u _ => hm.1 u a _))
      ⟨fun _ => x, by simp⟩⟩

theorem mem_incidentFactors (a : V ⊕ Sym2 V) (v : V) :
    a ∈ incidentFactors (isingGraph G) v ↔ (isingGraph G).incidence a v = true := by
  simp [incidentFactors]

/-- A vertex touches its field factor and its edges. -/
theorem incidentFactors_eq (v : V) : incidentFactors (isingGraph G) v =
    insert (.inl v) ((G.neighborFinset v).image fun u => Sum.inr s(v, u)) := by
  ext a
  cases a with
  | inl w => rw [mem_incidentFactors]; simp [isingGraph, eq_comm]
  | inr e =>
    induction e using Sym2.ind with
    | _ i j =>
      rw [mem_incidentFactors]
      simp only [isingGraph, decide_eq_true_eq,
        SimpleGraph.mem_edgeSet, Sym2.mem_iff, mem_insert, reduceCtorEq, false_or, mem_image,
        SimpleGraph.mem_neighborFinset, Sum.inr.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨h, rfl | rfl⟩
        · exact ⟨j, h, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨i, h.symm, .inr ⟨rfl, rfl⟩⟩
      · rintro ⟨u, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨h, .inl rfl⟩
        · exact ⟨h.symm, .inr rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- Different neighbours give different edges. -/
theorem inr_injOn (v : V) (S : Finset V) :
    Set.InjOn (fun u => (Sum.inr s(v, u) : V ⊕ Sym2 V)) S := fun a _ b _ h => by
  have h : s(v, a) = s(v, b) := Sum.inr.inj h
  exact Sym2.congr_right.1 h

/-- The variable-to-factor messages along edges, as half log-odds. Entry `k p` is the message from
`k` to the factor of the edge `k p`. -/
def cavity (J : V → V → ℝ) (m : BPMessages V (V ⊕ Sym2 V) (isingGraph G) Bool) (k p : V) : ℝ :=
  if J k p = 0 then 0 else halfLog (m.varToFactor k (.inr s(k, p)))

/-- The incoming message sum over the neighbours is a sum over all vertices. -/
theorem sum_neighbor_msg (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) (hs : ∀ i j, J i j = J j i)
    {m : BPMessages V (V ⊕ Sym2 V) (isingGraph G) Bool} (hm : Pos m) (v : V) (S : Finset V) :
    ∑ u ∈ (G.neighborFinset v) with u ∈ S,
        halfLog ((bpUpdate m (isingFactor J θ)).factorToVar (.inr s(v, u)) v) =
      ∑ u ∈ S, msg (J v u) (cavity J m u v) := by
  rw [← sum_subset (s₁ := (G.neighborFinset v).filter (· ∈ S)) (s₂ := S)
    (fun u hu => (mem_filter.1 hu).2) fun u hu hu' => ?_]
  · refine sum_congr rfl fun u hu => ?_
    rw [mem_filter, G.mem_neighborFinset] at hu
    change halfLog (bpFactorUpdate m (isingFactor J θ) _ v) = _
    rw [halfLog_edge hs hm hu.1, cavity, Sym2.eq_swap]
    split_ifs with h0
    · rw [hs, h0, msg_zero, msg_zero]
    · rfl
  · have : J v u = 0 := by
      by_contra h0; exact hu' (mem_filter.2 ⟨by simpa using hJ v u h0, hu⟩)
    rw [this, msg_zero]

/-- **Two sweeps are one step.** -/
theorem cavity_two_sweeps (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) (hs : ∀ i j, J i j = J j i)
    {m : BPMessages V (V ⊕ Sym2 V) (isingGraph G) Bool} (hm : Pos m) :
    cavity J (bpUpdate (bpUpdate m (isingFactor J θ)) (isingFactor J θ)) =
      isingStep J θ (cavity J m) := by
  ext k p
  rw [cavity, isingStep]
  split_ifs with h0
  · rfl
  have hkp := hJ k p h0
  set m' := bpUpdate m (isingFactor J θ)
  have hm' : Pos m' := pos_bpUpdate hm
  have ho : otherFactors (isingGraph G) k (.inr s(k, p)) =
      insert (.inl k) (((G.neighborFinset k).filter (· ∈ univ.erase p)).image
        fun u => Sum.inr s(k, u)) := by
    have : otherFactors (isingGraph G) k (.inr s(k, p)) =
        (incidentFactors (isingGraph G) k).filter (· ≠ .inr s(k, p)) := by
      ext a; simp [otherFactors, incidentFactors, and_comm]
    rw [this, incidentFactors_eq]
    ext a
    simp only [mem_filter, mem_insert, mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨rfl | ⟨u, hu, rfl⟩, h2⟩
      · exact .inl rfl
      · exact .inr ⟨u, ⟨hu, fun e => h2 (by rw [e])⟩, rfl⟩
    · rintro (rfl | ⟨u, ⟨hu, h2⟩, rfl⟩)
      · exact ⟨.inl rfl, by simp⟩
      · exact ⟨.inr ⟨u, hu, rfl⟩, fun e => h2 (Sym2.congr_right.1 (Sum.inr.inj e))⟩
  change halfLog (fun x => bpVariableUpdate m' k (.inr s(k, p)) x) = _
  simp only [bpVariableUpdate]
  rw [halfLog_prod _ fun b x => hm'.2 b k x, ho, sum_insert (by simp),
    sum_image (inr_injOn k _), sum_neighbor_msg hJ hs hm]
  congr 1
  exact halfLog_field m k

/-- The belief after a sweep, as half log-odds. -/
theorem halfLog_variableBelief (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) (hs : ∀ i j, J i j = J j i)
    {m : BPMessages V (V ⊕ Sym2 V) (isingGraph G) Bool} (hm : Pos m) (v : V) :
    halfLog (variableBelief (bpUpdate m (isingFactor J θ)) v) = belief J θ (cavity J m) v := by
  have hm' : Pos (bpUpdate m (isingFactor J θ)) := pos_bpUpdate hm
  change halfLog (fun x => ∏ a ∈ incidentFactors (isingGraph G) v, _) = _
  rw [halfLog_prod _ fun b x => hm'.2 b v x, incidentFactors_eq, sum_insert (by simp),
    sum_image (inr_injOn v _), belief]
  have := sum_neighbor_msg (θ := θ) hJ hs hm v univ
  simp only [mem_univ, filter_true] at this
  rw [this]
  congr 1
  exact halfLog_field m v

/-- The cavity messages after `2 n + i` sweeps. -/
theorem cavity_sweeps (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) (hs : ∀ i j, J i j = J j i)
    {m : BPMessages V (V ⊕ Sym2 V) (isingGraph G) Bool} (hm : Pos m) (n : ℕ) :
    Pos ((fun m => bpUpdate m (isingFactor J θ))^[2 * n] m) ∧
      cavity J ((fun m => bpUpdate m (isingFactor J θ))^[2 * n] m) =
        (isingStep J θ)^[n] (cavity J m) := by
  induction n with
  | zero => exact ⟨hm, rfl⟩
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨pos_bpUpdate (pos_bpUpdate ih.1), by rw [cavity_two_sweeps hJ hs ih.1, ih.2]⟩

/-- **Certified marginals for `bpUpdate`.** For a finite graph with degrees at most `D + 1`,
symmetric couplings on its edges with `|J| ≤ b`, any fields, and `α = D tanh b < 1`: from every
positive start `m` there is a constant `C` such that at every vertex `v` from which no walk closes a
cycle before step `g`, the normalized belief after `n + 1` sweeps is within
`tanh (b (D + 1) α ^ (g - 1)) + C α ^ (n / 2)` of the true marginal. -/
theorem bpUpdate_belief_certified (hs : ∀ i j, J i j = J j i)
    (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) (θ : V → ℝ) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ i j, |J i j| ≤ b) {D : ℕ} (hD : ∀ i, G.degree i ≤ D + 1) (hα : D * tanh b < 1) :
    ∃ q : V → ℝ, (∀ v g, 2 ≤ g → ClosesAfter G v g →
        |normalizedMarginal (isingFactor J θ) v true - q v| ≤
          tanh (b * (D + 1) * (D * tanh b) ^ (g - 1))) ∧
      ∀ m : BPMessages V (V ⊕ Sym2 V) (isingGraph G) Bool, Pos m → ∃ C : ℝ, ∀ n v,
        |beliefTrue ((fun m => bpUpdate m (isingFactor J θ))^[n + 1] m) v - q v| ≤
          C * (D * tanh b) ^ (n / 2) := by
  have hd (i : V) : J i i = 0 := by by_contra h0; exact G.irrefl (hJ i i h0)
  have ht0 : 0 ≤ tanh b := tanh_nonneg hb0
  set α := D * tanh b with hαd
  have hα0 : 0 ≤ α := by positivity
  obtain ⟨h, -, h2, h3⟩ := belief_propagation_certified hs hJ θ hb0 hb hD hα
  refine ⟨fun v => (1 + tanh (belief J θ h v)) / 2, fun v g hg2 hg => ?_, fun m hm => ?_⟩
  · rw [normalizedMarginal_eq hs hd]; exact h3 v g hg2 hg
  -- the even and odd sweeps are two runs of the same contraction
  set F := fun m : BPMessages V (V ⊕ Sym2 V) (isingGraph G) Bool => bpUpdate m (isingFactor J θ)
  set d := fun m : BPMessages V (V ⊕ Sym2 V) (isingGraph G) Bool =>
    dist (cavity J m) (isingStep J θ (cavity J m)) / (1 - α)
  set S := ∑ v, ∑ k, tanh |J v k|
  have h1α : 0 < 1 - α := by linarith
  have hd0 (m) : 0 ≤ d m := div_nonneg dist_nonneg h1α.le
  have hS (v : V) : ∑ k, tanh |J v k| ≤ S :=
    single_le_sum (f := fun v => ∑ k, tanh |J v k|)
      (fun _ _ => sum_nonneg fun _ _ => tanh_abs_nonneg _) (mem_univ v)
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => tanh_abs_nonneg _
  have key (m) (hm : Pos m) (k : ℕ) (v : V) :
      |beliefTrue (F (F^[2 * k] m)) v - (1 + tanh (belief J θ h v)) / 2| ≤ S * d m * α ^ k := by
    obtain ⟨hp, hc⟩ := cavity_sweeps (θ := θ) hJ hs hm k
    have hpos (x) : 0 < variableBelief (F (F^[2 * k] m)) v x :=
      prod_pos fun a _ => (pos_bpUpdate hp).2 a v x
    rw [beliefTrue, normalized_true hpos,
      halfLog_variableBelief hJ hs hp, hc, ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_two]
    have e1 := (abs_tanh_sub_tanh_le _ _).trans
      (abs_belief_sub_le J θ ((isingStep J θ)^[k] (cavity J m)) h v)
    have e2 : (∑ k, tanh |J v k|) * dist ((isingStep J θ)^[k] (cavity J m)) h ≤
        S * (d m * α ^ k) := by
      refine mul_le_mul (hS v) ((h2 _ k).trans_eq ?_) dist_nonneg hS0
      simp only [d]; ring
    have e3 : 0 ≤ S * (d m * α ^ k) := mul_nonneg hS0 (mul_nonneg (hd0 m) (pow_nonneg hα0 k))
    calc _ ≤ S * (d m * α ^ k) := by linarith [e1.trans e2]
      _ = _ := by ring
  refine ⟨S * d m + S * d (F m), fun n v => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · rw [Function.iterate_succ_apply', show 2 * k / 2 = k by omega]
    refine (key m hm k v).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα0 k))
    linarith [mul_nonneg hS0 (hd0 (F m))]
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      show (2 * k + 1) / 2 = k by omega]
    refine (key (F m) (pos_bpUpdate hm) k v).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα0 k))
    linarith [mul_nonneg hS0 (hd0 m)]

/-- **The same in terms of the tree radius.** In the window, the beliefs of `bpUpdate` converge from
every positive start to a limit that does not depend on the start. Where the ball of radius `r`
around `v` has no cycle, that limit is within `b (D + 1) α ^ (r + 2)` of the true marginal. -/
theorem bpUpdate_belief_tendsto (hs : ∀ i j, J i j = J j i)
    (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) (θ : V → ℝ) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ i j, |J i j| ≤ b) {D : ℕ} (hD : ∀ i, G.degree i ≤ D + 1) (hα : D * tanh b < 1) :
    ∃ q : V → ℝ, (∀ m : BPMessages V (V ⊕ Sym2 V) (isingGraph G) Bool, Pos m → ∀ v,
        Filter.Tendsto (fun n => beliefTrue ((fun m => bpUpdate m (isingFactor J θ))^[n] m) v)
          Filter.atTop (nhds (q v))) ∧
      ∀ v r, (G.induce {w | ∃ p : G.Walk w v, p.length ≤ r}).IsAcyclic →
        |normalizedMarginal (isingFactor J θ) v true - q v| ≤
          b * (D + 1) * (D * tanh b) ^ (r + 2) := by
  have ht0 : 0 ≤ tanh b := tanh_nonneg hb0
  obtain ⟨q, h1, h2⟩ := bpUpdate_belief_certified hs hJ θ hb0 hb hD hα
  refine ⟨q, fun m hm v => ?_, fun v r hr => ?_⟩
  · obtain ⟨C, hC⟩ := h2 m hm
    rw [← Filter.tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hC n v) ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hα).comp
      (Nat.tendsto_div_const_atTop two_ne_zero)
    simpa using this.const_mul C
  · refine (h1 v (r + 3) (by omega) (closesAfter_of_isAcyclic_ball hr)).trans ?_
    have h0 : 0 ≤ b * (D + 1) * (D * tanh b) ^ (r + 2) := by positivity
    have := abs_tanh_sub_tanh_le (b * (D + 1) * (D * tanh b) ^ (r + 2)) 0
    rw [tanh_zero, sub_zero, sub_zero, abs_of_nonneg h0] at this
    exact (le_abs_self _).trans this

end SKEFTHawking.BeliefPropagation.Ising
