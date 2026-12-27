import SKEFTHawking.BeliefPropagationCycle
import SKEFTHawking.BeliefPropagationOneCycleGraph

/-!
# Two cycles in one component: positive factors that never settle

On a branching core every factor softly asks its core neighbours to agree. Two
cones of messages, one leaning to `true` and one leaning to `false`, are then
exchanged between the two message families at every sweep.

Main result: `exists_positive_oscillation`. If some component of the incidence graph has two cycles,
there are strictly positive scope-local factors, a strictly positive start and a variable whose
normalized belief is at most `1/3` after every even number of sweeps and at least `2/3` after every
odd number.
-/

namespace SKEFTHawking.BeliefPropagation.PositiveCycle

open Finset
open CycleRotation (Pos beliefTrue)

variable {ν α : Type*}

open Classical in
/-- Weight one when the neighbours of `a` in `H` agree, and `ε` otherwise. -/
noncomputable def softWeight (H : SimpleGraph (ν ⊕ α)) (ε : ℝ) (a : α) (y : ν → Bool) : ℝ :=
  if ∀ u w, H.Adj (Sum.inr a) (Sum.inl u) → H.Adj (Sum.inr a) (Sum.inl w) → y u = y w
  then 1 else ε

theorem softWeight_pos (H : SimpleGraph (ν ⊕ α)) {ε : ℝ} (hε : 0 < ε) (a : α) (y : ν → Bool) :
    0 < softWeight H ε a y := by
  unfold softWeight; split_ifs
  · exact one_pos
  · exact hε

theorem adj_incidence {G : FactorGraph ν α} {H : SimpleGraph (ν ⊕ α)}
    (hle : H ≤ incidenceGraph G) {a : α} {v : ν} (h : H.Adj (Sum.inr a) (Sum.inl v)) :
    G.incidence a v = true :=
  (incidenceGraph_inl_inr_adj G v a).1 (hle h).symm

theorem softWeight_scopeLocal [Fintype ν] {G : FactorGraph ν α} {H : SimpleGraph (ν ⊕ α)}
    (hle : H ≤ incidenceGraph G) (ε : ℝ) : Probability.ScopeLocal G (softWeight H ε) := by
  intro a y z h
  unfold softWeight
  congr 1
  refine propext (forall_congr' fun u => forall_congr' fun w => ?_)
  refine imp_congr_right fun hu => imp_congr_right fun hw => ?_
  rw [h u (by simpa [Probability.factorScope] using adj_incidence hle hu),
    h w (by simpa [Probability.factorScope] using adj_incidence hle hw)]

variable [Fintype ν] [DecidableEq ν]

omit [Fintype ν] in
theorem softWeight_update {H : SimpleGraph (ν ⊕ α)} {ε : ℝ} {a : α} {v : ν}
    (h : ¬ H.Adj (Sum.inr a) (Sum.inl v)) (y : ν → Bool) (b : Bool) :
    softWeight H ε a (Function.update y v b) = softWeight H ε a y := by
  unfold softWeight
  congr 1
  refine propext (forall_congr' fun u => forall_congr' fun w => ?_)
  refine imp_congr_right fun hu => imp_congr_right fun hw => ?_
  have hu' : u ≠ v := by rintro rfl; exact h hu
  have hw' : w ≠ v := by rintro rfl; exact h hw
  rw [Function.update_of_ne hu', Function.update_of_ne hw']

/-- Off the core a factor sends constant messages. -/
theorem soft_const {G : FactorGraph ν α} {H : SimpleGraph (ν ⊕ α)} {ε : ℝ}
    (m : BPMessages ν α G Bool) {a : α} {v : ν} (h : ¬ H.Adj (Sum.inr a) (Sum.inl v)) :
    bpFactorUpdate m (softWeight H ε) a v true = bpFactorUpdate m (softWeight H ε) a v false := by
  unfold bpFactorUpdate
  refine Finset.sum_nbij' (fun y => Function.update y v false)
    (fun y => Function.update y v true) ?_ ?_ ?_ ?_ ?_
  · intro y _; simp
  · intro y _; simp
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy; simp [← hy]
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy; simp [← hy]
  · intro y _
    rw [softWeight_update h]
    congr 1
    refine prod_congr rfl fun u hu => ?_
    simp only [otherVars, mem_filter, mem_univ, true_and] at hu
    rw [Function.update_of_ne hu.1]

/-- A soft agreement factor passes on a lean of `k + 1` or more doublings, added
up over its other core neighbours, as a lean of at least `k` doublings. -/
theorem soft_pass {G : FactorGraph ν α} {H : SimpleGraph (ν ⊕ α)} {ε : ℝ}
    {m : BPMessages ν α G Bool} (hle : H ≤ incidenceGraph G)
    (hm : ∀ v a x, 0 < m.varToFactor v a x) {a : α} {v : ν}
    (hv : H.Adj (Sum.inr a) (Sum.inl v)) (σ : Bool) (l : ν → ℕ) (k : ℕ)
    (ht : ∀ u, H.Adj (Sum.inr a) (Sum.inl u) → u ≠ v →
      2 ^ l u * m.varToFactor u a (!σ) ≤ m.varToFactor u a σ)
    (hk : 2 ^ (k + 1) ≤ ∏ u, open Classical in
      if H.Adj (Sum.inr a) (Sum.inl u) ∧ u ≠ v then (2 : ℝ) ^ l u else 1)
    (hε : 0 < ε) (hε' : ε * (2 ^ Fintype.card ν * 2 ^ k + 1) ≤ 1 / 2) :
    2 ^ k * bpFactorUpdate m (softWeight H ε) a v (!σ) ≤
      bpFactorUpdate m (softWeight H ε) a v σ := by
  classical
  let g : ν → Bool → ℝ := fun u b => if u ∈ otherVars G a v then m.varToFactor u a b else 1
  have g0 : ∀ u b, 0 < g u b := fun u b => by simp only [g]; split_ifs <;> simp [hm]
  have gv : ∀ b, g v b = 1 := fun b => by simp [g, otherVars]
  have hprod : ∀ y : ν → Bool, ∏ u ∈ otherVars G a v, m.varToFactor u a (y u) = ∏ u, g u (y u) :=
    fun y => by simp only [g]; rw [Finset.prod_ite_mem, univ_inter]
  let tP : Bool → ν → Finset Bool := fun x u => if u = v then {x} else univ
  let tM : Bool → ν → Finset Bool := fun x u => if H.Adj (Sum.inr a) (Sum.inl u) then {x} else univ
  let P : Bool → ℝ := fun x => ∏ u, ∑ b ∈ tP x u, g u b
  let M : Bool → ℝ := fun x => ∏ u, ∑ b ∈ tM x u, g u b
  have hout : ∀ x, bpFactorUpdate m (softWeight H ε) a v x = ε * P x + (1 - ε) * M x := by
    intro x
    have eP : univ.filter (fun y : ν → Bool => y v = x) = Fintype.piFinset (tP x) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, tP]
      constructor
      · intro h u; split_ifs with hu
        · simp [hu, h]
        · simp
      · intro h; simpa using h v
    have eM : (univ.filter (fun y : ν → Bool => y v = x)).filter (fun y => ∀ u w,
        H.Adj (Sum.inr a) (Sum.inl u) → H.Adj (Sum.inr a) (Sum.inl w) → y u = y w) =
        Fintype.piFinset (tM x) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, tM]
      constructor
      · rintro ⟨h, h'⟩ u; split_ifs with hu
        · simp [h' u v hu hv, h]
        · simp
      · intro h
        have h' : ∀ u, H.Adj (Sum.inr a) (Sum.inl u) → y u = x := fun u hu => by
          have := h u; rwa [ite_eq_left hu, mem_singleton] at this
        exact ⟨h' v hv, fun u w hu hw => (h' u hu).trans (h' w hw).symm⟩
    simp only [P, M]
    rw [prod_univ_sum, prod_univ_sum, ← eP, ← eM, sum_filter (s := univ.filter _), mul_sum,
      mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [hprod]
    unfold softWeight
    split_ifs <;> ring
  have hPeq : P (!σ) = P σ := by
    refine prod_congr rfl fun u _ => ?_
    by_cases hu : u = v
    · simp [tP, hu, gv]
    · simp [tP, hu]
  have gt : ∀ u, H.Adj (Sum.inr a) (Sum.inl u) → u ≠ v → 2 ^ l u * g u (!σ) ≤ g u σ := by
    intro u hu huv
    have : u ∈ otherVars G a v := by simp [otherVars, huv, adj_incidence hle hu]
    simpa [g, this] using ht u hu huv
  have hMpos : 0 < M σ := prod_pos fun u _ => sum_pos (fun b _ => g0 u b) (by
    simp only [tM]; split_ifs <;> simp)
  have hPM : P σ ≤ 2 ^ Fintype.card ν * M σ := by
    have : (2 : ℝ) ^ Fintype.card ν = ∏ _u : ν, 2 := by simp
    rw [this, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun u _ => sum_nonneg fun b _ => (g0 u b).le) fun u _ => ?_
    by_cases huv : u = v
    · subst huv; simp [tP, tM, hv, gv]
    by_cases hu : H.Adj (Sum.inr a) (Sum.inl u)
    · have h1 := gt u hu huv
      have h2 : (1 : ℝ) ≤ 2 ^ l u := one_le_pow₀ (by norm_num)
      have h3 := g0 u (!σ)
      have h4 : g u (!σ) ≤ g u σ := by nlinarith
      simp only [tP, tM, huv, hu, ite_true, ite_false, Fintype.sum_bool, sum_singleton]
      cases σ <;> simp only [Bool.not_true, Bool.not_false] at h4 ⊢ <;> linarith
    · have h1 := g0 u true
      have h2 := g0 u false
      simp only [tP, tM, huv, hu, ite_false, Fintype.sum_bool]
      linarith
  have hMM : 2 ^ (k + 1) * M (!σ) ≤ M σ := by
    have hM0 : 0 ≤ M (!σ) := prod_nonneg fun u _ => sum_nonneg fun b _ => (g0 u b).le
    refine (mul_le_mul_of_nonneg_right hk hM0).trans ?_
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun u _ => mul_nonneg (by split_ifs <;> positivity)
      (sum_nonneg fun b _ => (g0 u b).le)) fun u _ => ?_
    by_cases hu : H.Adj (Sum.inr a) (Sum.inl u)
    · by_cases huv : u = v
      · subst huv; simp [tM, hv, gv]
      · simpa [tM, hu, huv] using gt u hu huv
    · simp [tM, hu]
  rw [hout, hout, hPeq]
  have hT : (0 : ℝ) < 2 ^ k := by positivity
  rw [pow_succ] at hMM
  set T : ℝ := 2 ^ k
  set N : ℝ := 2 ^ Fintype.card ν
  have hN : 0 < N := by positivity
  have hP0 : 0 ≤ P σ := prod_nonneg fun u _ => sum_nonneg fun b _ => (g0 u b).le
  have e1 : T * ε * P σ ≤ T * ε * (N * M σ) := mul_le_mul_of_nonneg_left hPM (by positivity)
  have hε1 : ε ≤ 1 / 2 := by nlinarith [mul_pos hε (mul_pos hN hT)]
  have e2 : (1 - ε) * (T * 2 * M (!σ)) ≤ (1 - ε) * M σ :=
    mul_le_mul_of_nonneg_left hMM (by linarith)
  have e3 := mul_le_mul_of_nonneg_right hε' hMpos.le
  have e4 := mul_nonneg hε.le hP0
  nlinarith

/-- A product of positive messages adds up their leans. -/
theorem prod_lean {ι : Type*} (S : Finset ι) (g : ι → Bool → ℝ) (l : ι → ℕ) (σ : Bool)
    (h0 : ∀ i ∈ S, 0 < g i (!σ)) (h : ∀ i ∈ S, 2 ^ l i * g i (!σ) ≤ g i σ) :
    2 ^ (∑ i ∈ S, l i) * ∏ i ∈ S, g i (!σ) ≤ ∏ i ∈ S, g i σ := by
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i hi => mul_nonneg (by positivity) (h0 i hi).le) h

variable [Fintype α] [DecidableEq α]

/-- Messages out of variables lean to `σ` and messages out of factors lean to
`τ`, both by the weights `l`; off the core factor messages are constant. -/
structure Cone {G : FactorGraph ν α} (H : SimpleGraph (ν ⊕ α)) (l : ν ⊕ α → ν ⊕ α → ℕ)
    (σ τ : Bool) (m : BPMessages ν α G Bool) : Prop where
  pos : Pos m
  var : ∀ v a, H.Adj (Sum.inl v) (Sum.inr a) →
    2 ^ l (Sum.inl v) (Sum.inr a) * m.varToFactor v a (!σ) ≤ m.varToFactor v a σ
  fac : ∀ a v, H.Adj (Sum.inr a) (Sum.inl v) →
    2 ^ l (Sum.inr a) (Sum.inl v) * m.factorToVar a v (!τ) ≤ m.factorToVar a v τ
  off : ∀ a v, ¬ H.Adj (Sum.inr a) (Sum.inl v) → m.factorToVar a v true = m.factorToVar a v false

/-- A positive factor keeps positive messages positive. -/
theorem pos_update {G : FactorGraph ν α} {f : α → (ν → Bool) → ℝ} (hf : ∀ a y, 0 < f a y)
    {m : BPMessages ν α G Bool} (hm : Pos m) : Pos (bpUpdate m f) :=
  ⟨fun v a x => prod_pos fun b _ => hm.2 b v x, fun a v x =>
    sum_pos (fun y _ => mul_pos (hf a y) (prod_pos fun u _ => hm.1 u a _)) ⟨fun _ => x, by simp⟩⟩

section step
variable {G : FactorGraph ν α} {H : SimpleGraph (ν ⊕ α)} {l : ν ⊕ α → ν ⊕ α → ℕ}

omit [Fintype ν] [DecidableEq ν] [Fintype α] [DecidableEq α] in
open Classical in
/-- The lean of the factor messages arriving at `v`, summed over any set of
factors. -/
theorem fac_prod_lean {σ τ : Bool} [Fintype ν] [DecidableEq ν] {m : BPMessages ν α G Bool}
    (h : Cone H l σ τ m) (v : ν) (S : Finset α) :
    2 ^ (∑ b ∈ S, if H.Adj (Sum.inr b) (Sum.inl v) then l (Sum.inr b) (Sum.inl v) else 0) *
      ∏ b ∈ S, m.factorToVar b v (!τ) ≤ ∏ b ∈ S, m.factorToVar b v τ := by
  refine prod_lean S (fun b => m.factorToVar b v) _ τ (fun b _ => h.pos.2 b v _) fun b _ => ?_
  split_ifs with hb
  · exact h.fac b v hb
  · have := h.off b v hb
    cases τ <;> simp [this]

open Classical in
theorem Cone.step (hle : H ≤ incidenceGraph G)
    (hl : ∀ x y, H.Adj x y → 1 ≤ l x y ∧ l x y + 1 ≤ ∑ z with H.Adj z x ∧ z ≠ y, l z x)
    {ε : ℝ} (hε : 0 < ε)
    (hε' : ∀ x y, ε * (2 ^ Fintype.card ν * 2 ^ l x y + 1) ≤ 1 / 2)
    {σ τ : Bool} {m : BPMessages ν α G Bool} (h : Cone H l σ τ m) :
    Cone H l τ σ (bpUpdate m (softWeight H ε)) where
  pos := pos_update (softWeight_pos H hε) h.pos
  var v a hva := by
    refine le_trans ?_ (fac_prod_lean h v (otherFactors G v a))
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_)
      (prod_nonneg fun b _ => (h.pos.2 b v _).le)
    refine ((Nat.le_succ _).trans (hl _ _ hva).2).trans ?_
    rw [sum_filter, Fintype.sum_sum_type, sum_eq_zero, zero_add]
    · rw [otherFactors, sum_filter]
      refine sum_le_sum fun b _ => ?_
      by_cases hb : H.Adj (Sum.inr b) (Sum.inl v)
      · simp [hb, adj_incidence hle hb]
      · simp [hb]
    · intro u _
      rw [ite_eq_right]
      rintro ⟨h1, -⟩
      simpa [incidenceGraph, SimpleGraph.fromRel_adj] using hle h1
  fac a v hav := by
    refine soft_pass hle h.pos.1 hav σ (fun u => l (Sum.inl u) (Sum.inr a)) _
      (fun u hu _ => h.var u a hu.symm) ?_ hε (hε' _ _)
    have := (hl _ _ hav).2
    rw [sum_filter, Fintype.sum_sum_type, add_comm (∑ _, _), sum_eq_zero, zero_add] at this
    · refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this).trans (le_of_eq ?_)
      rw [← prod_pow_eq_pow_sum]
      refine prod_congr rfl fun u _ => ?_
      by_cases hu : H.Adj (Sum.inr a) (Sum.inl u) ∧ u ≠ v
      · rw [ite_eq_left hu, ite_eq_left ⟨hu.1.symm, by simpa using hu.2⟩]
      · rw [ite_eq_right hu, ite_eq_right, pow_zero]
        exact fun h => hu ⟨h.1.symm, by simpa using h.2⟩
    · intro b _
      rw [ite_eq_right]
      rintro ⟨h1, -⟩
      simpa [incidenceGraph, SimpleGraph.fromRel_adj] using hle h1
  off a v hav := soft_const m hav

theorem Cone.belief (hle : H ≤ incidenceGraph G) (hl : ∀ x y, H.Adj x y → 1 ≤ l x y)
    {σ τ : Bool} {m : BPMessages ν α G Bool} (h : Cone H l σ τ m) {a : α} {v : ν}
    (hav : H.Adj (Sum.inr a) (Sum.inl v)) :
    2 * variableBelief m v (!τ) ≤ variableBelief m v τ := by
  classical
  refine le_trans ?_ (fac_prod_lean h v (incidentFactors G v))
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun b _ => (h.pos.2 b v _).le)
  have h1 := single_le_sum (s := incidentFactors G v) (f := fun b =>
      if H.Adj (Sum.inr b) (Sum.inl v) then l (Sum.inr b) (Sum.inl v) else 0)
    (fun _ _ => Nat.zero_le _) (a := a) (by simp [incidentFactors, adj_incidence hle hav])
  simp only [hav, ite_true] at h1
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) ((hl _ _ hav).trans h1)

end step

/-- **Two cycles in one component let positive belief propagation oscillate.**
There are strictly positive scope-local binary factors, a strictly positive start
and a variable whose normalized belief is at most `1/3` after every even number
of sweeps and at least `2/3` after every odd number. -/
theorem exists_positive_oscillation {G : FactorGraph ν α}
    (hG : ¬ AtMostOneCycle (incidenceGraph G)) :
    ∃ (f : α → (ν → Bool) → ℝ) (m : BPMessages ν α G Bool) (v : ν),
      Probability.ScopeLocal G f ∧ (∀ a y, 0 < f a y) ∧ Pos m ∧
      ∀ n, beliefTrue ((fun m' => bpUpdate m' f)^[2 * n] m) v ≤ 1 / 3 ∧
        2 / 3 ≤ beliefTrue ((fun m' => bpUpdate m' f)^[2 * n + 1] m) v := by
  classical
  obtain ⟨H, hle, w, hH⟩ := exists_core hG
  obtain ⟨l, hl₀⟩ := exists_weight hH
  have hl : ∀ x y, H.Adj x y → 1 ≤ l x y ∧ l x y + 1 ≤ ∑ z with H.Adj z x ∧ z ≠ y, l z x := by
    intro x y h
    convert hl₀ x y h
  obtain ⟨a, v, hav⟩ : ∃ a v, H.Adj (Sum.inr a) (Sum.inl v) := by
    obtain ⟨x, _, _, hx, _⟩ := hH.branch
    have := hle hx
    rcases w with v | b <;> rcases x with u | a
    · simp [incidenceGraph, SimpleGraph.fromRel_adj] at this
    · exact ⟨a, v, hx.symm⟩
    · exact ⟨b, u, hx⟩
    · simp [incidenceGraph, SimpleGraph.fromRel_adj] at this
  let K := univ.sup fun d : (ν ⊕ α) × (ν ⊕ α) => l d.1 d.2
  let ε : ℝ := 1 / (2 * (2 ^ Fintype.card ν * 2 ^ K + 1))
  have hε : 0 < ε := by positivity
  have hε' : ∀ x y, ε * (2 ^ Fintype.card ν * 2 ^ l x y + 1) ≤ 1 / 2 := by
    intro x y
    have h1 : l x y ≤ K := le_sup (f := fun d : (ν ⊕ α) × (ν ⊕ α) => l d.1 d.2) (mem_univ (x, y))
    have h2 : (2 : ℝ) ^ l x y ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) h1
    calc ε * (2 ^ Fintype.card ν * 2 ^ l x y + 1)
        ≤ ε * (2 ^ Fintype.card ν * 2 ^ K + 1) := by gcongr
      _ = 1 / 2 := by simp only [ε]; field_simp
  let m : BPMessages ν α G Bool :=
    { varToFactor := fun v a x => if x then 2 ^ l (Sum.inl v) (Sum.inr a) else 1
      factorToVar := fun a v x => if H.Adj (Sum.inr a) (Sum.inl v) ∧ x = false then
        2 ^ l (Sum.inr a) (Sum.inl v) else 1 }
  have h0 : Cone H l true false m := by
    refine ⟨⟨fun v a x => ?_, fun a v x => ?_⟩, fun v a _ => ?_, fun a v h => ?_, fun a v h => ?_⟩
    · simp only [m]; split_ifs <;> positivity
    · simp only [m]; split_ifs <;> positivity
    · simp [m]
    · simp [m, h]
    · simp [m, h]
  have hn : ∀ n, Cone H l true false ((fun m' => bpUpdate m' (softWeight H ε))^[2 * n] m) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact (ih.step hle hl hε hε').step hle hl hε hε'
  refine ⟨softWeight H ε, m, v, softWeight_scopeLocal hle ε, softWeight_pos H hε, h0.pos,
    fun n => ⟨?_, ?_⟩⟩
  · have hb := (hn n).belief hle (fun x y h => (hl x y h).1) hav
    have hp : ∀ x, 0 < variableBelief ((fun m' => bpUpdate m' (softWeight H ε))^[2 * n] m) v x :=
      fun x => prod_pos fun b _ => (hn n).pos.2 b v x
    simp only [Bool.not_false] at hb
    rw [beliefTrue, Fintype.sum_bool, div_le_div_iff₀ (add_pos (hp _) (hp _)) (by norm_num)]
    linarith
  · have hc := (hn n).step hle hl hε hε'
    rw [Function.iterate_succ_apply']
    have hb := hc.belief hle (fun x y h => (hl x y h).1) hav
    have hp : ∀ x, 0 < variableBelief (bpUpdate ((fun m' => bpUpdate m' (softWeight H ε))^[2 * n] m)
        (softWeight H ε)) v x := fun x => prod_pos fun b _ => hc.pos.2 b v x
    simp only [Bool.not_true] at hb
    rw [beliefTrue, Fintype.sum_bool, div_le_div_iff₀ (by norm_num) (add_pos (hp _) (hp _))]
    linarith

end SKEFTHawking.BeliefPropagation.PositiveCycle
