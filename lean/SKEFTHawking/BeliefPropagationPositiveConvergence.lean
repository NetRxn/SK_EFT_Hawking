import SKEFTHawking.BeliefPropagationPositiveFailure

/-!
# At most one cycle per component: positive belief propagation converges

In log-ratio coordinates a variable update is a sum, and a strictly positive
factor update changes by at most `κ < 1` times the total change of its inputs. If
every component has at most one cycle, a weighted maximum of the changes shrinks by
a fixed factor at every sweep. No factor locality is needed.

## Main results

* `AtMostOneCycle.beliefs_converge`: with at most one cycle per component, every normalized belief
  converges, to a limit that does not depend on the strictly positive start.
* `atMostOneCycle_iff_positive_beliefs_converge`: for binary variables this condition on the graph
  is equivalent to convergence for all strictly positive scope-local factors and starts.

## Relation to the literature

Convergence on a single cycle is known (Weiss 2000; Aji, Horn and McEliece 1998, as cited by later
authors), and the convergence half follows from Mooij and Kappen, arXiv:cs/0504030, Theorem 4, by
bounding the spectral radius there (its matrix has only the two directions of each cycle as
recurrent classes). No priority is claimed for either half.

## Scope

Binary variables and the undamped parallel update. The failure half gives some factors and some
start on each graph with two cycles in a component; it says nothing about a given model.
-/

namespace SKEFTHawking.BeliefPropagation.PositiveCycle

open Finset
open CycleRotation (Pos beliefTrue)

/-! ## One factor -/

/-- Log ratio of a binary message. -/
noncomputable def logRatio (g : Bool → ℝ) : ℝ := Real.log (g true) - Real.log (g false)

/-- A positive 2x2 matrix contracts log ratios. -/
theorem mobius_contract {A B C D M : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hM : 1 ≤ M) (h1 : A * D ≤ M * (B * C)) (h2 : B * C ≤ M * (A * D)) (s t : ℝ) :
    |(Real.log (A * Real.exp s + B) - Real.log (C * Real.exp s + D)) -
      (Real.log (A * Real.exp t + B) - Real.log (C * Real.exp t + D))| ≤
      (1 - 1 / M) * |s - t| := by
  have hM0 : 0 < M := by linarith
  have hd : ∀ x : ℝ, HasDerivAt
      (fun x => Real.log (A * Real.exp x + B) - Real.log (C * Real.exp x + D))
      (A * Real.exp x / (A * Real.exp x + B) - C * Real.exp x / (C * Real.exp x + D)) x := by
    intro x
    have hx := Real.exp_pos x
    exact ((((Real.hasDerivAt_exp x).const_mul A).add_const B).log (by positivity)).sub
      ((((Real.hasDerivAt_exp x).const_mul C).add_const D).log (by positivity))
  have hb : ∀ x : ℝ, ‖A * Real.exp x / (A * Real.exp x + B) -
      C * Real.exp x / (C * Real.exp x + D)‖ ≤ 1 - 1 / M := by
    intro x
    have hx := Real.exp_pos x
    set e := Real.exp x
    have hp : 0 < (A * e + B) * (C * e + D) := by positivity
    have e1 : A * e / (A * e + B) - C * e / (C * e + D) =
        e * (A * D - B * C) / ((A * e + B) * (C * e + D)) := by
      field_simp; ring
    have hq : 0 ≤ 1 - 1 / M := by
      rw [sub_nonneg, div_le_one hM0]; exact hM
    have k1 : A * D / M ≤ B * C := by rw [div_le_iff₀ hM0]; linarith
    have k2 : B * C / M ≤ A * D := by rw [div_le_iff₀ hM0]; linarith
    have k3 : |A * D - B * C| ≤ (1 - 1 / M) * (A * D + B * C) := by
      have p1 : 0 ≤ (1 - 1 / M) * (A * D) := by positivity
      have p2 : 0 ≤ (1 - 1 / M) * (B * C) := by positivity
      have q1 : (1 - 1 / M) * (A * D) = A * D - A * D / M := by ring
      have q2 : (1 - 1 / M) * (B * C) = B * C - B * C / M := by ring
      rw [mul_add, abs_le]
      constructor <;> linarith
    rw [e1, Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_mul, abs_of_pos hx]
    have k4 := mul_le_mul_of_nonneg_left k3 hx.le
    have k5 : 0 ≤ (1 - 1 / M) * (A * C * e ^ 2 + B * D) := by positivity
    nlinarith
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hb x) (Set.mem_univ t) (Set.mem_univ s)
  simpa [Real.norm_eq_abs] using this

/-- Coordinatewise contraction gives contraction in the sum of the changes. -/
theorem sum_contract {ι : Type*} [DecidableEq ι] {Φ : (ι → ℝ) → ℝ} {S : Finset ι} {κ : ℝ}
    (hS : ∀ g h : ι → ℝ, (∀ i ∈ S, g i = h i) → Φ g = Φ h)
    (hc : ∀ i ∈ S, ∀ (g : ι → ℝ) (c : ℝ), |Φ (Function.update g i c) - Φ g| ≤ κ * |c - g i|)
    (g h : ι → ℝ) : |Φ h - Φ g| ≤ κ * ∑ i ∈ S, |h i - g i| := by
  have key : ∀ T ⊆ S, |Φ (T.piecewise h g) - Φ g| ≤ κ * ∑ i ∈ T, |h i - g i| := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      intro hT
      have h1 := ih ((subset_insert _ _).trans hT)
      have h2 := hc j (hT (mem_insert_self _ _)) (T.piecewise h g) (h j)
      rw [piecewise_eq_of_notMem _ _ _ hj, ← piecewise_insert] at h2
      rw [sum_insert hj, mul_add]
      exact (abs_sub_le _ _ _).trans (add_le_add h2 h1)
  have := key S subset_rfl
  rwa [hS (S.piecewise h g) h fun i hi => piecewise_eq_of_mem _ _ _ hi] at this

section factor
variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- Factor output when the inputs have second entry one and log ratios `z`. -/
noncomputable def out (f : (ν → Bool) → ℝ) (S : Finset ν) (v : ν) (z : ν → ℝ) (x : Bool) : ℝ :=
  ∑ y : ν → Bool with y v = x, f y * ∏ u ∈ S, Real.exp (if y u then z u else 0)

/-- Product of the inputs other than `i`. -/
noncomputable def rest (S : Finset ν) (i : ν) (g : ν → ℝ) (y : ν → Bool) : ℝ :=
  ∏ u ∈ S.erase i, Real.exp (if y u then g u else 0)

/-- Part of the factor output with the values at `v` and `i` fixed. -/
noncomputable def part (f : (ν → Bool) → ℝ) (S : Finset ν) (v i : ν) (g : ν → ℝ)
    (x b : Bool) : ℝ :=
  ∑ y : ν → Bool with y v = x ∧ y i = b, f y * rest S i g y

omit [Fintype ν] in
theorem rest_pos (S : Finset ν) (i : ν) (g : ν → ℝ) (y : ν → Bool) : 0 < rest S i g y :=
  prod_pos fun _ _ => Real.exp_pos _

omit [Fintype ν] in
theorem rest_update (S : Finset ν) (i : ν) (g : ν → ℝ) (y : ν → Bool) (b : Bool) :
    rest S i g (Function.update y i b) = rest S i g y :=
  prod_congr rfl fun u hu => by rw [Function.update_of_ne (ne_of_mem_erase hu)]

theorem part_pos {f : (ν → Bool) → ℝ} (hf : ∀ y, 0 < f y) (S : Finset ν) {v i : ν}
    (hiv : v ≠ i) (g : ν → ℝ) (x b : Bool) : 0 < part f S v i g x b :=
  sum_pos (fun y _ => mul_pos (hf y) (rest_pos S i g y))
    ⟨Function.update (fun _ => x) i b, by simp [Function.update_of_ne hiv]⟩

theorem part_flip {f : (ν → Bool) → ℝ} {R : ℝ} (hfR : ∀ y y', f y ≤ R * f y') (S : Finset ν)
    {v i : ν} (hiv : v ≠ i) (g : ν → ℝ) (x b : Bool) :
    part f S v i g x b ≤ R * part f S v i g x (!b) := by
  have : part f S v i g x (!b) = ∑ y : ν → Bool with y v = x ∧ y i = b,
      f (Function.update y i (!b)) * rest S i g y := by
    unfold part
    refine sum_nbij' (fun y => Function.update y i b) (fun y => Function.update y i (!b))
      ?_ ?_ ?_ ?_ ?_
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
      simp [Function.update_of_ne hiv, hy.1]
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
      simp [Function.update_of_ne hiv, hy.1]
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy; simp [← hy.2]
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy; simp [← hy.2]
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      rw [rest_update, Function.update_idem, ← hy.2, Function.update_eq_self]
  rw [this, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hfR _ _) (rest_pos S i g y).le

theorem out_update (f : (ν → Bool) → ℝ) {S : Finset ν} (v : ν) {i : ν} (hi : i ∈ S)
    (g : ν → ℝ) (z : ℝ) (x : Bool) :
    out f S v (Function.update g i z) x =
      part f S v i g x true * Real.exp z + part f S v i g x false := by
  have hs : ∀ y : ν → Bool, ∏ u ∈ S, Real.exp (if y u then Function.update g i z u else 0) =
      Real.exp (if y i then z else 0) * rest S i g y := by
    intro y
    rw [← mul_prod_erase S _ hi, Function.update_self]
    congr 1
    exact prod_congr rfl fun u hu => by rw [Function.update_of_ne (ne_of_mem_erase hu)]
  unfold out part
  have h1 : ∑ y : ν → Bool with y v = x ∧ y i = true,
      f y * ∏ u ∈ S, Real.exp (if y u then Function.update g i z u else 0) =
      (∑ y : ν → Bool with y v = x ∧ y i = true, f y * rest S i g y) * Real.exp z := by
    rw [sum_mul]
    refine sum_congr rfl fun y hy => ?_
    have hy : y i = true := (mem_filter.1 hy).2.2
    rw [hs, hy, ite_eq_left rfl]; ring
  have h2 : ∑ y : ν → Bool with y v = x ∧ y i = false,
      f y * ∏ u ∈ S, Real.exp (if y u then Function.update g i z u else 0) =
      ∑ y : ν → Bool with y v = x ∧ y i = false, f y * rest S i g y := by
    refine sum_congr rfl fun y hy => ?_
    have hy : y i = false := (mem_filter.1 hy).2.2
    rw [hs, hy, ite_eq_right Bool.false_ne_true, Real.exp_zero, one_mul]
  rw [← h1, ← h2, ← sum_filter_add_sum_filter_not (univ.filter fun y : ν → Bool => y v = x)
    (fun y => y i = true), filter_filter, filter_filter]
  simp only [Bool.not_eq_true]

theorem out_contract_one {f : (ν → Bool) → ℝ} (hf : ∀ y, 0 < f y) {R : ℝ}
    (hR : 1 ≤ R) (hfR : ∀ y y', f y ≤ R * f y') {S : Finset ν} {v i : ν} (hv : v ∉ S)
    (hi : i ∈ S) (g : ν → ℝ) (c : ℝ) :
    |logRatio (out f S v (Function.update g i c)) - logRatio (out f S v g)| ≤
      (1 - 1 / R ^ 2) * |c - g i| := by
  have hiv : v ≠ i := fun e => hv (e ▸ hi)
  have hT := part_pos hf S hiv g
  have hF := part_flip hfR S hiv g
  have hg : out f S v g = out f S v (Function.update g i (g i)) := by
    rw [Function.update_eq_self]
  have hR0 : 0 < R := by linarith
  rw [hg, logRatio, logRatio, out_update f v hi, out_update f v hi, out_update f v hi,
    out_update f v hi]
  refine mobius_contract (hT _ _) (hT _ _) (hT _ _) (hT _ _) (one_le_pow₀ hR) ?_ ?_ c (g i)
  · refine (mul_le_mul (hF true true) (hF false false) (hT _ _).le
      (mul_pos hR0 (hT _ _)).le).trans (le_of_eq ?_)
    simp only [Bool.not_true, Bool.not_false]; ring
  · refine (mul_le_mul (hF true false) (hF false true) (hT _ _).le
      (mul_pos hR0 (hT _ _)).le).trans (le_of_eq ?_)
    simp only [Bool.not_true, Bool.not_false]; ring

theorem out_contract {f : (ν → Bool) → ℝ} (hf : ∀ y, 0 < f y) {R : ℝ}
    (hR : 1 ≤ R) (hfR : ∀ y y', f y ≤ R * f y') {S : Finset ν} {v : ν} (hv : v ∉ S)
    (g h : ν → ℝ) :
    |logRatio (out f S v h) - logRatio (out f S v g)| ≤
      (1 - 1 / R ^ 2) * ∑ i ∈ S, |h i - g i| := by
  refine sum_contract (Φ := fun z => logRatio (out f S v z)) ?_
    (fun i hi g c => out_contract_one hf hR hfR hv hi g c) g h
  intro g h hgh
  have : out f S v g = out f S v h := by
    funext x
    refine sum_congr rfl fun y _ => ?_
    congr 1
    exact prod_congr rfl fun u hu => by rw [hgh u hu]
  simp only [this]

/-- **A positive factor contracts.** The constant depends only on the ratio
of the largest to the smallest weight, not on the graph or the messages. -/
theorem factor_contract {α : Type*} {G : FactorGraph ν α} {f : α → (ν → Bool) → ℝ}
    (hf : ∀ a y, 0 < f a y) {R : ℝ} (hR : 1 ≤ R) (hfR : ∀ a y y', f a y ≤ R * f a y')
    {m m' : BPMessages ν α G Bool} (hm : ∀ v a x, 0 < m.varToFactor v a x)
    (hm' : ∀ v a x, 0 < m'.varToFactor v a x) (a : α) (v : ν) :
    |logRatio (bpFactorUpdate m f a v) - logRatio (bpFactorUpdate m' f a v)| ≤
      (1 - 1 / R ^ 2) * ∑ u ∈ otherVars G a v,
        |logRatio (m.varToFactor u a) - logRatio (m'.varToFactor u a)| := by
  have key : ∀ {m : BPMessages ν α G Bool}, (∀ v a x, 0 < m.varToFactor v a x) →
      logRatio (bpFactorUpdate m f a v) =
        logRatio (out (f a) (otherVars G a v) v fun u => logRatio (m.varToFactor u a)) := by
    intro m hm
    have hc : 0 < ∏ u ∈ otherVars G a v, m.varToFactor u a false := prod_pos fun u _ => hm u a _
    have ho : ∀ x, 0 < out (f a) (otherVars G a v) v (fun u => logRatio (m.varToFactor u a)) x :=
      fun x => sum_pos (fun y _ => mul_pos (hf a y) (prod_pos fun _ _ => Real.exp_pos _))
        ⟨fun _ => x, by simp⟩
    have he : ∀ x, bpFactorUpdate m f a v x = (∏ u ∈ otherVars G a v, m.varToFactor u a false) *
        out (f a) (otherVars G a v) v (fun u => logRatio (m.varToFactor u a)) x := by
      intro x
      unfold bpFactorUpdate out
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_left_comm, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun u _ => ?_
      cases y u
      · simp
      · simp only [ite_true, logRatio]
        rw [Real.exp_sub, Real.exp_log (hm u a _), Real.exp_log (hm u a _),
          mul_div_cancel₀ _ (hm u a _).ne']
    rw [logRatio, he, he, Real.log_mul hc.ne' (ho _).ne', Real.log_mul hc.ne' (ho _).ne', logRatio]
    ring
  rw [key hm, key hm']
  exact out_contract (hf a) hR (hfR a) (by simp [otherVars]) _ _

end factor

theorem logRatio_prod {ι : Type*} (S : Finset ι) (g : ι → Bool → ℝ)
    (h : ∀ i ∈ S, ∀ x, 0 < g i x) :
    logRatio (fun x => ∏ i ∈ S, g i x) = ∑ i ∈ S, logRatio (g i) := by
  unfold logRatio
  rw [Real.log_prod fun i hi => (h i hi _).ne', Real.log_prod fun i hi => (h i hi _).ne',
    sum_sub_distrib]

/-! ## The weighted contraction -/

/-- If at most one term reaches the top rank, a geometric weight sum is close to a
single top weight. -/
theorem rank_sum {ι : Type*} (T : Finset ι) (k : ι → ℕ) (k₀ : ℕ) {Q D : ℝ} (hQ : 1 ≤ Q)
    (hD : (T.card : ℝ) ≤ D) (h1 : ∀ i ∈ T, k i ≤ k₀)
    (h2 : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → k i < k₀ ∨ k j < k₀) :
    ∑ i ∈ T, Q ^ k i ≤ (1 + D / Q) * Q ^ k₀ := by
  classical
  have hQ0 : 0 < Q := by linarith
  have small : ∀ S ⊆ T, (∀ i ∈ S, k i < k₀) → ∑ i ∈ S, Q ^ k i ≤ D / Q * Q ^ k₀ := by
    intro S hS h
    have : ∀ i ∈ S, Q ^ k i ≤ Q ^ k₀ / Q := fun i hi => by
      rw [le_div_iff₀ hQ0, ← pow_succ]
      exact pow_le_pow_right₀ hQ (h i hi)
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc : (S.card : ℝ) ≤ D := le_trans (by exact_mod_cast card_le_card hS) hD
    calc (S.card : ℝ) * (Q ^ k₀ / Q) ≤ D * (Q ^ k₀ / Q) := by gcongr
      _ = _ := by ring
  rw [add_mul, one_mul]
  by_cases h : ∃ i ∈ T, k i = k₀
  · obtain ⟨i, hi, hk⟩ := h
    rw [← add_sum_erase T _ hi, hk]
    refine add_le_add_right (small _ (erase_subset _ _) fun j hj => ?_) _
    have := h2 i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
    omega
  · push Not at h
    have := small T subset_rfl fun i hi => lt_of_le_of_ne (h1 i hi) (h i hi)
    have h3 : 0 < Q ^ k₀ := by positivity
    linarith

variable {ν α : Type*} [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α]

/-- Incident messages of two bundles differ, in log ratio, by at most `C` times
the weight of the directed edge. -/
def Close {G : FactorGraph ν α} (h : ν ⊕ α → ν ⊕ α → ℝ) (C : ℝ)
    (m m' : BPMessages ν α G Bool) : Prop :=
  (∀ v a, G.incidence a v = true → |logRatio (m.varToFactor v a) - logRatio (m'.varToFactor v a)| ≤
    C * h (Sum.inl v) (Sum.inr a)) ∧
  ∀ a v, G.incidence a v = true → |logRatio (m.factorToVar a v) - logRatio (m'.factorToVar a v)| ≤
    C * h (Sum.inr a) (Sum.inl v)

/-- **Contraction.** With at most one cycle in each component there are edge
weights in which every sweep brings any two positive bundles closer by a fixed
factor. -/
theorem exists_contraction {G : FactorGraph ν α} (hG : AtMostOneCycle (incidenceGraph G))
    {f : α → (ν → Bool) → ℝ} (hf : ∀ a y, 0 < f a y) :
    ∃ (h : ν ⊕ α → ν ⊕ α → ℝ) (ρ : ℝ), (∀ x y, 0 < h x y) ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (C : ℝ) (m m' : BPMessages ν α G Bool), 0 ≤ C → Pos m → Pos m' → Close h C m m' →
        Close h (C * ρ) (bpUpdate m f) (bpUpdate m' f) := by
  classical
  obtain ⟨r, hr1, hr2⟩ := hG.exists_rank
  obtain ⟨R₀, hR₀⟩ := Finite.exists_le fun t : α × (ν → Bool) × (ν → Bool) =>
    f t.1 t.2.1 / f t.1 t.2.2
  let R := max 2 R₀
  have hR2 : 2 ≤ R := le_max_left _ _
  have hfR : ∀ a y y', f a y ≤ R * f a y' := fun a y y' => by
    rw [← div_le_iff₀ (hf a y')]
    exact (hR₀ (a, y, y')).trans (le_max_right _ _)
  let κ : ℝ := 1 - 1 / R ^ 2
  have hκ0 : 0 < κ := by
    have : 1 / R ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    simp only [κ]; linarith
  have hκ1 : κ < 1 := by
    have : 0 < 1 / R ^ 2 := by positivity
    simp only [κ]; linarith
  let θ := Real.sqrt κ
  have hθ0 : 0 < θ := Real.sqrt_pos.2 hκ0
  have hθ1 : θ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hκ1
  have hθ : θ * θ = κ := Real.mul_self_sqrt hκ0.le
  let D : ℝ := Fintype.card ν + Fintype.card α
  have hD : 0 ≤ D := by positivity
  let Q : ℝ := 1 + D * θ / (1 - θ)
  have hθ' : 0 < 1 - θ := by linarith
  have hQ : 1 ≤ Q := by
    have : 0 ≤ D * θ / (1 - θ) := by positivity
    simp only [Q]; linarith
  have hQ0 : 0 < Q := by linarith
  let ρ := θ * (1 + D / Q)
  have hρ1 : ρ < 1 := by
    have h1 : D * θ / (1 - θ) < Q := by simp only [Q]; linarith
    have h2 : D * θ / Q < 1 - θ := by
      rw [div_lt_iff₀ hQ0]; rw [div_lt_iff₀ hθ'] at h1; linarith
    have : ρ = θ + D * θ / Q := by simp only [ρ]; ring
    linarith
  have hρ0 : 0 < ρ := by positivity
  let h : ν ⊕ α → ν ⊕ α → ℝ := fun x y => Q ^ r x y * Sum.elim (fun _ => 1) (fun _ => θ) x
  have hadj : ∀ {a v}, G.incidence a v = true →
      (incidenceGraph G).Adj (Sum.inl v) (Sum.inr a) :=
    fun h => (incidenceGraph_inl_inr_adj G _ _).2 h
  refine ⟨h, ρ, fun x y => ?_, hρ0, hρ1, fun C m m' hC hm hm' hc => ⟨fun v a hi => ?_,
    fun a v hi => ?_⟩⟩
  · rcases x with x | x <;> simp only [h, Sum.elim_inl, Sum.elim_inr] <;> positivity
  · change |logRatio (fun x => ∏ b ∈ otherFactors G v a, m.factorToVar b v x) -
      logRatio (fun x => ∏ b ∈ otherFactors G v a, m'.factorToVar b v x)| ≤ _
    have mem : ∀ b ∈ otherFactors G v a, b ≠ a ∧ G.incidence b v = true := fun b hb => by
      simpa [otherFactors] using hb
    rw [logRatio_prod _ (fun b => m.factorToVar b v) fun b _ => hm.2 b v,
      logRatio_prod _ (fun b => m'.factorToVar b v) fun b _ => hm'.2 b v, ← sum_sub_distrib]
    have hs := rank_sum (otherFactors G v a) (fun b => r (Sum.inr b) (Sum.inl v))
      (r (Sum.inl v) (Sum.inr a)) hQ (D := D)
      (by have := card_le_univ (otherFactors G v a)
          have h1 : ((otherFactors G v a).card : ℝ) ≤ Fintype.card α := by exact_mod_cast this
          have h2 : (0 : ℝ) ≤ Fintype.card ν := by positivity
          simp only [D]; linarith)
      (fun b hb => hr1 _ _ _ (hadj (mem b hb).2).symm (hadj hi) (by simpa using (mem b hb).1))
      (fun b hb c hc hbc => hr2 _ _ _ _ (hadj hi) (hadj (mem b hb).2).symm
        (hadj (mem c hc).2).symm (by simpa using (mem b hb).1) (by simpa using (mem c hc).1)
        (by simpa using hbc))
    calc _ ≤ ∑ b ∈ otherFactors G v a,
          |logRatio (m.factorToVar b v) - logRatio (m'.factorToVar b v)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ otherFactors G v a, C * (Q ^ r (Sum.inr b) (Sum.inl v) * θ) :=
          sum_le_sum fun b hb => hc.2 b v (mem b hb).2
      _ = C * θ * ∑ b ∈ otherFactors G v a, Q ^ r (Sum.inr b) (Sum.inl v) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ C * θ * ((1 + D / Q) * Q ^ r (Sum.inl v) (Sum.inr a)) := by gcongr
      _ = C * ρ * h (Sum.inl v) (Sum.inr a) := by simp only [ρ, h, Sum.elim_inl]; ring
  · have mem : ∀ u ∈ otherVars G a v, u ≠ v ∧ G.incidence a u = true := fun b hb => by
      simpa [otherVars] using hb
    have hs := rank_sum (otherVars G a v) (fun u => r (Sum.inl u) (Sum.inr a))
      (r (Sum.inr a) (Sum.inl v)) hQ (D := D)
      (by have := card_le_univ (otherVars G a v)
          have h1 : ((otherVars G a v).card : ℝ) ≤ Fintype.card ν := by exact_mod_cast this
          have h2 : (0 : ℝ) ≤ Fintype.card α := by positivity
          simp only [D]; linarith)
      (fun b hb => hr1 _ _ _ (hadj (mem b hb).2) (hadj hi).symm (by simpa using (mem b hb).1))
      (fun b hb c hc hbc => hr2 _ _ _ _ (hadj hi).symm (hadj (mem b hb).2)
        (hadj (mem c hc).2) (by simpa using (mem b hb).1) (by simpa using (mem c hc).1)
        (by simpa using hbc))
    calc _ ≤ κ * ∑ u ∈ otherVars G a v,
          |logRatio (m.varToFactor u a) - logRatio (m'.varToFactor u a)| :=
          factor_contract hf (by linarith) hfR hm.1 hm'.1 a v
      _ ≤ κ * ∑ u ∈ otherVars G a v, C * (Q ^ r (Sum.inl u) (Sum.inr a) * 1) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => ?_) hκ0.le
          exact hc.1 u a (mem u hu).2
      _ = κ * C * ∑ u ∈ otherVars G a v, Q ^ r (Sum.inl u) (Sum.inr a) := by
          rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ κ * C * ((1 + D / Q) * Q ^ r (Sum.inr a) (Sum.inl v)) := by gcongr
      _ = C * ρ * h (Sum.inr a) (Sum.inl v) := by
          simp only [ρ, h, Sum.elim_inr]; rw [← hθ]; ring

theorem pos_iterate {G : FactorGraph ν α} {f : α → (ν → Bool) → ℝ} (hf : ∀ a y, 0 < f a y)
    {m : BPMessages ν α G Bool} (hm : Pos m) (n : ℕ) : Pos ((fun m' => bpUpdate m' f)^[n] m) := by
  induction n with
  | zero => exact hm
  | succ n ih => rw [Function.iterate_succ_apply']; exact pos_update hf ih

omit [DecidableEq ν] [DecidableEq α] in
/-- Any two positive bundles are within some finite weighted distance. -/
theorem exists_close {G : FactorGraph ν α} {h : ν ⊕ α → ν ⊕ α → ℝ} (hh : ∀ x y, 0 < h x y)
    (m m' : BPMessages ν α G Bool) : ∃ C, 0 ≤ C ∧ Close h C m m' := by
  obtain ⟨A, hA⟩ := Finite.exists_le fun t : ν × α =>
    |logRatio (m.varToFactor t.1 t.2) - logRatio (m'.varToFactor t.1 t.2)| /
      h (Sum.inl t.1) (Sum.inr t.2)
  obtain ⟨B, hB⟩ := Finite.exists_le fun t : α × ν =>
    |logRatio (m.factorToVar t.1 t.2) - logRatio (m'.factorToVar t.1 t.2)| /
      h (Sum.inr t.1) (Sum.inl t.2)
  refine ⟨max 0 (max A B), le_max_left _ _, fun v a _ => ?_, fun a v _ => ?_⟩
  · rw [← div_le_iff₀ (hh _ _)]
    exact (hA (v, a)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [← div_le_iff₀ (hh _ _)]
    exact (hB (a, v)).trans ((le_max_right _ _).trans (le_max_right _ _))

omit [Fintype ν] [DecidableEq ν] in
theorem beliefTrue_eq_logistic {G : FactorGraph ν α} {m : BPMessages ν α G Bool} (hm : Pos m)
    (v : ν) : beliefTrue m v =
      1 / (1 + Real.exp (-∑ a ∈ incidentFactors G v, logRatio (m.factorToVar a v))) := by
  have hp : ∀ x, 0 < variableBelief m v x := fun x => prod_pos fun b _ => hm.2 b v x
  have : ∑ a ∈ incidentFactors G v, logRatio (m.factorToVar a v) = logRatio (variableBelief m v) :=
    (logRatio_prod _ (fun a => m.factorToVar a v) fun a _ => hm.2 a v).symm
  rw [this, logRatio, neg_sub, Real.exp_sub, Real.exp_log (hp _), Real.exp_log (hp _), beliefTrue,
    Fintype.sum_bool]
  have h1 := hp true
  have h2 := hp false
  field_simp

/-- **Convergence with at most one cycle in each component.** For strictly
positive factors, local or not, every normalized belief converges, and its limit is
the same for every strictly positive start. -/
theorem AtMostOneCycle.beliefs_converge {G : FactorGraph ν α}
    (hG : AtMostOneCycle (incidenceGraph G)) {f : α → (ν → Bool) → ℝ} (hf : ∀ a y, 0 < f a y) :
    ∃ b : ν → ℝ, ∀ m : BPMessages ν α G Bool, Pos m → ∀ v,
      Filter.Tendsto (fun n => beliefTrue ((fun m' => bpUpdate m' f)^[n] m) v)
        Filter.atTop (nhds (b v)) := by
  obtain ⟨h, ρ, hh, hρ0, hρ1, hstep⟩ := exists_contraction hG hf
  let it : ℕ → BPMessages ν α G Bool → BPMessages ν α G Bool :=
    fun n m => (fun m' => bpUpdate m' f)^[n] m
  have hit : ∀ m m' : BPMessages ν α G Bool, Pos m → Pos m' → ∀ C, 0 ≤ C → Close h C m m' →
      ∀ n, Close h (C * ρ ^ n) (it n m) (it n m') := by
    intro m m' hm hm' C hC hc n
    induction n with
    | zero => simpa [it] using hc
    | succ n ih =>
      simp only [it, Function.iterate_succ_apply', pow_succ, ← mul_assoc]
      exact hstep _ _ _ (by positivity) (pos_iterate hf hm n) (pos_iterate hf hm' n) ih
  let m₀ : BPMessages ν α G Bool := ⟨fun _ _ _ => 1, fun _ _ _ => 1⟩
  have hm₀ : Pos m₀ := ⟨fun _ _ _ => one_pos, fun _ _ _ => one_pos⟩
  have hlim : ∀ a v, ∃ L, G.incidence a v = true →
      Filter.Tendsto (fun n => logRatio ((it n m₀).factorToVar a v)) Filter.atTop (nhds L) := by
    intro a v
    by_cases hi : G.incidence a v = true
    · obtain ⟨C, hC, hc⟩ := exists_close hh m₀ (bpUpdate m₀ f)
      have hcs := cauchySeq_of_le_geometric ρ (C * h (Sum.inr a) (Sum.inl v)) hρ1
        (f := fun n => logRatio ((it n m₀).factorToVar a v)) fun n => by
          have := (hit _ _ hm₀ (pos_update hf hm₀) C hC hc n).2 a v hi
          rw [Real.dist_eq]
          simp only [it, ← Function.iterate_succ_apply] at this ⊢
          linarith
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose L hL using hlim
  refine ⟨fun v => 1 / (1 + Real.exp (-∑ a ∈ incidentFactors G v, L a v)), fun m hm v => ?_⟩
  have hmL : ∀ a ∈ incidentFactors G v, Filter.Tendsto
      (fun n => logRatio ((it n m).factorToVar a v)) Filter.atTop (nhds (L a v)) := by
    intro a ha
    have hi : G.incidence a v = true := by simpa [incidentFactors] using ha
    obtain ⟨C, hC, hc⟩ := exists_close hh m m₀
    have h0 : Filter.Tendsto (fun n => logRatio ((it n m).factorToVar a v) -
        logRatio ((it n m₀).factorToVar a v)) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n => C * ρ ^ n * h (Sum.inr a) (Sum.inl v))
        (fun n => (hit _ _ hm hm₀ C hC hc n).2 a v hi) ?_
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C).mul_const
        (h (Sum.inr a) (Sum.inl v))
      simpa using this
    simpa using h0.add (hL a v hi)
  have hsum := tendsto_finsetSum _ hmL
  have hfin : Filter.Tendsto (fun n => 1 / (1 + Real.exp
      (-∑ a ∈ incidentFactors G v, logRatio ((it n m).factorToVar a v)))) Filter.atTop
      (nhds (1 / (1 + Real.exp (-∑ a ∈ incidentFactors G v, L a v)))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add
      ((Real.continuous_exp.tendsto _).comp hsum.neg)) (by positivity)
  refine hfin.congr fun n => ?_
  exact (beliefTrue_eq_logistic (pos_iterate hf hm n) v).symm

/-! ## The dichotomy -/

/-- **Which graphs always converge.** For a finite factor graph these are
equivalent: each component of the incidence graph has at most one cycle; for all
strictly positive scope-local binary factors and all strictly positive starts,
every normalized variable belief of the parallel update converges. -/
theorem atMostOneCycle_iff_positive_beliefs_converge (G : FactorGraph ν α) :
    AtMostOneCycle (incidenceGraph G) ↔
      ∀ (f : α → (ν → Bool) → ℝ) (m : BPMessages ν α G Bool),
        Probability.ScopeLocal G f → (∀ a y, 0 < f a y) → Pos m →
        ∀ v, ∃ L, Filter.Tendsto
          (fun n => beliefTrue ((fun m' => bpUpdate m' f)^[n] m) v) Filter.atTop (nhds L) := by
  constructor
  · intro hG f m _ hf hm v
    obtain ⟨b, hb⟩ := hG.beliefs_converge hf
    exact ⟨b v, hb m hm v⟩
  · intro h
    by_contra hG
    obtain ⟨f, m, v, hl, hf, hm, ho⟩ := exists_positive_oscillation hG
    obtain ⟨L, hL⟩ := h f m hl hf hm v
    have t0 : Filter.Tendsto (fun n : ℕ => 2 * n) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) Filter.tendsto_id
    have t1 : Filter.Tendsto (fun n : ℕ => 2 * n + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun n => by change n ≤ 2 * n + 1; omega) Filter.tendsto_id
    have e0 := le_of_tendsto' (hL.comp t0) fun n => (ho n).1
    have e1 := ge_of_tendsto' (hL.comp t1) fun n => (ho n).2
    linarith

/-! ## Both sides occur -/

/-- Two variables joined by three pair factors have more than one cycle. -/
def thetaGraph : FactorGraph (Fin 2) (Fin 3) := ⟨fun _ _ => true⟩

theorem theta_two_cycles : ¬ AtMostOneCycle (incidenceGraph thetaGraph) := by
  intro h
  have e : ∀ v a, (incidenceGraph thetaGraph).Adj (Sum.inl v) (Sum.inr a) :=
    fun v a => (incidenceGraph_inl_inr_adj _ v a).2 rfl
  have cyc : ∀ a b : Fin 3, a ≠ b → (SimpleGraph.Walk.cons (e 0 a) (.cons (e 1 a).symm
      (.cons (e 1 b) (.cons (e 0 b).symm .nil)))).IsCycle := by
    intro a b hab
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    simp [hab]
  have := (h _ _ (cyc 0 1 (by decide)) (cyc 0 2 (by decide)) .rfl s(Sum.inl 0, Sum.inr 1)).1
  simp at this

/-- A forest has at most one cycle in each component. -/
theorem atMostOneCycle_of_acyclic {ν α : Type*} {G : FactorGraph ν α}
    (h : IsAcyclicFactorGraph G) : AtMostOneCycle (incidenceGraph G) :=
  fun _ _ p _ hp => absurd hp (h p)

/-- The triangle of three pair factors has at most one cycle in each component, so
`AtMostOneCycle.beliefs_converge` applies to it. It is not a forest (`triangle_not_acyclic`). -/
theorem triangle_one_cycle : AtMostOneCycle (incidenceGraph BinaryTriangle.graph) := by
  by_contra h
  obtain ⟨H, hle, w, hH⟩ := exists_core h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hH.branch
  have ha := hle ha
  have hb := hle hb
  have hc := hle hc
  have kv : ∀ v a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ¬ (BinaryTriangle.graph.incidence a v = true ∧ BinaryTriangle.graph.incidence b v = true ∧
        BinaryTriangle.graph.incidence c v = true) := by decide +kernel
  have kf : ∀ v a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ¬ (BinaryTriangle.graph.incidence v a = true ∧ BinaryTriangle.graph.incidence v b = true ∧
        BinaryTriangle.graph.incidence v c = true) := by decide +kernel
  have l : ∀ u v, ¬ (incidenceGraph BinaryTriangle.graph).Adj (Sum.inl u) (Sum.inl v) := by
    simp [incidenceGraph, SimpleGraph.fromRel_adj]
  have r : ∀ u v, ¬ (incidenceGraph BinaryTriangle.graph).Adj (Sum.inr u) (Sum.inr v) := by
    simp [incidenceGraph, SimpleGraph.fromRel_adj]
  rcases w with w | w
  · rcases a with a | a
    · exact l _ _ ha
    rcases b with b | b
    · exact l _ _ hb
    rcases c with c | c
    · exact l _ _ hc
    rw [incidenceGraph_inl_inr_adj] at ha hb hc
    exact kv w a b c (by simpa using hab) (by simpa using hac) (by simpa using hbc) ⟨ha, hb, hc⟩
  · rcases a with a | a
    swap
    · exact r _ _ ha
    rcases b with b | b
    swap
    · exact r _ _ hb
    rcases c with c | c
    swap
    · exact r _ _ hc
    have ha := (incidenceGraph_inl_inr_adj _ _ _).1 ha.symm
    have hb := (incidenceGraph_inl_inr_adj _ _ _).1 hb.symm
    have hc := (incidenceGraph_inl_inr_adj _ _ _).1 hc.symm
    exact kf w a b c (by simpa using hab) (by simpa using hac) (by simpa using hbc) ⟨ha, hb, hc⟩

end SKEFTHawking.BeliefPropagation.PositiveCycle
