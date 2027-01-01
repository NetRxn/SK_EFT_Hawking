import SKEFTHawking.BeliefPropagationCertified
import SKEFTHawking.BeliefPropagationTriangle

/-!
# The partition function from certified conditional marginals

Let `w` be a nonnegative weight on `V → X` with `V` and `X` finite, `τ` a configuration of positive
weight and `v_0, ..., v_(n-1)` an enumeration of `V`. With `P` the law of weight `w / Z`, the chain
rule reads

  `log Z = log w(τ) - ∑ k, log P(x (v_k) = τ (v_k) | x = τ on v_0, ..., v_(k-1))`.

So estimates of the conditional marginals along one configuration give an estimate of `log Z`, and
the errors add up.

## Main results

* `log_partition_eq`: the chain rule.
* `abs_log_partition_sub_le`: marginals known up to factors `e ^ (± ε k)` give `log Z` up to
  `∑ k, ε k`.
* `log_partition_sub_bounds`, `abs_log_partition_sub_le_of_add`: marginals `q k` known up to
  additive errors `δ k < q k` give `log Z` up to `∑ k, log (q k / (q k - δ k))`.
* `condProb_weight`: in the Ising model a conditional marginal given the spins on `S` is the
  marginal of the Ising model with the edges at `S` removed and the fields shifted by the couplings
  to `S`. The pinned model has the same bounds on couplings and degrees.
* `abs_log_total_sub_bpEstimate_le`: belief propagation run on each pinned model estimates
  `log Z` with error at most `∑ k, 4 b (D + 1) α ^ (g k - 1)`, where `|J| ≤ b`, degrees are at most
  `D + 1`, `α = D tanh b ≤ 1`, and in the `k`-th pinned graph no walk from `v_k` closes a cycle
  before step `g k`.
* `abs_log_total_sub_bpEstimate_le_of_residual`: the same for arbitrary messages and `α < 1`, with
  an extra term proportional to the change of the messages under one more update.
* `four_cycle_log_total`, `triangle_estimate`: examples with numbers.

## Scope

The identity and the bounds are standard: self-reducibility goes back to Jerrum, Valiant and
Vazirani (1986), and its use with correlation decay to Weitz (2006). No novelty is claimed. The
bound for belief propagation counts all vertices with the full degree bound, so it grows linearly
in the number of vertices. It concerns the estimate built from `n` pinned models, not the Bethe
value of a single fixed point. For the loop expansion of `Z` around one fixed point, and a bound on
it, see `LoopExpansion`.
-/

namespace SKEFTHawking.BeliefPropagation.PartitionFromMarginals

open Finset

/-! ## The chain rule -/

section chain
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-- Total weight of the configurations that agree with `τ` on `S`. -/
def cylinder (w : (V → X) → ℝ) (τ : V → X) (S : Finset V) : ℝ :=
  ∑ x : V → X with ∀ i ∈ S, x i = τ i, w x

/-- Probability that `x v = τ v` given `x = τ` on `S`, under the law proportional to `w`. The
partition function cancels from the quotient. -/
noncomputable def condProb (w : (V → X) → ℝ) (τ : V → X) (S : Finset V) (v : V) : ℝ :=
  cylinder w τ (insert v S) / cylinder w τ S

omit [DecidableEq V] in
/-- The vertices with index less than `k` in the enumeration `e`. -/
def before {n : ℕ} (e : Fin n ≃ V) (k : ℕ) : Finset V := univ.filter fun v => (e.symm v : ℕ) < k

/-- Without constraints the cylinder weight is the partition function. -/
theorem cylinder_empty (w : (V → X) → ℝ) (τ : V → X) : cylinder w τ ∅ = ∑ x, w x := by
  simp [cylinder]

/-- With all coordinates fixed the cylinder weight is one weight. -/
theorem cylinder_univ (w : (V → X) → ℝ) (τ : V → X) : cylinder w τ univ = w τ := by
  have : (univ.filter fun x : V → X => ∀ i ∈ (univ : Finset V), x i = τ i) = {τ} := by
    ext x; simp [funext_iff]
  rw [cylinder, this, sum_singleton]

/-- Cylinder weights around a configuration of positive weight are positive. -/
theorem cylinder_pos {w : (V → X) → ℝ} (hw : ∀ x, 0 ≤ w x) {τ : V → X} (hτ : 0 < w τ)
    (S : Finset V) : 0 < cylinder w τ S :=
  hτ.trans_le (single_le_sum (fun x _ => hw x) (by simp))

/-- Conditional marginals along a configuration of positive weight are positive. -/
theorem condProb_pos {w : (V → X) → ℝ} (hw : ∀ x, 0 ≤ w x) {τ : V → X} (hτ : 0 < w τ)
    (S : Finset V) (v : V) : 0 < condProb w τ S v :=
  div_pos (cylinder_pos hw hτ _) (cylinder_pos hw hτ _)

/-- The conditional marginals at a free vertex sum to one over the values there. -/
theorem sum_condProb {w : (V → X) → ℝ} (hw : ∀ x, 0 ≤ w x) {τ : V → X} (hτ : 0 < w τ)
    {S : Finset V} {v : V} (hv : v ∉ S) :
    ∑ a, condProb w (Function.update τ v a) S v = 1 := by
  have hu : ∀ a, ∀ i ∈ S, Function.update τ v a i = τ i := fun a i hi =>
    Function.update_of_ne (ne_of_mem_of_not_mem hi hv) _ _
  have h1 : ∀ a, cylinder w (Function.update τ v a) S = cylinder w τ S := fun a => by
    unfold cylinder
    refine sum_congr (filter_congr fun x _ => forall₂_congr fun i hi => ?_) fun _ _ => rfl
    rw [hu a i hi]
  have h2 : ∀ a, cylinder w (Function.update τ v a) (insert v S) =
      ∑ x ∈ (univ.filter fun x : V → X => ∀ i ∈ S, x i = τ i) with x v = a, w x := fun a => by
    unfold cylinder
    rw [filter_filter]
    refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
    rw [forall_mem_insert, Function.update_self, and_comm]
    exact and_congr_left' (forall₂_congr fun i hi => by rw [hu a i hi])
  unfold condProb
  simp only [h1, h2]
  rw [← sum_div, sum_fiberwise]
  exact div_self (cylinder_pos hw hτ S).ne'

omit [DecidableEq V] in
/-- A vertex is not among those before it. -/
theorem notMem_before {n : ℕ} (e : Fin n ≃ V) (k : Fin n) : e k ∉ before e k := by
  simp [before]

/-- One step of the enumeration adds one vertex. -/
theorem before_succ {n : ℕ} (e : Fin n ≃ V) (k : Fin n) :
    before e (k + 1) = insert (e k) (before e k) := by
  ext v
  have : v = e k ↔ (e.symm v : ℕ) = k := by rw [← Fin.ext_iff, Equiv.symm_apply_eq]
  simp only [before, mem_filter, mem_univ, true_and, mem_insert, this]
  omega

/-- **Chain rule.** The logarithm of the partition function is the log weight of any configuration
of positive weight minus the log conditional marginals along it, in any order of the vertices. -/
theorem log_partition_eq {w : (V → X) → ℝ} (hw : ∀ x, 0 ≤ w x) {τ : V → X} (hτ : 0 < w τ) {n : ℕ}
    (e : Fin n ≃ V) :
    Real.log (∑ x, w x) =
      Real.log (w τ) - ∑ k : Fin n, Real.log (condProb w τ (before e k) (e k)) := by
  have h0 : before e 0 = ∅ := by simp [before]
  have hn : before e n = univ := by ext v; simp [before]
  have h : ∀ k : Fin n, Real.log (condProb w τ (before e k) (e k)) =
      Real.log (cylinder w τ (before e (k + 1))) - Real.log (cylinder w τ (before e k)) := by
    intro k
    rw [condProb, before_succ,
      Real.log_div (cylinder_pos hw hτ _).ne' (cylinder_pos hw hτ _).ne']
  rw [sum_congr rfl fun k _ => h k, Fin.sum_univ_eq_sum_range (fun k =>
    Real.log (cylinder w τ (before e (k + 1))) - Real.log (cylinder w τ (before e k))) n,
    sum_range_sub (fun k => Real.log (cylinder w τ (before e k))), h0, hn, cylinder_empty,
    cylinder_univ]
  ring

/-- The error of an estimate of `log Z` is the sum of the log errors of the marginals. -/
theorem log_partition_sub_eq {w : (V → X) → ℝ} (hw : ∀ x, 0 ≤ w x) {τ : V → X} (hτ : 0 < w τ)
    {n : ℕ} (e : Fin n ≃ V) (q : Fin n → ℝ) :
    Real.log (∑ x, w x) - (Real.log (w τ) - ∑ k, Real.log (q k)) =
      ∑ k, (Real.log (q k) - Real.log (condProb w τ (before e k) (e k))) := by
  rw [log_partition_eq hw hτ e, sum_sub_distrib]; ring

/-- **Multiplicative errors.** If every conditional marginal is known up to a factor
`e ^ (± ε k)`, the estimate of `log Z` is off by at most `∑ k, ε k`. -/
theorem abs_log_partition_sub_le {w : (V → X) → ℝ} (hw : ∀ x, 0 ≤ w x) {τ : V → X}
    (hτ : 0 < w τ) {n : ℕ} (e : Fin n ≃ V) {q ε : Fin n → ℝ}
    (hq : ∀ k, q k ∈ Set.Icc (Real.exp (-ε k) * condProb w τ (before e k) (e k))
      (Real.exp (ε k) * condProb w τ (before e k) (e k))) :
    |Real.log (∑ x, w x) - (Real.log (w τ) - ∑ k, Real.log (q k))| ≤ ∑ k, ε k := by
  rw [log_partition_sub_eq hw hτ e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  have hc := condProb_pos hw hτ (before e k) (e k)
  have hl : 0 < Real.exp (-ε k) * condProb w τ (before e k) (e k) := by positivity
  have h1 := Real.log_le_log hl (hq k).1
  have h2 := Real.log_le_log (hl.trans_le (hq k).1) (hq k).2
  rw [Real.log_mul (Real.exp_pos _).ne' hc.ne', Real.log_exp] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Additive errors, both signs.** If the conditional marginals are within `δ k` of the
estimates `q k`, and `δ k < q k`, then the estimate of `log Z` is too large by at most
`∑ k, log ((q k + δ k) / q k)` and too small by at most `∑ k, log (q k / (q k - δ k))`. -/
theorem log_partition_sub_bounds {w : (V → X) → ℝ} (hw : ∀ x, 0 ≤ w x) {τ : V → X}
    (hτ : 0 < w τ) {n : ℕ} (e : Fin n ≃ V) {q δ : Fin n → ℝ}
    (hq : ∀ k, |q k - condProb w τ (before e k) (e k)| ≤ δ k) (hδ : ∀ k, δ k < q k) :
    -∑ k, Real.log ((q k + δ k) / q k) ≤
        Real.log (∑ x, w x) - (Real.log (w τ) - ∑ k, Real.log (q k)) ∧
      Real.log (∑ x, w x) - (Real.log (w τ) - ∑ k, Real.log (q k)) ≤
        ∑ k, Real.log (q k / (q k - δ k)) := by
  rw [log_partition_sub_eq hw hτ e, ← sum_neg_distrib]
  have h : ∀ k, 0 ≤ δ k ∧ q k - δ k ≤ condProb w τ (before e k) (e k) ∧
      condProb w τ (before e k) (e k) ≤ q k + δ k := fun k => by
    have := abs_le.1 (hq k)
    exact ⟨(abs_nonneg _).trans (hq k), by linarith [this.2], by linarith [this.1]⟩
  constructor <;> refine sum_le_sum fun k _ => ?_ <;> obtain ⟨h0, h1, h2⟩ := h k <;>
    have hk := hδ k
  · rw [Real.log_div (by linarith) (by linarith)]
    linarith [Real.log_le_log (condProb_pos hw hτ (before e k) (e k)) h2]
  · rw [Real.log_div (by linarith) (by linarith)]
    linarith [Real.log_le_log (sub_pos.2 hk) h1]

/-- **Additive errors.** If the conditional marginals are within `δ k` of the estimates `q k`, and
`p k` is a lower bound of `q k` larger than `δ k`, then the estimate of `log Z` is off by at most
`∑ k, log (p k / (p k - δ k))`. -/
theorem abs_log_partition_sub_le_of_add {w : (V → X) → ℝ} (hw : ∀ x, 0 ≤ w x) {τ : V → X}
    (hτ : 0 < w τ) {n : ℕ} (e : Fin n ≃ V) {q δ p : Fin n → ℝ}
    (hq : ∀ k, |q k - condProb w τ (before e k) (e k)| ≤ δ k) (hδ : ∀ k, δ k < p k)
    (hp : ∀ k, p k ≤ q k) :
    |Real.log (∑ x, w x) - (Real.log (w τ) - ∑ k, Real.log (q k))| ≤
      ∑ k, Real.log (p k / (p k - δ k)) := by
  obtain ⟨h1, h2⟩ := log_partition_sub_bounds hw hτ e hq fun k => (hδ k).trans_le (hp k)
  have h : ∀ k, 0 ≤ δ k ∧ 0 < p k - δ k ∧ 0 < q k - δ k ∧ 0 < q k ∧ 0 < p k := fun k => by
    have h0 := (abs_nonneg _).trans (hq k)
    have := hδ k
    have := hp k
    exact ⟨h0, by linarith, by linarith, by linarith, by linarith⟩
  have a : ∑ k, Real.log (q k / (q k - δ k)) ≤ ∑ k, Real.log (p k / (p k - δ k)) :=
    sum_le_sum fun k _ => by
      obtain ⟨h0, h3, h4, h5, h6⟩ := h k
      refine Real.log_le_log (div_pos h5 h4) ((div_le_div_iff₀ h4 h3).2 ?_)
      nlinarith [mul_le_mul_of_nonneg_right (hp k) h0]
  have b : ∑ k, Real.log ((q k + δ k) / q k) ≤ ∑ k, Real.log (q k / (q k - δ k)) :=
    sum_le_sum fun k _ => by
      obtain ⟨h0, h3, h4, h5, h6⟩ := h k
      refine Real.log_le_log (by positivity) ((div_le_div_iff₀ h5 h4).2 ?_)
      nlinarith [mul_self_nonneg (δ k)]
  exact abs_le.2 ⟨by linarith, h2.trans a⟩

end chain

/-! ## Pinning spins of the Ising model -/

section ising
open Ising
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The fields after fixing the spins on `S` to those of `τ`. -/
noncomputable def pinField (J : V → V → ℝ) (θ : V → ℝ) (τ : V → Bool) (S : Finset V) (i : V) : ℝ :=
  θ i + ∑ r ∈ S, J i r * spin (τ r)

/-- On the configurations that agree with `τ` on `S`, the weight is a constant times the weight of
the model with the edges at `S` removed and shifted fields. -/
theorem exists_weight_pin {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i) (θ : V → ℝ) (τ : V → Bool)
    (S : Finset V) : ∃ C, 0 < C ∧ ∀ σ : V → Bool, (∀ i ∈ S, σ i = τ i) →
      weight J θ σ = C * weight (cut J S) (pinField J θ τ S) σ := by
  refine ⟨Real.exp (-(∑ i ∈ S, ∑ j ∈ S, J i j * (spin (τ i) * spin (τ j))) / 2),
    Real.exp_pos _, fun σ hσ => ?_⟩
  rw [weight, weight, ← Real.exp_add]
  congr 1
  have e (i j : V) : J i j * (spin (σ i) * spin (σ j)) =
      cut J S i j * (spin (σ i) * spin (σ j)) +
        (((if j ∈ S then J i j * (spin (σ i) * spin (σ j)) else 0) +
          if i ∈ S then J i j * (spin (σ i) * spin (σ j)) else 0) -
          if i ∈ S then (if j ∈ S then J i j * (spin (σ i) * spin (σ j)) else 0) else 0) := by
    unfold cut
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  have hB : ∑ i, ∑ j, (if i ∈ S then J i j * (spin (σ i) * spin (σ j)) else 0) =
      ∑ i, ∑ j, if j ∈ S then J i j * (spin (σ i) * spin (σ j)) else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i, mul_comm (spin (σ j))]
  have hD : ∑ i, ∑ j, (if i ∈ S then
      (if j ∈ S then J i j * (spin (σ i) * spin (σ j)) else 0) else 0) =
        ∑ i ∈ S, ∑ j ∈ S, J i j * (spin (τ i) * spin (τ j)) := by
    rw [← sum_subset (subset_univ S) fun i _ hi => by simp [hi]]
    refine sum_congr rfl fun i hi => ?_
    simp only [hi, ite_true]
    rw [← sum_subset (subset_univ S) fun j _ hj => by simp [hj]]
    exact sum_congr rfl fun j hj => by rw [ite_eq_left hj, hσ i hi, hσ j hj]
  have hF : ∑ i, pinField J θ τ S i * spin (σ i) = ∑ i, θ i * spin (σ i) +
      ∑ i, ∑ j, if j ∈ S then J i j * (spin (σ i) * spin (σ j)) else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [pinField, add_mul, sum_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
    exact congrArg _ (sum_congr rfl fun j hj => by rw [hσ j hj]; ring)
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j, hF]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [hB, hD]
  ring

/-- Turning over a decoupled spin multiplies the weight by a constant. -/
theorem weight_flip_to {K : V → V → ℝ} {r : V} (h : ∀ i, K r i = 0) (h' : ∀ i, K i r = 0)
    (φ : V → ℝ) (σ : V → Bool) (b : Bool) (hb : σ r ≠ b) :
    weight K φ σ =
      Real.exp (-2 * (φ r * spin b)) * weight K φ (Function.update σ r b) := by
  cases b
  · have hr : σ r = true := by simpa using hb
    have := weight_flip h h' φ (Function.update σ r false) (by simp)
    rw [Function.update_idem, ← hr, Function.update_eq_self] at this
    rw [this, ← mul_assoc, ← Real.exp_add, spin_false]
    ring_nf
    simp
  · simpa using weight_flip h h' φ σ (by simpa using hb)

/-- Fixing a decoupled spin divides the sum over an event about the other spins by a constant. -/
theorem sum_weight_decoupled {K : V → V → ℝ} {r : V} (h : ∀ i, K r i = 0) (h' : ∀ i, K i r = 0)
    (φ : V → ℝ) (b : Bool) (P : (V → Bool) → Prop) [DecidablePred P]
    (hP : ∀ σ c, P (Function.update σ r c) ↔ P σ) :
    ∑ σ with P σ, weight K φ σ =
      (1 + Real.exp (-2 * (φ r * spin b))) * ∑ σ with P σ ∧ σ r = b, weight K φ σ := by
  rw [← sum_filter_add_sum_filter_not (univ.filter P) (fun σ => σ r = b), filter_filter,
    filter_filter, add_mul, one_mul, mul_sum]
  congr 1
  refine sum_bij' (fun σ _ => Function.update σ r b) (fun σ _ => Function.update σ r (!b))
    (fun σ hσ => ?_) (fun σ hσ => ?_) (fun σ hσ => ?_) (fun σ hσ => ?_) fun σ hσ => ?_
  · simpa [hP] using (mem_filter.1 hσ).2.1
  · simpa [hP] using (mem_filter.1 hσ).2.1
  · have := (mem_filter.1 hσ).2.2
    rw [Function.update_idem, ← Bool.eq_not.2 this, Function.update_eq_self]
  · rw [Function.update_idem, ← (mem_filter.1 hσ).2.2, Function.update_eq_self]
  · exact weight_flip_to h h' φ σ b (mem_filter.1 hσ).2.2

/-- Fixing a set of decoupled spins divides the sum over any event about the other spins by one
constant, which does not depend on the event. -/
theorem exists_sum_weight_decoupled {K : V → V → ℝ} (φ : V → ℝ) (τ : V → Bool) (S : Finset V)
    (hK : ∀ r ∈ S, ∀ i, K r i = 0 ∧ K i r = 0) :
    ∃ C, 0 < C ∧ ∀ (P : (V → Bool) → Prop) [DecidablePred P],
      (∀ r ∈ S, ∀ σ c, P (Function.update σ r c) ↔ P σ) →
        ∑ σ with P σ, weight K φ σ =
          C * ∑ σ with P σ ∧ ∀ i ∈ S, σ i = τ i, weight K φ σ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun P _ _ => by simp⟩
  | insert r S hr ih =>
    obtain ⟨C, hC, h⟩ := ih fun i hi => hK i (mem_insert_of_mem hi)
    refine ⟨C * (1 + Real.exp (-2 * (φ r * spin (τ r)))), by positivity, fun P _ hP => ?_⟩
    have hKr := hK r (mem_insert_self _ _)
    rw [h P fun i hi => hP i (mem_insert_of_mem hi),
      sum_weight_decoupled (fun i => (hKr i).1) (fun i => (hKr i).2) φ (τ r)
        (fun σ => P σ ∧ ∀ i ∈ S, σ i = τ i) fun σ c => ?_, mul_assoc]
    · congr 2
      refine sum_congr (filter_congr fun σ _ => ?_) fun _ _ => rfl
      rw [forall_mem_insert]; tauto
    · refine and_congr (hP r (mem_insert_self _ _) σ c) (forall₂_congr fun i hi => ?_)
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hr)]

/-- **A conditional marginal is a marginal of a pinned model.** Given the spins on `S`, the law of
a spin outside `S` is its law in the Ising model with the edges at `S` removed and each field
shifted by the couplings to the fixed spins. -/
theorem condProb_weight {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i) (θ : V → ℝ) (τ : V → Bool)
    {S : Finset V} {v : V} (hv : v ∉ S) :
    condProb (weight J θ) τ S v = prob (cut J S) (pinField J θ τ S) v (τ v) := by
  obtain ⟨C, hC, h⟩ := exists_weight_pin hs θ τ S
  obtain ⟨B, hB, k⟩ := exists_sum_weight_decoupled (K := cut J S) (pinField J θ τ S) τ S
    fun r hr i => by simp [cut, hr]
  have k1 := k (fun σ => σ v = τ v) fun r hr σ c => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hr hv).symm]
  have k2 := k (fun _ => True) fun _ _ _ _ => Iff.rfl
  have c1 : cylinder (weight J θ) τ (insert v S) =
      C * ∑ σ with σ v = τ v ∧ ∀ i ∈ S, σ i = τ i, weight (cut J S) (pinField J θ τ S) σ := by
    rw [cylinder, mul_sum]
    refine sum_congr (filter_congr fun σ _ => by rw [forall_mem_insert]) fun σ hσ => ?_
    exact h σ (mem_filter.1 hσ).2.2
  have c2 : cylinder (weight J θ) τ S =
      C * ∑ σ with True ∧ ∀ i ∈ S, σ i = τ i, weight (cut J S) (pinField J θ τ S) σ := by
    rw [cylinder, mul_sum]
    refine sum_congr (filter_congr fun σ _ => by rw [true_and]) fun σ hσ => ?_
    exact h σ (mem_filter.1 hσ).2.2
  rw [condProb, c1, c2, mul_div_mul_left _ _ hC.ne', prob, pinned, total, k1,
    show ∑ σ, weight (cut J S) (pinField J θ τ S) σ =
      ∑ σ with True, weight (cut J S) (pinField J θ τ S) σ by simp, k2,
    mul_div_mul_left _ _ hB.ne']

/-- The probability of either spin value in terms of the half log-odds. -/
theorem prob_eq (J : V → V → ℝ) (θ : V → ℝ) (v : V) (b : Bool) :
    prob J θ v b = (1 + spin b * Real.tanh (logOdds J θ v)) / 2 := by
  have h := prob_true J θ v
  cases b
  · have : prob J θ v true + prob J θ v false = 1 := by
      rw [prob, prob, ← add_div, ← total_eq, div_self (total_pos J θ).ne']
    rw [spin_false]; linarith
  · rw [h, spin_true, one_mul]

/-- The log probability of a spin value changes by at most twice the change of the half
log-odds. -/
theorem abs_log_prob_sub_le (b : Bool) (x y : ℝ) :
    |Real.log ((1 + spin b * Real.tanh x) / 2) - Real.log ((1 + spin b * Real.tanh y) / 2)| ≤
      2 * |x - y| := by
  have key : ∀ x : ℝ, Real.log ((1 + Real.tanh x) / 2) =
      x - Real.log 2 - Real.log (Real.cosh x) := fun x => by
    have hc := Real.cosh_pos x
    have : (1 + Real.tanh x) / 2 = Real.exp x / 2 / Real.cosh x := by
      rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh x]; field_simp
    rw [this, Real.log_div (by positivity) hc.ne', Real.log_div (Real.exp_pos x).ne' two_ne_zero,
      Real.log_exp]
  have main : ∀ x y : ℝ, |Real.log ((1 + Real.tanh x) / 2) - Real.log ((1 + Real.tanh y) / 2)| ≤
      2 * |x - y| := fun x y => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => Real.log (Real.cosh y)) (f' := Real.tanh) (C := 1) (s := Set.univ)
      (x := y) (y := x) (fun x _ => (hasDerivAt_log_cosh x).hasDerivWithinAt)
      (fun x _ => by rw [Real.norm_eq_abs]; exact (Real.abs_tanh_lt_one x).le)
      convex_univ trivial trivial
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h
    rw [key, key, show x - Real.log 2 - Real.log (Real.cosh x) -
      (y - Real.log 2 - Real.log (Real.cosh y)) =
        (x - y) - (Real.log (Real.cosh x) - Real.log (Real.cosh y)) by ring]
    exact (abs_sub _ _).trans (by linarith)
  cases b
  · have := main (-x) (-y)
    rw [Real.tanh_neg, Real.tanh_neg, show -x - -y = -(x - y) by ring, abs_neg] at this
    simpa using this
  · simpa using main x y

/-- The estimate of `log Z` from approximate half log-odds `x k` of the vertex `e k` in the model
with the earlier vertices pinned to `τ`. -/
noncomputable def logOddsEstimate (J : V → V → ℝ) (θ : V → ℝ) (τ : V → Bool) {n : ℕ}
    (e : Fin n ≃ V) (x : Fin n → ℝ) : ℝ :=
  Real.log (weight J θ τ) -
    ∑ k, Real.log ((1 + spin (τ (e k)) * Real.tanh (x k)) / 2)

/-- **From half log-odds to `log Z`.** If `x k` is within `ε k` of the exact half log-odds of `e k`
in the model with the earlier vertices pinned, the estimate of `log Z` is off by at most
`2 * ∑ k, ε k`. No lower bound on the marginals is needed. -/
theorem abs_log_total_sub_logOddsEstimate_le {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i)
    (θ : V → ℝ) (τ : V → Bool) {n : ℕ} (e : Fin n ≃ V) {x ε : Fin n → ℝ}
    (hx : ∀ k : Fin n, |logOdds (cut J (before e k)) (pinField J θ τ (before e k)) (e k) - x k| ≤
      ε k) :
    |Real.log (total J θ) - logOddsEstimate J θ τ e x| ≤ 2 * ∑ k, ε k := by
  have hw : ∀ σ, 0 < weight J θ σ := fun σ => Real.exp_pos _
  rw [total, logOddsEstimate, log_partition_sub_eq (fun σ => (hw σ).le) (hw τ) e, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [condProb_weight hs θ τ (notMem_before e k), prob_eq]
  refine (abs_log_prob_sub_le _ _ _).trans ?_
  rw [abs_sub_comm]
  linarith [hx k]

/-! ## Belief propagation on the pinned models -/

omit [Fintype V] [DecidableEq V] in
/-- The graph with all edges at `S` removed. -/
def pinGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ i ∉ S ∧ j ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

omit [Fintype V] [DecidableEq V] in
/-- Pinning only removes edges. -/
theorem pinGraph_le (G : SimpleGraph V) (S : Finset V) : pinGraph G S ≤ G := fun _ _ h => h.1

omit [Fintype V] [DecidableEq V] in
/-- Removing edges cannot make a walk close a cycle earlier. -/
theorem closesAfter_mono {G H : SimpleGraph V} (h : H ≤ G) {v : V} {g : ℕ}
    (hg : ClosesAfter G v g) : ClosesAfter H v g := by
  intro k q hq r hr hrs hkr
  have := hg k (q.mapLe h) ((SimpleGraph.Walk.isPath_mapLe h).2 hq) r (by simpa using hr)
    (by simpa [SimpleGraph.Walk.snd, SimpleGraph.Walk.mapLe] using hrs) (h hkr)
  simpa [SimpleGraph.Walk.mapLe] using this

/-- The estimate of `log Z` from belief propagation: `h k` are messages for the model with the
vertices before `e k` pinned to `τ`, and the belief at `e k` replaces its half log-odds. -/
noncomputable def bpEstimate (J : V → V → ℝ) (θ : V → ℝ) (τ : V → Bool) {n : ℕ} (e : Fin n ≃ V)
    (h : Fin n → V → V → ℝ) : ℝ :=
  logOddsEstimate J θ τ e fun k =>
    belief (cut J (before e k)) (pinField J θ τ (before e k)) (h k) (e k)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A pinned model satisfies the hypotheses of the certified bounds with the same constants. -/
theorem pinned_model {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i)
    (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) {b : ℝ} (hb : ∀ i j, |J i j| ≤ b) {D : ℕ}
    (hD : ∀ i, G.degree i ≤ D + 1) (S : Finset V) [DecidableRel (pinGraph G S).Adj] :
    (∀ i j, cut J S i j = cut J S j i) ∧ (∀ i j, cut J S i j ≠ 0 → (pinGraph G S).Adj i j) ∧
      (∀ i j, |cut J S i j| ≤ b) ∧ ∀ i, (pinGraph G S).degree i ≤ D + 1 := by
  refine ⟨fun i j => by simp only [cut, or_comm, hs i j], fun i j h => ?_, fun i j => ?_,
    fun i => le_trans ?_ (hD i)⟩
  · unfold cut at h
    split_ifs at h with h0
    · exact absurd rfl h
    · exact ⟨hJ i j h, not_or.1 h0⟩
  · unfold cut
    split_ifs
    · simpa using (abs_nonneg _).trans (hb i j)
    · exact hb i j
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_le_card fun j hj => ?_
    rw [SimpleGraph.mem_neighborFinset] at hj ⊢
    exact hj.1

/-- **The partition function from belief propagation on pinned models.** Couplings at most `b`,
degrees at most `D + 1`, `α = D tanh b ≤ 1`; for each `k` a fixed point on the model with the
earlier vertices pinned, in whose graph no walk from `e k` closes a cycle before step `g k`. The
estimate of `log Z` is off by at most `∑ k, 4 b (D + 1) α ^ (g k - 1)`. -/
theorem abs_log_total_sub_bpEstimate_le {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i)
    (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) {b : ℝ} (hb : ∀ i j, |J i j| ≤ b) {D : ℕ}
    (hD : ∀ i, G.degree i ≤ D + 1) (hα : D * Real.tanh b ≤ 1) (θ : V → ℝ) (τ : V → Bool) {n : ℕ}
    (e : Fin n ≃ V) {h : Fin n → V → V → ℝ}
    (hfix : ∀ k : Fin n,
      isingStep (cut J (before e k)) (pinField J θ τ (before e k)) (h k) = h k)
    {g : Fin n → ℕ} (hg2 : ∀ k, 2 ≤ g k)
    (hg : ∀ k : Fin n, ClosesAfter (pinGraph G (before e k)) (e k) (g k)) :
    |Real.log (total J θ) - bpEstimate J θ τ e h| ≤
      ∑ k, 4 * b * (D + 1) * (D * Real.tanh b) ^ (g k - 1) := by
  classical
  refine (abs_log_total_sub_logOddsEstimate_le hs θ τ e fun k => ?_).trans_eq
    ((mul_sum _ _ _).trans (sum_congr rfl fun k _ =>
      show 2 * (2 * b * (D + 1) * (D * Real.tanh b) ^ (g k - 1)) = _ by ring))
  obtain ⟨h1, h2, h3, h4⟩ := pinned_model hs hJ hb hD (before e k)
  exact abs_logOdds_sub_belief_le_pow h1 h2 h3 h4 hα (hfix k) (hg2 k) (hg k)

/-- **The same bound for a run that was stopped.** For `α = D tanh b < 1` and arbitrary messages
`h k`, the distance to the fixed point is controlled by the change under one more update, which can
be read off from the run. -/
theorem abs_log_total_sub_bpEstimate_le_of_residual {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i)
    (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ i j, |J i j| ≤ b) {D : ℕ}
    (hD : ∀ i, G.degree i ≤ D + 1) (hα : D * Real.tanh b < 1) (θ : V → ℝ) (τ : V → Bool) {n : ℕ}
    (e : Fin n ≃ V) (h : Fin n → V → V → ℝ) {g : Fin n → ℕ} (hg2 : ∀ k, 2 ≤ g k)
    (hg : ∀ k : Fin n, ClosesAfter (pinGraph G (before e k)) (e k) (g k)) :
    |Real.log (total J θ) - bpEstimate J θ τ e h| ≤
      ∑ k : Fin n, (4 * b * (D + 1) * (D * Real.tanh b) ^ (g k - 1) +
        2 * ((D + 1) * Real.tanh b) * (dist (h k)
          (isingStep (cut J (before e k)) (pinField J θ τ (before e k)) (h k)) /
            (1 - D * Real.tanh b))) := by
  classical
  refine (abs_log_total_sub_logOddsEstimate_le hs θ τ e (ε := fun k : Fin n =>
    2 * b * (D + 1) * (D * Real.tanh b) ^ (g k - 1) + (D + 1) * Real.tanh b * (dist (h k)
      (isingStep (cut J (before e k)) (pinField J θ τ (before e k)) (h k)) /
        (1 - D * Real.tanh b))) fun k => ?_).trans_eq
    ((mul_sum _ _ _).trans (sum_congr rfl fun k _ => by ring))
  obtain ⟨h1, h2, h3, h4⟩ := pinned_model hs hJ hb hD (before e k)
  obtain ⟨m, hm, hc, -⟩ :=
    belief_propagation_certified h1 h2 (pinField J θ τ (before e k)) hb0 h3 h4 hα
  have a1 := abs_logOdds_sub_belief_le_pow h1 h2 h3 h4 hα.le ((hm m).2 rfl) (hg2 k) (hg k)
  have a2 := hc (h k) 0
  rw [Function.iterate_zero, id, pow_zero, mul_one] at a2
  have a3 := abs_belief_sub_le (cut J (before e k)) (pinField J θ τ (before e k)) m (h k) (e k)
  have a4 : ∑ l, Real.tanh |cut J (before e k) (e k) l| ≤ (D + 1) * Real.tanh b := by
    have hsub := sum_subset (subset_univ ((pinGraph G (before e k)).neighborFinset (e k)))
      (f := fun l => Real.tanh |cut J (before e k) (e k) l|) fun l _ hl => by
        have : cut J (before e k) (e k) l = 0 := by
          by_contra h0; exact hl (by simpa using h2 _ _ h0)
        simp [this]
    rw [← hsub]
    refine (sum_le_card_nsmul _ _ (Real.tanh b) fun l _ => tanh_mono (h3 _ l)).trans ?_
    rw [nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4 (e k)) (tanh_nonneg hb0)
  rw [dist_comm] at a2
  have a5 : |belief (cut J (before e k)) (pinField J θ τ (before e k)) m (e k) -
      belief (cut J (before e k)) (pinField J θ τ (before e k)) (h k) (e k)| ≤
        (D + 1) * Real.tanh b * (dist (h k)
          (isingStep (cut J (before e k)) (pinField J θ τ (before e k)) (h k)) /
            (1 - D * Real.tanh b)) :=
    a3.trans (mul_le_mul a4 a2 dist_nonneg (mul_nonneg (by positivity) (tanh_nonneg hb0)))
  exact (abs_sub_le _ _ _).trans (add_le_add a1 a5)

/-- **Uniform form.** For `α = D tanh b < 1` every pinned model has exactly one fixed point. If no
walk in the graph closes a cycle before step `g`, for instance if `g` is at most the girth, these
fixed points give `log Z` up to `n * (4 b (D + 1) α ^ (g - 1))`, with `n` the number of
vertices. -/
theorem exists_bpEstimate {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i)
    (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ i j, |J i j| ≤ b) {D : ℕ}
    (hD : ∀ i, G.degree i ≤ D + 1) (hα : D * Real.tanh b < 1) (θ : V → ℝ) (τ : V → Bool) {n : ℕ}
    (e : Fin n ≃ V) {g : ℕ} (hg2 : 2 ≤ g) (hg : ∀ v, ClosesAfter G v g) :
    ∃ h : Fin n → V → V → ℝ,
      (∀ (k : Fin n) (h' : V → V → ℝ),
        isingStep (cut J (before e k)) (pinField J θ τ (before e k)) h' = h' ↔ h' = h k) ∧
      |Real.log (total J θ) - bpEstimate J θ τ e h| ≤
        n * (4 * b * (D + 1) * (D * Real.tanh b) ^ (g - 1)) := by
  classical
  have hm : ∀ k : Fin n, ∃ m : V → V → ℝ, ∀ h',
      isingStep (cut J (before e k)) (pinField J θ τ (before e k)) h' = h' ↔ h' = m := fun k => by
    obtain ⟨h1, h2, h3, h4⟩ := pinned_model hs hJ hb hD (before e k)
    obtain ⟨m, hm, -⟩ :=
      belief_propagation_certified h1 h2 (pinField J θ τ (before e k)) hb0 h3 h4 hα
    exact ⟨m, hm⟩
  choose h hh using hm
  refine ⟨h, hh, ?_⟩
  have := abs_log_total_sub_bpEstimate_le hs hJ hb hD hα.le θ τ e
    (fun k => (hh k (h k)).2 rfl) (g := fun _ => g) (fun _ => hg2)
    fun k => closesAfter_mono (pinGraph_le G _) (hg (e k))
  simpa using this

end ising

/-! ## Examples -/

section examples
open Ising

/-- Couplings `1/10` on the edges of the cycle on four vertices. -/
noncomputable def cycleJ (i j : Fin 4) : ℝ :=
  if (SimpleGraph.cycleGraph 4).Adj i j then 1 / 10 else 0

/-- **A cycle with numbers.** On the cycle of four spins with couplings `1/10`, for all fields and
every reference configuration, the fixed points of belief propagation on the four pinned models
give `log Z` up to `4/125`. Only `g = 3` is used; a larger `g` gives a smaller bound. -/
theorem four_cycle_log_total (θ : Fin 4 → ℝ) (τ : Fin 4 → Bool) :
    ∃ h : Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∀ (k : Fin 4) (h' : Fin 4 → Fin 4 → ℝ),
        isingStep (cut cycleJ (before (Equiv.refl _) k))
          (pinField cycleJ θ τ (before (Equiv.refl _) k)) h' = h' ↔ h' = h k) ∧
      |Real.log (total cycleJ θ) - bpEstimate cycleJ θ τ (Equiv.refl _) h| ≤ 4 / 125 := by
  have ht := abs_tanh_sub_tanh_le (1 / 10) 0
  have ht0 : 0 ≤ Real.tanh (1 / 10) := tanh_nonneg (by norm_num)
  rw [Real.tanh_zero, sub_zero, sub_zero, abs_of_nonneg ht0, abs_of_nonneg (by norm_num)] at ht
  obtain ⟨h, h1, h2⟩ := exists_bpEstimate (G := SimpleGraph.cycleGraph 4) (J := cycleJ)
    (b := 1 / 10) (D := 1) (fun i j => by simp only [cycleJ, SimpleGraph.adj_comm])
    (fun i j h => by by_contra h0; exact h (by simp [cycleJ, h0])) (by norm_num)
    (fun i j => by unfold cycleJ; split_ifs <;> norm_num [abs_of_pos]) (by decide)
    (by push_cast; linarith) θ τ (Equiv.refl _) (g := 3) (by norm_num)
    fun v => closesAfter_three _ v
  refine ⟨h, h1, h2.trans ?_⟩
  push_cast
  norm_num
  nlinarith

open BinaryTriangle

private theorem sum_triple (F : (Fin 3 → Bool) → ℝ) :
    ∑ y, F y = ∑ l : Bool, ∑ b : Bool, ∑ r : Bool, F ![l, b, r] := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2]
      invFun := fun y => (y 0, y 1, y 2)
      left_inv := fun _ => rfl
      right_inv := fun y => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp F]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The conditional marginals of the binary triangle along the configuration with all bits set. -/
theorem triangle_condProb (k : Fin 3) :
    condProb joint (fun _ => true) (before (Equiv.refl _) k) k = ![1 / 2, 5 / 7, 4 / 5] k := by
  have h0 : before (Equiv.refl (Fin 3)) 0 = ∅ := by decide
  have h1 : before (Equiv.refl (Fin 3)) 1 = {0} := by decide
  have h2 : before (Equiv.refl (Fin 3)) 2 = {0, 1} := by decide
  fin_cases k <;>
    simp [h0, h1, h2, condProb, cylinder, sum_filter, sum_triple, joint, Fin.prod_univ_three,
      BinaryTriangle.weight, endpoints] <;> norm_num

/-- Estimates of these marginals. The second one is the pair probability of the belief-propagation
fixed point on the triangle divided by the probability `1 / 2` of the first bit. -/
noncomputable def triangleEstimate : Fin 3 → ℝ :=
  ![1 / 2, edgeProbability (factorBelief unitMessages BinaryTriangle.weight 0) true true / (1 / 2),
    4 / 5]

/-- **The additive bound with numbers.** On the binary triangle the conditional marginal `2 / 3`
obtained from the pair belief is off by `1 / 21` from the exact `5 / 7`. The estimate
of `log Z` is then too large by `log (15 / 14)`, and this is exactly the lower bound of
`log_partition_sub_bounds`. -/
theorem triangle_estimate :
    (∀ k : Fin 3, |triangleEstimate k -
        condProb joint (fun _ => true) (before (Equiv.refl _) k) k| ≤ ![0, 1 / 21, 0] k ∧
      ![0, 1 / 21, 0] k < triangleEstimate k) ∧
    Real.log (∑ y, joint y) - (Real.log (joint fun _ => true) -
      ∑ k, Real.log (triangleEstimate k)) = -Real.log (15 / 14) ∧
    ∑ k, Real.log ((triangleEstimate k + ![0, 1 / 21, 0] k) / triangleEstimate k) =
      Real.log (15 / 14) := by
  have hq : triangleEstimate = ![1 / 2, 2 / 3, 4 / 5] := by
    rw [triangleEstimate, fixed_point_pair_probability]; norm_num
  have hpos : ∀ y, 0 < joint y := fun y => prod_pos fun a _ => BinaryTriangle.weight_pos a y
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [triangle_condProb, hq]
    fin_cases k <;> norm_num [abs_of_neg]
  · rw [log_partition_sub_eq (fun y => (hpos y).le) (hpos _) (Equiv.refl _)]
    simp only [Equiv.refl_apply, triangle_condProb, hq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self, zero_add,
      add_zero]
    rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]
    norm_num
  · rw [hq, Fin.sum_univ_three]
    norm_num

end examples

end SKEFTHawking.BeliefPropagation.PartitionFromMarginals
