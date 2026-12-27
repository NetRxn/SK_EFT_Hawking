import SKEFTHawking.BeliefPropagationProbability
import SKEFTHawking.BPLDPSimulability

/-!
# Strictly positive pair factors on which belief propagation oscillates

Four binary variables are coupled in all six pairs. A pair table has weight
`1/30` for equal bits and `7/60` for unequal bits, so every factor is strictly
positive and local. Every factor touches two variables and no two share both,
so the four-cycle screen passes and its rate is zero.

From a positive initial bundle the parallel, undamped `bpUpdate` returns to its
starting bundle after four sweeps, in every coordinate. The normalized message
from variable 0 to factor 0 takes the values `4/5` and `1/5` at arbitrarily
late sweeps, so it has no limit. The same model has a positive fixed point with
constant messages, so the failure is one of the iteration and not of the existence of a
fixed point.

The statement concerns this model and this start. It does not say that every
start oscillates, and damping or a sequential schedule is not considered.

The model is a known case. It is the fully connected Ising model on four spins
with uniform coupling `J = log (2/7) / 2` and no field, so `|tanh J| = 5/9`.
Mooij and Kappen, *Sufficient conditions for convergence of the sum-product
algorithm* (arXiv:cs/0504030, Sec. VI-A and Fig. 4), report that parallel belief
propagation does not converge in the antiferromagnetic region where the Gibbs
measure on the computation tree is not unique. At zero field that region is
`|tanh J| > 1/2`. They credit the result to N. Taga and S. Mase, IEICE Trans.
Fundamentals E89-A, 575 (2006), which was not consulted here. What this module
adds is an explicit rational orbit checked in Lean.
-/

namespace SKEFTHawking.BeliefPropagation.PositiveOscillation

open Probability Filter
open SKEFTHawking.BPLDPSimulability

/-- The six pairs of four variables. -/
def endpoints : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- One factor for each pair. -/
def graph : FactorGraph (Fin 4) (Fin 6) where
  incidence a v := decide (v = (endpoints a).1 ∨ v = (endpoints a).2)

/-- Unequal bits are favoured by the ratio `7 : 2`. -/
noncomputable def weight (a : Fin 6) (y : Fin 4 → Bool) : ℝ :=
  if y (endpoints a).1 = y (endpoints a).2 then 1 / 30 else 7 / 60

theorem weight_pos (a : Fin 6) (y : Fin 4 → Bool) : 0 < weight a y := by
  unfold weight; split <;> norm_num

theorem weight_scopeLocal : ScopeLocal graph weight := by
  intro a y z h
  unfold weight
  rw [h (endpoints a).1 (by simp [factorScope, graph]),
    h (endpoints a).2 (by simp [factorScope, graph])]

theorem graph_fourCycleFree : IsFourCycleFreeFactorGraph graph := by
  apply fourCycleFree_of_pairwise_factors
  · unfold IsAtMostPairwise; decide
  · unfold HasDistinctScopes; decide

/-- Integer values of the four bundles on the orbit. The first sign is the
state favoured by variable messages, the second by factor messages. -/
def varValue (s : Bool) (v : Fin 4) (a : Fin 6) (x : Bool) : ℤ :=
  if x = s then (if graph.incidence a v = true then 4 else 8) else 1

def facValue (t : Bool) (a : Fin 6) (v : Fin 4) (x : Bool) : ℤ :=
  if graph.incidence a v = true then (if x = t then 2 else 1) else 3

/-- The orbit bundles. All entries are positive. -/
noncomputable def state (s t : Bool) : BPMessages (Fin 4) (Fin 6) graph Bool where
  varToFactor v a x := varValue s v a x
  factorToVar a v x := facValue t a v x

theorem state_pos (s t : Bool) :
    (∀ v a x, 0 < (state s t).varToFactor v a x) ∧
      ∀ a v x, 0 < (state s t).factorToVar a v x := by
  constructor <;> intro _ _ _ <;> simp only [state, varValue, facValue] <;>
    split_ifs <;> norm_num

private theorem var_int : ∀ (t : Bool) (v : Fin 4) (a : Fin 6) (x : Bool),
    ∏ b ∈ otherFactors graph v a, facValue t b v x = varValue t v a x := by
  decide +kernel

private theorem fac_int : ∀ (s : Bool) (a : Fin 6) (v : Fin 4) (x : Bool),
    ∑ y ∈ (Finset.univ : Finset (Fin 4 → Bool)).filter (fun y => y v = x),
      (if y (endpoints a).1 = y (endpoints a).2 then 2 else 7) *
        ∏ u ∈ otherVars graph a v, varValue s u a (y u) = 60 * facValue (!s) a v x := by
  decide +kernel

/-- One sweep of the repository's update on an orbit bundle. -/
theorem bpUpdate_state (s t : Bool) : bpUpdate (state s t) weight = state t (!s) := by
  have hv : bpVariableUpdate (state s t) = (state t (!s)).varToFactor := by
    funext v a x
    simp only [bpVariableUpdate, state]
    exact_mod_cast var_int t v a x
  have hf : bpFactorUpdate (state s t) weight = (state t (!s)).factorToVar := by
    funext a v x
    have h : (∑ y ∈ (Finset.univ : Finset (Fin 4 → Bool)).filter (fun y => y v = x),
        (if y (endpoints a).1 = y (endpoints a).2 then (2 : ℝ) else 7) *
          ∏ u ∈ otherVars graph a v, (varValue s u a (y u) : ℝ)) =
        60 * (facValue (!s) a v x : ℝ) := by
      exact_mod_cast fac_int s a v x
    simp only [bpFactorUpdate, state]
    rw [← mul_right_inj' (by norm_num : (60 : ℝ) ≠ 0), ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc]
    congr 1
    unfold weight
    split <;> norm_num
  change BPMessages.mk (bpVariableUpdate _) (bpFactorUpdate _ weight) = _
  rw [hv, hf]

/-- The iterates from the positive start `state true true`. -/
noncomputable def orbit (n : ℕ) : BPMessages (Fin 4) (Fin 6) graph Bool :=
  (fun m => bpUpdate m weight)^[n] (state true true)

theorem orbit_succ (n : ℕ) : orbit (n + 1) = bpUpdate (orbit n) weight :=
  Function.iterate_succ_apply' _ _ _

theorem orbit_values (k : ℕ) :
    orbit (4 * k) = state true true ∧ orbit (4 * k + 1) = state true false ∧
      orbit (4 * k + 2) = state false false ∧ orbit (4 * k + 3) = state false true := by
  have next : ∀ {n}, orbit n = state true true →
      orbit (n + 1) = state true false ∧ orbit (n + 2) = state false false ∧
        orbit (n + 3) = state false true ∧ orbit (n + 4) = state true true := by
    intro n h
    have h1 : orbit (n + 1) = state true false := by rw [orbit_succ, h, bpUpdate_state]; rfl
    have h2 : orbit (n + 2) = state false false := by rw [orbit_succ, h1, bpUpdate_state]; rfl
    have h3 : orbit (n + 3) = state false true := by rw [orbit_succ, h2, bpUpdate_state]; rfl
    exact ⟨h1, h2, h3, by rw [orbit_succ, h3, bpUpdate_state]; rfl⟩
  have h : orbit (4 * k) = state true true := by
    induction k with
    | zero => rfl
    | succ k ih => exact (next ih).2.2.2
  exact ⟨h, (next h).1, (next h).2.1, (next h).2.2.1⟩

/-- Every coordinate of the bundle repeats after four sweeps. -/
theorem orbit_period (n : ℕ) : orbit (n + 4) = orbit n := by
  unfold orbit
  rw [Function.iterate_add_apply]
  congr 1
  exact (orbit_values 1).1

/-- The message from variable 0 to factor 0, normalized, at state `true`.
Variable 0 belongs to factor 0. -/
noncomputable def normalizedEntry (m : BPMessages (Fin 4) (Fin 6) graph Bool) : ℝ :=
  m.varToFactor 0 0 true / ∑ x, m.varToFactor 0 0 x

theorem normalizedEntry_state (s t : Bool) :
    normalizedEntry (state s t) = if s = true then 4 / 5 else 1 / 5 := by
  cases s <;> norm_num [normalizedEntry, state, varValue, graph, endpoints]

/-- Two sweeps never return to the same bundle, so four is the least period. -/
theorem orbit_two_ne (n : ℕ) : orbit (n + 2) ≠ orbit n := by
  intro h
  have hs : ∀ k, orbit (n + k + 2) = orbit (n + k) := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [show n + (k + 1) + 2 = n + k + 2 + 1 by ring, orbit_succ, ih, ← orbit_succ]
      rfl
  have e := hs (3 * n)
  rw [show n + 3 * n = 4 * n by ring, (orbit_values n).1, (orbit_values n).2.2.1] at e
  have := congrArg normalizedEntry e
  norm_num [normalizedEntry_state] at this

/-- No iterate is a fixed point. -/
theorem orbit_not_fixed (n : ℕ) : ¬ IsBPFixedPoint (orbit n) weight := by
  intro h
  exact orbit_two_ne n (by rw [orbit_succ, orbit_succ, h, h])

/-- The normalized message has no limit. -/
theorem normalizedEntry_no_limit (L : ℝ) :
    ¬ Tendsto (fun n => normalizedEntry (orbit n)) atTop (nhds L) := by
  intro h
  have e₁ : (4 / 5 : ℝ) = L := tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds h
    (frequently_atTop.2 fun N => ⟨4 * N, by omega, by
      simp [(orbit_values N).1, normalizedEntry_state]⟩)
  have e₂ : (1 / 5 : ℝ) = L := tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds h
    (frequently_atTop.2 fun N => ⟨4 * N + 2, by omega, by
      simp [(orbit_values N).2.2.1, normalizedEntry_state]⟩)
  rw [← e₂] at e₁
  norm_num at e₁

/-- The four-cycle screen passes this model with zero rate. -/
theorem screen_passes :
    IsFourCycleFreeNonnegWeighted graph weight ∧ loopCorrectionRate graph = 0 := by
  have h : IsFourCycleFreeNonnegWeighted graph weight :=
    ⟨graph_fourCycleFree, fun a y => (weight_pos a y).le⟩
  exact ⟨h, ((fourCycleFree_nonneg_iff_ldp_rate_zero graph weight).1 h).1⟩

/-- Constant messages with the right scale are fixed. -/
noncomputable def constantFixed : BPMessages (Fin 4) (Fin 6) graph Bool where
  varToFactor v a _ := if graph.incidence a v = true then (5 / 3) ^ 2 else (5 / 3) ^ 3
  factorToVar a v _ := if graph.incidence a v = true then 5 / 3 else 3 / 5 * (5 / 3) ^ 4

private theorem otherFactors_card : ∀ v a, (otherFactors graph v a).card =
    if graph.incidence a v = true then 2 else 3 := by decide +kernel

private theorem otherVars_card : ∀ a v, (otherVars graph a v).card =
    if graph.incidence a v = true then 1 else 2 := by decide +kernel

private theorem weight_int : ∀ (a : Fin 6) (v : Fin 4) (x : Bool),
    ∑ y ∈ (Finset.univ : Finset (Fin 4 → Bool)).filter (fun y => y v = x),
      (if y (endpoints a).1 = y (endpoints a).2 then (2 : ℤ) else 7) = 36 := by
  decide +kernel

theorem constantFixed_pos :
    (∀ v a x, 0 < constantFixed.varToFactor v a x) ∧
      ∀ a v x, 0 < constantFixed.factorToVar a v x := by
  constructor <;> intro _ _ _ <;> simp only [constantFixed] <;> split_ifs <;> positivity

/-- The constant messages are a fixed point for the same factors. -/
theorem constantFixed_fixed : IsBPFixedPoint constantFixed weight := by
  have hw : ∀ (a : Fin 6) (v : Fin 4) (x : Bool),
      ∑ y ∈ (Finset.univ : Finset (Fin 4 → Bool)).filter (fun y => y v = x),
        weight a y = 3 / 5 := by
    intro a v x
    have h : (∑ y ∈ (Finset.univ : Finset (Fin 4 → Bool)).filter (fun y => y v = x),
        (if y (endpoints a).1 = y (endpoints a).2 then (2 : ℝ) else 7)) = 36 := by
      exact_mod_cast weight_int a v x
    rw [← mul_right_inj' (by norm_num : (60 : ℝ) ≠ 0), Finset.mul_sum]
    trans (36 : ℝ)
    · rw [← h]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold weight
      split <;> norm_num
    · norm_num
  have hv : bpVariableUpdate constantFixed = constantFixed.varToFactor := by
    funext v a x
    have h : bpVariableUpdate constantFixed v a x =
        ∏ b ∈ otherFactors graph v a, (5 / 3 : ℝ) := by
      refine Finset.prod_congr rfl fun b hb => ?_
      simp [constantFixed, (Finset.mem_filter.mp hb).2.2]
    rw [h, Finset.prod_const, otherFactors_card]
    simp only [constantFixed]
    split <;> rfl
  have hf : bpFactorUpdate constantFixed weight = constantFixed.factorToVar := by
    funext a v x
    have h : bpFactorUpdate constantFixed weight a v x =
        ∑ y ∈ (Finset.univ : Finset (Fin 4 → Bool)).filter (fun y => y v = x),
          weight a y * ((5 / 3 : ℝ) ^ 2) ^ (otherVars graph a v).card := by
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun u hu => ?_
      simp [constantFixed, (Finset.mem_filter.mp hu).2.2]
    rw [h, ← Finset.sum_mul, hw, otherVars_card]
    simp only [constantFixed]
    split <;> norm_num
  change BPMessages.mk (bpVariableUpdate _) (bpFactorUpdate _ weight) = _
  rw [hv, hf]

/-- **The four-cycle screen does not give convergence, even for strictly
positive factors.** One local, strictly positive, pairwise model passes the
screen with zero rate and has a positive fixed point, while from one positive start the
iterates have least period four, are never fixed, and have a normalized
message on an incident edge with no limit. -/
theorem screen_passes_and_never_settles :
    ScopeLocal graph weight ∧ (∀ a y, 0 < weight a y) ∧
      IsFourCycleFreeNonnegWeighted graph weight ∧ loopCorrectionRate graph = 0 ∧
      (∃ m : BPMessages (Fin 4) (Fin 6) graph Bool,
        ((∀ v a x, 0 < m.varToFactor v a x) ∧ ∀ a v x, 0 < m.factorToVar a v x) ∧
          IsBPFixedPoint m weight) ∧
      ((∀ v a x, 0 < (orbit 0).varToFactor v a x) ∧
        ∀ a v x, 0 < (orbit 0).factorToVar a v x) ∧
      (∀ n, orbit (n + 4) = orbit n) ∧ (∀ n, orbit (n + 2) ≠ orbit n) ∧
      (∀ n, ¬ IsBPFixedPoint (orbit n) weight) ∧
      graph.incidence 0 0 = true ∧
      ∀ L, ¬ Tendsto (fun n => normalizedEntry (orbit n)) atTop (nhds L) :=
  ⟨weight_scopeLocal, weight_pos, screen_passes.1, screen_passes.2,
    ⟨_, constantFixed_pos, constantFixed_fixed⟩, state_pos true true, orbit_period, orbit_two_ne,
    orbit_not_fixed,
    by decide, normalizedEntry_no_limit⟩

end SKEFTHawking.BeliefPropagation.PositiveOscillation
