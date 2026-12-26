import SKEFTHawking.BeliefPropagation

/-!
# A fixed point with an inexact pair marginal

On a binary triangle every edge gives equal bits twice the weight of unequal
bits. Dividing each pair table by six makes unit messages a fixed point of the
repository's synchronous update, even at nonincident coordinates. The joint
and factor-belief pair probabilities still disagree. By symmetry the
single-variable beliefs are exact here, since both are uniform. The failure
shown is for pair marginals only.
-/

namespace SKEFTHawking.BeliefPropagation.BinaryTriangle

noncomputable section

/-- The three factors follow the edges 01, 12 and 20. -/
def endpoints : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (2, 0)]

def graph : FactorGraph (Fin 3) (Fin 3) where
  incidence a v := decide (v = (endpoints a).1 ∨ v = (endpoints a).2)

/-- Positive pair potential scaled for the global-assignment sum in `bpFactorUpdate`. -/
def weight (a : Fin 3) (y : Fin 3 → Bool) : ℝ :=
  if y (endpoints a).1 = y (endpoints a).2 then 2 / 6 else 1 / 6

theorem weight_pos (a : Fin 3) (y : Fin 3 → Bool) : 0 < weight a y := by
  unfold weight
  split <;> norm_num

def unitMessages : BPMessages (Fin 3) (Fin 3) graph Bool where
  varToFactor _ _ _ := 1
  factorToVar _ _ _ := 1

private theorem sum_assignments (f : (Fin 3 → Bool) → ℝ) :
    ∑ y, f y = ∑ l : Bool, ∑ b : Bool, ∑ r : Bool, f ![l, b, r] := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2]
      invFun := fun y => (y 0, y 1, y 2)
      left_inv := fun _ => rfl
      right_inv := fun y => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem triple_last {α : Type*} (x y z : α) : ![x, y, z] (2 : Fin 3) = z := rfl

/-- All nine ordered factor/variable coordinates are fixed in both directions. -/
theorem unitMessages_fixed : IsBPFixedPoint unitMessages weight := by
  have hv : bpVariableUpdate unitMessages = unitMessages.varToFactor := by
    funext v a x
    simp [bpVariableUpdate, unitMessages]
  have hf : bpFactorUpdate unitMessages weight = unitMessages.factorToVar := by
    funext a v x
    simp only [bpFactorUpdate, unitMessages, Finset.prod_const_one, mul_one,
      Finset.sum_filter, sum_assignments]
    fin_cases a <;> fin_cases v <;> cases x <;> norm_num [weight, endpoints, triple_last]
  change BPMessages.mk (bpVariableUpdate unitMessages) (bpFactorUpdate unitMessages weight) = _
  rw [hv, hf]

/-- Push a global weight onto edge 01 by summing over the third bit. -/
def edgeMass (f : (Fin 3 → Bool) → ℝ) (l b : Bool) : ℝ :=
  ∑ r : Bool, f ![l, b, r]

/-- The pair event is normalized against the full global weight. -/
def edgeProbability (f : (Fin 3 → Bool) → ℝ) (l b : Bool) : ℝ :=
  edgeMass f l b / ∑ y, f y

/-- Joint weight from all three interactions. -/
def joint (y : Fin 3 → Bool) : ℝ := ∏ a, weight a y

/-- The positive joint partition is the total unscaled weight 28 divided by 6³. -/
theorem partition_eq : (∑ y, joint y) = 7 / 54 := by
  rw [sum_assignments]
  norm_num [joint, Fin.prod_univ_three, weight, endpoints, triple_last]

/-- Every normalized joint pair entry on edge 01, computed by full enumeration. -/
theorem joint_pair_probability (l b : Bool) :
    edgeProbability joint l b = if l = b then 5 / 14 else 1 / 7 := by
  rw [edgeProbability, partition_eq]
  cases l <;> cases b <;>
    norm_num [edgeMass, joint, Fin.prod_univ_three, weight, endpoints, triple_last]

/-- Normalized pair probabilities on edge 01 from the repository's factor belief
at the unit fixed point. They differ from `joint_pair_probability`. -/
theorem fixed_point_pair_probability (l b : Bool) :
    edgeProbability (factorBelief unitMessages weight 0) l b =
      if l = b then 1 / 3 else 1 / 6 := by
  cases l <;> cases b <;>
    norm_num [edgeProbability, edgeMass, sum_assignments, factorBelief, unitMessages,
      weight, endpoints]

/-- A literal BP fixed point and a positive partition coexist with an incorrect
pair belief at every one of the four entries of edge 01. -/
theorem fixed_point_inexact :
    IsBPFixedPoint unitMessages weight ∧ 0 < ∑ y, joint y ∧
    ∀ l b, edgeProbability (factorBelief unitMessages weight 0) l b ≠
      edgeProbability joint l b := by
  refine ⟨unitMessages_fixed, by rw [partition_eq]; norm_num, ?_⟩
  intro l b
  rw [fixed_point_pair_probability, joint_pair_probability]
  split <;> norm_num

end

end SKEFTHawking.BeliefPropagation.BinaryTriangle
