import SKEFTHawking.BeliefPropagation

/-!
# Exact middle marginal on a binary path

For a path with pair weights `L(l,b)` and `R(b,r)`, the middle marginal
sums the full joint over both endpoints. Starting with unit messages, one
synchronous `bpUpdate` sums each pair weight over the unused binary endpoint
as well. Each incoming message therefore carries a factor of two, which
cancels when the product of the messages is normalized.

`Probability.normalized_variableBelief_eq_global_marginal` covers every vertex
of this path but guarantees it only from the fifth sweep on. From unit messages,
the middle vertex needs one.
-/

namespace SKEFTHawking.BeliefPropagation.BinaryPath

noncomputable section

/-- Binary pair tables use the path order (left, middle) and (middle, right). -/
abbrev PairTable := Bool → Bool → ℝ

/-- Factor `false` joins vertices 0 and 1. Factor `true` joins 1 and 2. -/
def graph : FactorGraph (Fin 3) Bool where
  incidence
    | false, v => decide (v ≠ 2)
    | true, v => decide (v ≠ 0)

/-- Lift scope-local pair tables to the global-assignment API of `bpUpdate`. -/
def factors (L R : PairTable) : Bool → (Fin 3 → Bool) → ℝ
  | false, y => L (y 0) (y 1)
  | true, y => R (y 1) (y 2)

/-- Both directions start with the constant cavity weight one. -/
def unitMessages : BPMessages (Fin 3) Bool graph Bool where
  varToFactor _ _ _ := 1
  factorToVar _ _ _ := 1

/-- Sum of the joint weight at all eight global assignments. -/
def partition (L R : PairTable) : ℝ :=
  ∑ y : Fin 3 → Bool, factors L R false y * factors L R true y

/-- Joint mass of the event that the middle vertex is in state `b`. -/
def middleMass (L R : PairTable) (b : Bool) : ℝ :=
  ∑ y ∈ (Finset.univ : Finset (Fin 3 → Bool)).filter (fun y => y 1 = b),
    factors L R false y * factors L R true y

private def assignmentEquiv : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) where
  toFun t := ![t.2.1, t.1, t.2.2]
  invFun y := (y 1, y 0, y 2)
  left_inv _ := rfl
  right_inv y := by funext i; fin_cases i <;> rfl

private theorem sum_assignments (f : (Fin 3 → Bool) → ℝ) :
    ∑ y, f y = ∑ b : Bool, ∑ l : Bool, ∑ r : Bool, f ![l, b, r] := by
  rw [← assignmentEquiv.sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem sum_at_middle (b : Bool) (f : (Fin 3 → Bool) → ℝ) :
    ∑ y ∈ (Finset.univ : Finset (Fin 3 → Bool)).filter (fun y => y 1 = b), f y =
      ∑ l : Bool, ∑ r : Bool, f ![l, b, r] := by
  rw [Finset.sum_filter, sum_assignments]
  cases b <;> simp

/-- Summing out the two endpoint states separates the pair tables. -/
theorem middleMass_eq (L R : PairTable) (b : Bool) :
    middleMass L R b = (∑ l, L l b) * (∑ r, R b r) := by
  rw [middleMass, sum_at_middle]
  simp [factors]
  ring

/-- The two middle-state events exhaust the global assignment space. -/
theorem partition_eq_sum (L R : PairTable) :
    partition L R = ∑ b, middleMass L R b := by
  simp only [partition, sum_assignments, middleMass, sum_at_middle]

/-- Each factor-to-middle message includes two copies of its scoped sum. -/
theorem messages_after_one_sweep (L R : PairTable) (b : Bool) :
    (bpUpdate unitMessages (factors L R)).factorToVar false 1 b = 2 * ∑ l, L l b ∧
    (bpUpdate unitMessages (factors L R)).factorToVar true 1 b = 2 * ∑ r, R b r := by
  constructor <;>
    simp [bpUpdate, bpFactorUpdate, unitMessages, sum_at_middle, factors] <;>
    ring

/-- The product of the two incoming messages is four times the joint event mass. -/
theorem belief_after_one_sweep (L R : PairTable) (b : Bool) :
    variableBelief (bpUpdate unitMessages (factors L R)) 1 b = 4 * middleMass L R b := by
  have hinc : incidentFactors graph 1 = Finset.univ := by decide
  obtain ⟨hl, hr⟩ := messages_after_one_sweep L R b
  rw [variableBelief, hinc, Fintype.prod_bool, hl, hr, middleMass_eq]
  ring

/-- The total middle belief carries the same multiplicity as each state. -/
theorem total_belief_after_one_sweep (L R : PairTable) :
    (∑ b, variableBelief (bpUpdate unitMessages (factors L R)) 1 b) = 4 * partition L R := by
  simp only [belief_after_one_sweep, Finset.mul_sum, partition_eq_sum]

/-- For nonnegative pair tables and a positive joint partition, the normalized
middle belief after one synchronous sweep gives the exact event probability. -/
theorem normalized_middle_marginal (L R : PairTable) (hL : ∀ l b, 0 ≤ L l b)
    (hR : ∀ b r, 0 ≤ R b r) (hZ : 0 < partition L R) :
    let belief := variableBelief (bpUpdate unitMessages (factors L R)) 1
    (∀ b, 0 ≤ belief b / (∑ s, belief s)) ∧
    IsNormalizedAt (fun b => belief b / (∑ s, belief s)) ∧
    ∀ b, belief b / (∑ s, belief s) = middleMass L R b / partition L R := by
  dsimp only
  have hsum := total_belief_after_one_sweep L R
  have hpos : 0 < 4 * partition L R := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro b
    rw [hsum, belief_after_one_sweep, middleMass_eq]
    exact div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (Finset.sum_nonneg fun l _ => hL l b)
        (Finset.sum_nonneg fun r _ => hR b r))) hpos.le
  · rw [IsNormalizedAt, ← Finset.sum_div, hsum, div_self (ne_of_gt hpos)]
  · intro b
    rw [hsum, belief_after_one_sweep]
    field_simp [hZ.ne']

/-- Zero partition prevents any scalar rescaling from producing a probability law. -/
theorem no_normalization_of_zero_partition (L R : PairTable) (hZ : partition L R = 0) :
    ¬ ∃ c : ℝ, IsNormalizedAt
      (fun b => c * variableBelief (bpUpdate unitMessages (factors L R)) 1 b) := by
  rintro ⟨c, hc⟩
  simp only [IsNormalizedAt, ← Finset.mul_sum, total_belief_after_one_sweep,
    hZ, mul_zero, zero_ne_one] at hc

/-- Left D7 pilot table, indexed in false/true order. -/
def pilotLeft : PairTable
  | false, false => 2
  | true, true => 3
  | _, _ => 1

/-- Right D7 pilot table, indexed in false/true order. -/
def pilotRight : PairTable
  | false, false => 4
  | false, true => 1
  | true, false => 2
  | true, true => 5

/-- Full enumeration and one synchronous sweep on the D7 pilot. -/
theorem pilot_masses :
    middleMass pilotLeft pilotRight false = 15 ∧ middleMass pilotLeft pilotRight true = 28 ∧
    partition pilotLeft pilotRight = 43 ∧
    variableBelief (bpUpdate unitMessages (factors pilotLeft pilotRight)) 1 false = 60 ∧
    variableBelief (bpUpdate unitMessages (factors pilotLeft pilotRight)) 1 true = 112 := by
  norm_num [belief_after_one_sweep, partition_eq_sum, middleMass_eq, Fintype.sum_bool,
    pilotLeft, pilotRight]

end

end SKEFTHawking.BeliefPropagation.BinaryPath
