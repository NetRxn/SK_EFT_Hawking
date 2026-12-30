import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Finite exchange response on stationary sectors

For a joint label, let `g = (qA - qB) / 2`. The transfer from A to B is the drop in
`g` along a path conserving the total. With Gibbs factors `exp (-λ q)`, shifting
`λA = λ - t/2` and `λB = λ + t/2` tilts the initial law by `exp (t g)`.
Thus the affinity is `t = λB - λA`. Each derivative below varies one such coordinate
while holding the transition kernel fixed.

Reversal here transposes transition probabilities. For squared unitary entries this
corresponds to the adjoint experiment. Physical time reversal requires additional
assumptions. All covariances concern amounts transferred in one finite contact.
-/

noncomputable section

namespace SKEFTHawking.QuantumCrooks.FiniteResponse

variable {X : Type*}

/-- Half the difference of the two subsystem charges on a joint state. -/
def imbalance (a b : X → ℝ) (x : X) : ℝ := (a x - b x) / 2

/-- Under total conservation, the imbalance drop equals the gain of B. -/
theorem transfer_eq_gain (a b : X → ℝ) (x y : X) (h : a x + b x = a y + b y) :
    imbalance a b x - imbalance a b y = b y - b x := by
  unfold imbalance
  linarith

/-- Splitting the intensive parameters produces the positive tilt in the imbalance. -/
theorem gibbs_split (a b : X → ℝ) (x : X) (l t : ℝ) :
    Real.exp (-((l - t / 2) * a x + (l + t / 2) * b x)) =
      Real.exp (-(l * (a x + b x))) * Real.exp (t * imbalance a b x) := by
  rw [← Real.exp_add]
  congr 1
  unfold imbalance
  ring

/-- A bistochastic transition from column `x` to row `y`, with equilibrium weights
constant along supported transitions. This allows arbitrary sector masses. -/
structure Contact (X : Type*) [Fintype X] where
  p : X → ℝ
  T : X → X → ℝ
  p_nonneg : ∀ x, 0 ≤ p x
  mass : ∑ x, p x = 1
  nonneg : ∀ y x, 0 ≤ T y x
  row : ∀ y, ∑ x, T y x = 1
  col : ∀ x, ∑ y, T y x = 1
  sector : ∀ x y, T y x ≠ 0 → p x = p y

namespace Contact

variable [Fintype X] (k : Contact X) (g h : X → ℝ)

/-- Algebraic reverse experiment with the same starting law. -/
def rev : Contact X where
  p := k.p
  T x y := k.T y x
  p_nonneg := k.p_nonneg
  mass := k.mass
  nonneg x y := k.nonneg y x
  row := k.col
  col := k.row
  sector x y he := (k.sector y x he).symm

/-- Equilibrium probability of the ordered path from `x` to `y`. -/
def joint (x y : X) : ℝ := k.p x * k.T y x

theorem joint_rev (x y : X) : k.rev.joint y x = k.joint x y := by
  change k.p y * k.T y x = k.p x * k.T y x
  by_cases he : k.T y x = 0
  · simp [he]
  rw [k.sector x y he]

theorem start_marginal (x : X) : ∑ y, k.joint x y = k.p x := by
  simp only [joint, ← Finset.mul_sum, k.col, mul_one]

theorem stationary (y : X) : ∑ x, k.joint x y = k.p y := by
  simp_rw [← k.joint_rev]
  exact k.rev.start_marginal y

/-- Every equilibrium mean transfer vanishes, even for asymmetric transitions. -/
theorem zero_mean : ∑ x, ∑ y, k.joint x y * (g x - g y) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm (f := fun x y ↦ k.joint x y * g y)]
  simp only [← Finset.sum_mul, k.stationary, k.start_marginal]

/-- Transfer times the initial score, identified below as the response of the mean. -/
def response : ℝ := ∑ x, ∑ y, k.joint x y * (g x - g y) * h x

/-- Equilibrium transfer covariance in its zero-mean form. -/
def covariance : ℝ := ∑ x, ∑ y, k.joint x y * (g x - g y) * (h x - h y)

/-- Transpose reciprocity between the forward and reversed experiments. -/
theorem reverse_response : k.rev.response g h = k.response h g := by
  unfold response
  rw [Finset.sum_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← k.zero_mean (fun x ↦ -(g x * h x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [k.joint_rev]
  ring

theorem covariance_eq : k.covariance g h = k.response g h + k.response h g := by
  rw [← k.reverse_response g h]
  unfold covariance response
  rw [Finset.sum_comm (f := fun x y ↦ k.rev.joint x y * (g x - g y) * h x),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [k.joint_rev]
  ring

/-- Symmetric transition probabilities force reciprocal response. -/
theorem response_symmetric (hs : ∀ x y, k.T x y = k.T y x) :
    k.response g h = k.response h g := by
  have hr : k.rev = k := by
    cases k
    simp only [rev, mk.injEq, true_and]
    exact funext fun x ↦ funext fun y ↦ hs y x
  rw [← k.reverse_response g h, hr]

/-- Each reciprocal entry is half the equilibrium transfer covariance. -/
theorem reciprocal (hs : ∀ x y, k.T x y = k.T y x) :
    k.response g h = k.covariance g h / 2 := by
  rw [k.covariance_eq, k.response_symmetric g h hs]
  ring

variable {I : Type*} [Fintype I] (q : I → X → ℝ) (v : I → ℝ)

/-- A weighted sum of charges induces the same weighted sum of covariances. -/
theorem covariance_sum :
    k.covariance (fun x ↦ ∑ i, v i * q i x) h = ∑ i, v i * k.covariance (q i) h := by
  unfold covariance
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i x ↦ ∑ y, v i * (k.joint x y * (q i x - q i y) * (h x - h y)))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Positive semidefiniteness of the symmetric part, tested on every real vector. -/
theorem symmetric_part_nonneg :
    0 ≤ ∑ i, ∑ j, v i * v j *
      ((k.response (q i) (q j) + k.response (q j) (q i)) / 2) := by
  let u := fun x ↦ ∑ i, v i * q i x
  have hp : 0 ≤ k.covariance u u / 2 := by
    apply div_nonneg _ (by norm_num)
    refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (k.p_nonneg x) (k.nonneg y x)) (mul_self_nonneg _)
  refine le_of_le_of_eq hp ?_
  rw [k.covariance_sum u q v, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : k.covariance (q i) u = k.covariance u (q i) := by
    rw [k.covariance_eq, k.covariance_eq, add_comm]
  rw [hc, k.covariance_sum (q i) q v, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [k.covariance_eq]
  ring

/-- Unnormalized weight for a one-coordinate exponential tilt. -/
def weight (x : X) (t : ℝ) : ℝ := k.p x * Real.exp (t * h x)

/-- Partition function relative to equilibrium. -/
def partition (t : ℝ) : ℝ := ∑ x, k.weight h x t

theorem partition_zero : k.partition h 0 = 1 := by
  simp [partition, weight, k.mass]

theorem partition_pos (t : ℝ) : 0 < k.partition h t := by
  have hex : ∃ x, 0 < k.p x := by
    by_contra! hn
    have hn' := Finset.sum_nonpos (s := Finset.univ) (fun x _ ↦ hn x)
    rw [k.mass] at hn'
    norm_num at hn'
  obtain ⟨x, hx⟩ := hex
  exact Finset.sum_pos' (fun y _ ↦ mul_nonneg (k.p_nonneg y) (Real.exp_pos _).le)
    ⟨x, Finset.mem_univ _, mul_pos hx (Real.exp_pos _)⟩

/-- Initial probability after changing the affinity paired with `h`. -/
def prob (x : X) (t : ℝ) : ℝ := k.weight h x t / k.partition h t

theorem prob_nonneg (x : X) (t : ℝ) : 0 ≤ k.prob h x t :=
  div_nonneg (mul_nonneg (k.p_nonneg x) (Real.exp_pos _).le) (k.partition_pos h t).le

theorem prob_sum (t : ℝ) : ∑ x, k.prob h x t = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (k.partition_pos h t).ne'

theorem prob_zero (x : X) : k.prob h x 0 = k.p x := by
  simp [prob, weight, k.partition_zero]

/-- Path exchange for an exponential tilt. Taking `h` to be a linear combination of
imbalances incorporates any finite collection of affinities. -/
theorem path_exchange (x y : X) (t : ℝ) :
    k.prob h x t * k.T y x =
      Real.exp (t * (h x - h y)) * (k.rev.prob h y t * k.rev.T x y) := by
  have he : Real.exp (t * h x) = Real.exp (t * (h x - h y)) * Real.exp (t * h y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change (k.p x * Real.exp (t * h x) / k.partition h t) * k.T y x =
    _ * (k.p y * Real.exp (t * h y) / k.partition h t * k.T y x)
  by_cases hz : k.T y x = 0
  · simp [hz]
  rw [k.sector x y hz, he]
  ring

theorem weight_deriv (x : X) : HasDerivAt (k.weight h x) (k.p x * h x) 0 := by
  simpa using! (((hasDerivAt_id' (0 : ℝ)).mul_const (h x)).exp.const_mul (k.p x))

/-- Differentiating the normalization subtracts the mean score. -/
theorem prob_deriv (x : X) :
    HasDerivAt (k.prob h x) (k.p x * (h x - ∑ y, k.p y * h y)) 0 := by
  have hd : HasDerivAt (k.partition h) (∑ y, k.p y * h y) 0 :=
    HasDerivAt.fun_sum (fun y _ ↦ k.weight_deriv h y)
  have hw : k.weight h x 0 = k.p x := by simp [weight]
  simpa only [k.partition_zero, hw, mul_one, one_pow, div_one, mul_sub] using!
    (k.weight_deriv h x).fun_div hd (k.partition_pos h 0).ne'

/-- Mean transfer of `g` at affinity `t` in coordinate `h`. -/
def mean (t : ℝ) : ℝ := ∑ x, ∑ y, k.prob h x t * k.T y x * (g x - g y)

theorem mean_zero : k.mean g h 0 = 0 := by
  simp only [mean, k.prob_zero]
  exact k.zero_mean g

/-- The derivative of the actual tilted mean equals the equilibrium response entry. -/
theorem mean_deriv : HasDerivAt (k.mean g h) (k.response g h) 0 := by
  let c := ∑ y, k.p y * h y
  have he : k.response g h = ∑ x, ∑ y, k.p x * (h x - c) * k.T y x * (g x - g y) := by
    calc
      _ = k.response g h - (∑ x, ∑ y, k.joint x y * (g x - g y)) * c := by
        rw [k.zero_mean, zero_mul, sub_zero]
      _ = _ := by
        simp only [response, joint, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        ring
  rw [he]
  exact HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun y _ ↦
    ((k.prob_deriv h x).mul_const (k.T y x)).mul_const (g x - g y)

end Contact

/-! ## Two charges on nine product labels

Subsystem A carries the indicators of labels 1 and 2. Subsystem B carries their
negatives. The matching pairs have zero total for each charge. Only these three
pairs can move, while the other six pairs retain their full equilibrium mass.
-/

namespace Controls

abbrev Label := Fin 3 × Fin 3

/-- The uniform initial law and a deterministic permutation of the product labels. -/
def contact (σ : Equiv.Perm Label) : Contact Label where
  p _ := 1 / 9
  T y x := if σ x = y then 1 else 0
  p_nonneg _ := by norm_num
  mass := by norm_num [Label, Fintype.card_prod]
  nonneg _ _ := by split <;> norm_num
  row y := by simp [← σ.eq_symm_apply]
  col x := by simp
  sector _ _ _ := rfl

/-- Lift a subsystem charge to the imbalance against its negative on B. -/
def score (a : Fin 3 → ℝ) : Label → ℝ := imbalance (fun x ↦ a x.1) (fun x ↦ -a x.2)

def first : Label → ℝ := score (fun i ↦ if i = 1 then 1 else 0)
def second : Label → ℝ := score (fun i ↦ if i = 2 then 1 else 0)

/-- Matching pairs cycle from 0 to 1 to 2 to 0. -/
def cycle : Equiv.Perm Label :=
  (Equiv.swap (1, 1) (2, 2)).trans (Equiv.swap (0, 0) (1, 1))

/-- The involutive contact swaps just the last two matching pairs. -/
def swap : Equiv.Perm Label := Equiv.swap (1, 1) (2, 2)

/-- Each permutation preserves every charge total of the indicated form. -/
theorem conserves (σ : Equiv.Perm Label) (hs : σ = cycle ∨ σ = swap)
    (a : Fin 3 → ℝ) (x y : Label) (he : (contact σ).T y x ≠ 0) :
    a y.1 - a y.2 = a x.1 - a x.2 := by
  have he' : σ x = y := by
    by_contra hn
    simp [contact, hn] at he
  subst y
  have hm : ∀ z : Label, σ z = z ∨ (z.1 = z.2 ∧ (σ z).1 = (σ z).2) := by
    rcases hs with rfl | rfl <;> decide
  rcases hm x with hf | ⟨ha, hb⟩
  · rw [hf]
  rw [ha, hb, sub_self, sub_self]

theorem swap_symmetric (x y : Label) : (contact swap).T x y = (contact swap).T y x := by
  simp only [contact, swap, Equiv.swap_apply_eq_iff (z := y), eq_comm (a := y)]
  rfl

/-- Eliminate the deterministic final measurement before evaluating the initial sum. -/
theorem permutation_response (σ : Equiv.Perm Label) (g h : Label → ℝ) :
    (contact σ).response g h = ∑ x, 1 / 9 * (g x - g (σ x)) * h x := by
  unfold Contact.response
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (σ x)]
  · simp [Contact.joint, contact]
  · intro y _ hn
    simp [Contact.joint, contact, Ne.symm hn]
  · simp

/-- The six fixed off-diagonal labels contribute zero transfer. -/
theorem three_terms (σ : Equiv.Perm Label) (hs : σ = cycle ∨ σ = swap)
    (g h : Label → ℝ) :
    (contact σ).response g h =
      ∑ i : Fin 3, 1 / 9 * (g (i, i) - g (σ (i, i))) * h (i, i) := by
  rw [permutation_response, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · intro j _ hn
    have hf : ∀ a b : Fin 3, b ≠ a → σ (a, b) = (a, b) := by
      rcases hs with rfl | rfl <;> decide
    simp [hf i j hn]
  · simp

/-- The cycle samples the initial score before each of its three steps. -/
theorem cycle_formula (a b : Fin 3 → ℝ) :
    (contact cycle).response (score a) (score b) =
      ((a 0 - a 1) * b 0 + (a 1 - a 2) * b 1 + (a 2 - a 0) * b 2) / 9 := by
  rw [three_terms cycle (Or.inl rfl), Fin.sum_univ_three]
  rw [show cycle (0, 0) = (1, 1) by decide, show cycle (1, 1) = (2, 2) by decide,
    show cycle (2, 2) = (0, 0) by decide]
  simp only [score, imbalance]
  ring

theorem swap_formula (a b : Fin 3 → ℝ) :
    (contact swap).response (score a) (score b) =
      (a 1 - a 2) * (b 1 - b 2) / 9 := by
  rw [three_terms swap (Or.inr rfl), Fin.sum_univ_three]
  rw [show swap (0, 0) = (0, 0) by decide, show swap (1, 1) = (2, 2) by decide,
    show swap (2, 2) = (1, 1) by decide]
  simp only [score, imbalance]
  ring

/-- The cycle violates forward reciprocity. -/
theorem cycle_entries :
    (contact cycle).response first first = 1 / 9 ∧
    (contact cycle).response first second = 0 ∧
    (contact cycle).response second first = -(1 / 9) ∧
    (contact cycle).response second second = 1 / 9 := by
  norm_num [first, second, cycle_formula]

/-- Both cross entries survive in the reciprocal contact. -/
theorem swap_entries :
    (contact swap).response first first = 1 / 9 ∧
    (contact swap).response first second = -(1 / 9) ∧
    (contact swap).response second first = -(1 / 9) ∧
    (contact swap).response second second = 1 / 9 := by
  norm_num [first, second, swap_formula]

/-- Reversing the cycle turns the zero forward cross derivative into a nonzero one. -/
theorem cycle_reverse :
    HasDerivAt ((contact cycle).rev.mean first second) (-(1 / 9)) 0 ∧
    (contact cycle).covariance first second = -(1 / 9) := by
  obtain ⟨_, h₁₂, h₂₁, _⟩ := cycle_entries
  constructor
  · rw [← h₂₁, ← Contact.reverse_response]
    exact Contact.mean_deriv _ _ _
  rw [Contact.covariance_eq, h₁₂, h₂₁, zero_add]

/-- The swap's cross covariance is twice its nonzero cross derivative. -/
theorem swap_cross :
    HasDerivAt ((contact swap).mean first second) (-(1 / 9)) 0 ∧
    (contact swap).covariance first second = -(2 / 9) := by
  have he := swap_entries.2.1
  constructor
  · rw [← he]
    exact Contact.mean_deriv _ _ _
  have hc := (contact swap).reciprocal first second swap_symmetric
  linarith

end Controls

end SKEFTHawking.QuantumCrooks.FiniteResponse
