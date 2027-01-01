import SKEFTHawking.BetheStationary

/-!
# The loop expansion of the partition function around a belief propagation fixed point

For a factor graph with positive factors on binary variables and a positive fixed point of belief
propagation with normalized beliefs `b_v`, `b_a`, the partition function is

  `Z = Z_B * (1 + ∑ C, K(C))`,

where `Z_B` is the Bethe value and `C` runs over the generalised loops: the nonempty sets of edges
of the factor graph in which no variable and no factor has degree one. With the normalized spin
`φ_v = (x_v - m_v) / σ_v`,

  `K(C) = (∏ v, E_{b_v}[φ_v ^ d_v(C)]) * ∏ a, E_{b_a}[∏_{v ∈ C a} φ_v]`.

Proof: at a fixed point the joint weight is `Z_B ∏ b_v ∏ (b_a / ∏_{v ∈ a} b_v)`. Each quotient is
expanded in products of the orthonormal functions `1, φ_v`, and the terms with a variable or a
factor of degree one vanish because `b_a` has the marginals `b_v`.

## Main results

* `jointWeight_eq`: the weight in terms of the beliefs, for every finite alphabet.
* `partition_eq_loop_sum`: the loop expansion. Factors of any arity are allowed.
* `generalizedLoops_eq_empty`, `partition_eq_of_acyclic`: a forest has no generalised loop, so the
  Bethe value is exact. `exists_fixedPoint_of_acyclic` gives the fixed point.
* `partition_eq_of_ring`: on a cycle `Z = Z_B (1 + ∏ edge correlations)`. `scopeMoment_pair` is the
  formula for the correlation coefficient.
* `bethe_le_partition`: in an attractive pairwise model `Z_B ≤ Z` at every positive fixed point in
  which the means of all variables have the same sign, zero included.
* `abs_partition_div_sub_one_le`: if all joint moments of at least two spins within one factor are
  at most `κ` in absolute value, and each variable has mean zero or at most two factors, then
  `|Z / Z_B - 1| ≤ ∑ C, κ ^ |C|`, with `|C|` the number of factors used (`loopSize`).
  `theta_exceeds_bound` shows that the condition on the variables cannot be dropped.
* `triangle_loop_expansion`, `triangle_attractive`: the binary triangle with numbers.

## Scope

The results are standard: M. Chertkov and V. Y. Chernyak, J. Stat. Mech. P06009 (2006);
E. B. Sudderth, M. J. Wainwright and A. S. Willsky, NIPS (2007), also for attractive models.
N. Ruozzi, NIPS (2012), proves `Z_B ≤ Z` for attractive models without a condition on the means;
that is not proved here. No novelty is claimed.

`Z_B` is `exp (logZBLocal ..)`, with each factor belief summed over its own scope. A set of edges is
given by a subset `C a` of the scope of each factor `a`. The library's factor beliefs are functions
of all variables; for the joint moments this makes no difference.
-/

namespace SKEFTHawking.BeliefPropagation.LoopExpansion

open Finset Probability BetheStationary

/-! ## The normalized spin of a law on two states -/

section spin

/-- Mean of the spin under a law on two states. -/
noncomputable def spinMean (p : Bool → ℝ) : ℝ := ∑ x, p x * spin x

/-- The normalized spin `(x - m) / σ` with `m` the mean and `σ ^ 2 = 1 - m ^ 2` the variance. -/
noncomputable def normSpin (p : Bool → ℝ) (x : Bool) : ℝ :=
  (spin x - spinMean p) / √(1 - spinMean p ^ 2)

/-- The `k`-th moment of the normalized spin. -/
noncomputable def spinMoment (p : Bool → ℝ) (k : ℕ) : ℝ := ∑ x, p x * normSpin p x ^ k

variable {p : Bool → ℝ}

/-- The variance of the spin is `4 p(+) p(-)`. -/
theorem one_sub_spinMean_sq (h1 : ∑ x, p x = 1) :
    1 - spinMean p ^ 2 = 4 * (p true * p false) := by
  rw [Fintype.sum_bool] at h1
  have h : p false = 1 - p true := by linarith
  simp only [spinMean, Fintype.sum_bool, spin, ite_true, Bool.false_eq_true, ite_false, h]
  ring

/-- Deviation of the spin from its mean. -/
theorem spin_sub_spinMean (h1 : ∑ x, p x = 1) (x : Bool) :
    spin x - spinMean p = 2 * spin x * p (!x) := by
  rw [Fintype.sum_bool] at h1
  have h : p false = 1 - p true := by linarith
  cases x <;> simp only [spinMean, Fintype.sum_bool, spin, ite_true, Bool.false_eq_true, ite_false,
    h, Bool.not_true, Bool.not_false] <;> ring

/-- The normalized spin in terms of the probabilities. -/
theorem normSpin_eq (h1 : ∑ x, p x = 1) (x : Bool) :
    normSpin p x = 2 * spin x * p (!x) / √(1 - spinMean p ^ 2) := by
  rw [normSpin, spin_sub_spinMean h1]

/-- The standard deviation of a spin of positive probabilities is positive. -/
theorem sqrt_variance_pos (hp : ∀ x, 0 < p x) (h1 : ∑ x, p x = 1) :
    0 < √(1 - spinMean p ^ 2) := by
  rw [one_sub_spinMean_sq h1]
  exact Real.sqrt_pos.2 (mul_pos (by norm_num) (mul_pos (hp _) (hp _)))

/-- **Completeness of `1` and the normalized spin** in the functions on two states:
`1 + φ(x) φ(z) = δ_xz / p(x)`. -/
theorem one_add_normSpin_mul (hp : ∀ x, 0 < p x) (h1 : ∑ x, p x = 1) (x z : Bool) :
    1 + normSpin p x * normSpin p z = if x = z then (p x)⁻¹ else 0 := by
  have ht := hp true
  have hf := hp false
  have hv : 0 ≤ 1 - spinMean p ^ 2 := (Real.sqrt_pos.1 (sqrt_variance_pos hp h1)).le
  rw [normSpin, normSpin, div_mul_div_comm, Real.mul_self_sqrt hv, one_sub_spinMean_sq h1,
    spin_sub_spinMean h1, spin_sub_spinMean h1]
  rw [Fintype.sum_bool] at h1
  cases x <;> cases z <;> simp [spin] <;> field_simp <;> linarith

/-- The zeroth moment is `1`. -/
theorem spinMoment_zero (h1 : ∑ x, p x = 1) : spinMoment p 0 = 1 := by simpa [spinMoment] using h1

/-- The normalized spin has mean `0`. -/
theorem spinMoment_one (h1 : ∑ x, p x = 1) : spinMoment p 1 = 0 := by
  simp only [spinMoment, normSpin_eq h1, pow_one, Fintype.sum_bool, spin, ite_true,
    Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false]
  ring

/-- The normalized spin has variance `1`. -/
theorem spinMoment_two (hp : ∀ x, 0 < p x) (h1 : ∑ x, p x = 1) : spinMoment p 2 = 1 := by
  have h : ∀ x, p x * normSpin p x ^ 2 = 1 - p x := fun x => by
    have := one_add_normSpin_mul hp h1 x x
    rw [ite_eq_left rfl, ← sq] at this
    rw [show normSpin p x ^ 2 = (p x)⁻¹ - 1 by linarith, mul_sub, mul_inv_cancel₀ (hp x).ne',
      mul_one]
  simp only [spinMoment, h]
  rw [Fintype.sum_bool] at h1 ⊢
  linarith

/-- Exchanging the two states changes the sign of the odd moments. -/
theorem spinMoment_flip (p : Bool → ℝ) (k : ℕ) :
    spinMoment (fun x => p (!x)) k = (-1) ^ k * spinMoment p k := by
  have h0 : spinMean (fun x => p (!x)) = -spinMean p := by
    simp [spinMean, spin]
  have h : ∀ x, normSpin (fun x => p (!x)) x = -normSpin p (!x) := fun x => by
    rw [normSpin, normSpin, h0, neg_sq, ← neg_div]
    congr 1
    cases x <;> simp [spin] <;> ring
  simp only [spinMoment, h, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  rw [neg_pow, neg_pow (normSpin p true)]
  ring

/-- All moments of the normalized spin are nonnegative if the mean is at most `0`. -/
theorem spinMoment_nonneg (hp : ∀ x, 0 < p x) (h1 : ∑ x, p x = 1) (hm : spinMean p ≤ 0) (k : ℕ) :
    0 ≤ spinMoment p k := by
  have ht := hp true
  have hf := hp false
  have hle : p true ≤ p false := by
    simp [spinMean, spin] at hm; linarith
  rcases k with _ | k
  · rw [spinMoment_zero h1]; exact zero_le_one
  have e : spinMoment p (k + 1) = (p true * (2 * p false) ^ (k + 1) +
      p false * (-(2 * p true)) ^ (k + 1)) / √(1 - spinMean p ^ 2) ^ (k + 1) := by
    simp only [spinMoment, normSpin_eq h1, Fintype.sum_bool, spin, ite_true, Bool.false_eq_true,
      ite_false, Bool.not_true, Bool.not_false, div_pow]
    rw [show 2 * (1 : ℝ) * p false = 2 * p false by ring,
      show 2 * (-1 : ℝ) * p true = -(2 * p true) by ring]
    ring
  rw [e]
  refine div_nonneg ?_ (by positivity)
  have h2 : -(2 * p true) ^ (k + 1) ≤ (-(2 * p true)) ^ (k + 1) := by
    have := neg_abs_le ((-(2 * p true)) ^ (k + 1))
    rwa [abs_pow, abs_neg, abs_of_pos (by positivity)] at this
  have h3 : (2 * p true) ^ k ≤ (2 * p false) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  have h4 := mul_le_mul_of_nonneg_left h2 hf.le
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * (p true * p false) by positivity)
  rw [pow_succ] at h4 ⊢
  nlinarith

/-- The moments of the normalized spin of mean `0` are at most `1` in absolute value. -/
theorem abs_spinMoment_le_one (hp : ∀ x, 0 < p x) (h1 : ∑ x, p x = 1) (hm : spinMean p = 0)
    (k : ℕ) : |spinMoment p k| ≤ 1 := by
  have h : ∀ x, |normSpin p x| = 1 := fun x => by
    cases x <;> simp [normSpin, hm, spin]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp only [abs_mul, abs_pow, h, one_pow, mul_one, abs_of_pos (hp _), h1]

end spin

/-! ## Expansion in products of normalized spins -/

section expansion
variable {ν : Type*} [Fintype ν] [DecidableEq ν] {p : ν → Bool → ℝ}

/-- The joint moment `∑ y, B y ∏_{v ∈ T} φ_v(y_v)` of the normalized spins on `T` under `B`. -/
noncomputable def scopeMoment (p : ν → Bool → ℝ) (B : (ν → Bool) → ℝ) (T : Finset ν) : ℝ :=
  ∑ y, B y * ∏ v ∈ T, normSpin (p v) (y v)

/-- **Expansion of one factor.** The sum of the joint moments times the products of normalized spins
over all subsets of `S` is the marginal of `B` on `S` divided by the product of the one-variable
laws. -/
theorem sum_scopeMoment_mul (hp : ∀ v x, 0 < p v x) (h1 : ∀ v, ∑ x, p v x = 1)
    (B : (ν → Bool) → ℝ) (S : Finset ν) (y : ν → Bool) :
    ∑ T ∈ S.powerset, scopeMoment p B T * ∏ v ∈ T, normSpin (p v) (y v) =
      (∑ z : ν → Bool with ∀ v ∈ S, z v = y v, B z) / ∏ v ∈ S, p v (y v) := by
  have hk : ∀ z : ν → Bool, ∑ T ∈ S.powerset, (∏ v ∈ T, normSpin (p v) (z v)) *
      ∏ v ∈ T, normSpin (p v) (y v) =
        if ∀ v ∈ S, z v = y v then (∏ v ∈ S, p v (y v))⁻¹ else 0 := by
    intro z
    simp only [← prod_mul_distrib]
    rw [← prod_one_add,
      prod_congr rfl fun v _ => one_add_normSpin_mul (hp v) (h1 v) (z v) (y v)]
    split_ifs with h
    · rw [← prod_inv_distrib]
      exact prod_congr rfl fun v hv => by rw [ite_eq_left (h v hv), h v hv]
    · push Not at h
      obtain ⟨v, hv, hne⟩ := h
      exact prod_eq_zero hv (ite_eq_right hne)
  simp only [scopeMoment, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, hk]
  rw [sum_filter, sum_div]
  refine sum_congr rfl fun z _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

/-- Number of factors whose chosen subset contains `v`: the degree of `v` in the sub-edge set
`C`. -/
def loopDegree {α : Type*} [Fintype α] (C : α → Finset ν) (v : ν) : ℕ := #{a | v ∈ C a}

/-- **Expansion of the product.** The mean of a product of expansions in normalized spins under the
product of the one-variable laws. -/
theorem sum_prod_expansion {α : Type*} [Fintype α] [DecidableEq α] (p : ν → Bool → ℝ)
    (S : α → Finset ν) (M : α → Finset ν → ℝ) :
    ∑ y : ν → Bool, (∏ v, p v (y v)) *
        ∏ a, ∑ T ∈ (S a).powerset, M a T * ∏ v ∈ T, normSpin (p v) (y v) =
      ∑ C ∈ Fintype.piFinset fun a => (S a).powerset,
        (∏ v, spinMoment (p v) (loopDegree C v)) * ∏ a, M a (C a) := by
  simp only [prod_univ_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun C _ => ?_
  have hs : ∀ y : ν → Bool, ∏ a, ∏ v ∈ C a, normSpin (p v) (y v) =
      ∏ v, normSpin (p v) (y v) ^ loopDegree C v := by
    intro y
    rw [prod_comm' (t' := univ) (s' := fun v => univ.filter fun a => v ∈ C a) (by simp)]
    exact prod_congr rfl fun v _ => prod_const _
  have hm : ∏ v, spinMoment (p v) (loopDegree C v) =
      ∑ y : ν → Bool, ∏ v, p v (y v) * normSpin (p v) (y v) ^ loopDegree C v := by
    unfold spinMoment
    rw [prod_univ_sum, Fintype.piFinset_univ]
  rw [hm, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib, hs]
  ring

end expansion

/-! ## The fixed point as a reparametrization -/

section reparam
variable {ν α : Type*} [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α]
  {G : FactorGraph ν α}

/-- The Bethe value as a product of the totals of the beliefs. -/
theorem exp_logZB_eq_prod {X : Type*} [Fintype X] [Nonempty X] {m : BPMessages ν α G X}
    {f : α → (ν → X) → ℝ} (hf : ∀ a y, 0 < f a y) (hm : PosOn m) :
    Real.exp (logZB m f) = (∏ a, factorZ m f a) * (∏ v, variableZ m v) /
      ∏ v, ∏ a ∈ incidentFactors G v, edgeZ m v a := by
  unfold logZB
  rw [Real.exp_sub, Real.exp_add, Real.exp_sum, Real.exp_sum, Real.exp_sum]
  congr 1
  · congr 1
    · exact prod_congr rfl fun a _ => Real.exp_log (factorZ_pos hf hm a)
    · exact prod_congr rfl fun v _ => Real.exp_log (variableZ_pos hm v)
  · refine prod_congr rfl fun v _ => ?_
    rw [Real.exp_sum]
    exact prod_congr rfl fun a ha => Real.exp_log (edgeZ_pos hm (mem_incident.1 ha))

/-- **The weight in terms of the beliefs.** At a fixed point the joint weight is the Bethe value
times the product of the variable beliefs times, for each factor, its belief divided by the product
of its variable beliefs. This holds for every finite alphabet. -/
theorem jointWeight_eq {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {m : BPMessages ν α G X} {f : α → (ν → X) → ℝ} (hf : ∀ a y, 0 < f a y) (hm : PosOn m)
    (h : IsScaledFixedPoint m f) (y : ν → X) :
    jointWeight f y = Real.exp (logZB m f) * ((∏ v, normVariableBelief m v (y v)) *
      ∏ a, normFactorBelief m f a y / ∏ v ∈ factorScope G a, normVariableBelief m v (y v)) := by
  have hA := factorZ_pos hf hm
  have hV := variableZ_pos hm
  have hb := normVariableBelief_pos hm
  have h1 : ∀ a, f a y = factorZ m f a *
      (normFactorBelief m f a y / ∏ v ∈ factorScope G a, normVariableBelief m v (y v)) *
        ∏ v ∈ factorScope G a, m.factorToVar a v (y v) / edgeZ m v a := by
    intro a
    have hq : ∏ v ∈ factorScope G a, m.factorToVar a v (y v) / edgeZ m v a =
        (∏ v ∈ factorScope G a, normVariableBelief m v (y v)) /
          ∏ v ∈ factorScope G a, m.varToFactor v a (y v) := by
      rw [← prod_div_distrib]
      refine prod_congr rfl fun v hv => ?_
      have hi := mem_scope.1 hv
      have h0 := hm v a hi (y v)
      rw [((isScaledFixedPoint_iff_marginals hf hm).1 h v a hi (y v)).2, edgeBelief]
      field_simp [h0.1.ne', h0.2.ne', (edgeZ_pos hm hi).ne']
    have hB : normFactorBelief m f a y = f a y *
        (∏ v ∈ factorScope G a, m.varToFactor v a (y v)) / factorZ m f a := rfl
    have hP : 0 < ∏ v ∈ factorScope G a, m.varToFactor v a (y v) :=
      prod_pos fun v hv => (hm v a (mem_scope.1 hv) _).1
    have hQ : 0 < ∏ v ∈ factorScope G a, normVariableBelief m v (y v) :=
      prod_pos fun v _ => hb v _
    rw [hq, hB]
    field_simp [(hA a).ne']
  have h2 : ∏ a, ∏ v ∈ factorScope G a, m.factorToVar a v (y v) / edgeZ m v a =
      (∏ v, variableZ m v) * (∏ v, normVariableBelief m v (y v)) /
        ∏ v, ∏ a ∈ incidentFactors G v, edgeZ m v a := by
    rw [prod_comm' (t' := univ) (s' := fun v => incidentFactors G v)
      (by simp [mem_scope, mem_incident]), ← prod_mul_distrib, ← prod_div_distrib]
    refine prod_congr rfl fun v _ => ?_
    rw [prod_div_distrib, normVariableBelief, mul_div_cancel₀ _ (hV v).ne', variableBelief]
  rw [jointWeight, prod_congr rfl fun a _ => h1 a, prod_mul_distrib, prod_mul_distrib, h2,
    exp_logZB_eq_prod hf hm]
  ring

variable {m : BPMessages ν α G Bool} {f : α → (ν → Bool) → ℝ}

omit [Fintype α] [DecidableEq α] in
/-- The normalized belief of a scope-local factor only depends on the scope. -/
theorem normFactorBelief_dependsOn (hl : ScopeLocal G f) (a : α) :
    DependsOn (factorScope G a) (normFactorBelief m f a) := by
  intro y z hyz
  change f a y * (∏ v ∈ factorScope G a, m.varToFactor v a (y v)) / _ =
    f a z * (∏ v ∈ factorScope G a, m.varToFactor v a (z v)) / _
  rw [hl a y z hyz, prod_congr rfl fun v hv => by rw [hyz v hv]]

omit [Fintype α] [DecidableEq α] in
/-- Marginal on `S` of a function that only depends on `S`. -/
theorem sum_agree_dependsOn {S : Finset ν} {B : (ν → Bool) → ℝ} (hB : DependsOn S B)
    (y : ν → Bool) :
    ∑ z : ν → Bool with ∀ v ∈ S, z v = y v, B z = extensionMultiplicity (X := Bool) S * B y := by
  have h := sum_dependsOn_scope S (fun z => if ∀ v ∈ S, z v = y v then B z else 0) (by
    intro z z' hz
    have : (∀ v ∈ S, z v = y v) ↔ ∀ v ∈ S, z' v = y v :=
      forall₂_congr fun v hv => by rw [hz v hv]
    simp only [this, hB z z' hz]) y
  rw [sum_filter, h]
  congr 1
  rw [sum_eq_single fun v : S => y v]
  · have e : extendScope S (fun v : S => y v) y = y := by
      funext v; simp [extendScope]
    simp [e]
  · intro z _ hz
    refine ite_eq_right fun h0 => hz ?_
    funext v
    have := h0 v v.2
    simpa [extendScope] using this
  · simp

/-- The Bethe value with global sums is the one with local sums times the multiplicities. -/
theorem exp_logZB_eq (hf : ∀ a y, 0 < f a y) (hl : ScopeLocal G f) (hm : PosOn m)
    (background : ν → Bool) :
    Real.exp (logZB m f) = Real.exp (logZBLocal m f background) *
      ∏ a, extensionMultiplicity (X := Bool) (factorScope G a) := by
  rw [logZB_eq_local_add hf hl hm background, Real.exp_add, Real.exp_sum]
  congr 1
  refine prod_congr rfl fun a _ => ?_
  rw [← Nat.cast_sub (card_le_univ _), Real.exp_natCast_mul, Real.exp_log (by simp),
    extensionMultiplicity]

end reparam

/-! ## The loop expansion -/

section loops
variable {ν α : Type*} [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α]
  {G : FactorGraph ν α} {m : BPMessages ν α G Bool} {f : α → (ν → Bool) → ℝ}

/-- **Generalised loops.** A set of edges of the factor graph is given by a subset `C a` of the
scope of each factor `a`. It is a generalised loop if it is nonempty and no factor and no variable
has degree one in it. -/
def generalizedLoops (G : FactorGraph ν α) : Finset (α → Finset ν) :=
  {C ∈ Fintype.piFinset fun a => (factorScope G a).powerset |
    (∀ a, #(C a) ≠ 1) ∧ (∀ v, loopDegree C v ≠ 1) ∧ ∃ a, (C a).Nonempty}

/-- The conditions of `generalizedLoops`. -/
theorem mem_generalizedLoops {C : α → Finset ν} : C ∈ generalizedLoops G ↔
    (∀ a, C a ⊆ factorScope G a) ∧ (∀ a, #(C a) ≠ 1) ∧ (∀ v, loopDegree C v ≠ 1) ∧
      ∃ a, (C a).Nonempty := by
  simp [generalizedLoops]

/-- The contribution of a set of edges: a moment of the normalized spin for each variable, of order
its degree, times the joint moment of the normalized spins on `C a` under each factor belief. -/
noncomputable def loopTerm (m : BPMessages ν α G Bool) (f : α → (ν → Bool) → ℝ)
    (C : α → Finset ν) : ℝ :=
  (∏ v, spinMoment (normVariableBelief m v) (loopDegree C v)) *
    ∏ a, scopeMoment (normVariableBelief m) (normFactorBelief m f a) (C a)

omit [Fintype ν] [DecidableEq α] in
/-- In a set of edges without variables of degree one, every edge at `v` has a second one. -/
theorem exists_other_factor {C : α → Finset ν} {v : ν} {a : α}
    (hV : loopDegree C v ≠ 1) (hv : v ∈ C a) : ∃ b, v ∈ C b ∧ b ≠ a := by
  have h : 1 < #{b | v ∈ C b} :=
    lt_of_le_of_ne (card_pos.2 ⟨a, by simpa using hv⟩) (Ne.symm hV)
  obtain ⟨b, hb, hba⟩ := exists_mem_ne h a
  exact ⟨b, by simpa using hb, hba⟩

/-- At a fixed point the joint moments of one normalized spin vanish. -/
theorem scopeMoment_singleton (hf : ∀ a y, 0 < f a y) (hm : PosOn m) (h : IsScaledFixedPoint m f)
    {v : ν} {a : α} (hi : G.incidence a v = true) :
    scopeMoment (normVariableBelief m) (normFactorBelief m f a) {v} = 0 := by
  have h2 := sum_mul_sum_coord {v} (normFactorBelief m f a)
    fun v x => normSpin (normVariableBelief m v) x
  simp only [sum_singleton] at h2
  have h3 := spinMoment_one (sum_normVariableBelief hm v)
  simp only [spinMoment, pow_one] at h3
  simp only [scopeMoment, prod_singleton]
  rw [h2, ← h3]
  refine sum_congr rfl fun x _ => ?_
  have e := (isScaledFixedPoint_iff_marginals hf hm).1 h v a hi x
  rw [e.2, ← e.1, factorMarginal, mul_comm]

/-- **Loop expansion.** For a factor graph with positive factors on binary variables and a positive
fixed point of belief propagation up to scale, the partition function is the Bethe value times one
plus the sum of `loopTerm` over the generalised loops. -/
theorem partition_eq_loop_sum (hf : ∀ a y, 0 < f a y) (hl : ScopeLocal G f) (hm : PosOn m)
    (h : IsScaledFixedPoint m f) (background : ν → Bool) :
    partition f = Real.exp (logZBLocal m f background) *
      (1 + ∑ C ∈ generalizedLoops G, loopTerm m f C) := by
  have hp := normVariableBelief_pos hm
  have h1 := sum_normVariableBelief hm
  have hy : ∀ y, jointWeight f y = Real.exp (logZBLocal m f background) *
      ((∏ v, normVariableBelief m v (y v)) * ∏ a, ∑ T ∈ (factorScope G a).powerset,
        scopeMoment (normVariableBelief m) (normFactorBelief m f a) T *
          ∏ v ∈ T, normSpin (normVariableBelief m v) (y v)) := by
    intro y
    have e : ∀ a, ∑ T ∈ (factorScope G a).powerset,
        scopeMoment (normVariableBelief m) (normFactorBelief m f a) T *
          ∏ v ∈ T, normSpin (normVariableBelief m v) (y v) =
        extensionMultiplicity (X := Bool) (factorScope G a) *
          (normFactorBelief m f a y / ∏ v ∈ factorScope G a, normVariableBelief m v (y v)) := by
      intro a
      rw [sum_scopeMoment_mul hp h1, sum_agree_dependsOn (normFactorBelief_dependsOn hl a),
        mul_div_assoc]
    rw [jointWeight_eq hf hm h y, exp_logZB_eq hf hl hm background, prod_congr rfl fun a _ => e a,
      prod_mul_distrib]
    ring
  have hZ : partition f = ∑ y, jointWeight f y := by unfold partition; congr!
  rw [hZ, sum_congr rfl fun y _ => hy y, ← mul_sum, sum_prod_expansion]
  congr 1
  have h0 : (fun _ => ∅) ∉ generalizedLoops G := by simp [mem_generalizedLoops]
  have e : loopTerm m f (fun _ => ∅) = 1 := by
    simp [loopTerm, loopDegree, spinMoment_zero (h1 _), scopeMoment, sum_normFactorBelief hf hm]
  rw [← e, ← sum_insert h0]
  symm
  refine sum_subset (fun C hC => ?_) fun C hC hC' => ?_
  · rcases mem_insert.1 hC with rfl | hC
    · simp
    · simpa using (mem_generalizedLoops.1 hC).1
  · have hs : ∀ a, C a ⊆ factorScope G a := by simpa using hC
    by_contra hne
    have hne' := mul_ne_zero_iff.1 hne
    have hA : ∀ a, #(C a) ≠ 1 := fun a ha => by
      obtain ⟨v, hv⟩ := card_eq_one.1 ha
      refine prod_ne_zero_iff.1 hne'.2 a (mem_univ _) ?_
      rw [hv]
      exact scopeMoment_singleton hf hm h (mem_scope.1 (hs a (by simp [hv])))
    have hV : ∀ v, loopDegree C v ≠ 1 := fun v hv =>
      prod_ne_zero_iff.1 hne'.1 v (mem_univ _) (by rw [hv]; exact spinMoment_one (h1 v))
    refine hC' (mem_insert.2 ?_)
    by_cases hE : ∃ a, (C a).Nonempty
    · exact Or.inr (mem_generalizedLoops.2 ⟨hs, hA, hV, hE⟩)
    · left
      funext a
      exact not_nonempty_iff_eq_empty.1 (not_exists.1 hE a)

/-! ## Forests -/

/-- **A forest has no generalised loop.** -/
theorem generalizedLoops_eq_empty (hG : IsAcyclicFactorGraph G) : generalizedLoops G = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro C hC
  obtain ⟨hs, hA, hV, a, v, hv⟩ := mem_generalizedLoops.1 hC
  have key : ∀ n a v, v ∈ C a → (bpRankCertForest G hG).rank (Sum.inl (v, a)) = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a v hv hn
      obtain ⟨b, hb, hba⟩ := exists_other_factor (hV v) hv
      obtain ⟨u, hu, huv⟩ :=
        exists_mem_ne (lt_of_le_of_ne (card_pos.2 ⟨v, hb⟩) (Ne.symm (hA b))) v
      have h1 := (bpRankCertForest G hG).var_gt v a b hba (mem_scope.1 (hs b hb))
      have h2 := (bpRankCertForest G hG).fac_gt b v u huv (mem_scope.1 (hs b hu))
      exact ih _ (by omega) b u hu rfl
  exact key _ a v hv rfl

/-- **The Bethe value is exact on a forest**, for binary variables. -/
theorem partition_eq_of_acyclic (hG : IsAcyclicFactorGraph G) (hf : ∀ a y, 0 < f a y)
    (hl : ScopeLocal G f) (hm : PosOn m) (h : IsScaledFixedPoint m f) (background : ν → Bool) :
    partition f = Real.exp (logZBLocal m f background) := by
  rw [partition_eq_loop_sum hf hl hm h background, generalizedLoops_eq_empty hG, sum_empty,
    add_zero, mul_one]

/-- **A positive fixed point exists on every forest**, for positive factors, so the hypotheses of
`partition_eq_of_acyclic` can be met for every model on a forest. It is reached from unit messages
in finitely many updates. -/
theorem exists_fixedPoint_of_acyclic (hG : IsAcyclicFactorGraph G) (hf : ∀ a y, 0 < f a y) :
    ∃ m : BPMessages ν α G Bool, PosOn m ∧ IsScaledFixedPoint m f := by
  let m₀ : BPMessages ν α G Bool := ⟨fun _ _ _ => 1, fun _ _ _ => 1⟩
  have hpos : ∀ k : ℕ,
      (∀ v a x, 0 < ((fun m' => bpUpdate m' f)^[k] m₀).varToFactor v a x) ∧
        ∀ a v x, 0 < ((fun m' => bpUpdate m' f)^[k] m₀).factorToVar a v x := by
    intro k
    induction k with
    | zero => exact ⟨fun _ _ _ => one_pos, fun _ _ _ => one_pos⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨fun v a x => bpVariableUpdate_pos_of_factor_msgs_pos _ v a x fun b => ih.2 b v x,
        fun a v x => sum_pos (fun y _ => mul_pos (hf a y) (prod_pos fun u _ => ih.1 u a _))
          ⟨fun _ => x, by simp⟩⟩
  exact ⟨_, fun v a _ x => ⟨(hpos _).1 v a x, (hpos _).2 a v x⟩,
    (bp_converges_on_forest G hG f m₀).2.isScaledFixedPoint⟩

end loops

/-! ## One cycle -/

section ring

/-- The two ends of a factor of the cycle are different. -/
theorem ring_ne {n : ℕ} (a : Fin (n + 2)) : a ≠ a + 1 := fun h0 => by simp at h0

/-- Every variable of the cycle has two factors. -/
theorem loopDegree_ring {n : ℕ} (v : Fin (n + 2)) :
    loopDegree (fun a : Fin (n + 2) => {a, a + 1}) v = 2 := by
  have : ({a | v ∈ ({a, a + 1} : Finset (Fin (n + 2)))} : Finset (Fin (n + 2))) =
      {v, v - 1} := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, eq_sub_iff_add_eq]
    exact or_congr eq_comm eq_comm
  rw [loopDegree, this, card_pair]
  intro h0
  exact ring_ne (v - 1) (by rw [sub_add_cancel]; exact h0.symm)

/-- **The cycle has one generalised loop**, the whole graph. Factor `a` joins the variables `a` and
`a + 1`. -/
theorem generalizedLoops_ring {n : ℕ} {G : FactorGraph (Fin (n + 2)) (Fin (n + 2))}
    (hG : ∀ a v, G.incidence a v = true ↔ v = a ∨ v = a + 1) :
    generalizedLoops G = {fun a => {a, a + 1}} := by
  have hsc : ∀ a, factorScope G a = {a, a + 1} := fun a => by
    ext v; simp [mem_scope, hG]
  ext C
  rw [mem_generalizedLoops, mem_singleton]
  constructor
  · rintro ⟨hs, hA, hV, a₀, h₀⟩
    have full : ∀ a, (C a).Nonempty → C a = {a, a + 1} := fun a ha =>
      eq_of_subset_of_card_le (hsc a ▸ hs a) (by
        rw [card_pair (ring_ne a)]
        have := card_pos.2 ha
        have := hA a
        omega)
    have step : ∀ a, C a = {a, a + 1} → C (a + 1) = {a + 1, a + 1 + 1} := by
      intro a ha
      obtain ⟨b, hb, hba⟩ := exists_other_factor (hV (a + 1)) (show a + 1 ∈ C a by simp [ha])
      have hb' := hs b hb
      rw [hsc b, mem_insert, mem_singleton] at hb'
      rcases hb' with hb' | hb'
      · subst hb'
        exact full _ ⟨_, hb⟩
      · exact absurd (add_right_cancel hb').symm hba
    have all : ∀ (k : ℕ) (b : Fin (n + 2)), (b : ℕ) = ((a₀ : ℕ) + k) % (n + 2) →
        C b = {b, b + 1} := by
      intro k
      induction k with
      | zero =>
        intro b hb
        rw [add_zero, Nat.mod_eq_of_lt a₀.isLt] at hb
        rw [Fin.ext hb]
        exact full a₀ h₀
      | succ k ih =>
        intro b hb
        have e : b = ⟨((a₀ : ℕ) + k) % (n + 2), Nat.mod_lt _ (by omega)⟩ + 1 := by
          refine Fin.ext ?_
          rw [hb, Fin.val_add, Fin.val_one, Nat.mod_add_mod, add_assoc]
        rw [e]
        exact step _ (ih _ rfl)
    funext b
    refine all ((b : ℕ) + (n + 2) - a₀) b ?_
    have ha := a₀.isLt
    rw [show (a₀ : ℕ) + ((b : ℕ) + (n + 2) - a₀) = b + (n + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt b.isLt]
  · rintro rfl
    exact ⟨fun a => (hsc a).ge, fun a => by rw [card_pair (ring_ne a)]; norm_num,
      fun v => by rw [loopDegree_ring v]; norm_num, 0, by simp⟩

/-- **One cycle.** On the cycle of `n + 2` variables in which factor `a` joins the variables `a` and
`a + 1`, the partition function is the Bethe value times one plus the product of the edge
correlations (`scopeMoment_pair`) around the cycle. Fields are allowed. -/
theorem partition_eq_of_ring {n : ℕ} {G : FactorGraph (Fin (n + 2)) (Fin (n + 2))}
    (hG : ∀ a v, G.incidence a v = true ↔ v = a ∨ v = a + 1)
    {m : BPMessages (Fin (n + 2)) (Fin (n + 2)) G Bool}
    {f : Fin (n + 2) → (Fin (n + 2) → Bool) → ℝ} (hf : ∀ a y, 0 < f a y) (hl : ScopeLocal G f)
    (hm : PosOn m) (h : IsScaledFixedPoint m f) (background : Fin (n + 2) → Bool) :
    partition f = Real.exp (logZBLocal m f background) *
      (1 + ∏ a, scopeMoment (normVariableBelief m) (normFactorBelief m f a) {a, a + 1}) := by
  rw [partition_eq_loop_sum hf hl hm h background, generalizedLoops_ring hG, sum_singleton,
    loopTerm]
  simp only [loopDegree_ring, prod_const_one, one_mul,
    spinMoment_two (normVariableBelief_pos hm _) (sum_normVariableBelief hm _)]

end ring

/-! ## Edge correlations -/

section pairs
variable {ν α : Type*} [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α]
  {G : FactorGraph ν α} {m : BPMessages ν α G Bool} {f : α → (ν → Bool) → ℝ}

/-- **The joint moment of two normalized spins is their correlation coefficient** under the factor
belief: the mean of the product minus the product of the means, divided by the standard
deviations. -/
theorem scopeMoment_pair (hf : ∀ a y, 0 < f a y) (hm : PosOn m) (h : IsScaledFixedPoint m f)
    {u v : ν} {a : α} (huv : u ≠ v) (hu : G.incidence a u = true) (hv : G.incidence a v = true) :
    scopeMoment (normVariableBelief m) (normFactorBelief m f a) {u, v} =
      (∑ y, normFactorBelief m f a y * (spin (y u) * spin (y v)) -
        spinMean (normVariableBelief m u) * spinMean (normVariableBelief m v)) /
          (√(1 - spinMean (normVariableBelief m u) ^ 2) *
            √(1 - spinMean (normVariableBelief m v) ^ 2)) := by
  have hmean : ∀ w, G.incidence a w = true →
      ∑ y, normFactorBelief m f a y * spin (y w) = spinMean (normVariableBelief m w) := by
    intro w hw
    have h2 := sum_mul_sum_coord {w} (normFactorBelief m f a) fun _ x => spin x
    simp only [sum_singleton] at h2
    rw [h2]
    refine sum_congr rfl fun x _ => ?_
    have e := (isScaledFixedPoint_iff_marginals hf hm).1 h w a hw x
    rw [e.2, ← e.1, factorMarginal, mul_comm]
  have h1 := sum_normFactorBelief hf hm a
  have e : ∀ y : ν → Bool, normFactorBelief m f a y *
      ∏ w ∈ {u, v}, normSpin (normVariableBelief m w) (y w) =
      (normFactorBelief m f a y * (spin (y u) * spin (y v)) -
        normFactorBelief m f a y * spin (y u) * spinMean (normVariableBelief m v) -
        normFactorBelief m f a y * spin (y v) * spinMean (normVariableBelief m u) +
        normFactorBelief m f a y *
          (spinMean (normVariableBelief m u) * spinMean (normVariableBelief m v))) /
          (√(1 - spinMean (normVariableBelief m u) ^ 2) *
            √(1 - spinMean (normVariableBelief m v) ^ 2)) := by
    intro y
    rw [prod_pair huv, normSpin, normSpin, div_mul_div_comm, ← mul_div_assoc]
    congr 1
    ring
  rw [scopeMoment, sum_congr rfl fun y _ => e y, ← sum_div]
  congr 1
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, hmean u hu, hmean v hv, h1]
  ring

/-! ## Attractive models -/

/-- Log-supermodular factors. For a factor `exp (J x_u x_v + h_u x_u + h_v x_v)` this is `0 ≤ J`
(a remark, not proved here). -/
def IsAttractive (f : α → (ν → Bool) → ℝ) : Prop :=
  ∀ a y z, f a y * f a z ≤ f a (y ⊔ z) * f a (y ⊓ z)

omit [Fintype α] [DecidableEq α] in
/-- The messages do not change the sign of the interaction: factor beliefs of an attractive model
are attractive. -/
theorem normFactorBelief_attractive (hat : IsAttractive f) (hf : ∀ a y, 0 < f a y) (hm : PosOn m) :
    IsAttractive (normFactorBelief m f) := by
  intro a y z
  have hM : ∀ y : ν → Bool, normFactorBelief m f a y =
      f a y * ((∏ v ∈ factorScope G a, m.varToFactor v a (y v)) / factorZ m f a) := fun y => by
    rw [← mul_div_assoc]; rfl
  have hZ := factorZ_pos hf hm a
  have hpos : ∀ y : ν → Bool, 0 < ∏ v ∈ factorScope G a, m.varToFactor v a (y v) := fun y =>
    prod_pos fun v hv => (hm v a (mem_scope.1 hv) _).1
  have hE : (∏ v ∈ factorScope G a, m.varToFactor v a (y v)) *
      (∏ v ∈ factorScope G a, m.varToFactor v a (z v)) =
      (∏ v ∈ factorScope G a, m.varToFactor v a ((y ⊔ z) v)) *
        ∏ v ∈ factorScope G a, m.varToFactor v a ((y ⊓ z) v) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    rw [Pi.sup_apply, Pi.inf_apply]
    cases y v <;> cases z v <;> simp [mul_comm]
  have key := mul_le_mul_of_nonneg_right (hat a y z)
    (show 0 ≤ (∏ v ∈ factorScope G a, m.varToFactor v a (y v)) *
      (∏ v ∈ factorScope G a, m.varToFactor v a (z v)) / (factorZ m f a * factorZ m f a) from
        (div_pos (mul_pos (hpos y) (hpos z)) (mul_pos hZ hZ)).le)
  rw [hM, hM, hM, hM]
  calc _ = _ := by ring
    _ ≤ _ := key
    _ = _ := by rw [hE]; ring

/-- **Edge correlations of an attractive model are nonnegative**, at every fixed point and for all
fields. -/
theorem scopeMoment_pair_nonneg (hat : IsAttractive f) (hf : ∀ a y, 0 < f a y)
    (hl : ScopeLocal G f) (hm : PosOn m) (h : IsScaledFixedPoint m f) {u v : ν} {a : α}
    (huv : u ≠ v) (hsc : factorScope G a = {u, v}) :
    0 ≤ scopeMoment (normVariableBelief m) (normFactorBelief m f a) {u, v} := by
  have hu : G.incidence a u = true := mem_scope.1 (by simp [hsc])
  have hv : G.incidence a v = true := mem_scope.1 (by simp [hsc])
  let g : Bool → Bool → ν → Bool := fun x x' w => if w = u then x else x'
  let q : Bool → Bool → ℝ := fun x x' =>
    ∑ y : ν → Bool with y u = x ∧ y v = x', normFactorBelief m f a y
  have hq : ∀ x x', q x x' =
      extensionMultiplicity (X := Bool) (factorScope G a) * normFactorBelief m f a (g x x') := by
    intro x x'
    rw [← sum_agree_dependsOn (normFactorBelief_dependsOn hl a) (g x x')]
    refine sum_congr (filter_congr fun y _ => ?_) fun _ _ => rfl
    simp [hsc, g, huv.symm]
  have hdet : q true false * q false true ≤ q true true * q false false := by
    have h0 := normFactorBelief_attractive hat hf hm a (g true false) (g false true)
    have e1 : g true false ⊔ g false true = g true true := by
      funext w; by_cases hw : w = u <;> simp [g, hw]
    have e2 : g true false ⊓ g false true = g false false := by
      funext w; by_cases hw : w = u <;> simp [g, hw]
    rw [e1, e2] at h0
    have h2 := mul_le_mul_of_nonneg_left h0
      (sq_nonneg (extensionMultiplicity (X := Bool) (factorScope G a)))
    rw [hq, hq, hq, hq]
    linarith
  have hpu : ∀ x, normVariableBelief m u x = q x true + q x false := by
    intro x
    have e := (isScaledFixedPoint_iff_marginals hf hm).1 h u a hu x
    rw [e.2, ← e.1, factorMarginal,
      ← sum_fiberwise (univ.filter fun y : ν → Bool => y u = x) (fun y => y v), Fintype.sum_bool]
    simp only [filter_filter, q]
  have hpv : ∀ x, normVariableBelief m v x = q true x + q false x := by
    intro x
    have e := (isScaledFixedPoint_iff_marginals hf hm).1 h v a hv x
    rw [e.2, ← e.1, factorMarginal,
      ← sum_fiberwise (univ.filter fun y : ν → Bool => y v = x) (fun y => y u), Fintype.sum_bool]
    simp only [filter_filter, q, and_comm]
  have hS : scopeMoment (normVariableBelief m) (normFactorBelief m f a) {u, v} =
      ∑ x, ∑ x', q x x' *
        (normSpin (normVariableBelief m u) x * normSpin (normVariableBelief m v) x') := by
    rw [scopeMoment, ← sum_fiberwise univ (fun y : ν → Bool => (y u, y v)),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
    simp only [q, sum_mul, Prod.mk.injEq]
    refine sum_congr rfl fun y hy => ?_
    rw [prod_pair huv, (mem_filter.1 hy).2.1, (mem_filter.1 hy).2.2]
  have hsu := sqrt_variance_pos (normVariableBelief_pos hm u) (sum_normVariableBelief hm u)
  have hsv := sqrt_variance_pos (normVariableBelief_pos hm v) (sum_normVariableBelief hm v)
  have hone : q true true + q true false + (q false true + q false false) = 1 := by
    rw [← hpu, ← hpu, ← Fintype.sum_bool (f := normVariableBelief m u), sum_normVariableBelief hm]
  have hfin : scopeMoment (normVariableBelief m) (normFactorBelief m f a) {u, v} =
      4 * (q true true * q false false - q true false * q false true) /
        (√(1 - spinMean (normVariableBelief m u) ^ 2) *
          √(1 - spinMean (normVariableBelief m v) ^ 2)) := by
    rw [hS]
    simp only [Fintype.sum_bool, normSpin_eq (sum_normVariableBelief hm _),
      Bool.not_true, Bool.not_false, hpu, hpv, spin, ite_true, Bool.false_eq_true, ite_false]
    generalize √(1 - spinMean (normVariableBelief m u) ^ 2) = s
    generalize √(1 - spinMean (normVariableBelief m v) ^ 2) = t
    linear_combination
      4 * (q true true * q false false - q true false * q false true) / (s * t) * hone
  rw [hfin]
  exact div_nonneg (by linarith) (mul_pos hsu hsv).le

/-- In a pairwise model a generalised loop contains both ends of a factor or none. -/
theorem loop_pair {C : α → Finset ν} (hC : C ∈ generalizedLoops G) {a : α}
    (hpair : #(factorScope G a) ≤ 2) :
    C a = ∅ ∨ ∃ u v, u ≠ v ∧ factorScope G a = {u, v} ∧ C a = {u, v} := by
  obtain ⟨hs, hA, -, -⟩ := mem_generalizedLoops.1 hC
  rcases (C a).eq_empty_or_nonempty with h0 | h0
  · exact Or.inl h0
  right
  have h1 := card_pos.2 h0
  have h2 := hA a
  have h3 := card_le_card (hs a)
  have h4 : C a = factorScope G a := eq_of_subset_of_card_le (hs a) (by omega)
  obtain ⟨u, v, huv, e⟩ := card_eq_two.1 (show #(factorScope G a) = 2 by omega)
  exact ⟨u, v, huv, e, h4.trans e⟩

/-- **Every loop term of an attractive pairwise model is nonnegative** if the means of all
variables have the same sign. -/
theorem loopTerm_nonneg (hpair : ∀ a, #(factorScope G a) ≤ 2) (hat : IsAttractive f)
    (hf : ∀ a y, 0 < f a y) (hl : ScopeLocal G f) (hm : PosOn m) (h : IsScaledFixedPoint m f)
    (hsign : (∀ v, spinMean (normVariableBelief m v) ≤ 0) ∨
      ∀ v, 0 ≤ spinMean (normVariableBelief m v)) {C : α → Finset ν}
    (hC : C ∈ generalizedLoops G) : 0 ≤ loopTerm m f C := by
  have hp := normVariableBelief_pos hm
  have h1 := sum_normVariableBelief hm
  refine mul_nonneg ?_ (prod_nonneg fun a _ => ?_)
  · rcases hsign with hs | hs
    · exact prod_nonneg fun v _ => spinMoment_nonneg (hp v) (h1 v) (hs v) _
    · have hev : Even (∑ v, loopDegree C v) := by
        have e : ∑ v, loopDegree C v = ∑ a, #(C a) := by
          simp only [loopDegree, card_eq_sum_ones]
          exact sum_comm' (by simp)
        rw [e]
        refine even_sum _ fun a _ => ?_
        rcases loop_pair hC (hpair a) with h0 | ⟨u, v, huv, -, h0⟩
        · simp [h0]
        · rw [h0, card_pair huv]; exact even_two
      have e : ∀ v, spinMoment (normVariableBelief m v) (loopDegree C v) =
          (-1) ^ loopDegree C v *
            spinMoment (fun x => normVariableBelief m v (!x)) (loopDegree C v) := fun v => by
        rw [spinMoment_flip, ← mul_assoc, ← mul_pow]; norm_num
      rw [prod_congr rfl fun v _ => e v, prod_mul_distrib, prod_pow_eq_pow_sum, hev.neg_one_pow,
        one_mul]
      refine prod_nonneg fun v _ => spinMoment_nonneg (fun x => hp v _) ?_ ?_ _
      · have := h1 v
        rw [Fintype.sum_bool] at this ⊢
        simpa [add_comm] using this
      · have := hs v
        simp [spinMean, spin] at this ⊢
        linarith
  · rcases loop_pair hC (hpair a) with h0 | ⟨u, v, huv, hsc, h0⟩
    · rw [h0]; simp [scopeMoment, sum_normFactorBelief hf hm]
    · rw [h0]; exact scopeMoment_pair_nonneg hat hf hl hm h huv hsc

/-- **The Bethe value is a lower bound for attractive pairwise models** at every positive fixed
point in which the means of all variables have the same sign. Zero means are allowed, so the
fixed points of ferromagnetic models without field with symmetric beliefs are included. -/
theorem bethe_le_partition (hpair : ∀ a, #(factorScope G a) ≤ 2) (hat : IsAttractive f)
    (hf : ∀ a y, 0 < f a y) (hl : ScopeLocal G f) (hm : PosOn m) (h : IsScaledFixedPoint m f)
    (hsign : (∀ v, spinMean (normVariableBelief m v) ≤ 0) ∨
      ∀ v, 0 ≤ spinMean (normVariableBelief m v)) (background : ν → Bool) :
    Real.exp (logZBLocal m f background) ≤ partition f := by
  rw [partition_eq_loop_sum hf hl hm h background]
  refine le_mul_of_one_le_right (Real.exp_pos _).le (le_add_of_nonneg_right ?_)
  exact sum_nonneg fun C hC => loopTerm_nonneg hpair hat hf hl hm h hsign hC

/-! ## A bound on the correction -/

omit [Fintype ν] [DecidableEq ν] [DecidableEq α] in
/-- Number of factors used by a set of edges. -/
def loopSize (C : α → Finset ν) : ℕ := #{a | (C a).Nonempty}

/-- **Bound on the loop correction.** If every joint moment of at least two normalized spins in one
factor is at most `κ` in absolute value, and every variable has mean zero or at most two factors,
then the relative error of the Bethe value is at most the sum of `κ ^ |C|` over the generalised
loops, with `|C|` the number of factors in `C`. -/
theorem abs_partition_div_sub_one_le (hf : ∀ a y, 0 < f a y) (hl : ScopeLocal G f) (hm : PosOn m)
    (h : IsScaledFixedPoint m f)
    (hdeg : ∀ v, spinMean (normVariableBelief m v) = 0 ∨ #(incidentFactors G v) ≤ 2) {κ : ℝ}
    (hκ : ∀ a, ∀ T ⊆ factorScope G a, 2 ≤ #T →
      |scopeMoment (normVariableBelief m) (normFactorBelief m f a) T| ≤ κ)
    (background : ν → Bool) :
    |partition f / Real.exp (logZBLocal m f background) - 1| ≤
      ∑ C ∈ generalizedLoops G, κ ^ loopSize C := by
  have hp := normVariableBelief_pos hm
  have h1 := sum_normVariableBelief hm
  rw [partition_eq_loop_sum hf hl hm h background, mul_div_cancel_left₀ _ (Real.exp_pos _).ne',
    add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun C hC => ?_)
  obtain ⟨hs, hA, hV, -⟩ := mem_generalizedLoops.1 hC
  have hv : ∀ v, |spinMoment (normVariableBelief m v) (loopDegree C v)| ≤ 1 := by
    intro v
    rcases hdeg v with h0 | h0
    · exact abs_spinMoment_le_one (hp v) (h1 v) h0 _
    · have h2 : loopDegree C v ≤ #(incidentFactors G v) := card_le_card fun a ha =>
        mem_incident.2 (mem_scope.1 (hs a (by simpa using ha)))
      have h3 := hV v
      have h4 : loopDegree C v = 0 ∨ loopDegree C v = 2 := by omega
      rcases h4 with h4 | h4
      · rw [h4, spinMoment_zero (h1 v), abs_one]
      · rw [h4, spinMoment_two (hp v) (h1 v), abs_one]
  have ha : ∀ a, |scopeMoment (normVariableBelief m) (normFactorBelief m f a) (C a)| ≤
      if (C a).Nonempty then κ else 1 := by
    intro a
    split_ifs with h0
    · refine hκ a _ (hs a) ?_
      have := card_pos.2 h0
      have := hA a
      omega
    · rw [not_nonempty_iff_eq_empty.1 h0]
      simp [scopeMoment, sum_normFactorBelief hf hm]
  rw [loopTerm, abs_mul, abs_prod, abs_prod]
  have e : κ ^ loopSize C = ∏ a, if (C a).Nonempty then κ else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one, loopSize]
  rw [e, ← one_mul (∏ a, if (C a).Nonempty then κ else 1)]
  exact mul_le_mul (prod_le_one₀ (fun v _ => abs_nonneg _) fun v _ => hv v)
    (prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ => ha a)
    (prod_nonneg fun a _ => abs_nonneg _) zero_le_one

end pairs

/-! ## Examples -/

section examples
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

/-- The triangle of `BeliefPropagationTriangle` is the cycle with three variables. -/
theorem triangle_ring (a v : Fin 3) : graph.incidence a v = true ↔ v = a ∨ v = a + 1 := by
  revert a v; decide

/-- At the unit fixed point of the triangle all variable beliefs are uniform. -/
theorem triangle_belief (v : Fin 3) : normVariableBelief unitMessages v = fun _ => 1 / 2 := by
  funext x
  simp [normVariableBelief, variableBelief, variableZ, unitMessages]

/-- All means vanish at the unit fixed point of the triangle. -/
theorem triangle_spinMean (v : Fin 3) : spinMean (normVariableBelief unitMessages v) = 0 := by
  simp [triangle_belief, spinMean, spin]

/-- Every edge correlation of the triangle is `1/3` at the unit fixed point. -/
theorem triangle_correlation (a : Fin 3) :
    scopeMoment (normVariableBelief unitMessages) (normFactorBelief unitMessages weight a)
      {a, a + 1} = 1 / 3 := by
  have hi := triangle_ring a
  rw [scopeMoment_pair weight_pos unitMessages_posOn unitMessages_fixed.isScaledFixedPoint
    (ring_ne (n := 1) a) ((hi a).2 (Or.inl rfl)) ((hi (a + 1)).2 (Or.inr rfl))]
  simp only [triangle_spinMean]
  fin_cases a <;>
    simp [normFactorBelief, factorZ, factorBelief, unitMessages, sum_triple, weight, endpoints,
      spin] <;> norm_num

/-- **The triangle with numbers.** The Bethe value with local sums is `1/8`, the product of the edge
correlations is `1/27`, and `1/8 (1 + 1/27)` is the partition function `7/54` found by enumeration
(`BinaryTriangle.partition_eq`). -/
theorem triangle_loop_expansion (background : Fin 3 → Bool) :
    Real.exp (logZBLocal unitMessages weight background) = 1 / 8 ∧
      partition weight = 1 / 8 * (1 + (1 / 3) ^ 3) ∧
        1 / 8 * (1 + (1 / 3) ^ 3) = ∑ y, joint y := by
  have h8 : Real.exp (logZBLocal unitMessages weight background) = 1 / 8 := by
    rw [(triangle_bethe_ne_exact background).1, Real.exp_log (by norm_num)]
  refine ⟨h8, ?_, ?_⟩
  · rw [partition_eq_of_ring (n := 1) triangle_ring weight_pos weight_scopeLocal
      unitMessages_posOn unitMessages_fixed.isScaledFixedPoint background, h8,
      prod_congr rfl fun a _ => triangle_correlation a, prod_const, card_univ, Fintype.card_fin]
  · rw [BinaryTriangle.partition_eq]; norm_num

/-- The triangle meets the hypotheses of `bethe_le_partition` and of
`abs_partition_div_sub_one_le` with `κ = 1/3`, and there the second bound is `1/27`, the exact
relative error. -/
theorem triangle_attractive (background : Fin 3 → Bool) :
    Real.exp (logZBLocal unitMessages weight background) ≤ partition weight ∧
      |partition weight / Real.exp (logZBLocal unitMessages weight background) - 1| ≤
        ∑ C ∈ generalizedLoops graph, (1 / 3) ^ loopSize C ∧
      ∑ C ∈ generalizedLoops graph, (1 / 3 : ℝ) ^ loopSize C = 1 / 27 := by
  have hcard : ∀ a, #(factorScope graph a) = 2 := by decide
  have hsc : ∀ a, factorScope graph a = {a, a + 1} := by decide
  refine ⟨bethe_le_partition (fun a => (hcard a).le) ?_ weight_pos weight_scopeLocal
      unitMessages_posOn unitMessages_fixed.isScaledFixedPoint
        (Or.inl fun v => (triangle_spinMean v).le) background,
    abs_partition_div_sub_one_le weight_pos weight_scopeLocal unitMessages_posOn
      unitMessages_fixed.isScaledFixedPoint (fun v => Or.inl (triangle_spinMean v))
        (fun a T hT h2 => ?_) background, ?_⟩
  · have key : ∀ p q r s : Bool, (if p = q then 2 / 6 else 1 / 6 : ℝ) *
        (if r = s then 2 / 6 else 1 / 6) ≤
          (if p ⊔ r = q ⊔ s then 2 / 6 else 1 / 6) * if p ⊓ r = q ⊓ s then 2 / 6 else 1 / 6 := by
      intro p q r s
      cases p <;> cases q <;> cases r <;> cases s <;> norm_num
    exact fun a y z => key _ _ _ _
  · rw [eq_of_subset_of_card_le hT ((hcard a).le.trans h2), hsc a, triangle_correlation]
    norm_num
  · rw [generalizedLoops_ring (n := 1) triangle_ring, sum_singleton]
    have : loopSize (fun a : Fin 3 => ({a, a + 1} : Finset (Fin 3))) = 3 := by decide
    rw [this]; norm_num

/-! ### Two variables joined by three factors

The bound of `abs_partition_div_sub_one_le` needs the condition on the means: a variable of degree
three contributes the third moment of its normalized spin, which exceeds one for a large mean. -/

private theorem sum_pair_bool (F : (Fin 2 → Bool) → ℝ) :
    ∑ y, F y = ∑ l : Bool, ∑ b : Bool, F ![l, b] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp F, Fintype.sum_prod_type]
  rfl

/-- Two variables joined by three factors. -/
def theta : FactorGraph (Fin 2) (Fin 3) := ⟨fun _ _ => true⟩

/-- The same factor on the three edges: `17/4` for two bits set, `5` for no bit set, `1` for unequal
bits. -/
noncomputable def thetaWeight (_ : Fin 3) (y : Fin 2 → Bool) : ℝ :=
  if y 0 then (if y 1 then 17 / 4 else 1) else if y 1 then 1 else 5

/-- A fixed point: the variable beliefs are `8/9` and `1/9`. -/
def thetaMessages : BPMessages (Fin 2) (Fin 3) theta Bool where
  varToFactor _ _ x := if x then 4 else 1
  factorToVar _ _ x := if x then 2 else 1

/-- The factors are positive. -/
theorem thetaWeight_pos (a : Fin 3) (y : Fin 2 → Bool) : 0 < thetaWeight a y := by
  unfold thetaWeight; split_ifs <;> norm_num

/-- The messages are positive. -/
theorem thetaMessages_posOn : PosOn thetaMessages := fun _ _ _ x => by
  cases x <;> norm_num [thetaMessages]

/-- Every factor sees both variables. -/
theorem thetaWeight_scopeLocal : ScopeLocal theta thetaWeight := by
  intro a y z h
  have : y = z := funext fun v => h v (by simp [factorScope, theta])
  rw [this]

/-- The messages are a fixed point up to scale. -/
theorem thetaMessages_fixed : IsScaledFixedPoint thetaMessages thetaWeight := by
  have h1 : ∀ v a, otherFactors theta v a = univ.erase a := by decide
  have h2 : ∀ a v, otherVars theta a v = univ.erase v := by decide
  have h3 : ∀ a : Fin 3, #(univ.erase a) = 2 := by decide
  refine fun v a _ => ⟨⟨1, one_pos, fun x => ?_⟩, 1 / 9, by norm_num, fun x => ?_⟩
  · rw [bpVariableUpdate, h1]
    cases x
    · simp [thetaMessages]
    · simp [thetaMessages, h3]; norm_num
  · have e0 : (univ.erase 0 : Finset (Fin 2)) = {1} := by decide
    have e1 : (univ.erase 1 : Finset (Fin 2)) = {0} := by decide
    rw [bpFactorUpdate, h2, sum_filter, sum_pair_bool]
    fin_cases v <;> cases x <;> simp [thetaMessages, thetaWeight, e0, e1] <;> norm_num

/-- **The condition on the means is needed.** For two variables joined by three factors, every edge
correlation is `1/2` at the fixed point `thetaMessages`, so the sum over the four generalised loops
is `3 (1/2)^2 + (1/2)^3 = 7/8`, but the relative error of the Bethe value is `97/64 > 1`. -/
theorem theta_exceeds_bound (background : Fin 2 → Bool) :
    (∀ a, scopeMoment (normVariableBelief thetaMessages)
      (normFactorBelief thetaMessages thetaWeight a) {0, 1} = 1 / 2) ∧
    ∑ C ∈ generalizedLoops theta, (1 / 2 : ℝ) ^ loopSize C = 7 / 8 ∧
    partition thetaWeight /
      Real.exp (logZBLocal thetaMessages thetaWeight background) - 1 = 97 / 64 ∧
    ∑ C ∈ generalizedLoops theta, (1 / 2 : ℝ) ^ loopSize C <
      |partition thetaWeight / Real.exp (logZBLocal thetaMessages thetaWeight background) - 1| := by
  have hinc : ∀ v, incidentFactors theta v = univ := by decide
  have hsc : ∀ a, factorScope theta a = univ := by decide
  have hVZ : ∀ v, variableZ thetaMessages v = 9 := fun v => by
    simp [variableZ, variableBelief, hinc, thetaMessages]; norm_num
  have hFZ : ∀ a, factorZ thetaMessages thetaWeight a = 81 := fun a => by
    rw [factorZ, sum_pair_bool]
    simp [factorBelief, theta, thetaMessages, thetaWeight]; norm_num
  have hEZ : ∀ v a, edgeZ thetaMessages v a = 9 := fun v a => by
    simp [edgeZ, thetaMessages]; norm_num
  have hmean : ∀ v, spinMean (normVariableBelief thetaMessages v) = 7 / 9 := fun v => by
    simp only [spinMean, normVariableBelief, hVZ]
    simp [variableBelief, hinc, thetaMessages, spin]; norm_num
  have hsum : ∑ C ∈ generalizedLoops theta, (1 / 2 : ℝ) ^ loopSize C = 7 / 8 := by
    have h3 : ∀ C : Fin 3 → Finset (Fin 2), loopSize C ≤ 3 := fun C =>
      (card_le_univ _).trans (by simp)
    have hN : ∑ C ∈ generalizedLoops theta, 2 ^ (3 - loopSize C) = 7 := by decide +kernel
    have e : ∀ C : Fin 3 → Finset (Fin 2),
        (1 / 2 : ℝ) ^ loopSize C = ((2 ^ (3 - loopSize C) : ℕ) : ℝ) / 8 := by
      intro C
      have := h3 C
      interval_cases loopSize C <;> norm_num
    rw [sum_congr rfl fun C _ => e C, ← sum_div, ← Nat.cast_sum, hN]
    norm_num
  have hratio : partition thetaWeight /
      Real.exp (logZBLocal thetaMessages thetaWeight background) - 1 = 97 / 64 := by
    have hB : Real.exp (logZBLocal thetaMessages thetaWeight background) = 81 := by
      have h1 := exp_logZB_eq thetaWeight_pos thetaWeight_scopeLocal thetaMessages_posOn background
      rw [exp_logZB_eq_prod thetaWeight_pos thetaMessages_posOn] at h1
      simp [hVZ, hFZ, hEZ, hinc, hsc, extensionMultiplicity] at h1
      rw [← h1]; norm_num
    have hZ : partition thetaWeight = ∑ y, jointWeight thetaWeight y := by
      unfold partition; congr!
    rw [hB, hZ, sum_pair_bool]
    simp [jointWeight, thetaWeight]
    norm_num
  refine ⟨fun a => ?_, hsum, hratio, ?_⟩
  · rw [scopeMoment_pair thetaWeight_pos thetaMessages_posOn thetaMessages_fixed (by decide)
      (by rfl) (by rfl), hmean, hmean, Real.mul_self_sqrt (by norm_num), sum_pair_bool]
    simp only [normFactorBelief, hFZ]
    simp [factorBelief, theta, thetaMessages, thetaWeight, spin]
    norm_num
  · rw [hsum, hratio]
    norm_num

end examples

end SKEFTHawking.BeliefPropagation.LoopExpansion
