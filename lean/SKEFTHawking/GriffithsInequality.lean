import SKEFTHawking.ClassicalIsingDecay

/-!
# Griffiths inequalities

Spins `±1` sit on a finite set `V`. For a set `A` of sites, `spinProd A σ` is the product of the
spins in `A`. The energy is `∑ J k * spinProd (S k) σ` over a finite family of sets `S k`, and a
configuration has weight `exp` of it. Fields are the sets with one site, pair interactions the sets
with two. Taking the sets themselves as indices, with `S = id`, gives one coupling for each set.

* `griffiths_first`: if all `J k ≥ 0`, the mean of every `spinProd B` is at least zero.
* `griffiths_second`: if all `J k ≥ 0`, the products `spinProd A` and `spinProd B` have nonnegative
  covariance.
* `abs_expect_spinProd_le`: if `|J k| ≤ J' k`, the mean of `spinProd B` for `J` is at most its mean
  for `J'` in absolute value.
* `expect_spinProd_mono`: so these means are nondecreasing in every coupling `J k ≥ 0`.

The first inequality is due to Griffiths (J. Math. Phys. 8 (1967) 478 and 484), the general form of
both to Kelly and Sherman (J. Math. Phys. 9 (1968) 466). The proof with two copies of the system is
that of Ginibre (Commun. Math. Phys. 16 (1970) 310). No novelty is claimed.
-/

namespace SKEFTHawking.Griffiths

open Finset
open ClassicalIsing (spin)
open scoped symmDiff

noncomputable section

variable {V κ : Type*}

/-! ### Products of spins -/

/-- The product of the spins in `A`. -/
def spinProd (A : Finset V) (σ : V → Bool) : ℝ := ∏ i ∈ A, spin (σ i)

/-- A product of spins is `1` or `-1`. -/
theorem spinProd_eq_or (A : Finset V) (σ : V → Bool) : spinProd A σ = 1 ∨ spinProd A σ = -1 := by
  refine prod_induction _ (fun x : ℝ => x = 1 ∨ x = -1) ?_ (Or.inl rfl) fun i _ => ?_
  · rintro _ _ (rfl | rfl) (rfl | rfl) <;> norm_num
  · cases σ i <;> simp [spin]

/-- The sitewise product of two configurations. -/
private def mulConf (σ τ : V → Bool) : V → Bool := fun i => σ i == τ i

private theorem mulConf_mulConf (σ τ : V → Bool) : mulConf σ (mulConf σ τ) = τ := funext fun i => by
  unfold mulConf
  cases σ i <;> cases τ i <;> rfl

private theorem spinProd_mulConf (A : Finset V) (σ τ : V → Bool) :
    spinProd A (mulConf σ τ) = spinProd A σ * spinProd A τ := by
  unfold spinProd
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold mulConf
  cases σ i <;> cases τ i <;> norm_num [spin]

variable [Fintype V] [DecidableEq V]

private theorem spinProd_eq_univ (A : Finset V) (σ : V → Bool) :
    spinProd A σ = ∏ i, if i ∈ A then spin (σ i) else 1 := by
  rw [spinProd, prod_ite_mem, univ_inter]

/-- The product over `A` times the product over `B` is the product over the symmetric difference. -/
theorem spinProd_mul (A B : Finset V) (σ : V → Bool) :
    spinProd A σ * spinProd B σ = spinProd (A ∆ B) σ := by
  rw [spinProd_eq_univ, spinProd_eq_univ, spinProd_eq_univ, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> cases σ i <;> simp [mem_symmDiff, hA, hB, spin]

private theorem sum_spinProd_nonneg (A : Finset V) : 0 ≤ ∑ σ : V → Bool, spinProd A σ := by
  have h : ∑ σ : V → Bool, spinProd A σ = ∏ i, ∑ b : Bool, if i ∈ A then spin b else 1 := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun σ _ => spinProd_eq_univ A σ
  rw [h]
  refine prod_nonneg fun i _ => ?_
  by_cases hi : i ∈ A <;> simp [hi, spin]

/-! ### Means -/

omit [Fintype V] [DecidableEq V] in
/-- The sum of `J k * spinProd (S k) σ` over `k ∈ s`. -/
def energy (s : Finset κ) (S : κ → Finset V) (J : κ → ℝ) (σ : V → Bool) : ℝ :=
  ∑ k ∈ s, J k * spinProd (S k) σ

/-- The mean of `f` for the weight `exp (energy s S J σ)`. -/
def expect (s : Finset κ) (S : κ → Finset V) (J : κ → ℝ) (f : (V → Bool) → ℝ) : ℝ :=
  (∑ σ, Real.exp (energy s S J σ) * f σ) / ∑ σ, Real.exp (energy s S J σ)

private theorem partition_pos (s : Finset κ) (S : κ → Finset V) (J : κ → ℝ) :
    0 < ∑ σ, Real.exp (energy s S J σ) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

private theorem exp_mul_of_sign (J : ℝ) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    Real.exp (J * c) = Real.cosh J + Real.sinh J * c := by
  rcases hc with rfl | rfl
  · rw [mul_one, mul_one, Real.cosh_add_sinh]
  · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- The unnormalised form of the first inequality: expand each factor
`exp (J c) = cosh J + c sinh J`. -/
private theorem sum_exp_mul_spinProd_nonneg (s : Finset κ) (S : κ → Finset V) {J : κ → ℝ}
    (hJ : ∀ k ∈ s, 0 ≤ J k) (B : Finset V) :
    0 ≤ ∑ σ, Real.exp (energy s S J σ) * spinProd B σ := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty => simpa [energy] using sum_spinProd_nonneg B
  | insert k s hk ih =>
    have ih' := ih fun l hl => hJ l (mem_insert_of_mem hl)
    have hk0 := hJ k (mem_insert_self k s)
    have h : ∑ σ, Real.exp (energy (insert k s) S J σ) * spinProd B σ =
        Real.cosh (J k) * ∑ σ, Real.exp (energy s S J σ) * spinProd B σ +
          Real.sinh (J k) * ∑ σ, Real.exp (energy s S J σ) * spinProd (S k ∆ B) σ := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun σ _ => ?_
      rw [energy, sum_insert hk, Real.exp_add, exp_mul_of_sign _ (spinProd_eq_or _ _),
        ← spinProd_mul, energy]
      ring
    rw [h]
    exact add_nonneg (mul_nonneg (Real.cosh_pos _).le (ih' B))
      (mul_nonneg (Real.sinh_nonneg_iff.2 hk0) (ih' _))

/-- Two copies of the system with couplings `J'` and `J`. In the variables `σ` and `τ`, where the
second copy is the product of `σ` and `τ`, the couplings of `σ` are `J' k + J k * spinProd (S k) τ`,
which are at least zero. -/
private theorem two_copies_nonneg (s : Finset κ) (S : κ → Finset V) {J J' : κ → ℝ}
    (hJ : ∀ k ∈ s, |J k| ≤ J' k) (A B : Finset V) {c : ℝ} (hc : |c| ≤ 1) :
    0 ≤ ∑ σ, ∑ ρ, Real.exp (energy s S J' σ) * Real.exp (energy s S J ρ) *
      (spinProd A σ * (spinProd B σ + c * spinProd B ρ)) := by
  have h : ∑ σ, ∑ ρ, Real.exp (energy s S J' σ) * Real.exp (energy s S J ρ) *
      (spinProd A σ * (spinProd B σ + c * spinProd B ρ)) =
      ∑ τ, (1 + c * spinProd B τ) * ∑ σ,
        Real.exp (energy s S (fun k => J' k + J k * spinProd (S k) τ) σ) *
          spinProd (A ∆ B) σ := by
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (V → Bool)))
      (f := fun τ σ => (1 + c * spinProd B τ) *
        (Real.exp (energy s S (fun k => J' k + J k * spinProd (S k) τ) σ) * spinProd (A ∆ B) σ))]
    refine sum_congr rfl fun σ _ => ?_
    have hinv : Function.Involutive (mulConf σ) := mulConf_mulConf σ
    rw [← Equiv.sum_comp hinv.toPerm]
    refine sum_congr rfl fun τ _ => ?_
    have he : energy s S (fun k => J' k + J k * spinProd (S k) τ) σ =
        energy s S J' σ + energy s S J (mulConf σ τ) := by
      unfold energy
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [spinProd_mulConf]
      ring
    rw [Function.Involutive.coe_toPerm, he, Real.exp_add, ← spinProd_mul, spinProd_mulConf]
    ring
  rw [h]
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  refine sum_nonneg fun τ _ => mul_nonneg ?_ (sum_exp_mul_spinProd_nonneg s S (fun k hk => ?_) _)
  · rcases spinProd_eq_or B τ with h | h <;> rw [h] <;> linarith
  · obtain ⟨h1, h2⟩ := abs_le.1 (hJ k hk)
    rcases spinProd_eq_or (S k) τ with h | h <;> rw [h] <;> linarith

/-- **First Griffiths inequality.** If all couplings are at least zero, every product of spins has
mean at least zero. -/
theorem griffiths_first (s : Finset κ) (S : κ → Finset V) {J : κ → ℝ} (hJ : ∀ k ∈ s, 0 ≤ J k)
    (B : Finset V) : 0 ≤ expect s S J (spinProd B) :=
  div_nonneg (sum_exp_mul_spinProd_nonneg s S hJ B) (partition_pos s S J).le

/-- **Second Griffiths inequality** (Kelly and Sherman). If all couplings are at least zero, any two
products of spins have nonnegative covariance. -/
theorem griffiths_second (s : Finset κ) (S : κ → Finset V) {J : κ → ℝ} (hJ : ∀ k ∈ s, 0 ≤ J k)
    (A B : Finset V) : expect s S J (spinProd A) * expect s S J (spinProd B) ≤
      expect s S J fun σ => spinProd A σ * spinProd B σ := by
  have h := two_copies_nonneg s S (J := J) (J' := J) (fun k hk => (abs_of_nonneg (hJ k hk)).le) A B
    (c := -1) (by norm_num)
  have hZ := partition_pos s S J
  have h1 : ∑ σ, ∑ ρ, Real.exp (energy s S J σ) * Real.exp (energy s S J ρ) *
      (spinProd A σ * (spinProd B σ + -1 * spinProd B ρ)) =
      (∑ σ, Real.exp (energy s S J σ) * (spinProd A σ * spinProd B σ)) *
        (∑ σ, Real.exp (energy s S J σ)) -
      (∑ σ, Real.exp (energy s S J σ) * spinProd A σ) *
        ∑ σ, Real.exp (energy s S J σ) * spinProd B σ := by
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun ρ _ => by ring
  rw [h1] at h
  unfold expect
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sub_nonneg.1 h) hZ.le

/-- **Comparison of couplings.** If `|J k| ≤ J' k` for all `k`, the mean of a product of spins for
the couplings `J` is in absolute value at most its mean for the couplings `J'`. The couplings `J`
may have any sign. -/
theorem abs_expect_spinProd_le (s : Finset κ) (S : κ → Finset V) {J J' : κ → ℝ}
    (hJ : ∀ k ∈ s, |J k| ≤ J' k) (B : Finset V) :
    |expect s S J (spinProd B)| ≤ expect s S J' (spinProd B) := by
  have hZ := partition_pos s S J
  have hZ' := partition_pos s S J'
  have key (c : ℝ) (hc : |c| ≤ 1) :
      0 ≤ expect s S J' (spinProd B) + c * expect s S J (spinProd B) := by
    have h := two_copies_nonneg s S hJ ∅ B hc
    have h1 : ∑ σ, ∑ ρ, Real.exp (energy s S J' σ) * Real.exp (energy s S J ρ) *
        (spinProd ∅ σ * (spinProd B σ + c * spinProd B ρ)) =
        (∑ σ, Real.exp (energy s S J' σ) * spinProd B σ) * (∑ σ, Real.exp (energy s S J σ)) +
        (∑ σ, Real.exp (energy s S J' σ)) *
          (c * ∑ σ, Real.exp (energy s S J σ) * spinProd B σ) := by
      rw [mul_sum univ _ c, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun σ _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun ρ _ => ?_
      rw [show spinProd ∅ σ = 1 from prod_empty]
      ring
    rw [h1] at h
    unfold expect
    rw [mul_div_assoc', div_add_div _ _ hZ'.ne' hZ.ne']
    exact div_nonneg h (mul_pos hZ' hZ).le
  have h1 := key 1 (by norm_num)
  have h2 := key (-1) (by norm_num)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Monotonicity in the couplings.** If `0 ≤ J k ≤ J' k` for all `k`, the mean of a product of
spins for `J` is at most its mean for `J'`. -/
theorem expect_spinProd_mono (s : Finset κ) (S : κ → Finset V) {J J' : κ → ℝ}
    (h0 : ∀ k ∈ s, 0 ≤ J k) (h : ∀ k ∈ s, J k ≤ J' k) (B : Finset V) :
    expect s S J (spinProd B) ≤ expect s S J' (spinProd B) :=
  (le_abs_self _).trans
    (abs_expect_spinProd_le s S (fun k hk => (abs_of_nonneg (h0 k hk)).trans_le (h k hk)) B)

end

end SKEFTHawking.Griffiths
