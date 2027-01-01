import SKEFTHawking.IsingFiniteSizeCriterion

/-!
# Sharpness of the phase transition of the Ising model on `ℤᵈ`

The model is the zero-field Ising model of `IsingOrder`, with weight `exp (β s s')` for each bond
and `β ≥ 0`. `IsingFiniteSizeCriterion` shows that `phi β S < 1` for one finite set `S` that
contains the origin gives exponential decay of correlations, and that `β` is then below the critical
value. Here the converse is proved: for `d ≥ 2`, below the critical value there is such a set `S`.

* `expect_eq_rcMean`: in a finite system of pairs and fields, or any products of spins, the mean of
  a product of spins is a probability in the random cluster representation, where each interaction
  is open or closed.
* `rcMean_mul_le`: the representation is positively associated for `β ≥ 0`.
* `covariance_ge`, `sum_covariance_ge`: lower bounds for the covariance of a spin with one
  interaction, and with the sum of all interactions. The sites that are not connected to a field see
  a free boundary, and the sums that define `phi` appear.
* `deriv_boxMag_ge`: **the differential inequality**. With plus spins outside a finite region `Λ`,
  the mean spin `m` at the origin satisfies `dm/dβ ≥ 2 / (1 - exp (-2 β)) · c · (1 - m)`, where `c`
  is a lower bound on `phi β S` for the sets `S ⊆ Λ` that contain the origin.
* `boxMag_ge_of_one_le_phi`: its integral, uniform in `Λ`.
* `exists_phi_lt_one_iff`: for `d ≥ 2` and `β ≥ 0`, `phi β S < 1` for some `S` if and only if `β` is
  below the critical value.
* `exists_exp_decay_of_lt_criticalBeta`, `summable_plusState_iff_lt_criticalBeta`,
  `spontMag_ge_of_criticalBeta_le`, `ising_sharpness`: the consequences.

The lower bound on the spontaneous magnetisation above the critical value `β_c` is linear in
`β - β_c` near `β_c`. The bound of order `√(β - β_c)` in the papers cited below is stronger there
and is not proved here. Nothing is proved about the magnetisation at the critical value.

Sharpness is due to Aizenman, Barsky and Fernández (J. Stat. Phys. 47 (1987) 343). The argument with
`phi` is that of Duminil-Copin and Tassion (Commun. Math. Phys. 343 (2016) 725). They use random
currents for the Ising model. Here the differential inequality is derived instead in the random
cluster representation of Fortuin and Kasteleyn (Physica 57 (1972) 536), in the form of Edwards and
Sokal (Phys. Rev. D 38 (1988) 2009), along the lines of their argument for percolation. No novelty
is claimed.
-/

namespace SKEFTHawking.IsingSharpness

open Finset hiding expect
open Griffiths SimonLieb
open ClassicalIsing (spin)
open scoped symmDiff

noncomputable section

section RandomCluster

variable {V κ : Type*} [Fintype V] [DecidableEq V]

/-! ### The random cluster representation -/

open scoped Classical in
/-- The indicator of a proposition, as a real number. -/
def chi (p : Prop) : ℝ := if p then 1 else 0

private theorem chi_true {p : Prop} (h : p) : chi p = 1 := ite_eq_left h

private theorem chi_false {p : Prop} (h : ¬p) : chi p = 0 := ite_eq_right h

private theorem chi_nonneg (p : Prop) : 0 ≤ chi p := by
  by_cases h : p
  · rw [chi_true h]; exact zero_le_one
  · rw [chi_false h]

private theorem chi_mono {p q : Prop} (h : p → q) : chi p ≤ chi q := by
  by_cases hp : p
  · rw [chi_true hp, chi_true (h hp)]
  · rw [chi_false hp]; exact chi_nonneg q

private theorem prod_chi (ω : Finset κ) (p : κ → Prop) :
    ∏ k ∈ ω, chi (p k) = chi (∀ k ∈ ω, p k) := by
  by_cases h : ∀ k ∈ ω, p k
  · rw [chi_true h]
    exact prod_eq_one fun k hk => chi_true (h k hk)
  · rw [chi_false h]
    push Not at h
    obtain ⟨k, hk, h⟩ := h
    exact prod_eq_zero hk (chi_false h)

open scoped Classical in
/-- The spin configurations for which every open interaction `k ∈ ω` has spin product `1`. For a
pair interaction this says that the two spins agree, for a field that the spin is plus. -/
def satSet (C : κ → Finset V) (ω : Finset κ) : Finset (V → Bool) :=
  univ.filter fun σ => ∀ k ∈ ω, spinProd (C k) σ = 1

/-- The open interactions `ω` force the product of the spins in `A` to be `1`. For pairs and fields
and `A = {x}` this says that `x` is connected to a field, for `A = {x, y}` that `x` and `y` are
connected to each other or both to fields. -/
def Conn (C : κ → Finset V) (ω : Finset κ) (A : Finset V) : Prop :=
  ∀ σ ∈ satSet C ω, spinProd A σ = 1

/-- The weight of a set `ω` of open interactions in the random cluster representation of the Ising
model: `(exp (2 β) - 1)` to the number of open interactions, times the number of spin
configurations that are compatible with `ω`. -/
def rcWeight (C : κ → Finset V) (β : ℝ) (ω : Finset κ) : ℝ :=
  (Real.exp (2 * β) - 1) ^ ω.card * (satSet C ω).card

/-- The mean of `f` in the random cluster representation with interactions `s`. -/
def rcMean (s : Finset κ) (C : κ → Finset V) (β : ℝ) (f : Finset κ → ℝ) : ℝ :=
  (∑ ω ∈ s.powerset, rcWeight C β ω * f ω) / ∑ ω ∈ s.powerset, rcWeight C β ω

private theorem mem_satSet {C : κ → Finset V} {ω : Finset κ} {σ : V → Bool} :
    σ ∈ satSet C ω ↔ ∀ k ∈ ω, spinProd (C k) σ = 1 := by
  simp [satSet]

private theorem Conn.symmDiff {C : κ → Finset V} {ω : Finset κ} {A B : Finset V} (hA : Conn C ω A)
    (hB : Conn C ω B) : Conn C ω (A ∆ B) := fun σ hσ => by
  rw [← spinProd_mul, hA σ hσ, hB σ hσ, one_mul]

private theorem Conn.mono {C : κ → Finset V} {ω ω' : Finset κ} (h : ω ⊆ ω') {A : Finset V}
    (hA : Conn C ω A) : Conn C ω' A :=
  fun σ hσ => hA σ (mem_satSet.2 fun k hk => mem_satSet.1 hσ k (h hk))

private theorem conn_of_mem {C : κ → Finset V} {ω : Finset κ} {k : κ} (h : k ∈ ω) :
    Conn C ω (C k) := fun _ hσ => mem_satSet.1 hσ k h

private theorem conn_of_forall {C : κ → Finset V} {ω : Finset κ} {A : Finset V}
    (h : ∀ x ∈ A, Conn C ω {x}) : Conn C ω A := fun σ hσ =>
  prod_eq_one fun x hx => by
    have h1 := h x hx σ hσ
    rwa [spinProd, prod_singleton] at h1

/-- The sitewise product of two configurations. -/
private def mulConf (σ τ : V → Bool) : V → Bool := fun i => σ i == τ i

omit [Fintype V] [DecidableEq V] in
private theorem mulConf_mulConf (σ τ : V → Bool) : mulConf σ (mulConf σ τ) = τ := funext fun i => by
  unfold mulConf
  cases σ i <;> cases τ i <;> rfl

omit [Fintype V] [DecidableEq V] in
private theorem spinProd_mulConf (A : Finset V) (σ τ : V → Bool) :
    spinProd A (mulConf σ τ) = spinProd A σ * spinProd A τ := by
  unfold spinProd
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold mulConf
  cases σ i <;> cases τ i <;> norm_num [spin]

/-- Sums over spins as sums over open interactions and compatible spins. -/
private theorem sum_exp_mul (s : Finset κ) (C : κ → Finset V) (β : ℝ) (g : (V → Bool) → ℝ) :
    ∑ σ, Real.exp (energy s C (fun _ => β) σ) * g σ =
      Real.exp (-β) ^ s.card * ∑ ω ∈ s.powerset, (Real.exp (2 * β) - 1) ^ ω.card *
        ∑ σ ∈ satSet C ω, g σ := by
  classical
  have h1 (σ : V → Bool) : Real.exp (energy s C (fun _ => β) σ) = Real.exp (-β) ^ s.card *
      ∑ ω ∈ s.powerset, (Real.exp (2 * β) - 1) ^ ω.card * chi (σ ∈ satSet C ω) := by
    have h2 : ∀ k ∈ s, Real.exp (β * spinProd (C k) σ) =
        Real.exp (-β) * (1 + (Real.exp (2 * β) - 1) * chi (spinProd (C k) σ = 1)) := by
      intro k _
      rcases spinProd_eq_or (C k) σ with h | h
      · rw [h, chi_true rfl, mul_one, mul_one, add_sub_cancel, ← Real.exp_add]
        congr 1
        ring
      · rw [h, chi_false (by norm_num)]
        simp
    rw [energy, Real.exp_sum, prod_congr rfl h2, prod_mul_distrib, prod_const, prod_one_add]
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    rw [prod_mul_distrib, prod_const, prod_chi]
    congr 2
    exact propext mem_satSet.symm
  simp only [h1, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [← sum_subset (subset_univ (satSet C ω)) fun σ _ hσ => by rw [chi_false hσ]; ring]
  exact sum_congr rfl fun σ hσ => by rw [chi_true hσ]; ring

private theorem sum_satSet_spinProd (C : κ → Finset V) (ω : Finset κ) (A : Finset V) :
    ∑ σ ∈ satSet C ω, spinProd A σ = (satSet C ω).card * chi (Conn C ω A) := by
  by_cases h : Conn C ω A
  · rw [chi_true h, sum_congr rfl h, sum_const, nsmul_eq_mul]
  · rw [chi_false h, mul_zero]
    unfold Conn at h
    push Not at h
    obtain ⟨τ, hτ, h⟩ := h
    have h' := (spinProd_eq_or A τ).resolve_left h
    have hm : ∀ σ ∈ satSet C ω, mulConf τ σ ∈ satSet C ω := fun σ hσ => mem_satSet.2 fun k hk => by
      rw [spinProd_mulConf, mem_satSet.1 hσ k hk, mem_satSet.1 hτ k hk, one_mul]
    have h1 : ∑ σ ∈ satSet C ω, spinProd A σ = ∑ σ ∈ satSet C ω, -spinProd A σ :=
      sum_nbij' (mulConf τ) (mulConf τ) hm hm (fun σ _ => mulConf_mulConf τ σ)
        (fun σ _ => mulConf_mulConf τ σ) fun σ _ => by
          rw [spinProd_mulConf, h', neg_one_mul, neg_neg]
    rw [sum_neg_distrib] at h1
    linarith

private theorem sum_rcWeight_eq (s : Finset κ) (C : κ → Finset V) (β : ℝ) :
    ∑ σ, Real.exp (energy s C (fun _ => β) σ) =
      Real.exp (-β) ^ s.card * ∑ ω ∈ s.powerset, rcWeight C β ω := by
  have h := sum_exp_mul s C β fun _ => 1
  simpa only [mul_one, sum_const, nsmul_eq_mul, rcWeight] using h

private theorem sum_rcWeight_pos (s : Finset κ) (C : κ → Finset V) (β : ℝ) :
    0 < ∑ ω ∈ s.powerset, rcWeight C β ω := by
  have h : 0 < ∑ σ, Real.exp (energy s C (fun _ => β) σ) :=
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  rw [sum_rcWeight_eq] at h
  exact (pos_iff_pos_of_mul_pos h).1 (pow_pos (Real.exp_pos _) _)

/-- **The random cluster representation.** The mean of a product of spins is the probability that
the open interactions force this product to be `1`. The coupling `β` may have any sign. -/
theorem expect_eq_rcMean (s : Finset κ) (C : κ → Finset V) (β : ℝ) (A : Finset V) :
    expect s C (fun _ => β) (spinProd A) = rcMean s C β fun ω => chi (Conn C ω A) := by
  rw [expect, sum_exp_mul, sum_rcWeight_eq, rcMean,
    mul_div_mul_left _ _ (pow_pos (Real.exp_pos _) _).ne']
  congr 1
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_satSet_spinProd, rcWeight, mul_assoc]

/-! ### Positive association -/

private theorem exp_sub_one_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ Real.exp (2 * β) - 1 :=
  sub_nonneg.2 (Real.one_le_exp (by linarith))

private theorem rcWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (C : κ → Finset V) (ω : Finset κ) :
    0 ≤ rcWeight C β ω :=
  mul_nonneg (pow_nonneg (exp_sub_one_nonneg hβ) _) (Nat.cast_nonneg _)

private theorem card_satSet_mul_le [DecidableEq κ] (C : κ → Finset V) (a b : Finset κ) :
    (satSet C a).card * (satSet C b).card ≤ (satSet C (a ∪ b)).card * (satSet C (a ∩ b)).card := by
  rw [← card_product]
  have hi : (satSet C a ×ˢ satSet C b).image (fun p => mulConf p.1 p.2) ⊆ satSet C (a ∩ b) := by
    intro σ hσ
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hσ
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    refine mem_satSet.2 fun k hk => ?_
    rw [spinProd_mulConf, mem_satSet.1 h1 k (mem_inter.1 hk).1,
      mem_satSet.1 h2 k (mem_inter.1 hk).2, one_mul]
  refine (card_le_mul_card_image (f := fun p : (V → Bool) × (V → Bool) => mulConf p.1 p.2) _
    (satSet C (a ∪ b)).card fun σ hσ => ?_).trans (Nat.mul_le_mul_left _ (card_le_card hi))
  obtain ⟨q, hq, hqσ⟩ := mem_image.1 hσ
  obtain ⟨hq1, hq2⟩ := mem_product.1 hq
  refine card_le_card_of_injOn (fun p => mulConf q.1 p.1) (fun p hp => ?_) fun p hp p' hp' h => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    have h5 (A : Finset V) : spinProd A q.1 * spinProd A q.2 = spinProd A p.1 * spinProd A p.2 := by
      rw [← spinProd_mulConf, ← spinProd_mulConf, hqσ, h2]
    refine mem_satSet.2 fun k hk => ?_
    rw [spinProd_mulConf]
    rcases mem_union.1 hk with hk | hk
    · rw [mem_satSet.1 hq1 k hk, mem_satSet.1 h3 k hk, one_mul]
    · have h6 := h5 (C k)
      rw [mem_satSet.1 hq2 k hk, mem_satSet.1 h4 k hk, mul_one, mul_one] at h6
      rw [h6]
      rcases spinProd_eq_or (C k) p.1 with h | h <;> rw [h] <;> norm_num
  · have h1 : p.1 = p'.1 := by
      have h2 := congrArg (mulConf q.1) h
      simpa only [mulConf_mulConf] using h2
    have h2 : mulConf p.1 p.2 = mulConf p'.1 p'.2 :=
      (mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm
    rw [← h1] at h2
    have h3 := congrArg (mulConf p.1) h2
    simp only [mulConf_mulConf] at h3
    exact Prod.ext h1 h3

private theorem rcWeight_mul_le [DecidableEq κ] {β : ℝ} (hβ : 0 ≤ β) (C : κ → Finset V)
    (a b : Finset κ) : rcWeight C β a * rcWeight C β b ≤
      rcWeight C β (a ∩ b) * rcWeight C β (a ∪ b) := by
  have h1 : ((satSet C a).card : ℝ) * (satSet C b).card ≤
      (satSet C (a ∪ b)).card * (satSet C (a ∩ b)).card := by
    exact_mod_cast card_satSet_mul_le C a b
  have h2 := card_union_add_card_inter a b
  have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (exp_sub_one_nonneg hβ) (a.card + b.card))
  unfold rcWeight
  calc _ = (Real.exp (2 * β) - 1) ^ (a.card + b.card) *
        ((satSet C a).card * (satSet C b).card) := by rw [pow_add]; ring
    _ ≤ _ := h3
    _ = _ := by rw [← h2, pow_add]; ring

open scoped FinsetFamily in
/-- **Positive association** of the random cluster representation, for `β ≥ 0`: two nondecreasing
functions of the set of open interactions that are at least zero have nonnegative covariance. The
sign condition is for convenience: a constant added to `f` or `g` does not change the covariance. -/
theorem rcMean_mul_le (s : Finset κ) (C : κ → Finset V) {β : ℝ} (hβ : 0 ≤ β) {f g : Finset κ → ℝ}
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hf : Monotone f) (hg : Monotone g) :
    rcMean s C β f * rcMean s C β g ≤ rcMean s C β fun ω => f ω * g ω := by
  classical
  have hw := rcWeight_nonneg hβ C
  have h := four_functions_theorem (fun ω => rcWeight C β ω * f ω) (fun ω => rcWeight C β ω * g ω)
    (rcWeight C β) (fun ω => rcWeight C β ω * (f ω * g ω))
    (fun ω => mul_nonneg (hw ω) (hf0 ω)) (fun ω => mul_nonneg (hw ω) (hg0 ω)) hw
    (fun ω => mul_nonneg (hw ω) (mul_nonneg (hf0 ω) (hg0 ω))) (fun a b => by
      have h1 := mul_le_mul (rcWeight_mul_le hβ C a b)
        (mul_le_mul (hf (subset_union_left (s₁ := a) (s₂ := b)))
          (hg (subset_union_right (s₁ := a) (s₂ := b))) (hg0 b) (hf0 _))
        (mul_nonneg (hf0 a) (hg0 b)) (mul_nonneg (hw _) (hw _))
      calc _ = rcWeight C β a * rcWeight C β b * (f a * g b) := by ring
        _ ≤ _ := h1
        _ = _ := by ring) s.powerset s.powerset
  have h2 : s.powerset ⊼ s.powerset = s.powerset := by simp
  rw [h2, powerset_sups_powerset_self] at h
  have hZ := sum_rcWeight_pos s C β
  unfold rcMean
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  have h3 := mul_le_mul_of_nonneg_right h hZ.le
  linarith

/-! ### One interaction -/

private theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le

private theorem rcMean_mono {s : Finset κ} {C : κ → Finset V} {β : ℝ} (hβ : 0 ≤ β)
    {f g : Finset κ → ℝ} (h : ∀ ω, f ω ≤ g ω) : rcMean s C β f ≤ rcMean s C β g :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (h ω) (rcWeight_nonneg hβ C ω)) (sum_rcWeight_pos s C β).le

private theorem rcMean_add (s : Finset κ) (C : κ → Finset V) (β : ℝ) (f g : Finset κ → ℝ) :
    rcMean s C β (fun ω => f ω + g ω) = rcMean s C β f + rcMean s C β g := by
  simp only [rcMean, mul_add, sum_add_distrib, add_div]

private theorem rcMean_nonneg {s : Finset κ} {C : κ → Finset V} {β : ℝ} (hβ : 0 ≤ β)
    {f : Finset κ → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ rcMean s C β f :=
  div_nonneg (sum_nonneg fun ω _ => mul_nonneg (rcWeight_nonneg hβ C ω) (h ω))
    (sum_rcWeight_pos s C β).le

/-- The configurations in which the interaction `k` is closed are those of the system without it. -/
private theorem rcMean_closed [DecidableEq κ] {u : Finset κ} {k : κ} (hk : k ∉ u)
    (C : κ → Finset V) (β : ℝ) (F : Finset κ → ℝ) :
    (1 + Real.tanh β * expect u C (fun _ => β) (spinProd (C k))) *
        rcMean (insert k u) C β (fun ω => chi (k ∉ ω) * F ω) =
      (1 - Real.tanh β) * rcMean u C β F := by
  have hnum : ∑ ω ∈ (insert k u).powerset, rcWeight C β ω * (chi (k ∉ ω) * F ω) =
      ∑ ω ∈ u.powerset, rcWeight C β ω * F ω := by
    rw [← sum_subset (powerset_mono.2 (subset_insert k u)) fun ω hω hω' => ?_]
    · exact sum_congr rfl fun ω hω => by
        rw [chi_true fun h => hk (mem_powerset.1 hω h), one_mul]
    · have h1 : k ∈ ω := by
        by_contra h1
        exact hω' (mem_powerset.2 ((subset_insert_iff_of_notMem h1).1 (mem_powerset.1 hω)))
      rw [chi_false (not_not.2 h1), zero_mul, mul_zero]
  have hZ : ∑ σ, Real.exp (energy (insert k u) C (fun _ => β) σ) = Real.cosh β *
      (1 + Real.tanh β * expect u C (fun _ => β) (spinProd (C k))) *
        ∑ σ, Real.exp (energy u C (fun _ => β) σ) := by
    have hu : 0 < ∑ σ, Real.exp (energy u C (fun _ => β) σ) :=
      sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
    have h1 (σ : V → Bool) : Real.exp (energy (insert k u) C (fun _ => β) σ) =
        Real.cosh β * Real.exp (energy u C (fun _ => β) σ) +
          Real.sinh β * (Real.exp (energy u C (fun _ => β) σ) * spinProd (C k) σ) := by
      have h : Real.exp (β * spinProd (C k) σ) =
          Real.cosh β + Real.sinh β * spinProd (C k) σ := by
        rcases spinProd_eq_or (C k) σ with h | h <;> rw [h]
        · rw [mul_one, mul_one, Real.cosh_add_sinh]
        · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]
      rw [energy, sum_insert hk, Real.exp_add, h, energy]
      ring
    have hc := Real.cosh_pos β
    simp only [h1]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, expect, Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [sum_rcWeight_eq, sum_rcWeight_eq, card_insert_of_notMem hk, pow_succ] at hZ
  have hE := pow_pos (Real.exp_pos (-β)) u.card
  have hE' : Real.exp (-β) = Real.cosh β * (1 - Real.tanh β) := by
    rw [← Real.cosh_sub_sinh, Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hs := sum_rcWeight_pos (insert k u) C β
  have hu := sum_rcWeight_pos u C β
  have hc := Real.cosh_pos β
  rw [rcMean, rcMean, hnum]
  generalize ∑ ω ∈ u.powerset, rcWeight C β ω * F ω = N at *
  generalize ∑ ω ∈ u.powerset, rcWeight C β ω = Mu at *
  generalize ∑ ω ∈ (insert k u).powerset, rcWeight C β ω = Ms at *
  generalize expect u C (fun _ => β) (spinProd (C k)) = c at *
  have h1 : (1 - Real.tanh β) * Ms = (1 + Real.tanh β * c) * Mu := by
    have h2 : Real.exp (-β) ^ u.card * Real.cosh β * ((1 - Real.tanh β) * Ms) =
        Real.exp (-β) ^ u.card * Real.cosh β * ((1 + Real.tanh β * c) * Mu) := by
      calc _ = Real.exp (-β) ^ u.card * (Real.cosh β * (1 - Real.tanh β)) * Ms := by ring
        _ = _ := by rw [← hE', hZ]; ring
    exact mul_left_cancel₀ (mul_pos hE hc).ne' h2
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hs.ne' hu.ne']
  calc _ = (1 + Real.tanh β * c) * Mu * N := by ring
    _ = _ := by rw [← h1]; ring

/-- **The covariance with one interaction.** For `β ≥ 0` the covariance of the spin products of an
interaction `k` and of `A` is at least `1 + tanh β` times the probability that `k` is closed, `A` is
not forced to have spin product `1`, and `A` would be forced if `k` were opened. -/
theorem covariance_ge [DecidableEq κ] {s : Finset κ} (C : κ → Finset V) {β : ℝ} (hβ : 0 ≤ β)
    {k : κ} (hk : k ∈ s) (A : Finset V) :
    (1 + Real.tanh β) * rcMean s C β
        (fun ω => chi (k ∉ ω) * chi (Conn C ω (C k ∆ A) ∧ ¬Conn C ω A)) ≤
      expect s C (fun _ => β) (spinProd (C k ∆ A)) -
        expect s C (fun _ => β) (spinProd (C k)) * expect s C (fun _ => β) (spinProd A) := by
  obtain ⟨u, hku, rfl⟩ : ∃ u, k ∉ u ∧ insert k u = s :=
    ⟨s.erase k, notMem_erase k s, insert_erase hk⟩
  have hX := rcMean_closed hku C β fun ω => chi (Conn C ω (C k ∆ A) ∧ ¬Conn C ω A)
  have h1 := expect_insert hku C (fun _ => β) A
  have h2 := expect_insert hku C (fun _ => β) (C k)
  have h3 := expect_insert hku C (fun _ => β) (C k ∆ A)
  rw [symmDiff_self] at h2
  change _ = _ + _ * expect u C (fun _ => β) (spinProd ∅) at h2
  rw [expect_spinProd_empty] at h2
  rw [symmDiff_symmDiff_cancel_left] at h3
  have hB : 0 ≤ rcMean u C β fun ω => chi (Conn C ω (C k ∆ A) ∧ ¬Conn C ω A) :=
    rcMean_nonneg hβ fun _ => chi_nonneg _
  have hc0 := griffiths_first u C (J := fun _ => β) (fun _ _ => hβ) (C k)
  have ht0 := tanh_nonneg hβ
  have ht1 := (Real.tanh_lt_one β).le
  -- positive association in the system without `k`
  have key : expect u C (fun _ => β) (spinProd A) * expect u C (fun _ => β) (spinProd (C k)) +
      (1 + expect u C (fun _ => β) (spinProd (C k))) *
        rcMean u C β (fun ω => chi (Conn C ω (C k ∆ A) ∧ ¬Conn C ω A)) ≤
      expect u C (fun _ => β) (spinProd (C k ∆ A)) := by
    have hm (D : Finset V) : Monotone fun ω => chi (Conn C ω D) :=
      fun _ _ h => chi_mono (Conn.mono h)
    have h4 := rcMean_mul_le u C hβ (f := fun ω => chi (Conn C (insert k ω) A))
      (g := fun ω => chi (Conn C ω (C k))) (fun _ => chi_nonneg _) (fun _ => chi_nonneg _)
      (fun _ _ h => chi_mono (Conn.mono (insert_subset_insert k h))) (hm _)
    have h5 : rcMean u C β (fun ω => chi (Conn C ω A)) +
        rcMean u C β (fun ω => chi (Conn C ω (C k ∆ A) ∧ ¬Conn C ω A)) ≤
          rcMean u C β fun ω => chi (Conn C (insert k ω) A) := by
      rw [← rcMean_add]
      refine rcMean_mono hβ fun ω => ?_
      by_cases h6 : Conn C ω A
      · rw [chi_true h6, chi_false fun h => h.2 h6, add_zero,
          chi_true (Conn.mono (subset_insert k ω) h6)]
      · rw [chi_false h6, zero_add]
        refine chi_mono fun h => ?_
        have h7 := (conn_of_mem (C := C) (mem_insert_self k ω)).symmDiff
          (Conn.mono (subset_insert k ω) h.1)
        rwa [symmDiff_symmDiff_cancel_left] at h7
    have h6 : rcMean u C β (fun ω => chi (Conn C (insert k ω) A) * chi (Conn C ω (C k))) +
        rcMean u C β (fun ω => chi (Conn C ω (C k ∆ A) ∧ ¬Conn C ω A)) ≤
          rcMean u C β fun ω => chi (Conn C ω (C k ∆ A)) := by
      rw [← rcMean_add]
      refine rcMean_mono hβ fun ω => ?_
      by_cases h7 : Conn C ω (C k)
      · rw [chi_true h7, mul_one]
        have h8 : Conn C (insert k ω) A → Conn C ω A := fun h σ hσ =>
          h σ (mem_satSet.2 fun l hl => by
            rcases mem_insert.1 hl with rfl | hl
            exacts [h7 σ hσ, mem_satSet.1 hσ l hl])
        by_cases h9 : Conn C ω A
        · have h10 : ¬(Conn C ω (C k ∆ A) ∧ ¬Conn C ω A) := fun h => h.2 h9
          rw [chi_false h10, add_zero]
          exact chi_mono fun _ => h7.symmDiff h9
        · rw [chi_false (mt h8 h9), zero_add]
          exact chi_mono fun h => h.1
      · rw [chi_false h7, mul_zero, zero_add]
        exact chi_mono fun h => h.1
    rw [expect_eq_rcMean u C β A, expect_eq_rcMean u C β (C k ∆ A)]
    rw [expect_eq_rcMean u C β (C k)] at hc0 ⊢
    have h7 := mul_le_mul_of_nonneg_right h5 hc0
    linarith
  generalize rcMean (insert k u) C β _ = X at *
  generalize rcMean u C β _ = B at *
  generalize expect (insert k u) C (fun _ => β) (spinProd A) = eA at *
  generalize expect (insert k u) C (fun _ => β) (spinProd (C k)) = eC at *
  generalize expect (insert k u) C (fun _ => β) (spinProd (C k ∆ A)) = eD at *
  generalize expect u C (fun _ => β) (spinProd A) = a at *
  generalize expect u C (fun _ => β) (spinProd (C k)) = c at *
  generalize expect u C (fun _ => β) (spinProd (C k ∆ A)) = d at *
  generalize Real.tanh β = t at *
  have hD : 0 < 1 + t * c := by positivity
  refine le_of_mul_le_mul_right ?_ (mul_pos hD hD)
  have ht : 0 ≤ (1 + t) * (1 - t) := mul_nonneg (by linarith) (by linarith)
  have h8 : B * (1 + t * c) ≤ d - a * c := by nlinarith [mul_nonneg hB hc0]
  calc _ = (1 + t) * (1 + t * c) * ((1 + t * c) * X) := by ring
    _ = (1 + t) * (1 - t) * (B * (1 + t * c)) := by rw [hX]; ring
    _ ≤ (1 + t) * (1 - t) * (d - a * c) := mul_le_mul_of_nonneg_left h8 ht
    _ = eD * (1 + t * c) * (1 + t * c) - eC * (1 + t * c) * (eA * (1 + t * c)) := by
        rw [h1, h2, h3]
        ring
    _ = _ := by ring

/-! ### The sites that are not connected to a field -/

open scoped Classical in
/-- The sites whose spin is not forced to be plus by the open interactions. For pairs and fields
these are the sites that are not connected to a field. -/
def offSet (C : κ → Finset V) (ω : Finset κ) : Finset V := univ.filter fun x => ¬Conn C ω {x}

private theorem mem_offSet {C : κ → Finset V} {ω : Finset κ} {x : V} :
    x ∈ offSet C ω ↔ ¬Conn C ω {x} := by
  simp [offSet]

private theorem spin_eq_one {b : Bool} : spin b = 1 ↔ b = true := by
  cases b <;> norm_num [spin]

omit [Fintype V] [DecidableEq V] in
private theorem spinProd_single (x : V) (σ : V → Bool) : spinProd {x} σ = spin (σ x) :=
  prod_singleton _ _

/-- An open interaction does not have exactly one site in `offSet`. -/
private theorem card_inter_offSet_ne {C : κ → Finset V} {ω : Finset κ} {k : κ} (hk : k ∈ ω) :
    (C k ∩ offSet C ω).card ≠ 1 := fun h => by
  obtain ⟨x, hx⟩ := card_eq_one.1 h
  have h1 : Conn C ω (C k \ offSet C ω) := conn_of_forall fun y hy => by
    have h2 := (mem_sdiff.1 hy).2
    rwa [mem_offSet, not_not] at h2
  have h2 := (conn_of_mem (C := C) hk).symmDiff h1
  have h3 : C k ∆ (C k \ offSet C ω) = C k ∩ offSet C ω := by
    ext y
    simp only [mem_symmDiff, mem_sdiff, mem_inter]
    tauto
  rw [h3, hx] at h2
  have h4 : x ∈ C k ∩ offSet C ω := hx ▸ mem_singleton_self x
  exact mem_offSet.1 (mem_inter.1 h4).2 h2

private theorem offSet_union_eq_iff [DecidableEq κ] {s : Finset κ} {C : κ → Finset V}
    {S : Finset V} {ω₁ ω₂ : Finset κ} (h1 : ω₁ ⊆ inner s C S) (h2 : ∀ k ∈ ω₂, C k ∩ S = ∅) :
    offSet C (ω₁ ∪ ω₂) = S ↔ ∀ y ∈ Sᶜ, Conn C ω₂ {y} := by
  have hout {k : κ} (hk : k ∈ ω₂) {x : V} (hx : x ∈ C k) : x ∉ S := fun h => by
    have h3 := mem_inter.2 ⟨hx, h⟩
    rw [h2 k hk] at h3
    exact notMem_empty x h3
  have hin {k : κ} (hk : k ∈ ω₁) : C k ⊆ S ∧ (C k).card = 2 := (mem_filter.1 (h1 hk)).2
  have ha {y : V} (hy : y ∈ S) : ¬Conn C (ω₁ ∪ ω₂) {y} := fun h => by
    have h3 := h (fun x => decide (x ∉ S)) (mem_satSet.2 fun k hk => by
      rcases mem_union.1 hk with hk | hk
      · rw [spinProd, prod_congr rfl fun x hx => show spin (decide (x ∉ S)) = -1 by
          simp [(hin hk).1 hx, spin], prod_const, (hin hk).2]
        norm_num
      · exact prod_eq_one fun x hx => by simp [hout hk hx, spin])
    rw [spinProd_single, spin_eq_one] at h3
    simp [hy] at h3
  have hb {y : V} (hy : y ∉ S) : Conn C (ω₁ ∪ ω₂) {y} ↔ Conn C ω₂ {y} := by
    refine ⟨fun h σ hσ => ?_, Conn.mono subset_union_right⟩
    have h3 := h (fun x => if x ∈ S then true else σ x) (mem_satSet.2 fun k hk => by
      rcases mem_union.1 hk with hk | hk
      · exact prod_eq_one fun x hx => by simp [(hin hk).1 hx, spin]
      · rw [← mem_satSet.1 hσ k hk]
        exact prod_congr rfl fun x hx => by simp [hout hk hx])
    rw [spinProd_single] at h3 ⊢
    simpa [hy] using h3
  constructor
  · intro h y hy
    rw [mem_compl] at hy
    rw [← hb hy]
    rw [← h, mem_offSet, not_not] at hy
    exact hy
  · intro h
    ext y
    rw [mem_offSet]
    by_cases hy : y ∈ S
    · exact iff_of_true (ha hy) hy
    · exact iff_of_false (not_not.2 ((hb hy).2 (h y (mem_compl.2 hy)))) hy

private theorem mem_satSet_union [DecidableEq κ] {C : κ → Finset V} {S : Finset V}
    {ω₁ ω₂ : Finset κ} (h2 : ∀ k ∈ ω₂, C k ∩ S = ∅) (h : ∀ y ∈ Sᶜ, Conn C ω₂ {y})
    {σ : V → Bool} : σ ∈ satSet C (ω₁ ∪ ω₂) ↔ σ ∈ satSet C ω₁ ∧ ∀ y ∈ Sᶜ, σ y = true := by
  constructor
  · intro hσ
    refine ⟨mem_satSet.2 fun k hk => mem_satSet.1 hσ k (mem_union_left _ hk), fun y hy => ?_⟩
    have h3 := h y hy σ (mem_satSet.2 fun k hk => mem_satSet.1 hσ k (mem_union_right _ hk))
    rwa [spinProd_single, spin_eq_one] at h3
  · rintro ⟨h3, h4⟩
    refine mem_satSet.2 fun k hk => ?_
    rcases mem_union.1 hk with hk | hk
    · exact mem_satSet.1 h3 k hk
    · refine prod_eq_one fun x hx => spin_eq_one.2 (h4 x (mem_compl.2 fun h5 => ?_))
      have h6 := mem_inter.2 ⟨hx, h5⟩
      rw [h2 k hk] at h6
      exact notMem_empty x h6

/-- Fixing the spins outside `S` to be plus does not change the means of products of spins in `S`
for the inner interactions. -/
private theorem sum_inner_plus (s : Finset κ) (C : κ → Finset V) (β : ℝ) {S A : Finset V}
    (hA : A ⊆ S) : ∑ σ, Real.exp (energy (inner s C S) C (fun _ => β) σ) *
      (chi (∀ y ∈ Sᶜ, σ y = true) * spinProd A σ) =
      (1 / 2) ^ Sᶜ.card * (∑ σ, Real.exp (energy (inner s C S) C (fun _ => β) σ)) *
        expect (inner s C S) C (fun _ => β) (spinProd A) := by
  have hZ : 0 < ∑ σ, Real.exp (energy (inner s C S) C (fun _ => β) σ) :=
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hN (D : Finset V) : ∑ σ, Real.exp (energy (inner s C S) C (fun _ => β) σ) * spinProd D σ =
      (∑ σ, Real.exp (energy (inner s C S) C (fun _ => β) σ)) *
        expect (inner s C S) C (fun _ => β) (spinProd D) := by
    rw [expect, mul_div_cancel₀ _ hZ.ne']
  have hP (σ : V → Bool) : chi (∀ y ∈ Sᶜ, σ y = true) =
      (1 / 2) ^ Sᶜ.card * ∑ D ∈ Sᶜ.powerset, spinProd D σ := by
    have h1 (y : V) : chi (σ y = true) = 1 / 2 * (1 + spin (σ y)) := by
      cases h : σ y
      · rw [chi_false (by simp)]
        norm_num [spin]
      · rw [chi_true rfl]
        norm_num [spin]
    rw [← prod_chi, prod_congr rfl fun y _ => h1 y, prod_mul_distrib, prod_const, prod_one_add]
    rfl
  have h2 (σ : V → Bool) : Real.exp (energy (inner s C S) C (fun _ => β) σ) *
      (chi (∀ y ∈ Sᶜ, σ y = true) * spinProd A σ) = ∑ D ∈ Sᶜ.powerset, (1 / 2) ^ Sᶜ.card *
        (Real.exp (energy (inner s C S) C (fun _ => β) σ) * spinProd (D ∆ A) σ) := by
    rw [hP, mul_sum, sum_mul, mul_sum]
    exact sum_congr rfl fun D _ => by rw [← spinProd_mul]; ring
  simp only [h2]
  rw [sum_comm, sum_eq_single_of_mem ∅ (empty_mem_powerset _) fun D hD hD0 => ?_]
  · rw [← mul_sum, hN, show (∅ : Finset V) ∆ A = A from bot_symmDiff A]
    ring
  · obtain ⟨y, hy⟩ := ne_empty_iff_nonempty.1 hD0
    have hyS := mem_compl.1 (mem_powerset.1 hD hy)
    rw [← mul_sum, hN, expect_eq_zero _ (a := y) (fun k hk h => hyS ((mem_filter.1 hk).2.1 h))
      (mem_symmDiff.2 (Or.inl ⟨hy, fun h => hyS (hA h)⟩)), mul_zero, mul_zero]

/-- **The sites not connected to a field see a free boundary.** Conditioned on `offSet C ω = S`, the
spins in `S` have the law of the system with the inner interactions only. -/
private theorem exists_sector (s : Finset κ) (C : κ → Finset V)
    (hC : ∀ k ∈ s, (C k).card ≤ 2) (β : ℝ) (S : Finset V) : ∃ R : ℝ, ∀ A ⊆ S,
      ∑ ω ∈ s.powerset, rcWeight C β ω * (chi (offSet C ω = S) * chi (Conn C ω A)) =
        R * expect (inner s C S) C (fun _ => β) (spinProd A) := by
  classical
  set r := Real.exp (2 * β) - 1 with hr
  set I := inner s C S with hI
  set O := s.filter fun k => C k ∩ S = ∅ with hO
  have hIO : Disjoint I O := disjoint_left.2 fun k h1 h2 => by
    obtain ⟨-, h3, h4⟩ := mem_filter.1 h1
    have h5 := (mem_filter.1 h2).2
    rw [inter_eq_left.2 h3] at h5
    rw [h5, card_empty] at h4
    omega
  refine ⟨(∑ ω ∈ O.powerset, r ^ ω.card * chi (∀ y ∈ Sᶜ, Conn C ω {y})) *
    ((Real.exp (-β) ^ I.card)⁻¹ * ((1 / 2) ^ Sᶜ.card *
      ∑ σ, Real.exp (energy I C (fun _ => β) σ))), fun A hA => ?_⟩
  have hE := (pow_pos (Real.exp_pos (-β)) I.card).ne'
  have h1 : ∑ ω ∈ I.powerset, r ^ ω.card * ∑ σ ∈ satSet C ω,
      (chi (∀ y ∈ Sᶜ, σ y = true) * spinProd A σ) = (Real.exp (-β) ^ I.card)⁻¹ *
        ((1 / 2) ^ Sᶜ.card * (∑ σ, Real.exp (energy I C (fun _ => β) σ)) *
          expect I C (fun _ => β) (spinProd A)) := by
    rw [← sum_inner_plus s C β hA, sum_exp_mul, inv_mul_cancel_left₀ hE]
  have h2 : ∑ ω ∈ s.powerset, rcWeight C β ω * (chi (offSet C ω = S) * chi (Conn C ω A)) =
      ∑ ω ∈ (I ∪ O).powerset, rcWeight C β ω * (chi (offSet C ω = S) * chi (Conn C ω A)) := by
    refine (sum_subset (powerset_mono.2 (union_subset (filter_subset _ _) (filter_subset _ _)))
      fun ω hω hω' => ?_).symm
    rw [chi_false (p := offSet C ω = S), zero_mul, mul_zero]
    intro h
    refine hω' (mem_powerset.2 fun k hk => ?_)
    have hks := mem_powerset.1 hω hk
    have h3 := card_inter_offSet_ne (C := C) hk
    rw [h] at h3
    have h4 := card_le_card (inter_subset_left (s₁ := C k) (s₂ := S))
    have h5 := hC k hks
    by_cases h6 : C k ∩ S = ∅
    · exact mem_union_right _ (mem_filter.2 ⟨hks, h6⟩)
    · have h7 := card_pos.2 (ne_empty_iff_nonempty.1 h6)
      have h8 : C k ∩ S = C k := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact mem_union_left _ (mem_filter.2 ⟨hks, inter_eq_left.1 h8, by rw [h8] at h3 h7; omega⟩)
  have h3 : ∑ ω ∈ (I ∪ O).powerset, rcWeight C β ω *
      (chi (offSet C ω = S) * chi (Conn C ω A)) =
      ∑ p ∈ O.powerset ×ˢ I.powerset, (r ^ p.1.card * chi (∀ y ∈ Sᶜ, Conn C p.1 {y})) *
        (r ^ p.2.card * ∑ σ ∈ satSet C p.2, chi (∀ y ∈ Sᶜ, σ y = true) * spinProd A σ) := by
    symm
    refine sum_nbij' (fun p => p.2 ∪ p.1) (fun ω => (ω ∩ O, ω ∩ I)) (fun p hp => ?_)
      (fun ω hω => ?_) (fun p hp => ?_) (fun ω hω => ?_) fun p hp => ?_
    · obtain ⟨h4, h5⟩ := mem_product.1 hp
      exact mem_powerset.2 (union_subset_union (mem_powerset.1 h5) (mem_powerset.1 h4))
    · exact mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_powerset.2 inter_subset_right⟩
    · obtain ⟨h4, h5⟩ := mem_product.1 hp
      rw [mem_powerset] at h4 h5
      refine Prod.ext ?_ ?_
      · change (p.2 ∪ p.1) ∩ O = p.1
        rw [union_inter_distrib_right, inter_eq_left.2 h4,
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left h5 hIO), empty_union]
      · change (p.2 ∪ p.1) ∩ I = p.2
        rw [union_inter_distrib_right, inter_eq_left.2 h5,
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left h4 hIO.symm), union_empty]
    · change ω ∩ I ∪ ω ∩ O = ω
      rw [← inter_union_distrib_left]
      exact inter_eq_left.2 (mem_powerset.1 hω)
    · obtain ⟨h4, h5⟩ := mem_product.1 hp
      rw [mem_powerset] at h4 h5
      have h6 : ∀ k ∈ p.1, C k ∩ S = ∅ := fun k hk => (mem_filter.1 (h4 hk)).2
      have h7 := offSet_union_eq_iff h5 h6
      have h8 : (p.2 ∪ p.1).card = p.2.card + p.1.card :=
        card_union_of_disjoint (disjoint_of_subset_left h5 (disjoint_of_subset_right h4 hIO))
      change _ = rcWeight C β (p.2 ∪ p.1) *
        (chi (offSet C (p.2 ∪ p.1) = S) * chi (Conn C (p.2 ∪ p.1) A))
      by_cases h9 : ∀ y ∈ Sᶜ, Conn C p.1 {y}
      · have h10 : ∑ σ ∈ satSet C (p.2 ∪ p.1), spinProd A σ =
            ∑ σ ∈ satSet C p.2, chi (∀ y ∈ Sᶜ, σ y = true) * spinProd A σ := by
          refine (sum_congr rfl fun σ hσ => ?_).trans (sum_subset (fun σ hσ =>
            ((mem_satSet_union h6 h9).1 hσ).1) fun σ hσ hσ' => ?_)
          · rw [chi_true ((mem_satSet_union h6 h9).1 hσ).2, one_mul]
          · rw [chi_false fun h => hσ' ((mem_satSet_union h6 h9).2 ⟨hσ, h⟩), zero_mul]
        rw [sum_satSet_spinProd] at h10
        rw [← h10, chi_true h9, chi_true (h7.2 h9), one_mul, rcWeight, h8, pow_add, ← hr]
        ring
      · rw [chi_false h9, chi_false (mt h7.1 h9)]
        ring
  rw [h2, h3, sum_product]
  refine (sum_mul_sum O.powerset I.powerset
    (fun ω => r ^ ω.card * chi (∀ y ∈ Sᶜ, Conn C ω {y})) fun ω => r ^ ω.card *
      ∑ σ ∈ satSet C ω, chi (∀ y ∈ Sᶜ, σ y = true) * spinProd A σ).symm.trans ?_
  rw [h1]
  ring

/-- **The sum of the covariances.** All interactions are pairs and fields, with the same coupling
`β ≥ 0`. Let `c` be a lower bound, for every set `S` of sites that contains `a`, on the sum over the
interactions with exactly one site `x` in `S` of the correlation of the spins at `a` and `x` in `S`
with free boundary. Then the sum over all interactions of the covariance of their spin product with
the spin at `a` is at least `(1 + tanh β) c` times one minus the mean spin at `a`. -/
theorem sum_covariance_ge (s : Finset κ) (C : κ → Finset V) (hC : ∀ k ∈ s, (C k).card ≤ 2) {β : ℝ}
    (hβ : 0 ≤ β) (a : V) {c : ℝ} (hc : ∀ S : Finset V, a ∈ S → c ≤ ∑ k ∈ cut s C S,
      expect (inner s C S) C (fun _ => β) (spinProd ({a} ∆ (C k ∩ S)))) :
    (1 + Real.tanh β) * (c * (1 - expect s C (fun _ => β) (spinProd {a}))) ≤
      ∑ k ∈ s, (expect s C (fun _ => β) (spinProd (C k ∆ {a})) -
        expect s C (fun _ => β) (spinProd (C k)) * expect s C (fun _ => β) (spinProd {a})) := by
  classical
  have hM := sum_rcWeight_pos s C β
  have hw := rcWeight_nonneg hβ C
  refine le_trans ?_ (sum_le_sum fun k hk => covariance_ge C hβ hk {a})
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (add_nonneg zero_le_one (tanh_nonneg hβ))
  have h1 : 1 - expect s C (fun _ => β) (spinProd {a}) =
      (∑ ω ∈ s.powerset, rcWeight C β ω * chi (a ∈ offSet C ω)) /
        ∑ ω ∈ s.powerset, rcWeight C β ω := by
    rw [expect_eq_rcMean, rcMean, eq_div_iff hM.ne', sub_mul, div_mul_cancel₀ _ hM.ne', one_mul,
      ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : Conn C ω {a}
    · rw [chi_true h, chi_false fun h' => mem_offSet.1 h' h]
      ring
    · rw [chi_false h, chi_true (mem_offSet.2 h)]
      ring
  rw [h1]
  simp only [rcMean]
  rw [← sum_div, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hM.le
  rw [sum_comm]
  -- split according to the set of sites that are not connected to a field
  have h2 (ω : Finset κ) : chi (a ∈ offSet C ω) =
      ∑ S ∈ univ.filter (a ∈ ·), chi (offSet C ω = S) := by
    by_cases h : a ∈ offSet C ω
    · rw [sum_eq_single_of_mem (offSet C ω) (mem_filter.2 ⟨mem_univ _, h⟩) fun S _ hS =>
        chi_false hS.symm, chi_true h, chi_true rfl]
    · rw [chi_false h]
      exact (sum_eq_zero fun S hS => chi_false
        fun h' : offSet C ω = S => h (h' ▸ (mem_filter.1 hS).2)).symm
  have h3 : ∀ S ∈ univ.filter (a ∈ ·),
      c * ∑ ω ∈ s.powerset, rcWeight C β ω * chi (offSet C ω = S) ≤
        ∑ ω ∈ s.powerset, rcWeight C β ω * (chi (offSet C ω = S) *
          ∑ k ∈ cut s C S, chi (Conn C ω ({a} ∆ (C k ∩ S)))) := by
    intro S hS
    have haS := (mem_filter.1 hS).2
    obtain ⟨R, hR⟩ := exists_sector s C hC β S
    have hR0 : ∑ ω ∈ s.powerset, rcWeight C β ω * chi (offSet C ω = S) = R := by
      have h4 := hR ∅ (empty_subset S)
      rw [expect_spinProd_empty, mul_one] at h4
      rw [← h4]
      exact sum_congr rfl fun ω _ => by
        rw [chi_true (p := Conn C ω ∅) (fun _ _ => prod_empty), mul_one]
    have hRn : 0 ≤ R := hR0 ▸ sum_nonneg fun ω _ => mul_nonneg (hw ω) (chi_nonneg _)
    rw [hR0]
    simp only [mul_sum]
    rw [sum_comm]
    have h5 : ∀ k ∈ cut s C S, ∑ ω ∈ s.powerset, rcWeight C β ω *
        (chi (offSet C ω = S) * chi (Conn C ω ({a} ∆ (C k ∩ S)))) =
          R * expect (inner s C S) C (fun _ => β) (spinProd ({a} ∆ (C k ∩ S))) := fun k _ =>
      hR _ fun y hy => by
        rcases mem_symmDiff.1 hy with h | h
        exacts [mem_singleton.1 h.1 ▸ haS, (mem_inter.1 h.1).2]
    rw [sum_congr rfl h5, ← mul_sum, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hc S haS) hRn
  calc c * ∑ ω ∈ s.powerset, rcWeight C β ω * chi (a ∈ offSet C ω) =
        ∑ S ∈ univ.filter (a ∈ ·),
          c * ∑ ω ∈ s.powerset, rcWeight C β ω * chi (offSet C ω = S) := by
        simp only [h2, mul_sum]
        rw [sum_comm]
    _ ≤ ∑ S ∈ univ.filter (a ∈ ·), ∑ ω ∈ s.powerset, rcWeight C β ω * (chi (offSet C ω = S) *
          ∑ k ∈ cut s C S, chi (Conn C ω ({a} ∆ (C k ∩ S)))) := sum_le_sum h3
    _ = ∑ ω ∈ s.powerset, rcWeight C β ω * ∑ S ∈ univ.filter (a ∈ ·), (chi (offSet C ω = S) *
          ∑ k ∈ cut s C S, chi (Conn C ω ({a} ∆ (C k ∩ S)))) := by
        rw [sum_comm]
        simp only [mul_sum]
    _ ≤ _ := by
        refine sum_le_sum fun ω _ => ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hw ω)
        have hn : 0 ≤ ∑ k ∈ s, chi (k ∉ ω) * chi (Conn C ω (C k ∆ {a}) ∧ ¬Conn C ω {a}) :=
          sum_nonneg fun k _ => mul_nonneg (chi_nonneg _) (chi_nonneg _)
        by_cases h : a ∈ offSet C ω
        swap
        · refine (sum_eq_zero fun S hS => ?_).trans_le hn
          rw [chi_false fun h' : offSet C ω = S => h (h' ▸ (mem_filter.1 hS).2), zero_mul]
        rw [sum_eq_single_of_mem (offSet C ω) (mem_filter.2 ⟨mem_univ _, h⟩) fun S _ hS => by
          rw [chi_false hS.symm, zero_mul], chi_true rfl, one_mul]
        refine le_trans (sum_le_sum fun k hk => ?_) (sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) fun k _ _ => mul_nonneg (chi_nonneg _) (chi_nonneg _))
        have hk1 : k ∉ ω := fun hk' => card_inter_offSet_ne (C := C) hk' (mem_filter.1 hk).2
        rw [chi_true hk1, one_mul]
        refine chi_mono fun h4 => ⟨?_, mem_offSet.1 h⟩
        have h5 : Conn C ω (C k \ offSet C ω) := conn_of_forall fun y hy => by
          have h6 := (mem_sdiff.1 hy).2
          rwa [mem_offSet, not_not] at h6
        have h7 : ({a} ∆ (C k ∩ offSet C ω)) ∆ (C k \ offSet C ω) = C k ∆ {a} := by
          ext y
          simp only [mem_symmDiff, mem_sdiff, mem_inter]
          tauto
        exact h7 ▸ h4.symmDiff h5

/-- **The derivative in `β`** of the mean of a product of spins is the sum over the interactions of
the covariances. -/
theorem hasDerivAt_expect (s : Finset κ) (C : κ → Finset V) (A : Finset V) (β : ℝ) :
    HasDerivAt (fun b => expect s C (fun _ => b) (spinProd A))
      (∑ k ∈ s, (expect s C (fun _ => β) (spinProd (C k ∆ A)) -
        expect s C (fun _ => β) (spinProd (C k)) * expect s C (fun _ => β) (spinProd A))) β := by
  have hZ (b : ℝ) : 0 < ∑ σ, Real.exp (energy s C (fun _ => b) σ) :=
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hE (σ : V → Bool) : HasDerivAt (fun b => Real.exp (energy s C (fun _ => b) σ))
      (Real.exp (energy s C (fun _ => β) σ) * ∑ k ∈ s, spinProd (C k) σ) β := by
    refine HasDerivAt.exp ?_
    have h := (hasDerivAt_id β).mul_const (∑ k ∈ s, spinProd (C k) σ)
    rw [one_mul] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b => (mul_sum _ _ _).symm)
  have h1 := (HasDerivAt.fun_sum (u := univ) fun σ _ => (hE σ).mul_const (spinProd A σ)).div
    (HasDerivAt.fun_sum (u := univ) fun σ _ => hE σ) (hZ β).ne'
  refine h1.congr_deriv ?_
  have h2 : ∑ σ, Real.exp (energy s C (fun _ => β) σ) * (∑ k ∈ s, spinProd (C k) σ) *
      spinProd A σ = ∑ k ∈ s, ∑ σ, Real.exp (energy s C (fun _ => β) σ) * spinProd (C k ∆ A) σ := by
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun k _ => by rw [← spinProd_mul]; ring
  have h3 : ∑ σ, Real.exp (energy s C (fun _ => β) σ) * (∑ k ∈ s, spinProd (C k) σ) =
      ∑ k ∈ s, ∑ σ, Real.exp (energy s C (fun _ => β) σ) * spinProd (C k) σ := by
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => mul_sum _ _ _
  rw [h2, h3]
  simp only [expect]
  have h4 := (hZ β).ne'
  rw [sum_sub_distrib, ← sum_mul, ← sum_div, ← sum_div]
  field_simp

end RandomCluster

section Lattice

open MeasureTheory IsingContour IsingOrder IsingCritical IsingPlusState IsingFiniteSizeCriterion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The lattice model as a system of pairs and fields -/

/-- The sites of `B` that lie in `Λ`. -/
private def sub (Λ B : Finset (ι → ℤ)) : Finset Λ := B.subtype (· ∈ Λ)

omit [DecidableEq ι] in
private theorem mem_sub {Λ B : Finset (ι → ℤ)} {x : Λ} : x ∈ sub Λ B ↔ x.1 ∈ B := mem_subtype

/-- The ends of a bond that lie in `Λ`. -/
private def bondSet (Λ : Finset (ι → ℤ)) (b : Bond ι) : Finset Λ :=
  sub Λ {b.1} ∆ sub Λ {shift b.1 b.2 1}

omit [DecidableEq ι] in
private theorem spin_glue (Λ : Finset (ι → ℤ)) (ξ : Λ → Bool) (x : ι → ℤ) :
    spin (glue Λ ξ (fun _ => true) x) = spinProd (sub Λ {x}) ξ := by
  by_cases hx : x ∈ Λ
  · have h : sub Λ {x} = {⟨x, hx⟩} := by
      ext y
      rw [mem_sub, mem_singleton, mem_singleton, Subtype.ext_iff]
    rw [glue_mem _ _ hx, h, spinProd, prod_singleton]
  · have h : sub Λ {x} = ∅ := eq_empty_of_forall_notMem fun y hy =>
      hx (mem_singleton.1 (mem_sub.1 hy) ▸ y.2)
    rw [glue_notMem _ _ hx, h, spinProd, prod_empty]
    norm_num [spin]

omit [Fintype ι] in
private theorem ne_shift (x : ι → ℤ) (i : ι) : x ≠ shift x i 1 := fun h => by
  have h1 := congrFun h i
  rw [shift_self] at h1
  omega

private theorem mem_bondSet {Λ : Finset (ι → ℤ)} {b : Bond ι} {x : Λ} :
    x ∈ bondSet Λ b ↔ x.1 = b.1 ∨ x.1 = shift b.1 b.2 1 := by
  have h := ne_shift b.1 b.2
  rw [bondSet, mem_symmDiff, mem_sub, mem_sub, mem_singleton, mem_singleton]
  constructor
  · tauto
  · rintro (h1 | h1)
    · exact Or.inl ⟨h1, fun h2 => h (h1.symm.trans h2)⟩
    · exact Or.inr ⟨h1, fun h2 => h (h2.symm.trans h1)⟩

private theorem card_bondSet_le (Λ : Finset (ι → ℤ)) (b : Bond ι) : (bondSet Λ b).card ≤ 2 := by
  have h : (bondSet Λ b).map (Function.Embedding.subtype _) ⊆ {b.1, shift b.1 b.2 1} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    rw [mem_insert, mem_singleton]
    exact mem_bondSet.1 hy
  have h1 := card_le_card h
  rw [card_map] at h1
  exact h1.trans card_le_two

private theorem boxMag_eq_expect (β : ℝ) (Λ : Finset (ι → ℤ)) (x : ι → ℤ) :
    boxMag β Λ x =
      expect (touching Λ) (bondSet Λ) (fun _ => β) (spinProd (sub Λ {x})) := by
  have h (ξ : Λ → Bool) : weight β Λ (glue Λ ξ fun _ => true) =
      Real.exp (energy (touching Λ) (bondSet Λ) (fun _ => β) ξ) := by
    rw [weight, bondSum, energy, mul_sum]
    refine congrArg _ (sum_congr rfl fun b _ => ?_)
    rw [spin_glue, spin_glue, spinProd_mul, bondSet]
  rw [boxMag, isingSpec_condDist, integral_boxLaw]
  unfold mean partition expect
  simp only [h, spin_glue]

/-- The correlations in `S` with free boundary, computed in a region that contains `S`. -/
private theorem freeCorr_eq_expect (β : ℝ) {S Λ : Finset (ι → ℤ)} (h : S ⊆ Λ) {x y : ι → ℤ}
    (hx : x ∈ S) (hy : y ∈ S) : freeCorr β S x y =
      expect (innerBonds S) (bondSet Λ) (fun _ => β) (spinProd (sub Λ {x} ∆ sub Λ {y})) := by
  let e : S ↪ Λ := ⟨fun u => ⟨u.1, h u.2⟩, fun u w huw =>
    Subtype.ext (congrArg (fun z : Λ => z.1) huw)⟩
  have hsite {p q : ι → ℤ} (hp : p ∈ S) (hq : q ∈ S) :
      (sub S {p} ∆ sub S {q}).map e = sub Λ {p} ∆ sub Λ {q} := by
    ext z
    simp only [mem_map, mem_symmDiff, mem_sub, mem_singleton]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hz
      have hzS : z.1 ∈ S := hz.elim (fun h1 => h1.1 ▸ hp) fun h1 => h1.1 ▸ hq
      exact ⟨⟨z.1, hzS⟩, hz, rfl⟩
  have hen (σ : Λ → Bool) : energy (innerBonds S) (bondSet Λ) (fun _ => β) σ =
      energy (innerBonds S) (fun b => (bondSet S b).map e) (fun _ => β) σ :=
    sum_congr rfl fun b hb => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hb
      have h3 : (bondSet S b).map e = bondSet Λ b := hsite h1 h2
      change β * spinProd _ σ = β * spinProd ((bondSet S b).map e) σ
      rw [h3]
  have h1 := expect_map e (innerBonds S) (bondSet S) (fun _ => β) (sub S {x} ∆ sub S {y})
  rw [hsite hx hy] at h1
  have h2 (ξ : S → Bool) : Real.exp (β * ∑ b ∈ innerBonds S,
      spin (glue S ξ (fun _ => true) b.1) * spin (glue S ξ (fun _ => true) (shift b.1 b.2 1))) =
      Real.exp (energy (innerBonds S) (bondSet S) (fun _ => β) ξ) := by
    rw [energy, mul_sum]
    refine congrArg _ (sum_congr rfl fun b _ => ?_)
    rw [spin_glue, spin_glue, spinProd_mul, bondSet]
  have h3 : freeCorr β S x y = expect (innerBonds S) (bondSet S) (fun _ => β)
      (spinProd (sub S {x} ∆ sub S {y})) := by
    unfold freeCorr freeMean expect
    simp only [h2]
    simp only [spin_glue, spinProd_mul]
  rw [h3, ← h1]
  simp only [expect, hen]

private theorem inEnd_mem {S : Finset (ι → ℤ)} {b : Bond ι} (hb : b ∈ cutBonds S) :
    inEnd S b ∈ S := by
  have h := (mem_filter.1 hb).2
  rw [inEnd]
  split_ifs with h1
  · exact h1
  · by_contra h2
    exact h (iff_of_false h1 h2)

private theorem bondSet_inter {S Λ : Finset (ι → ℤ)} {b : Bond ι} (hb : b ∈ cutBonds S) :
    bondSet Λ b ∩ sub Λ S = sub Λ {inEnd S b} := by
  have h := (mem_filter.1 hb).2
  ext x
  rw [mem_inter, mem_bondSet, mem_sub, mem_sub, mem_singleton, inEnd]
  by_cases h1 : b.1 ∈ S
  · have h2 : shift b.1 b.2 1 ∉ S := fun h2 => h (iff_of_true h1 h2)
    rw [ite_eq_left h1]
    constructor
    · rintro ⟨h3 | h3, h4⟩
      exacts [h3, absurd (h3 ▸ h4) h2]
    · exact fun h3 => ⟨Or.inl h3, h3 ▸ h1⟩
  · have h2 : shift b.1 b.2 1 ∈ S := by
      by_contra h2
      exact h (iff_of_false h1 h2)
    rw [ite_eq_right h1]
    constructor
    · rintro ⟨h3 | h3, h4⟩
      exacts [absurd (h3 ▸ h4) h1, h3]
    · exact fun h3 => ⟨Or.inr h3, h3 ▸ h2⟩

omit [DecidableEq ι] in
private theorem card_sub_singleton {Λ : Finset (ι → ℤ)} {x : ι → ℤ} (hx : x ∈ Λ) :
    (sub Λ {x}).card = 1 :=
  card_eq_one.2 ⟨⟨x, hx⟩, by
    ext y
    rw [mem_sub, mem_singleton, mem_singleton, Subtype.ext_iff]⟩

/-- For a bond with both ends or no end in `S`. -/
private theorem bondSet_of_iff {S Λ : Finset (ι → ℤ)} (h : S ⊆ Λ) {b : Bond ι}
    (hb : b.1 ∈ S ↔ shift b.1 b.2 1 ∈ S) :
    (b.1 ∈ S ∧ bondSet Λ b ⊆ sub Λ S ∧ (bondSet Λ b).card = 2) ∨
      (b.1 ∉ S ∧ bondSet Λ b ∩ sub Λ S = ∅) := by
  by_cases h1 : b.1 ∈ S
  · have h2 := hb.1 h1
    refine Or.inl ⟨h1, fun x hx => ?_, card_eq_two.2 ⟨⟨_, h h1⟩, ⟨_, h h2⟩, fun h3 =>
      ne_shift b.1 b.2 (congrArg (fun z : Λ => z.1) h3), ?_⟩⟩
    · rw [mem_sub]
      rcases mem_bondSet.1 hx with h3 | h3 <;> rw [h3] <;> assumption
    · ext x
      rw [mem_bondSet, mem_insert, mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
  · have h2 := mt hb.2 h1
    refine Or.inr ⟨h1, eq_empty_of_forall_notMem fun x hx => ?_⟩
    obtain ⟨h3, h4⟩ := mem_inter.1 hx
    rw [mem_sub] at h4
    rcases mem_bondSet.1 h3 with h5 | h5 <;> rw [h5] at h4
    exacts [h1 h4, h2 h4]

private theorem touching_mono {S Λ : Finset (ι → ℤ)} (h : S ⊆ Λ) :
    touching S ⊆ touching Λ := fun b hb => by
  rw [mem_touching] at hb ⊢
  exact hb.imp (fun h1 => h h1) fun h1 => h h1

private theorem inner_eq {S Λ : Finset (ι → ℤ)} (h : S ⊆ Λ) :
    SimonLieb.inner (touching Λ) (bondSet Λ) (sub Λ S) = innerBonds S := by
  ext b
  rw [SimonLieb.inner, innerBonds, mem_filter, mem_filter]
  constructor
  · rintro ⟨-, h1, h2⟩
    have h3 : b.1 ∈ S ↔ shift b.1 b.2 1 ∈ S := by
      by_contra h3
      have h4 : b ∈ cutBonds S := mem_filter.2 ⟨mem_touching.2 (by
        by_contra h4
        rw [not_or] at h4
        exact h3 (iff_of_false h4.1 h4.2)), h3⟩
      have h5 := bondSet_inter (Λ := Λ) h4
      rw [inter_eq_left.2 h1] at h5
      rw [h5, card_sub_singleton (h (inEnd_mem h4))] at h2
      omega
    rcases bondSet_of_iff h h3 with h4 | h4
    · exact ⟨mem_touching.2 (Or.inl h4.1), h4.1, h3.1 h4.1⟩
    · rw [inter_eq_left.2 h1] at h4
      rw [h4.2, card_empty] at h2
      omega
  · rintro ⟨h1, h2, h3⟩
    rcases bondSet_of_iff h (iff_of_true h2 h3) with h4 | h4
    · exact ⟨touching_mono h h1, h4.2⟩
    · exact absurd h2 h4.1

private theorem cut_eq {S Λ : Finset (ι → ℤ)} (h : S ⊆ Λ) :
    cut (touching Λ) (bondSet Λ) (sub Λ S) = cutBonds S := by
  ext b
  constructor
  · intro hb
    obtain ⟨-, h1⟩ := mem_filter.1 hb
    have h3 : ¬(b.1 ∈ S ↔ shift b.1 b.2 1 ∈ S) := fun h3 => by
      rcases bondSet_of_iff h h3 with h4 | h4
      · rw [inter_eq_left.2 h4.2.1, h4.2.2] at h1
        omega
      · rw [h4.2, card_empty] at h1
        omega
    refine mem_filter.2 ⟨mem_touching.2 ?_, h3⟩
    by_contra h4
    rw [not_or] at h4
    exact h3 (iff_of_false h4.1 h4.2)
  · intro hb
    exact mem_filter.2 ⟨touching_mono h (mem_filter.1 hb).1, by
      rw [bondSet_inter hb, card_sub_singleton (h (inEnd_mem hb))]⟩

/-! ### The differential inequality -/

private theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos x)

/-- The mean spin in a finite region with plus spins outside is differentiable in `β`. -/
theorem differentiable_boxMag (Λ : Finset (ι → ℤ)) (x : ι → ℤ) :
    Differentiable ℝ fun β => boxMag β Λ x := fun β => by
  simp only [boxMag_eq_expect]
  exact (hasDerivAt_expect _ _ _ β).differentiableAt

/-- **The differential inequality.** Let `β > 0`, let `Λ` be a finite region that contains the
origin, and let `c` be a lower bound on `phi β S` for the subsets `S` of `Λ` that contain the
origin. With plus spins outside `Λ`, the derivative in `β` of the mean spin `m` at the origin is at
least `2 / (1 - exp (-2 β))` times `c (1 - m)`. -/
theorem deriv_boxMag_ge {β : ℝ} (hβ : 0 < β) {Λ : Finset (ι → ℤ)} (h0 : 0 ∈ Λ) {c : ℝ}
    (hc : ∀ S ⊆ Λ, 0 ∈ S → c ≤ phi β S) :
    2 / (1 - Real.exp (-(2 * β))) * (c * (1 - boxMag β Λ 0)) ≤
      deriv (fun b => boxMag b Λ 0) β := by
  have ht := tanh_pos hβ
  have hs : sub Λ {0} = {⟨0, h0⟩} := by
    ext y
    rw [mem_sub, mem_singleton, mem_singleton, Subtype.ext_iff]
  have key := sum_covariance_ge (touching Λ) (bondSet Λ) (fun b _ => card_bondSet_le Λ b) hβ.le
    ⟨0, h0⟩ (c := c / Real.tanh β) fun T hT => by
      have hT' : sub Λ (T.map (Function.Embedding.subtype _)) = T := by
        ext x
        rw [mem_sub, mem_map]
        exact ⟨fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      have hS : T.map (Function.Embedding.subtype _) ⊆ Λ := fun x hx => by
        obtain ⟨y, -, rfl⟩ := mem_map.1 hx
        exact y.2
      have h0S : (0 : ι → ℤ) ∈ T.map (Function.Embedding.subtype _) :=
        mem_map.2 ⟨⟨0, h0⟩, hT, rfl⟩
      generalize T.map (Function.Embedding.subtype _) = S at *
      subst hT'
      rw [div_le_iff₀ ht, inner_eq hS, cut_eq hS, sum_mul]
      refine (hc S hS h0S).trans_eq (sum_congr rfl fun b hb => ?_)
      rw [bondSet_inter hb, freeCorr_eq_expect β hS h0S (inEnd_mem hb), hs, mul_comm]
  rw [show (fun b => boxMag b Λ 0) = fun b => expect (touching Λ) (bondSet Λ) (fun _ => b)
    (spinProd (sub Λ {0})) from funext fun b => boxMag_eq_expect b Λ 0,
    (hasDerivAt_expect _ _ _ β).deriv, boxMag_eq_expect, hs]
  refine le_trans (le_of_eq ?_) key
  have hpos : 0 < 1 - Real.exp (-(2 * β)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have h1 : (1 + Real.tanh β) / Real.tanh β = 2 / (1 - Real.exp (-(2 * β))) := by
    rw [div_eq_div_iff ht.ne' hpos.ne', Real.tanh_eq]
    have h2 : Real.exp (-(2 * β)) = Real.exp (-β) * Real.exp (-β) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp β * Real.exp (-β) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h4 : 0 < Real.exp β + Real.exp (-β) := by positivity
    rw [h2]
    field_simp
    linear_combination (-2 * Real.exp (-β)) * h3
  rw [← h1]
  ring

/-! ### Integration -/

/-- **Monotonicity of the finite-size quantity.** For `0 ≤ β ≤ β'` one has
`phi β S ≤ phi β' S`, by the second Griffiths inequality. -/
theorem phi_mono {β β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β') {S : Finset (ι → ℤ)} (h0 : 0 ∈ S) :
    phi β S ≤ phi β' S := by
  refine sum_le_sum fun b hb => mul_le_mul (BeliefPropagation.Ising.tanh_mono h) ?_
    (freeCorr_nonneg hβ _ _ _) (tanh_nonneg (hβ.trans h))
  rw [freeCorr_eq_expect β subset_rfl h0 (inEnd_mem hb),
    freeCorr_eq_expect β' subset_rfl h0 (inEnd_mem hb)]
  exact expect_spinProd_mono _ _ (fun _ _ => hβ) (fun _ _ => h) _

private theorem phi_zero (S : Finset (ι → ℤ)) : phi 0 S = 0 :=
  sum_eq_zero fun _ _ => by rw [Real.tanh_zero, zero_mul]

private theorem pos_of_one_le_phi {β₀ : ℝ} (h0 : 0 ≤ β₀)
    (h : ∀ S : Finset (ι → ℤ), 0 ∈ S → 1 ≤ phi β₀ S) : 0 < β₀ := by
  refine h0.lt_of_ne fun h1 => ?_
  have h2 := h {0} (mem_singleton_self 0)
  rw [← h1, phi_zero] at h2
  norm_num at h2

/-- **A lower bound on the mean spin, uniform in the region.** If `phi β₀ S ≥ 1` at some `β₀ ≥ 0`
for every finite set `S` that contains the origin, then for every `β ≥ β₀` and every finite region
with plus spins outside, the mean spin at the origin is at least
`1 - (exp (2 β₀) - 1) / (exp (2 β) - 1)`. -/
theorem boxMag_ge_of_one_le_phi {β₀ β : ℝ} (h0 : 0 ≤ β₀) (hβ : β₀ ≤ β)
    (h : ∀ S : Finset (ι → ℤ), 0 ∈ S → 1 ≤ phi β₀ S) {Λ : Finset (ι → ℤ)} (hΛ : 0 ∈ Λ) :
    1 - (Real.exp (2 * β₀) - 1) / (Real.exp (2 * β) - 1) ≤ boxMag β Λ 0 := by
  have hpos := pos_of_one_le_phi h0 h
  have hE {b : ℝ} (hb : 0 < b) : 0 < Real.exp (2 * b) - 1 :=
    sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith))
  have hder (b : ℝ) : HasDerivAt (fun b => (Real.exp (2 * b) - 1) * (1 - boxMag b Λ 0))
      (Real.exp (2 * b) * 2 * (1 - boxMag b Λ 0) +
        (Real.exp (2 * b) - 1) * -deriv (fun b => boxMag b Λ 0) b) b := by
    have h1 : HasDerivAt (fun b : ℝ => Real.exp (2 * b) - 1) (Real.exp (2 * b) * 2) b := by
      have h2 := ((hasDerivAt_id b).const_mul (2 : ℝ)).exp.sub_const 1
      rwa [mul_one] at h2
    exact h1.mul ((differentiable_boxMag Λ 0 b).hasDerivAt.const_sub 1)
  have hanti : AntitoneOn (fun b => (Real.exp (2 * b) - 1) * (1 - boxMag b Λ 0)) (Set.Ici β₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici β₀)
      (fun b _ => (hder b).continuousAt.continuousWithinAt)
      (fun b _ => (hder b).differentiableAt.differentiableWithinAt) fun b hb => ?_
    rw [interior_Ici] at hb
    have hb0 : 0 < b := hpos.trans hb
    have h1 := deriv_boxMag_ge hb0 hΛ (c := 1) fun S _ hS =>
      (h S hS).trans (phi_mono h0 (le_of_lt hb) hS)
    have h2 : 2 / (1 - Real.exp (-(2 * b))) =
        2 * Real.exp (2 * b) / (Real.exp (2 * b) - 1) := by
      have h3 : 0 < 1 - Real.exp (-(2 * b)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      have h4 : Real.exp (2 * b) * Real.exp (-(2 * b)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [div_eq_div_iff h3.ne' (hE hb0).ne']
      linear_combination 2 * h4
    rw [h2, one_mul, div_mul_eq_mul_div, div_le_iff₀ (hE hb0)] at h1
    rw [(hder b).deriv]
    linarith
  have h1 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hβ) hβ
  have h2 := boxMag_nonneg h0 Λ 0
  have h3 := hE (hpos.trans_le hβ)
  have h4 := hE hpos
  rw [sub_le_comm, le_div_iff₀ h3]
  have h5 : (Real.exp (2 * β₀) - 1) * (1 - boxMag β₀ Λ 0) ≤ Real.exp (2 * β₀) - 1 :=
    mul_le_of_le_one_right h4.le (by linarith)
  linarith [h1.trans h5]

/-- The same lower bound for the spontaneous magnetisation. It holds in every dimension. -/
theorem spontMag_ge_of_one_le_phi {β₀ β : ℝ} (h0 : 0 ≤ β₀) (hβ : β₀ ≤ β)
    (h : ∀ S : Finset (ι → ℤ), 0 ∈ S → 1 ≤ phi β₀ S) :
    1 - (Real.exp (2 * β₀) - 1) / (Real.exp (2 * β) - 1) ≤ spontMag ι β :=
  le_ciInf fun n => boxMag_ge_of_one_le_phi h0 hβ h (mem_cube_iff.2 (Finset.sup_le fun _ _ => by
    simp))

private theorem lower_bound_pos {β₀ β : ℝ} (h0 : 0 ≤ β₀) (h : β₀ < β) :
    0 < 1 - (Real.exp (2 * β₀) - 1) / (Real.exp (2 * β) - 1) := by
  rw [sub_pos, div_lt_one (sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith)))]
  exact sub_lt_sub_right (Real.exp_lt_exp.2 (by linarith)) 1

/-! ### Sharpness -/

/-- **Sharpness, in every dimension.** If the spontaneous magnetisation is zero at some `β'`, then
for every `β` with `0 ≤ β < β'` there is a finite set `S` that contains the origin with
`phi β S < 1`. -/
theorem exists_phi_lt_one_of_spontMag_eq_zero {β β' : ℝ} (hβ : 0 ≤ β) (h : β < β')
    (hm : spontMag ι β' = 0) : ∃ S : Finset (ι → ℤ), 0 ∈ S ∧ phi β S < 1 := by
  by_contra hc
  push Not at hc
  have h1 := spontMag_ge_of_one_le_phi hβ h.le hc
  rw [hm] at h1
  exact (lower_bound_pos hβ h).not_ge h1

/-- **Sharpness of the phase transition.** For `d ≥ 2` and `β ≥ 0`, there is a finite set `S` that
contains the origin with `phi β S < 1` if and only if `β` is below the critical value. -/
theorem exists_phi_lt_one_iff [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β) :
    (∃ S : Finset (ι → ℤ), 0 ∈ S ∧ phi β S < 1) ↔ β < criticalBeta ι := by
  refine ⟨fun ⟨S, h0, h⟩ => lt_criticalBeta_of_phi_lt_one hβ h0 h, fun h => ?_⟩
  obtain ⟨b, h1, h2⟩ := exists_between h
  exact exists_phi_lt_one_of_spontMag_eq_zero hβ h1
    (spontMag_eq_zero_of_lt_criticalBeta (hβ.trans h1.le) h2)

/-- For `d ≥ 2` the critical value is the supremum of the `β ≥ 0` for which `phi β S < 1` for some
finite set `S` that contains the origin. -/
theorem criticalBeta_eq_sSup_phi [Nontrivial ι] : criticalBeta ι =
    sSup {β : ℝ | 0 ≤ β ∧ ∃ S : Finset (ι → ℤ), 0 ∈ S ∧ phi β S < 1} := by
  have h0 : 0 < criticalBeta ι := lt_of_lt_of_le (by positivity) criticalBeta_mem_Icc.1
  have h : {β : ℝ | 0 ≤ β ∧ ∃ S : Finset (ι → ℤ), 0 ∈ S ∧ phi β S < 1} =
      Set.Ico 0 (criticalBeta ι) :=
    Set.ext fun _ => and_congr_right exists_phi_lt_one_iff
  rw [h, csSup_Ico h0]

/-- **Finite susceptibility below the critical value, and only there.** For `d ≥ 2` and `β ≥ 0` the
two-point function of the plus state is summable over the lattice if and only if `β` is below the
critical value. -/
theorem summable_plusState_iff_lt_criticalBeta [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β) :
    (Summable fun x => ∫ τ, spin (τ 0) * spin (τ x) ∂(plusState ι β : Measure (Config ι))) ↔
      β < criticalBeta ι :=
  (summable_plusState_iff hβ).trans (exists_phi_lt_one_iff hβ)

/-- For `d ≥ 2` and `β ≥ 0` the two-point function with free boundary is summable over the lattice
if and only if `β` is below the critical value. -/
theorem summable_freeTwoPoint_iff_lt_criticalBeta [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β) :
    Summable (freeTwoPoint (ι := ι) β) ↔ β < criticalBeta ι :=
  (summable_freeTwoPoint_iff hβ).trans (exists_phi_lt_one_iff hβ)

/-- **Exponential decay below the critical value.** For `d ≥ 2` and `0 ≤ β` below the critical value
the two-point function of the plus state is at most a multiple of an exponential in the distance,
with the same constants for all pairs of sites. -/
theorem exists_exp_decay_of_lt_criticalBeta [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β)
    (h : β < criticalBeta ι) : ∃ c > 0, ∃ C : ℝ, ∀ x y : ι → ℤ,
      ∫ τ, spin (τ x) * spin (τ y) ∂(plusState ι β : Measure (Config ι)) ≤
        C * Real.exp (-(c * supNorm (y - x))) := by
  obtain ⟨S, h0, h1⟩ := (exists_phi_lt_one_iff hβ).2 h
  exact exists_exp_decay hβ h0 h1

/-- **A lower bound on the spontaneous magnetisation.** For `d ≥ 2` and `β` at or above the critical
value `β_c`, the spontaneous magnetisation is at least
`1 - (exp (2 β_c) - 1) / (exp (2 β) - 1)`. This is positive for `β > β_c` and grows linearly in
`β - β_c` near `β_c`. -/
theorem spontMag_ge_of_criticalBeta_le [Nontrivial ι] {β : ℝ} (h : criticalBeta ι ≤ β) :
    1 - (Real.exp (2 * criticalBeta ι) - 1) / (Real.exp (2 * β) - 1) ≤ spontMag ι β :=
  spontMag_ge_of_one_le_phi (le_trans (by positivity) criticalBeta_mem_Icc.1) h
    fun _ => one_le_phi_criticalBeta

/-- **Dimension one.** On `ℤ` the two-point function of the plus state decays exponentially for
every `β ≥ 0`. -/
theorem exists_exp_decay_dim_one {β : ℝ} (hβ : 0 ≤ β) : ∃ c > 0, ∃ C : ℝ, ∀ x y : Fin 1 → ℤ,
    ∫ τ, spin (τ x) * spin (τ y) ∂(plusState (Fin 1) β : Measure (Config (Fin 1))) ≤
      C * Real.exp (-(c * supNorm (y - x))) := by
  obtain ⟨S, h0, h1⟩ := exists_phi_lt_one_of_spontMag_eq_zero (ι := Fin 1) hβ (lt_add_one β)
    (spontMag_dim_one (by linarith))
  exact exists_exp_decay hβ h0 h1

/-- **Sharpness of the phase transition of the Ising model on `ℤᵈ`, `d ≥ 2`.** For `0 ≤ β` below the
critical value `β_c` the two-point function of the plus state decays exponentially in the distance.
For `β` above `β_c` the spontaneous magnetisation is at least the positive number
`1 - (exp (2 β_c) - 1) / (exp (2 β) - 1)`, so by `IsingPlusState.spontMag_sq_le` the two-point
function does not decay. -/
theorem ising_sharpness {d : ℕ} (hd : 2 ≤ d) :
    (∀ β : ℝ, 0 ≤ β → β < criticalBeta (Fin d) → ∃ c > 0, ∃ C : ℝ, ∀ x y : Fin d → ℤ,
      ∫ τ, spin (τ x) * spin (τ y) ∂(plusState (Fin d) β : Measure (Config (Fin d))) ≤
        C * Real.exp (-(c * supNorm (y - x)))) ∧
    ∀ β : ℝ, criticalBeta (Fin d) < β →
      0 < 1 - (Real.exp (2 * criticalBeta (Fin d)) - 1) / (Real.exp (2 * β) - 1) ∧
        1 - (Real.exp (2 * criticalBeta (Fin d)) - 1) / (Real.exp (2 * β) - 1) ≤
          spontMag (Fin d) β ∧
        ∀ x y : Fin d → ℤ,
          (1 - (Real.exp (2 * criticalBeta (Fin d)) - 1) / (Real.exp (2 * β) - 1)) ^ 2 ≤
            ∫ τ, spin (τ x) * spin (τ y) ∂(plusState (Fin d) β : Measure (Config (Fin d))) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  have hc : 0 ≤ criticalBeta (Fin d) := le_trans (by positivity) criticalBeta_mem_Icc.1
  refine ⟨fun β h0 h => exists_exp_decay_of_lt_criticalBeta h0 h, fun β h => ?_⟩
  have h1 := lower_bound_pos hc h
  exact ⟨h1, spontMag_ge_of_criticalBeta_le h.le, fun x y => (pow_le_pow_left₀ h1.le
    (spontMag_ge_of_criticalBeta_le h.le) 2).trans (spontMag_sq_le (hc.trans h.le) x y)⟩

end Lattice

end

end SKEFTHawking.IsingSharpness
