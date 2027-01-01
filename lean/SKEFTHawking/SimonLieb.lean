import SKEFTHawking.GriffithsInequality

/-!
# The Simon-Lieb inequality

Spins `±1` sit on a finite set `V` and interact through `∑ k ∈ s, J k * spinProd (C k) σ` with all
`J k ≥ 0`, as in `GriffithsInequality`. Let `S` be a set of sites. An interaction is inner if `C k`
is a pair in `S`, and a cut interaction if `C k` has exactly one site in `S`.

* `expect_insert`: the effect of one more interaction on the mean of a product of spins.
* `expect_spinProd_mono_subset`: more interactions give larger means.
* `simon_lieb`: for `a ∈ S` and a set `B` of sites outside `S`, the mean of `σ_a σ_B` is at most the
  sum over the cut interactions `k`, with end `x` in `S` and remaining sites `D` outside `S`, of
  `tanh (J k)` times the mean of `σ_a σ_x` in the system with the inner interactions only, times the
  mean of `σ_D σ_B` in the full system.
* `simon_lieb_pair`: the case of pair interactions and one site `z` outside `S`.
* `expect_map`: the mean does not change if sites without interactions are added.

The sets `C k` outside `S` are arbitrary. A cut interaction may have `D = ∅`, which is an external
field at a site of `S`. This covers boundary spins that are fixed to be plus.

The inequality is due to Simon (Commun. Math. Phys. 77 (1980) 111), with the full system in place of
the inner one, and to Lieb (Commun. Math. Phys. 77 (1980) 127) in the form given here. The proof
removes the interactions at `a` one by one. This is the first step of the expansion in paths from
`a`, and each removal is controlled by the second Griffiths inequality. No novelty is claimed.
-/

namespace SKEFTHawking.SimonLieb

open Finset hiding expect
open Griffiths
open ClassicalIsing (spin)
open scoped symmDiff

noncomputable section

variable {V κ : Type*} [Fintype V] [DecidableEq V]

/-! ### One more interaction -/

private theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le

/-- The unnormalised mean. -/
private def num (s : Finset κ) (C : κ → Finset V) (J : κ → ℝ) (A : Finset V) : ℝ :=
  ∑ σ, Real.exp (energy s C J σ) * spinProd A σ

private theorem num_empty_pos (s : Finset κ) (C : κ → Finset V) (J : κ → ℝ) :
    0 < num s C J ∅ :=
  sum_pos (fun σ _ => by rw [spinProd, prod_empty, mul_one]; exact Real.exp_pos _) univ_nonempty

private theorem expect_eq_num (s : Finset κ) (C : κ → Finset V) (J : κ → ℝ) (A : Finset V) :
    expect s C J (spinProd A) = num s C J A / num s C J ∅ := by
  simp only [expect, num, spinProd, prod_empty, mul_one]

private theorem num_insert [DecidableEq κ] {s : Finset κ} {k : κ} (hk : k ∉ s)
    (C : κ → Finset V) (J : κ → ℝ) (A : Finset V) :
    num (insert k s) C J A =
      Real.cosh (J k) * num s C J A + Real.sinh (J k) * num s C J (C k ∆ A) := by
  unfold num
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have h : Real.exp (J k * spinProd (C k) σ) =
      Real.cosh (J k) + Real.sinh (J k) * spinProd (C k) σ := by
    rcases spinProd_eq_or (C k) σ with h | h <;> rw [h]
    · rw [mul_one, mul_one, Real.cosh_add_sinh]
    · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]
  rw [energy, sum_insert hk, Real.exp_add, h, ← spinProd_mul, energy]
  ring

/-- **One more interaction.** Adding the interaction `k` to `s` changes the mean of `spinProd A` by
this rule, for couplings of any sign. -/
theorem expect_insert [DecidableEq κ] {s : Finset κ} {k : κ} (hk : k ∉ s) (C : κ → Finset V)
    (J : κ → ℝ) (A : Finset V) :
    expect (insert k s) C J (spinProd A) *
        (1 + Real.tanh (J k) * expect s C J (spinProd (C k))) =
      expect s C J (spinProd A) + Real.tanh (J k) * expect s C J (spinProd (C k ∆ A)) := by
  have h0 := num_empty_pos s C J
  have h1 := num_empty_pos (insert k s) C J
  have hc := Real.cosh_pos (J k)
  have h2 := num_insert hk C J ∅
  rw [show C k ∆ ∅ = C k from symmDiff_bot _] at h2
  simp only [expect_eq_num, num_insert hk C J A, Real.tanh_eq_sinh_div_cosh]
  have h3 : 1 + Real.sinh (J k) / Real.cosh (J k) * (num s C J (C k) / num s C J ∅) =
      num (insert k s) C J ∅ / (Real.cosh (J k) * num s C J ∅) := by
    rw [h2]
    field_simp
  rw [h3]
  field_simp

/-- The mean of the empty product is one. -/
theorem expect_spinProd_empty (s : Finset κ) (C : κ → Finset V) (J : κ → ℝ) :
    expect s C J (spinProd ∅) = 1 := by
  rw [expect_eq_num, div_self (num_empty_pos s C J).ne']

private theorem one_le_denom {s : Finset κ} {C : κ → Finset V} {J : κ → ℝ}
    (hJ : ∀ k ∈ s, 0 ≤ J k) {j : ℝ} (hj : 0 ≤ j) (A : Finset V) :
    1 ≤ 1 + Real.tanh j * expect s C J (spinProd A) :=
  le_add_of_nonneg_right (mul_nonneg (tanh_nonneg hj) (griffiths_first s C hJ A))

private theorem expect_le_insert [DecidableEq κ] {s : Finset κ} {k : κ} (hk : k ∉ s)
    (C : κ → Finset V) {J : κ → ℝ} (hJ : ∀ l ∈ insert k s, 0 ≤ J l) (A : Finset V) :
    expect s C J (spinProd A) ≤ expect (insert k s) C J (spinProd A) := by
  have hJ' : ∀ l ∈ s, 0 ≤ J l := fun l hl => hJ l (mem_insert_of_mem hl)
  have hk0 := hJ k (mem_insert_self k s)
  have hd := one_le_denom (C := C) hJ' hk0 (C k)
  refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hd)
  have h := griffiths_second s C hJ' (C k) A
  simp only [spinProd_mul] at h
  rw [expect_insert hk]
  have h1 := mul_le_mul_of_nonneg_left h (tanh_nonneg hk0)
  have h2 : expect s C J (spinProd A) * (1 + Real.tanh (J k) * expect s C J (spinProd (C k))) =
      expect s C J (spinProd A) +
        Real.tanh (J k) * (expect s C J (spinProd (C k)) * expect s C J (spinProd A)) := by ring
  rw [h2]
  exact add_le_add_right h1 _

/-- **Monotonicity in the set of interactions.** If all couplings are at least zero, the mean of a
product of spins does not decrease when interactions are added. -/
theorem expect_spinProd_mono_subset {s u : Finset κ} (h : s ⊆ u) (C : κ → Finset V) {J : κ → ℝ}
    (hJ : ∀ k ∈ u, 0 ≤ J k) (A : Finset V) :
    expect s C J (spinProd A) ≤ expect u C J (spinProd A) := by
  classical
  induction u using Finset.induction_on generalizing s with
  | empty => rw [subset_empty.1 h]
  | insert k u hk ih =>
    have hJ' : ∀ l ∈ u, 0 ≤ J l := fun l hl => hJ l (mem_insert_of_mem hl)
    by_cases hks : k ∈ s
    · have h1 : s.erase k ⊆ u := fun l hl =>
        (mem_insert.1 (h (mem_of_mem_erase hl))).resolve_left (ne_of_mem_erase hl)
      -- both means grow by the same rule, so compare through couplings that vanish off `s`
      let J₀ : κ → ℝ := fun l => if l ∈ s then J l else 0
      have h2 : expect s C J (spinProd A) = expect (insert k u) C J₀ (spinProd A) := by
        have he (σ : V → Bool) : energy (insert k u) C J₀ σ = energy s C J σ := by
          unfold energy
          rw [← sum_subset h fun l _ hl => by simp only [J₀, ite_eq_right hl, zero_mul]]
          exact sum_congr rfl fun l hl => by simp only [J₀, ite_eq_left hl]
        simp only [expect, he]
      rw [h2]
      refine expect_spinProd_mono _ C (fun l hl => ?_) (fun l hl => ?_) A
      · simp only [J₀]
        split_ifs
        exacts [hJ l hl, le_rfl]
      · simp only [J₀]
        split_ifs
        exacts [le_rfl, hJ l hl]
    · have h1 : s ⊆ u := fun l hl =>
        (mem_insert.1 (h hl)).resolve_left fun hlk => hks (hlk ▸ hl)
      exact (ih h1 hJ').trans (expect_le_insert hk C hJ A)

/-- If no interaction contains `a`, every product that contains the spin at `a` has mean zero. -/
theorem expect_eq_zero {s : Finset κ} {C : κ → Finset V} (J : κ → ℝ) {a : V}
    (h : ∀ k ∈ s, a ∉ C k) {A : Finset V} (ha : a ∈ A) : expect s C J (spinProd A) = 0 := by
  let φ : (V → Bool) → V → Bool := fun σ => Function.update σ a (!σ a)
  have hφ : Function.Involutive φ := fun σ => by
    funext x
    by_cases hx : x = a
    · subst hx
      simp [φ]
    · simp [φ, hx]
  have hoff {D : Finset V} (hD : a ∉ D) (σ : V → Bool) : spinProd D (φ σ) = spinProd D σ :=
    prod_congr rfl fun x hx => by
      rw [show φ σ x = σ x from Function.update_of_ne (ne_of_mem_of_not_mem hx hD) _ _]
  have hon (σ : V → Bool) : spinProd A (φ σ) = -spinProd A σ := by
    rw [spinProd, spinProd, ← mul_prod_erase _ _ ha, ← mul_prod_erase _ _ ha, ← neg_mul]
    congr 1
    · simp only [φ, Function.update_self]
      cases σ a <;> norm_num [spin]
    · exact hoff (notMem_erase a A) σ
  have he (σ : V → Bool) : energy s C J (φ σ) = energy s C J σ :=
    sum_congr rfl fun k hk => by rw [hoff (h k hk)]
  have h1 : ∑ σ, Real.exp (energy s C J σ) * spinProd A σ =
      -∑ σ, Real.exp (energy s C J σ) * spinProd A σ := by
    conv_lhs => rw [← Equiv.sum_comp hφ.toPerm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [Function.Involutive.coe_toPerm, he, hon, mul_neg]
  rw [expect, show ∑ σ, Real.exp (energy s C J σ) * spinProd A σ = 0 by linarith, zero_div]

/-! ### The inequality -/

/-- The interactions in `s` that are pairs of sites of `S`. -/
def inner (s : Finset κ) (C : κ → Finset V) (S : Finset V) : Finset κ :=
  s.filter fun k => C k ⊆ S ∧ (C k).card = 2

/-- The interactions in `s` with exactly one site in `S`. -/
def cut (s : Finset κ) (C : κ → Finset V) (S : Finset V) : Finset κ :=
  s.filter fun k => (C k ∩ S).card = 1

/-- **The Simon-Lieb inequality.** All couplings are at least zero, and every interaction either has
at most one site in `S` or is a pair in `S`. Let `a ∈ S`, and let `B` be a set of sites outside `S`.
The mean of `σ_a σ_B` is at most the sum over the cut interactions `k` of `tanh (J k)`, times the
mean of `σ_a σ_x` for the inner interactions only, where `x` is the site of `C k` in `S`, times the
mean of the product of `σ_B` and the spins of `C k` outside `S`. -/
theorem simon_lieb (s : Finset κ) (C : κ → Finset V) {J : κ → ℝ} (hJ : ∀ k ∈ s, 0 ≤ J k)
    {S : Finset V} (hS : ∀ k ∈ s, (C k ∩ S).card ≤ 1 ∨ C k ⊆ S ∧ (C k).card = 2)
    {a : V} (ha : a ∈ S) {B : Finset V} (hB : Disjoint B S) :
    expect s C J (spinProd ({a} ∆ B)) ≤ ∑ k ∈ cut s C S, Real.tanh (J k) *
      expect (inner s C S) C J (spinProd ({a} ∆ (C k ∩ S))) *
        expect s C J (spinProd ((C k \ S) ∆ B)) := by
  classical
  induction s using Finset.strongInduction generalizing a with
  | H s ih =>
  have haB : a ∉ B := fun h => disjoint_left.1 hB h ha
  have hin : inner s C S ⊆ s := filter_subset _ _
  by_cases hex : ∃ k ∈ s, a ∈ C k
  swap
  · push Not at hex
    rw [expect_eq_zero J hex (mem_symmDiff.2 (Or.inl ⟨mem_singleton_self a, haB⟩))]
    exact sum_nonneg fun k hk => mul_nonneg (mul_nonneg
      (tanh_nonneg (hJ k (mem_filter.1 hk).1))
      (griffiths_first _ C (fun l hl => hJ l (hin hl)) _)) (griffiths_first s C hJ _)
  obtain ⟨k, hk, hak⟩ := hex
  obtain ⟨u, hku, rfl⟩ : ∃ u, k ∉ u ∧ insert k u = s :=
    ⟨s.erase k, notMem_erase k s, insert_erase hk⟩
  have hJu : ∀ l ∈ u, 0 ≤ J l := fun l hl => hJ l (mem_insert_of_mem hl)
  have hk0 := tanh_nonneg (hJ k hk)
  have hSu : ∀ l ∈ u, (C l ∩ S).card ≤ 1 ∨ C l ⊆ S ∧ (C l).card = 2 :=
    fun l hl => hS l (mem_insert_of_mem hl)
  have hss : u ⊂ insert k u := ssubset_insert hku
  have hinu : inner u C S ⊆ u := filter_subset _ _
  have hJi : ∀ l ∈ inner u C S, 0 ≤ J l := fun l hl => hJu l (hinu hl)
  have hd := one_le_denom (C := C) hJu (hJ k hk) (C k)
  have hmono (A : Finset V) := expect_le_insert hku C hJ A
  have hstep := expect_insert hku C J ({a} ∆ B)
  have hakS : a ∈ C k ∩ S := mem_inter.2 ⟨hak, ha⟩
  rcases hS k hk with hc | ⟨hc1, hc2⟩
  · -- a cut interaction at `a`
    have hCk : C k ∩ S = {a} :=
      (eq_singleton_iff_unique_mem.2 ⟨hakS, fun y hy => card_le_one.1 hc y hy a hakS⟩)
    have hsym : C k ∆ ({a} ∆ B) = (C k \ S) ∆ B := by
      rw [← symmDiff_assoc]
      congr 1
      ext y
      have h1 : y ∈ C k ∧ y ∈ S ↔ y = a := by rw [← mem_inter, hCk, mem_singleton]
      simp only [mem_symmDiff, mem_sdiff, mem_singleton]
      tauto
    have hcut : cut (insert k u) C S = insert k (cut u C S) := by
      rw [cut, filter_insert, ite_eq_left (by rw [hCk, card_singleton]), cut]
    have hinner : inner (insert k u) C S = inner u C S := by
      rw [inner, filter_insert, ite_eq_right, inner]
      rintro ⟨h1, h2⟩
      rw [inter_eq_left.2 h1] at hCk
      rw [hCk, card_singleton] at h2
      omega
    have h1 := ih u hss hJu hSu ha
    have hkc : k ∉ cut u C S := fun h => hku (mem_filter.1 h).1
    rw [hcut, hinner, sum_insert hkc, hCk, symmDiff_self]
    change _ ≤ Real.tanh (J k) * expect _ C J (spinProd ∅) * _ + _
    rw [expect_spinProd_empty, mul_one]
    rw [hsym] at hstep
    calc expect (insert k u) C J (spinProd ({a} ∆ B))
        ≤ expect (insert k u) C J (spinProd ({a} ∆ B)) *
            (1 + Real.tanh (J k) * expect u C J (spinProd (C k))) :=
          le_mul_of_one_le_right (griffiths_first _ C hJ _) hd
      _ = Real.tanh (J k) * expect u C J (spinProd ((C k \ S) ∆ B)) +
            expect u C J (spinProd ({a} ∆ B)) := by rw [hstep, add_comm]
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_of_nonneg_left (hmono _) hk0) (h1.trans ?_)
          refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hmono _) ?_
          exact mul_nonneg (tanh_nonneg (hJu l (mem_filter.1 hl).1))
            (griffiths_first _ C hJi _)
  · -- an inner pair at `a`
    obtain ⟨w, hwa, hw⟩ : ∃ w, w ≠ a ∧ C k = {a, w} := by
      obtain ⟨x, y, hxy, h⟩ := card_eq_two.1 hc2
      rw [h, mem_insert, mem_singleton] at hak
      rcases hak with rfl | rfl
      · exact ⟨y, hxy.symm, h⟩
      · exact ⟨x, hxy, h.trans (pair_comm _ _)⟩
    have hwS : w ∈ S := hc1 (by rw [hw]; simp)
    have hsym (D : Finset V) : C k ∆ ({a} ∆ D) = {w} ∆ D := by
      rw [← symmDiff_assoc, hw]
      congr 1
      ext y
      simp only [mem_symmDiff, mem_insert, mem_singleton]
      constructor
      · tauto
      · rintro rfl
        tauto
    have hcut : cut (insert k u) C S = cut u C S := by
      rw [cut, filter_insert, ite_eq_right (by rw [inter_eq_left.2 hc1, hc2]; omega), cut]
    have hinner : inner (insert k u) C S = insert k (inner u C S) := by
      rw [inner, filter_insert, ite_eq_left ⟨hc1, hc2⟩, inner]
    have hki : k ∉ inner u C S := fun h => hku (hinu h)
    have h1 := ih u hss hJu hSu ha
    have h2 := ih u hss hJu hSu hwS
    rw [hsym] at hstep
    have hdi : 1 + Real.tanh (J k) * expect (inner u C S) C J (spinProd (C k)) ≤
        1 + Real.tanh (J k) * expect u C J (spinProd (C k)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (expect_spinProd_mono_subset hinu C hJu _) hk0) _
    have hJi' : ∀ l ∈ insert k (inner u C S), 0 ≤ J l := fun l hl =>
      hJ l (insert_subset_insert k hinu hl)
    refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hd)
    rw [hstep, hcut, hinner]
    refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hk0)).trans ?_
    rw [mul_sum, ← sum_add_distrib, sum_mul]
    refine sum_le_sum fun l hl => ?_
    have hl0 := tanh_nonneg (hJu l (mem_filter.1 hl).1)
    have h3 := expect_insert hki C J ({a} ∆ (C l ∩ S))
    rw [hsym] at h3
    have hE := griffiths_first u C hJu ((C l \ S) ∆ B)
    have hF := griffiths_first _ C hJi' ({a} ∆ (C l ∩ S))
    calc _ = Real.tanh (J l) * (expect (insert k (inner u C S)) C J
              (spinProd ({a} ∆ (C l ∩ S))) *
              (1 + Real.tanh (J k) * expect (inner u C S) C J (spinProd (C k)))) *
            expect u C J (spinProd ((C l \ S) ∆ B)) := by
          rw [h3]
          ring
      _ ≤ Real.tanh (J l) * (expect (insert k (inner u C S)) C J
              (spinProd ({a} ∆ (C l ∩ S))) *
              (1 + Real.tanh (J k) * expect u C J (spinProd (C k)))) *
            expect (insert k u) C J (spinProd ((C l \ S) ∆ B)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdi hF) hl0)
            (hmono _) hE (mul_nonneg hl0 (mul_nonneg hF (zero_le_one.trans hd)))
      _ = _ := by ring

/-- **The Simon-Lieb inequality for pair interactions.** The interactions are bonds `k` that join
two different sites `p k` and `q k`, with couplings `J k ≥ 0`. For `a ∈ S` and `z ∉ S` the
correlation of the spins at `a` and `z` is at most the sum, over the bonds from a site `x ∈ S` to a
site `y ∉ S`, of `tanh (J k)` times the correlation of `a` and `x` in the system restricted to the
bonds in `S`, times the correlation of `y` and `z` in the full system. The two sums are over the
bonds with `p k ∈ S`, `q k ∉ S` and with `q k ∈ S`, `p k ∉ S`. -/
theorem simon_lieb_pair (s : Finset κ) (p q : κ → V) (hpq : ∀ k ∈ s, p k ≠ q k) {J : κ → ℝ}
    (hJ : ∀ k ∈ s, 0 ≤ J k) {S : Finset V} {a z : V} (ha : a ∈ S) (hz : z ∉ S) :
    expect s (fun k => {p k, q k}) J (fun σ => spin (σ a) * spin (σ z)) ≤
      (∑ k ∈ s with p k ∈ S ∧ q k ∉ S, Real.tanh (J k) *
        expect (s.filter fun l => p l ∈ S ∧ q l ∈ S) (fun k => {p k, q k}) J
          (fun σ => spin (σ a) * spin (σ (p k))) *
        expect s (fun k => {p k, q k}) J fun σ => spin (σ (q k)) * spin (σ z)) +
      ∑ k ∈ s with q k ∈ S ∧ p k ∉ S, Real.tanh (J k) *
        expect (s.filter fun l => p l ∈ S ∧ q l ∈ S) (fun k => {p k, q k}) J
          (fun σ => spin (σ a) * spin (σ (q k))) *
        expect s (fun k => {p k, q k}) J fun σ => spin (σ (p k)) * spin (σ z) := by
  classical
  have hpair (x y : V) : (fun σ : V → Bool => spin (σ x) * spin (σ y)) =
      spinProd ({x} ∆ {y}) := funext fun σ => by
    rw [← spinProd_mul, spinProd, spinProd, prod_singleton, prod_singleton]
  have hI1 {k : κ} (h1 : p k ∈ S) (h2 : q k ∉ S) : ({p k, q k} : Finset V) ∩ S = {p k} ∧
      ({p k, q k} : Finset V) \ S = {q k} := by
    constructor <;> ext y <;> simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
    · exact ⟨fun ⟨h, hy⟩ => h.resolve_right fun h' => h2 (h' ▸ hy), fun h => ⟨Or.inl h, h ▸ h1⟩⟩
    · exact ⟨fun ⟨h, hy⟩ => h.resolve_left fun h' => hy (h' ▸ h1), fun h => ⟨Or.inr h, h ▸ h2⟩⟩
  have hI2 {k : κ} (h1 : q k ∈ S) (h2 : p k ∉ S) : ({p k, q k} : Finset V) ∩ S = {q k} ∧
      ({p k, q k} : Finset V) \ S = {p k} := by
    constructor <;> ext y <;> simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
    · exact ⟨fun ⟨h, hy⟩ => h.resolve_left fun h' => h2 (h' ▸ hy), fun h => ⟨Or.inr h, h ▸ h1⟩⟩
    · exact ⟨fun ⟨h, hy⟩ => h.resolve_right fun h' => hy (h' ▸ h1), fun h => ⟨Or.inl h, h ▸ h2⟩⟩
  have hI3 {k : κ} (h1 : p k ∈ S) (h2 : q k ∈ S) : ({p k, q k} : Finset V) ⊆ S :=
    insert_subset h1 (singleton_subset_iff.2 h2)
  have hI4 {k : κ} (h1 : p k ∉ S) (h2 : q k ∉ S) : ({p k, q k} : Finset V) ∩ S = ∅ := by
    rw [← disjoint_iff_inter_eq_empty, disjoint_left]
    intro y hy
    rcases mem_insert.1 hy with rfl | h
    exacts [h1, mem_singleton.1 h ▸ h2]
  have hinner : inner s (fun k => {p k, q k}) S = s.filter fun l => p l ∈ S ∧ q l ∈ S :=
    filter_congr fun k hk => ⟨fun h => ⟨h.1 (mem_insert_self _ _),
      h.1 (mem_insert_of_mem (mem_singleton_self _))⟩,
      fun h => ⟨hI3 h.1 h.2, card_pair (hpq k hk)⟩⟩
  have hcut : cut s (fun k => {p k, q k}) S = (s.filter fun k => p k ∈ S ∧ q k ∉ S) ∪
      s.filter fun k => q k ∈ S ∧ p k ∉ S := by
    rw [← filter_or]
    refine filter_congr fun k hk => ?_
    by_cases h1 : p k ∈ S <;> by_cases h2 : q k ∈ S
    · simp only [inter_eq_left.2 (hI3 h1 h2), card_pair (hpq k hk), h1, h2]
      simp
    · simp only [(hI1 h1 h2).1, card_singleton, h1, h2]
      simp
    · simp only [(hI2 h2 h1).1, card_singleton, h1, h2]
      simp
    · simp only [hI4 h1 h2, card_empty, h1, h2]
      simp
  have h := simon_lieb s (fun k => {p k, q k}) hJ (S := S) (fun k hk => by
    by_cases h1 : p k ∈ S <;> by_cases h2 : q k ∈ S
    · exact Or.inr ⟨hI3 h1 h2, card_pair (hpq k hk)⟩
    · exact Or.inl (by rw [(hI1 h1 h2).1, card_singleton])
    · exact Or.inl (by rw [(hI2 h2 h1).1, card_singleton])
    · exact Or.inl (by rw [hI4 h1 h2, card_empty]; omega)) ha (disjoint_singleton_left.2 hz)
  rw [hinner, hcut, sum_union (disjoint_filter.2 fun k _ h1 h2 => h1.2 h2.1)] at h
  simp only [hpair]
  refine h.trans_eq (congrArg₂ _ (sum_congr rfl fun k hk => ?_) (sum_congr rfl fun k hk => ?_))
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hk).2
    rw [(hI1 h1 h2).1, (hI1 h1 h2).2]
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hk).2
    rw [(hI2 h1 h2).1, (hI2 h1 h2).2]

/-! ### Sites without interactions -/

/-- **Sites without interactions do not matter.** If the sites `W` are embedded in `V` and all
interactions and the observable are among the sites of `W`, the mean can be taken in `W`. -/
theorem expect_map {W : Type*} [Fintype W] [DecidableEq W] (e : W ↪ V) (s : Finset κ)
    (C : κ → Finset W) (J : κ → ℝ) (A : Finset W) :
    expect s (fun k => (C k).map e) J (spinProd (A.map e)) = expect s C J (spinProd A) := by
  classical
  have hp (D : Finset W) (σ : V → Bool) : spinProd (D.map e) σ = spinProd D (σ ∘ e) := by
    rw [spinProd, prod_map]
    rfl
  let E : (V → Bool) ≃ (W → Bool) × ({x // x ∉ Set.range e} → Bool) :=
    (Equiv.piEquivPiSubtypeProd (fun x => x ∈ Set.range e) fun _ => Bool).trans
      (Equiv.prodCongr ((Equiv.ofInjective e e.injective).symm.arrowCongr (Equiv.refl Bool))
        (Equiv.refl _))
  have hE (σ : V → Bool) : (E σ).1 = σ ∘ e := by
    funext w
    simp [E, Equiv.arrowCongr, Equiv.piEquivPiSubtypeProd]
  have hsum (F : (W → Bool) → ℝ) : ∑ σ : V → Bool, F (σ ∘ e) =
      Fintype.card ({x // x ∉ Set.range e} → Bool) * ∑ ξ, F ξ := by
    simp only [← hE]
    rw [Equiv.sum_comp E fun p => F p.1, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [mul_sum]
  have hen (σ : V → Bool) : energy s (fun k => (C k).map e) J σ = energy s C J (σ ∘ e) :=
    sum_congr rfl fun k _ => by rw [hp]
  have hc : (Fintype.card ({x // x ∉ Set.range e} → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [expect, hen, hp]
  rw [hsum fun ξ => Real.exp (energy s C J ξ) * spinProd A ξ,
    hsum fun ξ => Real.exp (energy s C J ξ), mul_div_mul_left _ _ hc]

end

end SKEFTHawking.SimonLieb
