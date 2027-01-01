/-
A noise ceiling for CSS codes of every size.

Setting. A CSS code has `k` logical qubits. Qubit `i` suffers an `X` error with probability
`pX i` and a `Z` error with probability `pZ i`, all independent. The logical information of
one type is a uniformly random class in `ker HZ / rowSpace HX`; a uniformly random
representative is stored and the word `y`, with flips, is received. `infoX` is the mutual
information between class and received word, in nats, and `infoZ` is the same quantity for the
other type. Reading `y` includes reading the syndrome without error.

Results.
* `mutualInfo_flips_le_losses`: for any law of a word, flips at rates `p i` leave at most as
  much information as announced losses with probabilities `e i ≤ 1 - (1 - 2 p i)²`.
* `CSSCode.infoX_lost`: if the qubits in `A` are lost, `(k - g_X(A)) log 2` is left, with
  `g_X(A)` the number of independent logical operators of `X` type on `A`.
* `CSSCode.infoX_add_infoZ_le`: if `(1 - 2 pX i)² + (1 - 2 pZ i)² ≤ 1` for every qubit, then
  `infoX + infoZ ≤ k log 2`. Without noise the sum is `2 k log 2`.
* `CSSCode.one_sub_le_failure_add_failure`: under the same condition the failure
  probabilities of any two syndrome decoders, one per type, add up to at least `1 - 2/k`.

Equal rates satisfy the condition for `1/2 - 1/(2√2) ≤ p ≤ 1/2 + 1/(2√2)`, which starts at
about `0.1464`.

Scope. `X` and `Z` errors are independent and syndromes are perfect. Correlated errors, such
as pure `Y` noise, are excluded. Nothing is said about a device. The ingredients are known:
the cleaning lemma (Bravyi and Terhal; Yoshida and Chuang) and the comparison of flips with
erasures (Ahlswede and Gács; Evans, Kenyon, Peres and Schulman 2000). No novelty is claimed.

An announced loss of the set `A` is modelled by replacing the bits in `A` by fair random bits
(`lost A`) while `A` is known, so that only the bits off `A` say anything.
-/

import SKEFTHawking.FaultTolerance.CleaningIdentity
import SKEFTHawking.FaultTolerance.FlipErasure

namespace SKEFTHawking.FaultTolerance

open Finset Matrix Module Real

section Channel

variable {ι U T : Type*} [Fintype ι] [Fintype U] [Fintype T]

/-- The probability that independent flips at rates `p i` turn the word `x` into `y`. -/
def flipProb (p : ι → ℝ) (x y : ι → ZMod 2) : ℝ := ∏ i, if x i = y i then 1 - p i else p i

/-- The joint law of `U` and the received word, when `J` is the joint law of `U` and the
stored word. -/
def received [DecidableEq ι] (p : ι → ℝ) (J : U → (ι → ZMod 2) → ℝ) (u : U)
    (y : ι → ZMod 2) : ℝ :=
  ∑ x, J u x * flipProb p x y

/-- The entropy of `U` given `Y`, in nats, for a joint law `J`. -/
noncomputable def equivocation (J : U → T → ℝ) : ℝ := ∑ y, spread fun u => J u y

/-- The mutual information `H(U) + H(Y) - H(U, Y)` in nats, for a joint law `J`. -/
noncomputable def mutualInfo (J : U → T → ℝ) : ℝ :=
  ∑ u, negMulLog (∑ y, J u y) + ∑ y, negMulLog (∑ u, J u y) - ∑ u, ∑ y, negMulLog (J u y)

/-- `I(U; Y) = H(U) - H(U | Y)`. -/
theorem mutualInfo_eq (J : U → T → ℝ) :
    mutualInfo J = ∑ u, negMulLog (∑ y, J u y) - equivocation J := by
  simp only [mutualInfo, equivocation, spread, sum_sub_distrib]
  rw [sum_comm (f := fun u y => negMulLog (J u y))]
  ring

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- Transition probabilities are nonnegative. -/
theorem flipProb_nonneg {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (x y : ι → ZMod 2) :
    0 ≤ flipProb p x y :=
  prod_nonneg fun i _ => by
    split_ifs
    · exact sub_nonneg.2 (hp i).2
    · exact (hp i).1

/-- The transition probabilities out of a word add up to one. -/
theorem sum_flipProb (p : ι → ℝ) (x : ι → ZMod 2) : ∑ y, flipProb p x y = 1 := by
  have h := prod_univ_sum (fun _ : ι => (univ : Finset (ZMod 2)))
    fun i b => if x i = b then 1 - p i else p i
  rw [Fintype.piFinset_univ] at h
  unfold flipProb
  rw [← h]
  refine prod_eq_one fun i _ => ?_
  have : ∀ (c : ZMod 2) (q : ℝ), ∑ b, (if c = b then 1 - q else q) = 1 := by
    intro c q
    rw [show (univ : Finset (ZMod 2)) = {0, 1} from rfl, sum_pair (by decide)]
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl <;> simp
  exact this _ _

omit [Fintype U] in
/-- Noise does not change the law of `U`. -/
theorem sum_received (p : ι → ℝ) (J : U → (ι → ZMod 2) → ℝ) (u : U) :
    ∑ y, received p J u y = ∑ x, J u x := by
  unfold received
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← mul_sum, sum_flipProb, mul_one]

omit [Fintype U] in
/-- The received law has nonnegative masses. -/
theorem received_nonneg {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {J : U → (ι → ZMod 2) → ℝ} (hJ : ∀ u x, 0 ≤ J u x) (u : U) (y : ι → ZMod 2) :
    0 ≤ received p J u y :=
  sum_nonneg fun x _ => mul_nonneg (hJ u x) (flipProb_nonneg hp x y)

omit [Fintype U] in
/-- As a function of the rate `q` at position `i`, the received law at `y`, and at `y` with the
bit `i` flipped, is a mixture of the same two laws. -/
theorem exists_received_update {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {J : U → (ι → ZMod 2) → ℝ} (hJ : ∀ u x, 0 ≤ J u x) (i : ι) (y : ι → ZMod 2) :
    ∃ a b : U → ℝ, (∀ u, 0 ≤ a u) ∧ (∀ u, 0 ≤ b u) ∧ ∀ q u,
      received (Function.update p i q) J u y = (1 - q) * a u + q * b u ∧
      received (Function.update p i q) J u (y + Pi.single i 1) =
        q * a u + (1 - q) * b u := by
  set R : (ι → ZMod 2) → ℝ := fun x =>
    ∏ j ∈ univ.erase i, if x j = y j then 1 - p j else p j with hR
  have hR0 : ∀ x, 0 ≤ R x := fun x => prod_nonneg fun j _ => by
    split_ifs
    · exact sub_nonneg.2 (hp j).2
    · exact (hp j).1
  have h1 : ∀ q x, flipProb (Function.update p i q) x y =
      (if x i = y i then 1 - q else q) * R x := by
    intro q x
    unfold flipProb
    rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have h2 : ∀ q x, flipProb (Function.update p i q) x (y + Pi.single i 1) =
      (if x i = y i then q else 1 - q) * R x := by
    intro q x
    unfold flipProb
    rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    · have : ∀ c d : ZMod 2, c = d + 1 ↔ ¬ c = d := by decide
      simp only [Pi.add_apply, Pi.single_eq_same, this, ite_not]
    · refine prod_congr rfl fun j hj => ?_
      have hne := ne_of_mem_erase hj
      rw [Function.update_of_ne hne, Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
  refine ⟨fun u => ∑ x, if x i = y i then J u x * R x else 0,
    fun u => ∑ x, if x i = y i then 0 else J u x * R x,
    fun u => sum_nonneg fun x _ => ?_, fun u => sum_nonneg fun x _ => ?_, fun q u => ⟨?_, ?_⟩⟩
  · split_ifs
    · exact mul_nonneg (hJ u x) (hR0 x)
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (hJ u x) (hR0 x)
  · simp only [received, h1, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> ring
  · simp only [received, h2, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> ring

/-- **Exchange at one position.** A flip at rate `p i` leaves at least as much uncertainty
about `U` as delivering the bit with probability `v ≥ (1 - 2 p i)²` and losing it otherwise. -/
theorem equivocation_update_le {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {J : U → (ι → ZMod 2) → ℝ} (hJ : ∀ u x, 0 ≤ J u x) (i : ι) {v : ℝ}
    (hv : (1 - 2 * p i) ^ 2 ≤ v) :
    v * equivocation (received (Function.update p i 0) J) +
        (1 - v) * equivocation (received (Function.update p i (1 / 2)) J) ≤
      equivocation (received p J) := by
  have hpair : ∀ q, 2 * equivocation (received (Function.update p i q) J) =
      ∑ y, ((spread fun u => received (Function.update p i q) J u y) +
        spread fun u => received (Function.update p i q) J u (y + Pi.single i 1)) := by
    intro q
    rw [sum_add_distrib, two_mul]
    congr 1
    exact (Equiv.sum_comp (Equiv.addRight (Pi.single i 1))
      fun y => spread fun u => received (Function.update p i q) J u y).symm
  have hpi := hpair (p i)
  rw [Function.update_eq_self] at hpi
  have h : v * (2 * equivocation (received (Function.update p i 0) J)) +
      (1 - v) * (2 * equivocation (received (Function.update p i (1 / 2)) J)) ≤
      2 * equivocation (received p J) := by
    rw [hpair, hpair, hpi, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    obtain ⟨a, b, ha, hb, hab⟩ := exists_received_update hp hJ i y
    have hs := spread_flip_ge ha hb (hp i) hv
    have hh := hab (p i)
    rw [Function.update_eq_self] at hh
    have e0 : (fun u => (1 - (0 : ℝ)) * a u + 0 * b u) = a := by funext u; ring
    have e0' : (fun u => (0 : ℝ) * a u + (1 - 0) * b u) = b := by funext u; ring
    have e1 : (fun u => (1 - (1 / 2 : ℝ)) * a u + 1 / 2 * b u) =
        fun u => 1 / 2 * (a u + b u) := by funext u; ring
    have e1' : (fun u => (1 / 2 : ℝ) * a u + (1 - 1 / 2) * b u) =
        fun u => 1 / 2 * (a u + b u) := by funext u; ring
    simp only [(hab _ _).1, (hab _ _).2, (hh _).1, (hh _).2]
    rw [e0, e0', e1, e1', spread_const_mul]
    linarith
  linarith

/-- The rates that describe the loss of the set `A`: fair random bits on `A`, no noise off `A`. -/
noncomputable def lost (A : Finset ι) (i : ι) : ℝ := if i ∈ A then 1 / 2 else 0

/-- With the bits in `A` lost, a word goes with equal probability to every word that agrees
with it off `A`. -/
theorem flipProb_lost (A : Finset ι) (x y : ι → ZMod 2) [Decidable (∀ i, i ∉ A → x i = y i)] :
    flipProb (lost A) x y = if ∀ i, i ∉ A → x i = y i then (1 / 2 : ℝ) ^ A.card else 0 := by
  unfold flipProb
  split_ifs with h
  · rw [← prod_const, ← prod_subset (subset_univ A)]
    · refine prod_congr rfl fun i hi => ?_
      simp only [lost, hi, ite_true]
      split_ifs <;> norm_num
    · intro i _ hi
      simp [lost, hi, h i hi]
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [lost, hi, hne])

/-- The joint law of `U` and the bits off `A`: what is delivered when `A` is lost. -/
noncomputable def visible (A : Finset ι) (J : U → (ι → ZMod 2) → ℝ) (u : U)
    (z : {i // ¬ i ∈ A} → ZMod 2) : ℝ :=
  ∑ x : ι → ZMod 2, if (fun i : {i // ¬ i ∈ A} => x i) = z then J u x else 0

/-- **The model of a loss is faithful.** Replacing the bits in `A` by fair random bits leaves
exactly the information carried by the bits off `A`. -/
theorem mutualInfo_lost (A : Finset ι) (J : U → (ι → ZMod 2) → ℝ) :
    mutualInfo (received (lost A) J) = mutualInfo (visible A J) := by
  have h1 : ∀ u, ∑ z, visible A J u z = ∑ x, J u x := by
    intro u
    unfold visible
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  have h2 : ∀ u y, received (lost A) J u y =
      (1 / 2) ^ A.card * visible A J u fun i => y i := by
    intro u y
    simp only [received, visible, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [flipProb_lost]
    have : (∀ i, i ∉ A → x i = y i) ↔
        (fun i : {i // ¬ i ∈ A} => x i) = fun i : {i // ¬ i ∈ A} => y i :=
      ⟨fun h => funext fun i => h i i.2, fun h i hi => congrFun h ⟨i, hi⟩⟩
    simp only [this]
    split_ifs <;> ring
  have h3 : equivocation (received (lost A) J) = equivocation (visible A J) := by
    simp only [equivocation, h2, spread_const_mul, ← mul_sum]
    rw [← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => ZMod 2).symm,
      Fintype.sum_prod_type]
    have h4 : ∀ (a : {i // i ∈ A} → ZMod 2) (z : {i // ¬ i ∈ A} → ZMod 2),
        (fun i : {i // ¬ i ∈ A} =>
          (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => ZMod 2).symm (a, z) i) = z := by
      intro a z
      funext i
      simp [Equiv.piEquivPiSubtypeProd, i.2]
    simp only [h4, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe,
      nsmul_eq_mul]
    rw [← mul_assoc]
    push_cast
    rw [← mul_pow]
    norm_num
  rw [mutualInfo_eq, mutualInfo_eq, h3]
  simp only [sum_received, h1]

/-- The probability that exactly the positions in `A` are lost, for independent losses. -/
def lossProb (e : ι → ℝ) (A : Finset ι) : ℝ := (∏ i ∈ A, e i) * ∏ i ∈ Aᶜ, (1 - e i)

/-- The probabilities of the sets of lost positions add up to one. -/
theorem sum_lossProb (e : ι → ℝ) : ∑ A, lossProb e A = 1 := by
  have h := prod_add e (fun i => 1 - e i) univ
  simp only [add_sub_cancel, prod_const_one, powerset_univ, ← compl_eq_univ_sdiff] at h
  exact h.symm

/-- Losses with the complementary probabilities hit the complementary set. -/
theorem lossProb_one_sub_compl (e : ι → ℝ) (A : Finset ι) :
    lossProb (fun i => 1 - e i) Aᶜ = lossProb e A := by
  simp only [lossProb, compl_compl, sub_sub_cancel]
  ring

/-- **Exchange over all positions.** Flips at rates `p i` leave at least as much uncertainty
about `U` as announced independent losses with probabilities `e i ≤ 1 - (1 - 2 p i)²`. -/
theorem sum_lossProb_mul_equivocation_le {p e : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (he0 : ∀ i, 0 ≤ e i) (he : ∀ i, e i ≤ 1 - (1 - 2 * p i) ^ 2)
    {J : U → (ι → ZMod 2) → ℝ} (hJ : ∀ u x, 0 ≤ J u x) :
    ∑ A, lossProb e A * equivocation (received (lost A) J) ≤ equivocation (received p J) := by
  set r : Finset ι → Finset ι → ι → ℝ := fun S A i =>
    if i ∈ A then 1 / 2 else if i ∈ S then 0 else p i with hr
  have he1 : ∀ i, 0 ≤ 1 - e i := fun i => by nlinarith [he i, sq_nonneg (1 - 2 * p i)]
  have key : ∀ S : Finset ι, ∑ A ∈ S.powerset, (∏ i ∈ A, e i) * (∏ i ∈ S \ A, (1 - e i)) *
      equivocation (received (r S A) J) ≤ equivocation (received p J) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [hr]
    | insert i S hi ih =>
      refine le_trans ?_ ih
      rw [sum_powerset_insert hi, ← sum_add_distrib]
      refine sum_le_sum fun A hA => ?_
      have hAS := mem_powerset.1 hA
      have hiA : i ∉ A := fun h => hi (hAS h)
      have hr0 : r (insert i S) A = Function.update (r S A) i 0 := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [hr, hiA]
        · simp [hr, hj]
      have hr1 : r (insert i S) (insert i A) = Function.update (r S A) i (1 / 2) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [hr]
        · simp [hr, hj]
      have hpi : r S A i = p i := by simp [hr, hiA, hi]
      have hrange : ∀ j, r S A j ∈ Set.Icc (0 : ℝ) 1 := by
        intro j
        simp only [hr]
        split_ifs
        · norm_num
        · norm_num
        · exact hp j
      have hs1 : insert i S \ A = insert i (S \ A) := insert_sdiff_of_notMem _ hiA
      have hs2 : insert i S \ insert i A = S \ A := by
        rw [insert_sdiff_insert, sdiff_insert_of_notMem hi]
      have h := equivocation_update_le hrange hJ i (v := 1 - e i)
        (by rw [hpi]; linarith [he i])
      rw [hr0, hr1, hs1, hs2, prod_insert hiA,
        prod_insert (fun h => hi (mem_sdiff.1 h).1)]
      have hw : 0 ≤ (∏ j ∈ A, e j) * ∏ j ∈ S \ A, (1 - e j) :=
        mul_nonneg (prod_nonneg fun j _ => he0 j) (prod_nonneg fun j _ => he1 j)
      have := mul_le_mul_of_nonneg_left h hw
      linarith
  have h := key univ
  have hru : ∀ A, r univ A = lost A := fun A => by funext i; simp [hr, lost]
  simpa only [powerset_univ, hru, ← compl_eq_univ_sdiff, lossProb] using h

/-- **Flips against losses.** Let `J` be the joint law of `U` and a word of `n` bits. Flips at
rates `p i` leave at most as much information about `U` as announced independent losses with
probabilities `e i ≤ 1 - (1 - 2 p i)²`. -/
theorem mutualInfo_flips_le_losses {p e : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (he0 : ∀ i, 0 ≤ e i) (he : ∀ i, e i ≤ 1 - (1 - 2 * p i) ^ 2)
    {J : U → (ι → ZMod 2) → ℝ} (hJ : ∀ u x, 0 ≤ J u x) :
    mutualInfo (received p J) ≤ ∑ A, lossProb e A * mutualInfo (received (lost A) J) := by
  have h := sum_lossProb_mul_equivocation_le hp he0 he hJ
  simp only [mutualInfo_eq, sum_received, mul_sub, sum_sub_distrib, ← sum_mul, sum_lossProb,
    one_mul]
  linarith

end Channel

section Cosets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The joint law of a uniformly random class of `C / B` and a uniformly random representative:
the word is uniform on `C` and the class is its image modulo `B`. -/
noncomputable def classLaw (B C : Submodule (ZMod 2) (ι → ZMod 2))
    (u : (ι → ZMod 2) ⧸ B) (x : ι → ZMod 2) : ℝ :=
  if x ∈ C ∧ Submodule.Quotient.mk x = u then (Nat.card C : ℝ)⁻¹ else 0

variable {B C : Submodule (ZMod 2) (ι → ZMod 2)}

omit [Fintype ι] [DecidableEq ι] in
/-- The masses of `classLaw` are nonnegative. -/
theorem classLaw_nonneg (u : (ι → ZMod 2) ⧸ B) (x : ι → ZMod 2) : 0 ≤ classLaw B C u x := by
  unfold classLaw; split_ifs <;> positivity

omit [DecidableEq ι] in
/-- A binary space of dimension `d` has `2 ^ d` elements. -/
theorem natCard_submodule (D : Submodule (ZMod 2) (ι → ZMod 2)) :
    (Nat.card D : ℝ) = 2 ^ finrank (ZMod 2) D := by
  rw [natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]; norm_num

omit [DecidableEq ι] in
/-- A binary space is not empty. -/
theorem natCard_submodule_pos (D : Submodule (ZMod 2) (ι → ZMod 2)) : 0 < (Nat.card D : ℝ) := by
  rw [natCard_submodule]; positivity

/-- A set of words closed under differences in `D` is empty or a coset of `D`. -/
theorem card_filter_coset (D : Submodule (ZMod 2) (ι → ZMod 2)) (P : (ι → ZMod 2) → Prop)
    [DecidablePred P] (h : ∀ x₀ x, P x₀ → (P x ↔ x - x₀ ∈ D)) :
    (univ.filter P).card = 0 ∨ (univ.filter P).card = Nat.card D := by
  classical
  by_cases hP : ∃ x₀, P x₀
  · obtain ⟨x₀, hx₀⟩ := hP
    right
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_equiv (Equiv.subRight x₀) fun x => by simp [h x₀ x hx₀]
  · left
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun x _ hx => hP ⟨x, hx⟩

/-- Under `classLaw` the word is uniform on `C`. -/
theorem sum_classLaw_left (x : ι → ZMod 2) [Decidable (x ∈ C)] :
    ∑ u, classLaw B C u x = if x ∈ C then (Nat.card C : ℝ)⁻¹ else 0 := by
  classical
  by_cases hx : x ∈ C <;> simp [classLaw, hx]

/-- `classLaw` has total mass one. -/
theorem sum_classLaw : ∑ u, ∑ x, classLaw B C u x = 1 := by
  classical
  rw [sum_comm, sum_congr rfl fun x _ => sum_classLaw_left x, ← sum_filter, sum_const,
    nsmul_eq_mul]
  have : (univ.filter fun x => x ∈ C).card = Nat.card C := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [this, mul_inv_cancel₀ (natCard_submodule_pos C).ne']

/-- The received law of `classLaw` has total mass one. -/
theorem sum_sum_received (p : ι → ℝ) : ∑ y, ∑ u, received p (classLaw B C) u y = 1 := by
  rw [sum_comm, sum_congr rfl fun u _ => sum_received p _ u, sum_classLaw]

/-- The number of words of the class `u` in `C` that agree with `y` off `A`, as a mass. -/
theorem received_lost [DecidablePred (· ∈ C)] (A : Finset ι) (u : (ι → ZMod 2) ⧸ B)
    (y : ι → ZMod 2) [DecidablePred fun x : ι → ZMod 2 =>
      x ∈ C ∧ Submodule.Quotient.mk x = u ∧ ∀ i, i ∉ A → x i = y i] :
    received (lost A) (classLaw B C) u y = (Nat.card C : ℝ)⁻¹ * (1 / 2) ^ A.card *
      (univ.filter fun x : ι → ZMod 2 =>
        x ∈ C ∧ Submodule.Quotient.mk x = u ∧ ∀ i, i ∉ A → x i = y i).card := by
  classical
  rw [card_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [flipProb_lost, classLaw]
  by_cases h1 : x ∈ C <;> by_cases h2 : (Submodule.Quotient.mk x : (ι → ZMod 2) ⧸ B) = u <;>
    by_cases h3 : ∀ i, i ∉ A → x i = y i <;> simp [h1, h2, h3]

omit [DecidableEq ι] in
/-- The logarithm of a ratio of subspace sizes is the difference of dimensions, in bits. -/
theorem log_mul_card_sub (c : ℝ) (hc : c ≠ 0) (D E : Submodule (ZMod 2) (ι → ZMod 2)) :
    log (c * Nat.card D) - log (c * Nat.card E) =
      (finrank (ZMod 2) D - finrank (ZMod 2) E : ℝ) * log 2 := by
  rw [log_mul hc (natCard_submodule_pos D).ne', log_mul hc (natCard_submodule_pos E).ne',
    natCard_submodule, natCard_submodule, log_pow, log_pow]
  ring

/-- If the bits in `A` are lost, the class of a word of `C` modulo `B` stays unknown by
`dim (C on A) - dim (B on A)` bits. -/
theorem equivocation_lost (hBC : B ≤ C) (A : Finset ι) :
    equivocation (received (lost A) (classLaw B C)) =
      (finrank (ZMod 2) ↥(C ⊓ supportedOn (ZMod 2) A) -
        finrank (ZMod 2) ↥(B ⊓ supportedOn (ZMod 2) A) : ℝ) * log 2 := by
  classical
  set c : ℝ := (Nat.card C : ℝ)⁻¹ * (1 / 2) ^ A.card with hc
  have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero (natCard_submodule_pos C).ne') (by positivity)
  have hcol : ∀ y, (spread fun u => received (lost A) (classLaw B C) u y) =
      (∑ u, received (lost A) (classLaw B C) u y) *
        ((finrank (ZMod 2) ↥(C ⊓ supportedOn (ZMod 2) A) -
          finrank (ZMod 2) ↥(B ⊓ supportedOn (ZMod 2) A) : ℝ) * log 2) := by
    intro y
    rw [← log_mul_card_sub c hc0]
    apply spread_eq_of_uniform
    · intro u
      rw [received_lost]
      refine (card_filter_coset (B ⊓ supportedOn (ZMod 2) A) _ ?_).imp
        (fun h => by rw [h]; simp) fun h => by rw [h]
      rintro x₀ x ⟨h1, h2, h3⟩
      rw [Submodule.mem_inf, mem_supportedOn, ← h2, Submodule.Quotient.eq]
      refine ⟨fun h => ⟨h.2.1, fun i hi => ?_⟩, fun h => ⟨?_, h.1, fun i hi => ?_⟩⟩
      · rw [Pi.sub_apply, h.2.2 i hi, h3 i hi, sub_self]
      · simpa using C.add_mem (hBC h.1) h1
      · rw [sub_eq_zero.1 (h.2 i hi), h3 i hi]
    · have e : ∑ u, received (lost A) (classLaw B C) u y =
          c * (univ.filter fun x : ι → ZMod 2 => x ∈ C ∧ ∀ i, i ∉ A → x i = y i).card := by
        simp only [received_lost, ← mul_sum]
        congr 1
        rw [← Nat.cast_sum]
        congr 1
        rw [card_eq_sum_card_fiberwise (f := fun x => (Submodule.Quotient.mk x : _ ⧸ B))
          (t := univ) (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun u _ => ?_
        rw [filter_filter]
        congr 1
        ext x
        simp only [mem_filter, mem_univ, true_and]
        tauto
      rw [e]
      refine (card_filter_coset (C ⊓ supportedOn (ZMod 2) A) _ ?_).imp
        (fun h => by rw [h]; simp) fun h => by rw [h]
      rintro x₀ x ⟨h1, h3⟩
      rw [Submodule.mem_inf, mem_supportedOn]
      refine ⟨fun h => ⟨C.sub_mem h.1 h1, fun i hi => ?_⟩, fun h => ⟨?_, fun i hi => ?_⟩⟩
      · rw [Pi.sub_apply, h.2 i hi, h3 i hi, sub_self]
      · simpa using C.add_mem h.1 h1
      · rw [sub_eq_zero.1 (h.2 i hi), h3 i hi]
  rw [equivocation, sum_congr rfl fun y _ => hcol y, ← sum_mul, sum_sum_received, one_mul]

/-- The class is uniform on `C / B`: its entropy is `dim C - dim B` bits. -/
theorem sum_negMulLog_classLaw (hBC : B ≤ C) :
    ∑ u, negMulLog (∑ x, classLaw B C u x) =
      (finrank (ZMod 2) C - finrank (ZMod 2) B : ℝ) * log 2 := by
  classical
  have hc0 : (Nat.card C : ℝ)⁻¹ ≠ 0 := inv_ne_zero (natCard_submodule_pos C).ne'
  have h := spread_eq_of_uniform (a := fun u => ∑ x, classLaw B C u x)
    (β := (Nat.card C : ℝ)⁻¹ * Nat.card B) (γ := (Nat.card C : ℝ)⁻¹ * Nat.card C) ?_ ?_
  · rw [log_mul_card_sub _ hc0, sum_classLaw, one_mul] at h
    rw [← h, spread, sum_classLaw, negMulLog_one, sub_zero]
  · intro u
    have e : ∑ x, classLaw B C u x = (Nat.card C : ℝ)⁻¹ *
        (univ.filter fun x => x ∈ C ∧ (Submodule.Quotient.mk x : _ ⧸ B) = u).card := by
      simp only [classLaw]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [e]
    refine (card_filter_coset B _ ?_).imp (fun h => by rw [h]; simp) fun h => by rw [h]
    rintro x₀ x ⟨h1, h2⟩
    rw [← h2, Submodule.Quotient.eq]
    exact ⟨fun h => h.2, fun h => ⟨by simpa using C.add_mem (hBC h) h1, h⟩⟩
  · right
    rw [sum_classLaw, inv_mul_cancel₀ (natCard_submodule_pos C).ne']

end Cosets

namespace CSSCode

variable {ρ ρ' ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The information, in nats, that the received word carries about a uniformly random logical
class of `ker HZ / rowSpace HX`, when qubit `i` suffers an `X` error with probability `p i`. -/
noncomputable def infoX (Q : CSSCode ρ ρ' ι) (p : ι → ℝ) : ℝ :=
  mutualInfo (received p (classLaw (rowSpace Q.HX) Q.cycleX))

/-- The information, in nats, that the received word carries about a uniformly random logical
class of `ker HX / rowSpace HZ`, when qubit `i` suffers a `Z` error with probability `p i`. -/
noncomputable def infoZ (Q : CSSCode ρ ρ' ι) (p : ι → ℝ) : ℝ :=
  mutualInfo (received p (classLaw (rowSpace Q.HZ) Q.cycleZ))

/-- The information is `k` bits minus what stays unknown about the class. -/
theorem infoX_eq (Q : CSSCode ρ ρ' ι) (p : ι → ℝ) :
    Q.infoX p = Q.numLogical * log 2 -
      equivocation (received p (classLaw (rowSpace Q.HX) Q.cycleX)) := by
  rw [infoX, mutualInfo_eq]
  simp only [sum_received]
  rw [sum_negMulLog_classLaw Q.rowSpace_HX_le, numLogical,
    Nat.cast_sub (Submodule.finrank_mono Q.rowSpace_HX_le)]

/-- If the qubits in `A` are lost, `g_X(A)` bits of the class stay unknown. -/
theorem equivocation_lost_X (Q : CSSCode ρ ρ' ι) (A : Finset ι) :
    equivocation (received (lost A) (classLaw (rowSpace Q.HX) Q.cycleX)) =
      Q.logicalXOn A * log 2 := by
  rw [equivocation_lost Q.rowSpace_HX_le, ← Q.logicalXOn_add A]
  push_cast; ring

/-- **Losses.** If the qubits in `A` are lost, the information left is the number of logical
qubits minus the number of independent logical operators on `A`, in bits. -/
theorem infoX_lost (Q : CSSCode ρ ρ' ι) (A : Finset ι) :
    Q.infoX (lost A) = (Q.numLogical - Q.logicalXOn A : ℝ) * log 2 := by
  rw [infoX_eq, equivocation_lost_X]; ring

/-- **The ceiling.** If `(1 - 2 pX i)² + (1 - 2 pZ i)² ≤ 1` for every qubit, the information
about the two kinds of logical class adds up to at most `k` bits, for a CSS code of any size.
The condition forces all rates to lie in `[0, 1]`. Equality holds for `pX = 0`, `pZ = 1/2`. -/
theorem infoX_add_infoZ_le (Q : CSSCode ρ ρ' ι) {pX pZ : ι → ℝ}
    (h : ∀ i, (1 - 2 * pX i) ^ 2 + (1 - 2 * pZ i) ^ 2 ≤ 1) :
    Q.infoX pX + Q.infoZ pZ ≤ Q.numLogical * log 2 := by
  have hrange : ∀ q : ℝ, (1 - 2 * q) ^ 2 ≤ 1 → q ∈ Set.Icc (0 : ℝ) 1 := fun q hq =>
    ⟨by nlinarith, by nlinarith⟩
  have hX : ∀ i, (1 - 2 * pX i) ^ 2 ≤ 1 := fun i => by nlinarith [h i, sq_nonneg (1 - 2 * pZ i)]
  have hZ : ∀ i, (1 - 2 * pZ i) ^ 2 ≤ 1 := fun i => by nlinarith [h i, sq_nonneg (1 - 2 * pX i)]
  set e : ι → ℝ := fun i => 1 - (1 - 2 * pX i) ^ 2 with he
  have h1 := sum_lossProb_mul_equivocation_le (p := pX) (e := e) (fun i => hrange _ (hX i))
    (fun i => sub_nonneg.2 (hX i)) (fun i => le_rfl)
    (classLaw_nonneg (B := rowSpace Q.HX) (C := Q.cycleX))
  have h2 := sum_lossProb_mul_equivocation_le (p := pZ) (e := fun i => 1 - e i)
    (fun i => hrange _ (hZ i)) (fun i => by simp only [he]; nlinarith [sq_nonneg (1 - 2 * pX i)])
    (fun i => by simp only [he]; linarith [h i])
    (classLaw_nonneg (B := rowSpace Q.HZ) (C := Q.cycleZ))
  have h3 : ∀ A, equivocation (received (lost A) (classLaw (rowSpace Q.HZ) Q.cycleZ)) =
      Q.logicalZOn A * log 2 := Q.swap.equivocation_lost_X
  rw [← Equiv.sum_comp (compl_involutive (α := Finset ι)).toPerm] at h2
  simp only [Function.Involutive.coe_toPerm, lossProb_one_sub_compl, h3] at h2
  simp only [equivocation_lost_X] at h1
  have h4 : ∑ A, lossProb e A * (Q.logicalXOn A * log 2) +
      ∑ A, lossProb e A * (Q.logicalZOn Aᶜ * log 2) = Q.numLogical * log 2 := by
    rw [← sum_add_distrib, ← one_mul ((Q.numLogical : ℝ) * log 2), ← sum_lossProb e, sum_mul]
    refine sum_congr rfl fun A _ => ?_
    rw [← Q.logicalXOn_add_logicalZOn_compl A]
    push_cast; ring
  have h5 := Q.infoX_eq pX
  have h6 : Q.infoZ pZ = Q.numLogical * log 2 -
      equivocation (received pZ (classLaw (rowSpace Q.HZ) Q.cycleZ)) := by
    have := Q.swap.infoX_eq pZ
    rwa [numLogical_swap] at this
  linarith

/-- **The ceiling at equal rates.** For `1/2 - 1/(2√2) ≤ p ≤ 1/2 + 1/(2√2)`. -/
theorem infoX_add_infoZ_le_of_rate (Q : CSSCode ρ ρ' ι) {p : ℝ}
    (h1 : 1 / 2 - 1 / (2 * √2) ≤ p) (h2 : p ≤ 1 / 2 + 1 / (2 * √2)) :
    Q.infoX (fun _ => p) + Q.infoZ (fun _ => p) ≤ Q.numLogical * log 2 := by
  refine Q.infoX_add_infoZ_le fun _ => ?_
  have hs : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hr : 1 / (2 * √2) = 1 / √2 / 2 := by rw [div_div, mul_comm]
  rw [hr] at h1 h2
  have h3 : (1 - 2 * p) ^ 2 ≤ (1 / √2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  linarith

/-- Without noise all `k` bits of one type are received. -/
theorem infoX_noiseless (Q : CSSCode ρ ρ' ι) : Q.infoX (fun _ => 0) = Q.numLogical * log 2 := by
  have h := Q.infoX_lost ∅
  have h0 : Q.logicalXOn ∅ = 0 := by
    rw [logicalXOn, supportedOn_empty, inf_bot_eq, inf_bot_eq, finrank_bot]
  have hl : lost (∅ : Finset ι) = fun _ => 0 := by funext i; simp [lost]
  rw [hl, h0, Nat.cast_zero, sub_zero] at h
  exact h

/-- **The ceiling is attained** on the boundary of the condition: no `X` noise and completely
random `Z` noise. Without noise of either type the sum would be twice as large. -/
theorem infoX_add_infoZ_eq (Q : CSSCode ρ ρ' ι) :
    Q.infoX (fun _ => 0) + Q.infoZ (fun _ => 1 / 2) = Q.numLogical * log 2 := by
  have h : Q.infoZ (lost univ) = (Q.numLogical - Q.logicalZOn univ : ℝ) * log 2 := by
    have := Q.swap.infoX_lost univ
    rwa [numLogical_swap] at this
  have h0 : Q.logicalZOn univ = Q.numLogical := by
    rw [← numLogical_swap, logicalZOn, supportedOn_univ, inf_top_eq, inf_top_eq]
    rfl
  have hl : lost (univ : Finset ι) = fun _ => 1 / 2 := by funext i; simp [lost]
  rw [hl, h0, sub_self, zero_mul] at h
  rw [h, infoX_noiseless, add_zero]

/-- A concrete case: the `[[4,2,2]]` code at error rate `1/5` of each type keeps at most two
of its four classical bits, two of each type. -/
theorem infoX_add_infoZ_fourTwoTwo_le :
    fourTwoTwo.infoX (fun _ => 1 / 5) + fourTwoTwo.infoZ (fun _ => 1 / 5) ≤ 2 * log 2 := by
  have h := fourTwoTwo.infoX_add_infoZ_le (pX := fun _ => 1 / 5) (pZ := fun _ => 1 / 5)
    fun _ => by norm_num
  rwa [numLogical_fourTwoTwo] at h

end CSSCode

section Fano

variable {U T : Type*} [Fintype U] [Fintype T]

open Classical in
/-- The probability that the guess `D y` of `U` from the observation `y` is wrong. -/
noncomputable def errorProb (J : U → T → ℝ) (D : T → U) : ℝ :=
  ∑ y, ∑ u, if u = D y then 0 else J u y

/-- **Fano's inequality** for a joint law supported on `N` values of `U`, with `log N` in place
of `log (N - 1)`. -/
theorem equivocation_le_fano {J : U → T → ℝ} (hJ : ∀ u y, 0 ≤ J u y)
    (hJ1 : ∑ y, ∑ u, J u y = 1) {s : Finset U} (hs : s.Nonempty)
    (hsupp : ∀ u, u ∉ s → ∀ y, J u y = 0) (D : T → U) :
    equivocation J ≤ binEntropy (errorProb J D) + errorProb J D * log s.card := by
  classical
  set e : T → ℝ := fun y => ∑ u, if u = D y then 0 else J u y with he
  have he0 : ∀ y, 0 ≤ e y := fun y => sum_nonneg fun u _ => by split_ifs <;> simp [hJ]
  have hsplit : ∀ y, ∑ u, J u y - e y = J (D y) y := by
    intro y
    simp only [he]
    rw [← sum_sub_distrib, sum_eq_single (D y)]
    · simp
    · intro u _ hu; simp [hu]
    · simp
  have hcol : ∀ y, (spread fun u => J u y) ≤
      (negMulLog (∑ u, J u y - e y) + negMulLog (e y) - negMulLog (∑ u, J u y)) +
        e y * log s.card := by
    intro y
    have hN : (0 : ℝ) < s.card := by exact_mod_cast card_pos.2 hs
    have h1 : ∑ u, negMulLog (J u y) = negMulLog (J (D y) y) +
        ∑ u, negMulLog (if u = D y then 0 else J u y) := by
      rw [← sub_eq_iff_eq_add, ← sum_sub_distrib, sum_eq_single (D y)]
      · simp
      · intro u _ hu; simp [hu]
      · simp
    have h2 : ∑ u, negMulLog (if u = D y then 0 else J u y) =
        ∑ u ∈ s, negMulLog (if u = D y then 0 else J u y) :=
      (sum_subset (subset_univ s) fun u _ hu => by simp [hsupp u hu y]).symm
    have h3 : ∑ u ∈ s, (if u = D y then 0 else J u y) = e y :=
      sum_subset (subset_univ s) fun u _ hu => by simp [hsupp u hu y]
    have h4 := QuantumNetwork.sum_negMulLog_le_card_nsmul s hs
      (fun u => if u = D y then 0 else J u y) fun u _ => by
        show (0 : ℝ) ≤ if u = D y then 0 else J u y
        split_ifs <;> simp [hJ]
    rw [h3] at h4
    have h5 : (s.card : ℝ) * negMulLog (e y / s.card) = negMulLog (e y) + e y * log s.card := by
      rw [div_eq_mul_inv, negMulLog_mul, negMulLog, negMulLog, log_inv]
      field_simp
    rw [spread, h1, h2, hsplit y]
    linarith
  have h := QuantumNetwork.sum_g_le_binEntropy univ (fun y => ∑ u, J u y) e
    (fun y _ => sum_nonneg fun u _ => hJ u y) hJ1 (fun y _ => he0 y)
    (fun y _ => by linarith [hsplit y, hJ (D y) y])
  calc equivocation J ≤ _ := sum_le_sum fun y _ => hcol y
    _ ≤ _ := by rw [sum_add_distrib, ← sum_mul]; exact add_le_add_left h _

end Fano

section Decoder

variable {ρ ι : Type*} [Fintype ι] [DecidableEq ι]
  {B C : Submodule (ZMod 2) (ι → ZMod 2)}

/-- The logarithm of the number of classes of `C` modulo `B` is `(dim C - dim B) log 2`. -/
theorem card_classes (hBC : B ≤ C) [DecidablePred (· ∈ C.map B.mkQ)] :
    log (univ.filter (· ∈ C.map B.mkQ)).card =
      (finrank (ZMod 2) C - finrank (ZMod 2) B : ℝ) * log 2 := by
  have h1 : (univ.filter (· ∈ C.map B.mkQ)).card = 2 ^ finrank (ZMod 2) (C.map B.mkQ) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (natCard_eq_pow_finrank (K := ZMod 2) (V := C.map B.mkQ)).trans
      (by rw [Nat.card_zmod])
  have h2 := LinearMap.finrank_range_add_finrank_ker (B.mkQ.domRestrict C)
  have h3 : LinearMap.range (B.mkQ.domRestrict C) = C.map B.mkQ :=
    LinearMap.range_domRestrict _ _
  have h4 : LinearMap.ker (B.mkQ.domRestrict C) = B.comap C.subtype := by
    ext x; simp [LinearMap.domRestrict]
  rw [h3, h4, (Submodule.comapSubtypeEquivOfLe hBC).finrank_eq] at h2
  rw [h1, Nat.cast_pow, log_pow, ← h2]
  push_cast; ring

/-- What a decoder of error probability `ε` leaves unknown: at most `1 + ε (dim C - dim B)`
bits. -/
theorem equivocation_le_errorProb (hBC : B ≤ C) {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (D : (ι → ZMod 2) → (ι → ZMod 2) ⧸ B) :
    equivocation (received p (classLaw B C)) ≤ log 2 +
      errorProb (received p (classLaw B C)) D *
        ((finrank (ZMod 2) C - finrank (ZMod 2) B : ℝ) * log 2) := by
  classical
  have h := equivocation_le_fano (received_nonneg hp classLaw_nonneg)
    (sum_sum_received (B := B) (C := C) p) (s := univ.filter (· ∈ C.map B.mkQ))
    ⟨0, mem_filter.2 ⟨mem_univ _, Submodule.zero_mem _⟩⟩ (fun u hu y => ?_) D
  · rw [card_classes hBC] at h
    exact h.trans (by gcongr; exact binEntropy_le_log_two)
  · refine sum_eq_zero fun x _ => ?_
    have : ¬ (x ∈ C ∧ (Submodule.Quotient.mk x : _ ⧸ B) = u) := by
      rintro ⟨h1, h2⟩
      exact hu (mem_filter.2 ⟨mem_univ _, Submodule.mem_map.2 ⟨x, h1, h2⟩⟩)
    rw [classLaw, ite_eq_right this, zero_mul]

open Classical in
/-- The failure probability of the syndrome decoder `D` for errors at independent rates `p i`:
after the correction `D (H *ᵥ e)` of the error `e` an operator outside `B` is left. -/
noncomputable def failureProb (B : Submodule (ZMod 2) (ι → ZMod 2)) (H : Matrix ρ ι (ZMod 2))
    (D : (ρ → ZMod 2) → ι → ZMod 2) (p : ι → ℝ) : ℝ :=
  ∑ e, if e + D (H *ᵥ e) ∈ B then 0 else flipProb p 0 e

/-- The failure probability of a syndrome decoder is the probability that the class read off
the corrected word is wrong. -/
theorem errorProb_eq_failureProb {H : Matrix ρ ι (ZMod 2)} (hC : ∀ x ∈ C, H *ᵥ x = 0)
    (D : (ρ → ZMod 2) → ι → ZMod 2) (p : ι → ℝ) :
    errorProb (received p (classLaw B C)) (fun y => Submodule.Quotient.mk (y + D (H *ᵥ y))) =
      failureProb B H D p := by
  classical
  have h1 : ∀ x ∈ C, ∑ y, (if (Submodule.Quotient.mk x : _ ⧸ B) =
      Submodule.Quotient.mk (y + D (H *ᵥ y)) then 0 else flipProb p x y) =
        failureProb B H D p := by
    intro x hx
    rw [← Equiv.sum_comp (Equiv.addLeft x), failureProb]
    refine sum_congr rfl fun e _ => ?_
    rw [Equiv.coe_addLeft, mulVec_add, hC x hx, zero_add, Submodule.Quotient.eq]
    have e1 : x - (x + e + D (H *ᵥ e)) = -(e + D (H *ᵥ e)) := by abel
    have e2 : flipProb p x (x + e) = flipProb p 0 e := by
      unfold flipProb
      refine prod_congr rfl fun i _ => ?_
      simp [eq_comm]
    rw [e1, e2]
    simp only [neg_mem_iff]
  have h2 : ∀ x y, ∑ u, (if u = (Submodule.Quotient.mk (y + D (H *ᵥ y)) : _ ⧸ B) then 0
      else classLaw B C u x * flipProb p x y) =
      if x ∈ C then (Nat.card C : ℝ)⁻¹ * (if (Submodule.Quotient.mk x : _ ⧸ B) =
        Submodule.Quotient.mk (y + D (H *ᵥ y)) then 0 else flipProb p x y) else 0 := by
    intro x y
    by_cases hx : x ∈ C
    · rw [sum_eq_single (Submodule.Quotient.mk x : _ ⧸ B)]
      · simp only [classLaw, hx, true_and, ite_true, mul_ite, mul_zero]
      · intro u _ hu; simp [classLaw, hu.symm]
      · simp
    · simp [classLaw, hx]
  have h3 : errorProb (received p (classLaw B C))
      (fun y => Submodule.Quotient.mk (y + D (H *ᵥ y))) =
      ∑ x, ∑ y, ∑ u, (if u = (Submodule.Quotient.mk (y + D (H *ᵥ y)) : _ ⧸ B) then 0
      else classLaw B C u x * flipProb p x y) := by
    unfold errorProb
    symm
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> simp [received]
  have h4 : ∀ x, ∑ y, ∑ u, (if u = (Submodule.Quotient.mk (y + D (H *ᵥ y)) : _ ⧸ B) then 0
      else classLaw B C u x * flipProb p x y) =
      (∑ u, classLaw B C u x) * failureProb B H D p := by
    intro x
    rw [sum_classLaw_left]
    simp only [h2]
    by_cases hx : x ∈ C
    · simp only [hx, ite_true, ← mul_sum]; rw [h1 x hx]
    · simp [hx]
  rw [h3, sum_congr rfl fun x _ => h4 x, ← sum_mul, sum_comm, sum_classLaw, one_mul]

end Decoder

namespace CSSCode

variable {ρ ρ' ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If a syndrome decoder fails with probability `ε`, at most `1 + ε k` bits of the logical
information are missing from the received word. -/
theorem numLogical_sub_infoX_le (Q : CSSCode ρ ρ' ι) {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (D : (ρ' → ZMod 2) → ι → ZMod 2) :
    Q.numLogical * log 2 - Q.infoX p ≤
      log 2 + failureProb (rowSpace Q.HX) Q.HZ D p * (Q.numLogical * log 2) := by
  have h1 := equivocation_le_errorProb Q.rowSpace_HX_le hp
    fun y => Submodule.Quotient.mk (y + D (Q.HZ *ᵥ y))
  rw [errorProb_eq_failureProb (fun x hx => mem_cycleX.1 hx)] at h1
  rw [infoX_eq, numLogical, Nat.cast_sub (Submodule.finrank_mono Q.rowSpace_HX_le)]
  linarith

/-- **No CSS code of any size protects both kinds of logical information above the ceiling.**
Let `(1 - 2 pX i)² + (1 - 2 pZ i)² ≤ 1` for every qubit. For any decoder `DX` of the `X` errors
from the `Z` syndrome and any decoder `DZ` of the `Z` errors from the `X` syndrome, the two
probabilities of leaving a nontrivial logical operator (the two alternatives in
`LogicalFailure`) add up to at least `1 - 2/k`. So they do not both tend to zero along any
family of codes with at least three logical qubits. -/
theorem one_sub_le_failure_add_failure (Q : CSSCode ρ ρ' ι) (hk : 0 < Q.numLogical)
    {pX pZ : ι → ℝ} (h : ∀ i, (1 - 2 * pX i) ^ 2 + (1 - 2 * pZ i) ^ 2 ≤ 1)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) :
    1 - 2 / (Q.numLogical : ℝ) ≤
      failureProb (rowSpace Q.HX) Q.HZ DX pX + failureProb (rowSpace Q.HZ) Q.HX DZ pZ := by
  have hX : ∀ i, pX i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨by nlinarith [h i, sq_nonneg (1 - 2 * pZ i)], by nlinarith [h i, sq_nonneg (1 - 2 * pZ i)]⟩
  have hZ : ∀ i, pZ i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨by nlinarith [h i, sq_nonneg (1 - 2 * pX i)], by nlinarith [h i, sq_nonneg (1 - 2 * pX i)]⟩
  have h1 := Q.numLogical_sub_infoX_le hX DX
  have h2 := Q.swap.numLogical_sub_infoX_le hZ DZ
  rw [numLogical_swap] at h2
  have h3 := Q.infoX_add_infoZ_le h
  have h4 : Q.swap.infoX pZ = Q.infoZ pZ := rfl
  rw [h4] at h2
  have hk' : (0 : ℝ) < Q.numLogical := by exact_mod_cast hk
  have hl : 0 < log 2 := log_pos one_lt_two
  have h5 : ((Q.numLogical : ℝ) - 2) * log 2 ≤ ((failureProb (rowSpace Q.HX) Q.HZ DX pX +
      failureProb (rowSpace Q.HZ) Q.HX DZ pZ) * Q.numLogical) * log 2 := by
    have e : failureProb (rowSpace Q.swap.HX) Q.swap.HZ DZ pZ =
      failureProb (rowSpace Q.HZ) Q.HX DZ pZ := rfl
    rw [e] at h2
    linarith
  have h6 := le_of_mul_le_mul_right h5 hl
  rw [one_sub_div hk'.ne', div_le_iff₀ hk']
  exact h6

/-- The `[[6,4,2]]` code: one check `XXXXXX` and one check `ZZZZZZ`. -/
def sixFourTwo : CSSCode (Fin 1) (Fin 1) (Fin 6) where
  HX := fun _ _ => 1
  HZ := fun _ _ => 1
  orthogonal := by decide

/-- The `[[6,4,2]]` code has four logical qubits. -/
theorem numLogical_sixFourTwo : sixFourTwo.numLogical = 4 := by
  have h1 : finrank (ZMod 2) (rowSpace sixFourTwo.HX) = 1 := by
    have h : rowSpace sixFourTwo.HX = Submodule.span (ZMod 2) {fun _ => 1} := by
      unfold rowSpace; congr 1; ext v; simp [sixFourTwo]
    rw [h, finrank_span_singleton fun h0 => one_ne_zero (congrFun h0 0)]
  have h2 : finrank (ZMod 2) (rowSpace sixFourTwo.HZ) = 1 := h1
  have h := sixFourTwo.numLogical_add
  rw [h1, h2, Fintype.card_fin] at h
  omega

/-- A concrete case: for the `[[6,4,2]]` code at error rate `1/5` of each type, the failure
probabilities of any two syndrome decoders add up to at least `1/2`. -/
theorem half_le_failure_sixFourTwo (DX DZ : (Fin 1 → ZMod 2) → Fin 6 → ZMod 2) :
    1 / 2 ≤ failureProb (rowSpace sixFourTwo.HX) sixFourTwo.HZ DX (fun _ => 1 / 5) +
      failureProb (rowSpace sixFourTwo.HZ) sixFourTwo.HX DZ (fun _ => 1 / 5) := by
  have h := sixFourTwo.one_sub_le_failure_add_failure (by rw [numLogical_sixFourTwo]; norm_num)
    (pX := fun _ => 1 / 5) (pZ := fun _ => 1 / 5) (fun _ => by norm_num) DX DZ
  rw [numLogical_sixFourTwo] at h
  norm_num at h ⊢
  exact h

end CSSCode

end SKEFTHawking.FaultTolerance
