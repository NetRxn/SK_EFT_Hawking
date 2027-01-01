/-
A noise ceiling for CSS codes of every size.

Setting. A CSS code has `k` logical qubits. Qubit `i` suffers an `X` error with probability
`pX i` and a `Z` error with probability `pZ i`, independently between qubits. The logical
information of one type is a uniformly random class in `ker HZ / rowSpace HX`; a uniformly random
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
* `CSSCode.infoX_eq_syndrome`: `infoX` is `k log 2` minus what the syndrome leaves unknown about
  the class of the error.
* `CSSCode.mul_log_two_le_failure`: under the same condition the failure probabilities `fX`, `fZ`
  of two syndrome decoders, one per type, whose corrections have the measured syndrome satisfy
  `k log 2 ≤ h(fX) + h(fZ) + (fX + fZ) log (2^k - 1)`.
* `CSSCode.eleven_div_lt_failure_add_failure`: for `k ≥ 1` and any two syndrome decoders the
  failure probabilities add up to more than `11/50`, so the larger one exceeds `11/100`
  (`CSSCode.eleven_div_lt_max_failure`). Their sum is also at least `1 - 2/k`
  (`CSSCode.one_sub_le_failure_add_failure`), which is empty for `k ≤ 2`.
* `CSSCode.eleven_div_lt_measureReal`: the same bound for the probability of `LogicalFailure`.

Equal rates satisfy the condition for `1/2 - 1/(2√2) ≤ p ≤ 1/2 + 1/(2√2)`, which starts at
about `0.1464`.

Scope. Errors on different qubits are independent. If `X` and `Z` errors on one qubit are
correlated, as for pure `Y` noise, the statements still bound decoders that each see one
syndrome. No statement here covers a joint decoder, which can do better for correlated errors.
Syndromes are perfect. Nothing is said about a device. The
ingredients are known: Fano's inequality, the cleaning lemma (Bravyi and Terhal; Yoshida and
Chuang) and the comparison of flips with erasures (Ahlswede and Gács; Evans, Kenyon, Peres and
Schulman 2000). No novelty is claimed.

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

/-- A concrete case: the `[[4,2,2]]` code at error rate `1/5` of each type keeps at most two bits
in total, out of two of `X` type and two of `Z` type. -/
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

/-- **Fano's inequality** for a joint law supported on a set `s` of `N` values of `U`:
`H(U | Y) ≤ h(f) + f log (N - 1)` for a guess in `s` that is wrong with probability `f`. The
guess has to lie in `s`: a guess outside is always wrong and excludes none of the `N` values. -/
theorem equivocation_le_fano {J : U → T → ℝ} (hJ : ∀ u y, 0 ≤ J u y)
    (hJ1 : ∑ y, ∑ u, J u y = 1) {s : Finset U}
    (hsupp : ∀ u, u ∉ s → ∀ y, J u y = 0) {D : T → U} (hD : ∀ y, D y ∈ s) :
    equivocation J ≤ binEntropy (errorProb J D) + errorProb J D * log (s.card - 1) := by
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
        e y * log (s.card - 1) := by
    intro y
    set t := s.erase (D y) with ht
    have hcard : (t.card : ℝ) = s.card - 1 := by
      rw [ht, card_erase_of_mem (hD y), Nat.cast_sub (card_pos.2 ⟨_, hD y⟩), Nat.cast_one]
    have ht0 : ∀ u, u ∉ t → (if u = D y then 0 else J u y) = 0 := by
      intro u hu
      split_ifs with huD
      · rfl
      · exact hsupp u (fun hus => hu (mem_erase.2 ⟨huD, hus⟩)) y
    have h1: ∑ u, negMulLog (J u y) = negMulLog (J (D y) y) +
        ∑ u, negMulLog (if u = D y then 0 else J u y) := by
      rw [← sub_eq_iff_eq_add, ← sum_sub_distrib, sum_eq_single (D y)]
      · simp
      · intro u _ hu; simp [hu]
      · simp
    have h2 : ∑ u, negMulLog (if u = D y then 0 else J u y) =
        ∑ u ∈ t, negMulLog (if u = D y then 0 else J u y) :=
      (sum_subset (subset_univ t) fun u _ hu => by rw [ht0 u hu, negMulLog_zero]).symm
    have h3 : ∑ u ∈ t, (if u = D y then 0 else J u y) = e y :=
      sum_subset (subset_univ t) fun u _ hu => ht0 u hu
    have h6 : ∑ u ∈ t, negMulLog (if u = D y then 0 else J u y) ≤
        negMulLog (e y) + e y * log t.card := by
      rcases t.eq_empty_or_nonempty with h0 | hne
      · rw [← h3, h0]; simp
      · have hN : (0 : ℝ) < t.card := by exact_mod_cast card_pos.2 hne
        have h4 := QuantumNetwork.sum_negMulLog_le_card_nsmul t hne
          (fun u => if u = D y then 0 else J u y) fun u _ => by
            show (0 : ℝ) ≤ if u = D y then 0 else J u y
            split_ifs <;> simp [hJ]
        rw [h3] at h4
        refine h4.trans_eq ?_
        rw [div_eq_mul_inv, negMulLog_mul, negMulLog, negMulLog, log_inv]
        field_simp
    rw [spread, h1, h2, hsplit y, ← hcard]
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

omit [Fintype ι] [DecidableEq ι] in
/-- Binary words add up to zero exactly when they are equal. -/
theorem binary_add_eq_zero {a b : ι → ZMod 2} : a + b = 0 ↔ a = b := by
  have h : ∀ c d : ZMod 2, c + d = 0 ↔ c = d := by decide
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, h]

/-- The number of classes of `C` modulo `B` is `2 ^ (dim C - dim B)`. -/
theorem card_classes (hBC : B ≤ C) [DecidablePred (· ∈ C.map B.mkQ)] :
    (univ.filter (· ∈ C.map B.mkQ)).card =
      2 ^ (finrank (ZMod 2) C - finrank (ZMod 2) B) := by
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
  rw [h1, ← h2, Nat.add_sub_cancel]

/-- What a guess of the class leaves unknown: at most `h(f) + f log (N - 1)`, with `f` the
probability that the guess is wrong and `N = 2 ^ (dim C - dim B)` the number of classes. -/
theorem equivocation_le_errorProb (hBC : B ≤ C) {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {D : (ι → ZMod 2) → (ι → ZMod 2) ⧸ B}
    (hD : ∀ y, D y ∈ C.map B.mkQ) :
    equivocation (received p (classLaw B C)) ≤
      binEntropy (errorProb (received p (classLaw B C)) D) +
        errorProb (received p (classLaw B C)) D *
          log (2 ^ (finrank (ZMod 2) C - finrank (ZMod 2) B) - 1) := by
  classical
  have h := equivocation_le_fano (received_nonneg hp classLaw_nonneg)
    (sum_sum_received (B := B) (C := C) p) (s := univ.filter (· ∈ C.map B.mkQ))
    (fun u hu y => ?_) fun y => mem_filter.2 ⟨mem_univ _, hD y⟩
  · rw [card_classes hBC] at h
    exact_mod_cast h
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

/-- Failure probabilities are nonnegative. -/
theorem failureProb_nonneg {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (H : Matrix ρ ι (ZMod 2)) (D : (ρ → ZMod 2) → ι → ZMod 2) : 0 ≤ failureProb B H D p :=
  sum_nonneg fun e _ => by
    split_ifs
    · exact le_rfl
    · exact flipProb_nonneg hp 0 e

/-- Every syndrome decoder can be changed, without failing more often, into one whose
correction has the measured syndrome. A correction with another syndrome always fails. -/
theorem exists_decoder_mulVec_eq {H : Matrix ρ ι (ZMod 2)} (hB : ∀ x ∈ B, H *ᵥ x = 0)
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (D : (ρ → ZMod 2) → ι → ZMod 2) :
    ∃ D' : (ρ → ZMod 2) → ι → ZMod 2, (∀ e, H *ᵥ D' (H *ᵥ e) = H *ᵥ e) ∧
      failureProb B H D' p ≤ failureProb B H D p := by
  classical
  refine ⟨fun s => if H *ᵥ D s = s then D s else Function.invFun (fun x => H *ᵥ x) s,
    fun e => ?_, sum_le_sum fun e _ => ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · exact Function.invFun_eq (f := fun x => H *ᵥ x) ⟨e, rfl⟩
  · by_cases he : e + D (H *ᵥ e) ∈ B
    · have h := hB _ he
      rw [mulVec_add, binary_add_eq_zero] at h
      simp [← h, he]
    · rw [ite_eq_right he]
      split_ifs
      · exact flipProb_nonneg hp 0 e
      exact le_rfl

open Classical in
/-- The joint law of the class modulo `B` and the syndrome `H *ᵥ e` of an error `e` with
independent flips at rates `p i`. -/
noncomputable def errorClassLaw (B : Submodule (ZMod 2) (ι → ZMod 2)) (H : Matrix ρ ι (ZMod 2))
    (p : ι → ℝ) (u : (ι → ZMod 2) ⧸ B) (s : ρ → ZMod 2) : ℝ :=
  ∑ e, if Submodule.Quotient.mk e = u ∧ H *ᵥ e = s then flipProb p 0 e else 0

/-- The received word `y` determines the class `u` of the stored word exactly as well as the
syndrome of `y` determines the class of the error. -/
theorem received_classLaw_eq {H : Matrix ρ ι (ZMod 2)} (hC : ∀ x, x ∈ C ↔ H *ᵥ x = 0)
    (p : ι → ℝ) (u : (ι → ZMod 2) ⧸ B) (y : ι → ZMod 2) :
    received p (classLaw B C) u y =
      (Nat.card C : ℝ)⁻¹ * errorClassLaw B H p (Submodule.Quotient.mk y - u) (H *ᵥ y) := by
  classical
  unfold received errorClassLaw
  rw [← Equiv.sum_comp (Equiv.subLeft y), mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have h1 : y - e ∈ C ↔ H *ᵥ e = H *ᵥ y := by
    rw [hC, mulVec_sub, sub_eq_zero, eq_comm]
  have h2 : (Submodule.Quotient.mk (y - e) : _ ⧸ B) = u ↔
      (Submodule.Quotient.mk e : _ ⧸ B) = Submodule.Quotient.mk y - u := by
    rw [Submodule.Quotient.mk_sub, sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm, eq_comm]
  have h3 : flipProb p (y - e) y = flipProb p 0 e := by
    unfold flipProb
    have h : ∀ a b : ZMod 2, a - b = a ↔ 0 = b := by decide
    exact prod_congr rfl fun i _ => by simp only [Pi.sub_apply, Pi.zero_apply, h]
  rw [Equiv.subLeft_apply, h3, classLaw]
  simp only [h1, h2, and_comm (a := H *ᵥ e = H *ᵥ y)]
  split_ifs <;> simp

/-- **The random representative is harmless.** What the received word leaves unknown about the
class of the stored word is what the syndrome leaves unknown about the class of the error. -/
theorem equivocation_errorClassLaw [Fintype ρ] [DecidableEq ρ] {H : Matrix ρ ι (ZMod 2)}
    (hC : ∀ x, x ∈ C ↔ H *ᵥ x = 0) (p : ι → ℝ) :
    equivocation (received p (classLaw B C)) = equivocation (errorClassLaw B H p) := by
  classical
  have h1 : ∀ y, (spread fun u => received p (classLaw B C) u y) =
      (Nat.card C : ℝ)⁻¹ * spread fun u => errorClassLaw B H p u (H *ᵥ y) := by
    intro y
    simp only [received_classLaw_eq hC, spread_const_mul]
    congr 1
    exact congrArg₂ (fun a b => a - negMulLog b)
      (Equiv.sum_comp (Equiv.subLeft (Submodule.Quotient.mk y : _ ⧸ B))
        fun u => negMulLog (errorClassLaw B H p u (H *ᵥ y)))
      (Equiv.sum_comp (Equiv.subLeft (Submodule.Quotient.mk y : _ ⧸ B))
        fun u => errorClassLaw B H p u (H *ᵥ y))
  unfold equivocation
  rw [sum_congr rfl fun y _ => h1 y, ← sum_fiberwise univ fun y => H *ᵥ y]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2], sum_const, nsmul_eq_mul]
  rcases card_filter_coset C (fun y => H *ᵥ y = s) (fun x₀ x h => by
    rw [hC, mulVec_sub, h, sub_eq_zero]) with h | h
  · have h0 : ∀ u, errorClassLaw B H p u s = 0 := fun u => sum_eq_zero fun e _ =>
      ite_eq_right fun he => (filter_eq_empty_iff.1 (card_eq_zero.1 h)) (mem_univ e) he.2
    simp [h0, spread]
  · rw [h, ← mul_assoc, mul_inv_cancel₀ (natCard_submodule_pos C).ne', one_mul]

end Decoder

section Numbers

/-- `log (2 ^ k - 1)` lies between `0` and `k log 2`. -/
theorem log_two_pow_sub_one_mem (k : ℕ) :
    log (2 ^ k - 1 : ℝ) ∈ Set.Icc 0 ((k : ℝ) * log 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h : (2 : ℝ) ≤ 2 ^ k := by simpa using pow_le_pow_right₀ one_le_two hk
    refine ⟨log_nonneg (by linarith), ?_⟩
    rw [← log_pow]
    exact log_le_log (by linarith) (by linarith)

/-- `h(11/100)` is less than half a bit. -/
theorem binEntropy_eleven_div_lt : binEntropy (11 / 100) < log 2 / 2 := by
  have h : log ((100 : ℝ) ^ 100) < log (2 ^ 50 * 11 ^ 11 * 89 ^ 89) :=
    log_lt_log (by positivity) (by norm_num)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast at h
  rw [binEntropy, show (1 - 11 / 100 : ℝ) = 89 / 100 by norm_num, log_inv, log_inv,
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)]
  linarith

/-- `h(9/50) + (9/50) log 3` is less than one bit. -/
theorem binEntropy_nine_div_add_lt : binEntropy (9 / 50) + 9 / 50 * log 3 < log 2 := by
  have h : log ((50 : ℝ) ^ 50 * 3 ^ 9) < log (2 ^ 50 * 9 ^ 9 * 41 ^ 41) :=
    log_lt_log (by positivity) (by norm_num)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast at h
  rw [binEntropy, show (1 - 9 / 50 : ℝ) = 41 / 50 by norm_num, log_inv, log_inv,
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)]
  linarith

/-- Rates with `(1 - 2a)² + (1 - 2b)² ≤ 1` lie in `[0, 1]`. -/
theorem mem_Icc_of_sq_add_sq_le {a b : ℝ} (h : (1 - 2 * a) ^ 2 + (1 - 2 * b) ^ 2 ≤ 1) :
    a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [sq_nonneg (1 - 2 * b)], by nlinarith [sq_nonneg (1 - 2 * b)]⟩

end Numbers

section Probability

open MeasureTheory

/-- If a random element `e` of a finite type has the point probabilities `P`, the probability
that `e` lies outside `S` is the sum of `P` off `S`. No measurability is needed. -/
theorem measureReal_notMem_eq_sum {Ω W : Type*} [Fintype W] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {e : Ω → W} {P : W → ℝ} (hP : ∀ v, μ.real {ω | e ω = v} = P v)
    (hP1 : ∑ v, P v = 1) (S : Set W) [DecidablePred (· ∈ S)] :
    μ.real {ω | e ω ∉ S} = ∑ v, if v ∈ S then 0 else P v := by
  have hle : ∀ (T : Set W) [DecidablePred (· ∈ T)],
      μ.real {ω | e ω ∈ T} ≤ ∑ v, if v ∈ T then P v else 0 := by
    intro T _
    have h := measureReal_biUnion_finset_le (μ := μ) (univ.filter (· ∈ T)) fun v => {ω | e ω = v}
    have hs : (⋃ v ∈ univ.filter (· ∈ T), {ω | e ω = v}) = {ω | e ω ∈ T} := by ext ω; simp
    rw [hs, sum_congr rfl fun v _ => hP v, sum_filter] at h
    exact h
  have h1 := hle S
  have h2 := hle Sᶜ
  have h3 := measureReal_union_le (μ := μ) {ω | e ω ∈ S} {ω | e ω ∉ S}
  have h4 : {ω | e ω ∈ S} ∪ {ω | e ω ∉ S} = Set.univ := by ext ω; simp [em]
  rw [h4, probReal_univ] at h3
  have h5 : (∑ v, if v ∈ S then P v else 0) + ∑ v, (if v ∈ S then 0 else P v) = 1 := by
    rw [← sum_add_distrib, ← hP1]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp
  have h6 : (∑ v, if v ∈ Sᶜ then P v else 0) = ∑ v, if v ∈ S then 0 else P v :=
    sum_congr rfl fun v _ => by simp only [Set.mem_compl_iff, ite_not]
  rw [h6] at h2
  exact le_antisymm h2 (by linarith)

/-- Independent flips are the law of a random word: there is a probability measure on the words
with the point probabilities `flipProb p 0`. -/
theorem exists_measure_flipProb {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (_ : MeasurableSpace (ι → ZMod 2)) (μ : Measure (ι → ZMod 2)),
      IsProbabilityMeasure μ ∧ ∀ v, μ.real {e | e = v} = flipProb p 0 v := by
  let _ : MeasurableSpace (ι → ZMod 2) := ⊤
  have h1 : ∑ v, ENNReal.ofReal (flipProb p 0 v) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => flipProb_nonneg hp 0 v, sum_flipProb,
      ENNReal.ofReal_one]
  refine ⟨⊤, (PMF.ofFintype _ h1).toMeasure, PMF.toMeasure.isProbabilityMeasure _, fun v => ?_⟩
  rw [Set.ofPred_eq_eq_singleton, Measure.real,
    PMF.toMeasure_apply_singleton _ _ MeasurableSpace.measurableSet_top, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (flipProb_nonneg hp 0 v)]

end Probability

namespace CSSCode

variable {ρ ρ' ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The information is `k` bits minus what the syndrome `HZ *ᵥ e` leaves unknown about the
class of the error `e` modulo `rowSpace HX`. Neither the stored class nor its random
representative occurs on the right. -/
theorem infoX_eq_syndrome [Fintype ρ'] [DecidableEq ρ'] (Q : CSSCode ρ ρ' ι) (p : ι → ℝ) :
    Q.infoX p = Q.numLogical * log 2 - equivocation (errorClassLaw (rowSpace Q.HX) Q.HZ p) := by
  rw [infoX_eq, equivocation_errorClassLaw fun _ => mem_cycleX]

/-- If the corrections of a syndrome decoder have the measured syndrome and the decoder fails
with probability `f`, at most `h(f) + f log (2^k - 1)` of the logical information is missing
from the received word. -/
theorem numLogical_sub_infoX_le (Q : CSSCode ρ ρ' ι) {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {D : (ρ' → ZMod 2) → ι → ZMod 2}
    (hD : ∀ e, Q.HZ *ᵥ D (Q.HZ *ᵥ e) = Q.HZ *ᵥ e) :
    Q.numLogical * log 2 - Q.infoX p ≤
      binEntropy (failureProb (rowSpace Q.HX) Q.HZ D p) +
        failureProb (rowSpace Q.HX) Q.HZ D p * log (2 ^ Q.numLogical - 1) := by
  have h1 := equivocation_le_errorProb Q.rowSpace_HX_le hp
    (D := fun y => Submodule.Quotient.mk (y + D (Q.HZ *ᵥ y))) fun y =>
      Submodule.mem_map.2 ⟨_, mem_cycleX.2 (by rw [mulVec_add, binary_add_eq_zero, hD]), rfl⟩
  rw [errorProb_eq_failureProb (fun x hx => mem_cycleX.1 hx)] at h1
  rw [infoX_eq, sub_sub_cancel]
  exact h1

/-- **Fano's inequality for syndrome decoding.** If the corrections of the decoder have the
measured syndrome and it fails with probability `f`, the syndrome leaves at most
`h(f) + f log (2^k - 1)` unknown about the class of the error. -/
theorem equivocation_errorClassLaw_le [Fintype ρ'] [DecidableEq ρ'] (Q : CSSCode ρ ρ' ι)
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {D : (ρ' → ZMod 2) → ι → ZMod 2}
    (hD : ∀ e, Q.HZ *ᵥ D (Q.HZ *ᵥ e) = Q.HZ *ᵥ e) :
    equivocation (errorClassLaw (rowSpace Q.HX) Q.HZ p) ≤
      binEntropy (failureProb (rowSpace Q.HX) Q.HZ D p) +
        failureProb (rowSpace Q.HX) Q.HZ D p * log (2 ^ Q.numLogical - 1) := by
  have h := Q.numLogical_sub_infoX_le hp hD
  rwa [infoX_eq_syndrome, sub_sub_cancel] at h

/-- **Above the ceiling two separate decoders cannot both succeed, for any CSS code.** Let
`(1 - 2 pX i)² + (1 - 2 pZ i)² ≤ 1` for every qubit, let `fX` be the failure probability of a
decoder of the `X` errors from the `Z` syndrome, and `fZ` that of a decoder of the `Z` errors
from the `X` syndrome; failure means leaving an operator that is not a stabilizer. Then
`k log 2 ≤ h(fX) + h(fZ) + (fX + fZ) log (2^k - 1)`. For `k = 1` this reads
`h(fX) + h(fZ) ≥ log 2`, one bit.

The corrections must have the measured syndrome, as those of a minimum-weight decoder do; the
inequality can fail otherwise (`exists_lt_mul_log_two`). The bounds `lt_max_failure`,
`eleven_div_lt_max_failure` and `one_sub_le_failure_add_failure` hold for all decoders. -/
theorem mul_log_two_le_failure (Q : CSSCode ρ ρ' ι) {pX pZ : ι → ℝ}
    (h : ∀ i, (1 - 2 * pX i) ^ 2 + (1 - 2 * pZ i) ^ 2 ≤ 1)
    {DX : (ρ' → ZMod 2) → ι → ZMod 2} (hDX : ∀ e, Q.HZ *ᵥ DX (Q.HZ *ᵥ e) = Q.HZ *ᵥ e)
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDZ : ∀ e, Q.HX *ᵥ DZ (Q.HX *ᵥ e) = Q.HX *ᵥ e) :
    Q.numLogical * log 2 ≤ binEntropy (failureProb (rowSpace Q.HX) Q.HZ DX pX) +
      binEntropy (failureProb (rowSpace Q.HZ) Q.HX DZ pZ) +
      (failureProb (rowSpace Q.HX) Q.HZ DX pX + failureProb (rowSpace Q.HZ) Q.HX DZ pZ) *
        log (2 ^ Q.numLogical - 1) := by
  have h1 := Q.numLogical_sub_infoX_le (fun i => mem_Icc_of_sq_add_sq_le (h i)) hDX
  have h2 : Q.numLogical * log 2 - Q.infoZ pZ ≤
      binEntropy (failureProb (rowSpace Q.HZ) Q.HX DZ pZ) +
        failureProb (rowSpace Q.HZ) Q.HX DZ pZ * log (2 ^ Q.numLogical - 1) := by
    have := Q.swap.numLogical_sub_infoX_le
      (fun i => mem_Icc_of_sq_add_sq_le ((add_comm _ _).trans_le (h i))) hDZ
    rwa [numLogical_swap] at this
  have h3 := Q.infoX_add_infoZ_le h
  linarith

/-- The ceiling for arbitrary decoders: there are numbers `a ≤ fX` and `b ≤ fZ` that obey the
inequality of `mul_log_two_le_failure`. They are the failure probabilities of two decoders with
the right syndromes. -/
theorem exists_mul_log_two_le (Q : CSSCode ρ ρ' ι) {pX pZ : ι → ℝ}
    (h : ∀ i, (1 - 2 * pX i) ^ 2 + (1 - 2 * pZ i) ^ 2 ≤ 1)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) :
    ∃ a b : ℝ, a ∈ Set.Icc 0 (failureProb (rowSpace Q.HX) Q.HZ DX pX) ∧
      b ∈ Set.Icc 0 (failureProb (rowSpace Q.HZ) Q.HX DZ pZ) ∧
      Q.numLogical * log 2 ≤
        binEntropy a + binEntropy b + (a + b) * log (2 ^ Q.numLogical - 1) := by
  have hX := fun i => mem_Icc_of_sq_add_sq_le (h i)
  have hZ := fun i => mem_Icc_of_sq_add_sq_le ((add_comm _ _).trans_le (h i))
  obtain ⟨DX', h1, h2⟩ := exists_decoder_mulVec_eq (B := rowSpace Q.HX) (H := Q.HZ)
    (fun x hx => mem_cycleX.1 (Q.rowSpace_HX_le hx)) hX DX
  obtain ⟨DZ', h3, h4⟩ := exists_decoder_mulVec_eq (B := rowSpace Q.HZ) (H := Q.HX)
    (fun x hx => mem_cycleZ.1 (Q.rowSpace_HZ_le hx)) hZ DZ
  exact ⟨_, _, ⟨failureProb_nonneg hX _ _, h2⟩, ⟨failureProb_nonneg hZ _ _, h4⟩,
    Q.mul_log_two_le_failure h h1 h3⟩

/-- **A bound on the sum of the failure probabilities,** for all pairs of syndrome decoders: if
`t ≤ 1/2` and `2 (h(t) + t log (2^k - 1)) < k log 2`, the sum exceeds `2 t`. -/
theorem two_mul_lt_failure_add_failure (Q : CSSCode ρ ρ' ι) {pX pZ : ι → ℝ}
    (h : ∀ i, (1 - 2 * pX i) ^ 2 + (1 - 2 * pZ i) ^ 2 ≤ 1) {t : ℝ} (ht : t ≤ 1 / 2)
    (hkt : 2 * (binEntropy t + t * log (2 ^ Q.numLogical - 1)) < Q.numLogical * log 2)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) :
    2 * t < failureProb (rowSpace Q.HX) Q.HZ DX pX + failureProb (rowSpace Q.HZ) Q.HX DZ pZ := by
  by_contra hcon
  obtain ⟨a, b, ha, hb, hab⟩ := Q.exists_mul_log_two_le h DX DZ
  have h0 : a + b ≤ 2 * t := (add_le_add ha.2 hb.2).trans (not_lt.1 hcon)
  have ha0 := ha.1
  have hb0 := hb.1
  have hL := (log_two_pow_sub_one_mem Q.numLogical).1
  have hc : binEntropy a + binEntropy b ≤ 2 * binEntropy ((a + b) / 2) := by
    have h1 := (StrictConcaveOn.concaveOn strictConcave_binEntropy).2
      (show a ∈ Set.Icc (0 : ℝ) 1 from ⟨ha0, by linarith⟩)
      (show b ∈ Set.Icc (0 : ℝ) 1 from ⟨hb0, by linarith⟩)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h1
    rw [show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring] at h1
    linarith
  have hm : binEntropy ((a + b) / 2) ≤ binEntropy t :=
    binEntropy_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hl := mul_le_mul_of_nonneg_right h0 hL
  linarith

/-- **A bound on the larger failure probability,** for all pairs of syndrome decoders: every
`t ≤ 1/2` with `2 (h(t) + t log (2^k - 1)) < k log 2` is exceeded. -/
theorem lt_max_failure (Q : CSSCode ρ ρ' ι) {pX pZ : ι → ℝ}
    (h : ∀ i, (1 - 2 * pX i) ^ 2 + (1 - 2 * pZ i) ^ 2 ≤ 1) {t : ℝ} (ht : t ≤ 1 / 2)
    (hkt : 2 * (binEntropy t + t * log (2 ^ Q.numLogical - 1)) < Q.numLogical * log 2)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) :
    t < max (failureProb (rowSpace Q.HX) Q.HZ DX pX)
      (failureProb (rowSpace Q.HZ) Q.HX DZ pZ) := by
  have h1 := Q.two_mul_lt_failure_add_failure h ht hkt DX DZ
  have h2 := add_le_add (le_max_left (failureProb (rowSpace Q.HX) Q.HZ DX pX)
    (failureProb (rowSpace Q.HZ) Q.HX DZ pZ)) (le_max_right (failureProb (rowSpace Q.HX) Q.HZ DX pX)
    (failureProb (rowSpace Q.HZ) Q.HX DZ pZ))
  linarith

/-- **One bound for every code.** Let `(1 - 2 pX i)² + (1 - 2 pZ i)² ≤ 1` for every qubit. For
every CSS code with at least one logical qubit and every pair of syndrome decoders, the two
failure probabilities add up to more than `11/50`. So they do not both tend to zero along any
family of such codes. -/
theorem eleven_div_lt_failure_add_failure (Q : CSSCode ρ ρ' ι) (hk : 0 < Q.numLogical)
    {pX pZ : ι → ℝ} (h : ∀ i, (1 - 2 * pX i) ^ 2 + (1 - 2 * pZ i) ^ 2 ≤ 1)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) :
    11 / 50 < failureProb (rowSpace Q.HX) Q.HZ DX pX +
      failureProb (rowSpace Q.HZ) Q.HX DZ pZ := by
  have hkt : 2 * (binEntropy (11 / 100) + 11 / 100 * log (2 ^ Q.numLogical - 1)) <
      Q.numLogical * log 2 := by
    have h1 := binEntropy_eleven_div_lt
    have hl : 0 < log 2 := log_pos one_lt_two
    rcases Nat.lt_or_ge 1 Q.numLogical with h2 | h2
    · have h3 := (log_two_pow_sub_one_mem Q.numLogical).2
      have h4 : (2 : ℝ) ≤ Q.numLogical := by exact_mod_cast h2
      nlinarith
    · have h3 : Q.numLogical = 1 := by omega
      rw [h3]
      norm_num
      linarith
  have h5 := Q.two_mul_lt_failure_add_failure h (by norm_num) hkt DX DZ
  linarith

/-- One of the two failure probabilities is larger than `11/100`, for every CSS code with a
logical qubit and every pair of syndrome decoders, at the rates of
`eleven_div_lt_failure_add_failure`. -/
theorem eleven_div_lt_max_failure (Q : CSSCode ρ ρ' ι) (hk : 0 < Q.numLogical)
    {pX pZ : ι → ℝ} (h : ∀ i, (1 - 2 * pX i) ^ 2 + (1 - 2 * pZ i) ^ 2 ≤ 1)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) :
    11 / 100 < max (failureProb (rowSpace Q.HX) Q.HZ DX pX)
      (failureProb (rowSpace Q.HZ) Q.HX DZ pZ) := by
  have h1 := Q.eleven_div_lt_failure_add_failure hk h DX DZ
  by_contra hcon
  obtain ⟨h2, h3⟩ := max_le_iff.1 (not_lt.1 hcon)
  linarith

/-- **Many logical qubits.** Under the condition of `mul_log_two_le_failure` the failure
probabilities of any two syndrome decoders, one per type, add up to at least `1 - 2/k`. This is
empty for `k ≤ 2`, where `eleven_div_lt_max_failure` still applies. -/
theorem one_sub_le_failure_add_failure (Q : CSSCode ρ ρ' ι) (hk : 0 < Q.numLogical)
    {pX pZ : ι → ℝ} (h : ∀ i, (1 - 2 * pX i) ^ 2 + (1 - 2 * pZ i) ^ 2 ≤ 1)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) :
    1 - 2 / (Q.numLogical : ℝ) ≤
      failureProb (rowSpace Q.HX) Q.HZ DX pX + failureProb (rowSpace Q.HZ) Q.HX DZ pZ := by
  obtain ⟨a, b, ha, hb, hab⟩ := Q.exists_mul_log_two_le h DX DZ
  have hk' : (0 : ℝ) < Q.numLogical := by exact_mod_cast hk
  have h1 := mul_le_mul_of_nonneg_left (log_two_pow_sub_one_mem Q.numLogical).2
    (add_nonneg ha.1 hb.1)
  have h2 : binEntropy a ≤ log 2 := binEntropy_le_log_two
  have h3 : binEntropy b ≤ log 2 := binEntropy_le_log_two
  have h4 : ((Q.numLogical : ℝ) - 2) * log 2 ≤ ((a + b) * Q.numLogical) * log 2 := by linarith
  have h5 := le_of_mul_le_mul_right h4 (log_pos one_lt_two)
  have h6 : 1 - 2 / (Q.numLogical : ℝ) ≤ a + b := by
    rw [one_sub_div hk'.ne', div_le_iff₀ hk']
    exact h5
  exact h6.trans (add_le_add ha.2 hb.2)

section Measure

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `failureProb` is the probability of the first alternative in `LogicalFailure`, for a random
error `eX` whose law is that of independent flips. Exchanging the types gives the second. -/
theorem measureReal_failure_eq (Q : CSSCode ρ ρ' ι) {p : ι → ℝ} {eX : Ω → ι → ZMod 2}
    (hX : ∀ v, μ.real {ω | eX ω = v} = flipProb p 0 v) (DX : (ρ' → ZMod 2) → ι → ZMod 2) :
    μ.real {ω | eX ω + DX (Q.HZ *ᵥ eX ω) ∉ rowSpace Q.HX} =
      failureProb (rowSpace Q.HX) Q.HZ DX p := by
  classical
  exact measureReal_notMem_eq_sum hX (sum_flipProb p 0)
    {v | v + DX (Q.HZ *ᵥ v) ∈ rowSpace Q.HX}

/-- **The probability of `LogicalFailure`** is at least each of the two failure probabilities.
The `X` part `eX` and the `Z` part `eZ` of the error may depend on each other in any way; only
their separate laws enter. -/
theorem max_failure_le_measureReal (Q : CSSCode ρ ρ' ι) {pX pZ : ι → ℝ}
    {eX eZ : Ω → ι → ZMod 2} (hX : ∀ v, μ.real {ω | eX ω = v} = flipProb pX 0 v)
    (hZ : ∀ v, μ.real {ω | eZ ω = v} = flipProb pZ 0 v)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) :
    max (failureProb (rowSpace Q.HX) Q.HZ DX pX) (failureProb (rowSpace Q.HZ) Q.HX DZ pZ) ≤
      μ.real {ω | Q.LogicalFailure DX DZ (eX ω) (eZ ω)} := by
  rw [← Q.measureReal_failure_eq hX DX]
  have h2 : μ.real {ω | eZ ω + DZ (Q.HX *ᵥ eZ ω) ∉ rowSpace Q.HZ} =
    failureProb (rowSpace Q.HZ) Q.HX DZ pZ := Q.swap.measureReal_failure_eq hZ DZ
  rw [← h2]
  exact max_le (measureReal_mono fun _ h => Or.inl h) (measureReal_mono fun _ h => Or.inr h)

/-- **Above the ceiling separate decoders fail for every CSS code.** Let `X` and `Z` errors hit
the qubits at rates
with `(1 - 2 pX i)² + (1 - 2 pZ i)² ≤ 1`, independently between qubits. For every code with a
logical qubit and every pair of decoders that each see one syndrome, `LogicalFailure` has
probability larger than `11/100`, also if the `X` and `Z` errors depend on each other. -/
theorem eleven_div_lt_measureReal (Q : CSSCode ρ ρ' ι) (hk : 0 < Q.numLogical)
    {pX pZ : ι → ℝ} (h : ∀ i, (1 - 2 * pX i) ^ 2 + (1 - 2 * pZ i) ^ 2 ≤ 1)
    {eX eZ : Ω → ι → ZMod 2} (hX : ∀ v, μ.real {ω | eX ω = v} = flipProb pX 0 v)
    (hZ : ∀ v, μ.real {ω | eZ ω = v} = flipProb pZ 0 v)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) :
    11 / 100 < μ.real {ω | Q.LogicalFailure DX DZ (eX ω) (eZ ω)} :=
  (Q.eleven_div_lt_max_failure hk h DX DZ).trans_le (Q.max_failure_le_measureReal hX hZ DX DZ)

end Measure

/-- The `[[4,1,2]]` code: one check `XXXX` and two checks `ZZII` and `IIZZ`. -/
def fourOneTwo : CSSCode (Fin 1) (Fin 2) (Fin 4) where
  HX := fun _ _ => 1
  HZ := !![1, 1, 0, 0; 0, 0, 1, 1]
  orthogonal := by decide

/-- The `[[4,1,2]]` code has one logical qubit. -/
theorem numLogical_fourOneTwo : fourOneTwo.numLogical = 1 := by
  have h1 : finrank (ZMod 2) (rowSpace fourOneTwo.HX) = 1 := finrank_rowSpace_fourTwoTwo
  have h2 : finrank (ZMod 2) (rowSpace fourOneTwo.HZ) = 2 := by
    have h : LinearIndependent (ZMod 2) fun r : Fin 2 => (fourOneTwo.HZ r : Fin 4 → ZMod 2) :=
      Fintype.linearIndependent_iff.2 (by decide)
    exact (finrank_span_eq_card h).trans (Fintype.card_fin 2)
  have h := fourOneTwo.numLogical_add
  rw [h1, h2, Fintype.card_fin] at h
  omega

/-- A concrete case with one logical qubit: for the `[[4,1,2]]` code at error rate `1/5` of each
type, the binary entropies of the two failure probabilities add up to at least one bit. -/
theorem log_two_le_fourOneTwo {DX : (Fin 2 → ZMod 2) → Fin 4 → ZMod 2}
    (hDX : ∀ e, fourOneTwo.HZ *ᵥ DX (fourOneTwo.HZ *ᵥ e) = fourOneTwo.HZ *ᵥ e)
    {DZ : (Fin 1 → ZMod 2) → Fin 4 → ZMod 2}
    (hDZ : ∀ e, fourOneTwo.HX *ᵥ DZ (fourOneTwo.HX *ᵥ e) = fourOneTwo.HX *ᵥ e) :
    log 2 ≤ binEntropy (failureProb (rowSpace fourOneTwo.HX) fourOneTwo.HZ DX fun _ => 1 / 5) +
      binEntropy (failureProb (rowSpace fourOneTwo.HZ) fourOneTwo.HX DZ fun _ => 1 / 5) := by
  have h := fourOneTwo.mul_log_two_le_failure (pX := fun _ => 1 / 5) (pZ := fun _ => 1 / 5)
    (fun _ => by norm_num) hDX hDZ
  rw [numLogical_fourOneTwo] at h
  norm_num at h ⊢
  exact h

/-- A concrete case with two logical qubits: for the `[[4,2,2]]` code at error rate `1/5` of each
type, one of the failure probabilities of any two syndrome decoders is larger than `9/50`. -/
theorem nine_div_lt_fourTwoTwo (DX DZ : (Fin 1 → ZMod 2) → Fin 4 → ZMod 2) :
    9 / 50 < max (failureProb (rowSpace fourTwoTwo.HX) fourTwoTwo.HZ DX fun _ => 1 / 5)
      (failureProb (rowSpace fourTwoTwo.HZ) fourTwoTwo.HX DZ fun _ => 1 / 5) := by
  refine fourTwoTwo.lt_max_failure (fun _ => by norm_num) (by norm_num) ?_ DX DZ
  rw [numLogical_fourTwoTwo, show ((2 : ℝ) ^ 2 - 1) = 3 by norm_num]
  have := binEntropy_nine_div_add_lt
  push_cast
  linarith

/-- A concrete case with dependent errors: pure `Y` noise at rate `1/5` on the `[[4,1,2]]` code,
where the `X` part and the `Z` part of the error are equal. Any two decoders that each see one
syndrome leave a logical failure with probability larger than `11/100`. -/
theorem exists_pureY_fourOneTwo :
    ∃ (_ : MeasurableSpace (Fin 4 → ZMod 2)) (μ : MeasureTheory.Measure (Fin 4 → ZMod 2)),
      (∀ v, μ.real {e | e = v} = flipProb (fun _ => 1 / 5) 0 v) ∧
      ∀ DX DZ, 11 / 100 < μ.real {e | fourOneTwo.LogicalFailure DX DZ e e} := by
  obtain ⟨m, μ, hμ, h⟩ := exists_measure_flipProb (p := fun _ : Fin 4 => (1 / 5 : ℝ))
    fun _ => by norm_num
  exact ⟨m, μ, h, fourOneTwo.eleven_div_lt_measureReal
    (by rw [numLogical_fourOneTwo]; exact one_pos) (fun _ => by norm_num) h h⟩

/-- **The syndrome condition in `mul_log_two_le_failure` is needed.** For the `[[4,2,2]]` code
with completely random `X` errors and no `Z` errors, a decoder that always returns a correction
with the wrong syndrome has `fX = 1`, and `fZ = 0`. The rates satisfy the
condition `(1 - 2 pX)² + (1 - 2 pZ)² ≤ 1`. The right side is then `log 3 < 2 log 2`. -/
theorem exists_lt_mul_log_two : ∃ DX DZ : (Fin 1 → ZMod 2) → Fin 4 → ZMod 2,
    binEntropy (failureProb (rowSpace fourTwoTwo.HX) fourTwoTwo.HZ DX fun _ => 1 / 2) +
      binEntropy (failureProb (rowSpace fourTwoTwo.HZ) fourTwoTwo.HX DZ fun _ => 0) +
      (failureProb (rowSpace fourTwoTwo.HX) fourTwoTwo.HZ DX (fun _ => 1 / 2) +
        failureProb (rowSpace fourTwoTwo.HZ) fourTwoTwo.HX DZ fun _ => 0) *
        log (2 ^ fourTwoTwo.numLogical - 1) < fourTwoTwo.numLogical * log 2 := by
  classical
  refine ⟨fun s => if s = 0 then Pi.single 0 1 else 0, fun _ => 0, ?_⟩
  have h1 : failureProb (rowSpace fourTwoTwo.HX) fourTwoTwo.HZ
      (fun s => if s = 0 then Pi.single 0 1 else 0) (fun _ => 1 / 2) = 1 := by
    refine (sum_congr rfl fun e _ => ite_eq_right fun he => ?_).trans
      (sum_flipProb (fun _ : Fin 4 => (1 / 2 : ℝ)) 0)
    have h := mem_cycleX.1 (fourTwoTwo.rowSpace_HX_le he)
    rw [mulVec_add, binary_add_eq_zero] at h
    dsimp only at h
    split_ifs at h with h0
    · rw [h0] at h
      exact absurd h (by decide)
    · exact h0 (h.trans (mulVec_zero _))
  have h2 : failureProb (rowSpace fourTwoTwo.HZ) fourTwoTwo.HX (fun _ => 0) (fun _ => 0) = 0 := by
    refine sum_eq_zero fun e _ => ?_
    split_ifs with he
    · rfl
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h0 : e = 0 => he (by simp [h0])
      exact prod_eq_zero (mem_univ i) (ite_eq_right fun h0 => hi h0.symm)
  rw [h1, h2, numLogical_fourTwoTwo, binEntropy_one, binEntropy_zero]
  have h3 : log ((2 : ℝ) ^ 2 - 1) < log (2 ^ 2) := log_lt_log (by norm_num) (by norm_num)
  rw [log_pow] at h3
  linarith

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
