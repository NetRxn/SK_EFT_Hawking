/-
A local master equation for stabilizer memories.

In `JointBath` every jump resolves the full syndrome. Here the bath couples to one qubit, and its
jumps resolve only the checks that see a flip of this qubit.

* `CSSCode.localProjector`: the projector on a pattern `a` of outcomes of the checks that see the
  flip `k` (`X` or `Z` on one qubit). It is the product of `(1 ± S) / 2` over these checks
  (`CSSCode.localProjector_eq_prod`). It and the jump operators commute with all Pauli operators
  outside `CSSCode.localRegion` (`CSSCode.localProjector_commute`, `CSSCode.localJump_commute`,
  `CSSCode.daviesJump_commute`). In the four-dimensional toric code this region has at most `21`
  qubits for every size (`FourDToric.card_localRegion_le`).
* `CSSCode.bohrFrequency`: the energy that the flip costs, a function of the local pattern
  (`CSSCode.syndromeEnergy_flip`).
* `CSSCode.localJump`: one jump operator for each flip and local pattern. `CSSCode.daviesJump`:
  one for each flip and Bohr frequency. The latter are eigenoperators of the commutator with the
  code Hamiltonian (`CSSCode.daviesJump_commutator`), and for unit rates they add up to the flip
  (`CSSCode.sum_daviesJump_one`).
* `CSSCode.heatBathSpectrum_bohrFrequency`, `CSSCode.propagator_daviesJump_heatBath`: the heat bath
  of this file has the rates of the heat bath in `JointBath` and gives the same process on mixtures
  of Pauli errors on an encoded state.
* `CSSCode.propagator_localJump`, `CSSCode.propagator_daviesJump`: on mixtures of Pauli errors on
  an encoded state both give the same evolution, the classical flip process with the local rates.
  Each such error has a definite syndrome, so products of different patterns vanish.
* `CSSCode.propagator_localJump_thermalState`, `CSSCode.propagator_daviesJump_thermalState`: the
  thermal state `e^{-βH} / Z` of the code Hamiltonian is stationary, if the rates satisfy the
  KMS condition.
* `FourDToric.traceDist_localBath_le`, `FourDToric.traceDist_daviesBath_le`: the error of six
  stored qubits after the time `t` and one recovery is at most `768 r t L⁴ ε / (1 - ε)`.
* `FourDToric.exists_exponential_localBath_storage`,
  `FourDToric.exists_exponential_daviesBath_storage`: for `kT < 2J / ln 7` the storage time grows
  exponentially with `L`, for all rates between `0` and `r` that satisfy the KMS condition.

Scope. The generator is written down in Davies form. The weak coupling limit that leads to it is
not derived here. There is no Lamb shift term. The baths for `X` and for `Z` are independent, and
there is no coupling through `Y`. The start is thermal within the trivial sector and has small
clusters only. The measurement and the corrections at the end are perfect.

The form of the generator is due to Davies, Commun. Math. Phys. 39, 91 (1974). Its use for the
four-dimensional toric code is due to Alicki, Horodecki, Horodecki and Horodecki, Open Syst. Inf.
Dyn. 17, 1 (2010). They prove that the four-dimensional toric code is thermally stable under such a
generator. The theorems here are a version of that known result with explicit constants, for a start
within a sector and one final recovery. Nothing here is claimed as new.
-/

import SKEFTHawking.FaultTolerance.JointBath

noncomputable section

namespace SKEFTHawking.FaultTolerance

open Finset Matrix ReversibleExit SKEFTHawking.QuantumNetwork SKEFTHawking.OpenSystems
open scoped Kronecker

namespace CSSCode

/-! ### The checks that see a flip -/

section Checks

variable {ι ρ ρ' : Type*}

/-- The outcome of one check in the syndrome `σ`. The check `inl c` is the row `c` of `HZ`, the
check `inr c` is the row `c` of `HX`. -/
def outcomeAt (σ : Syndrome ρ ρ') : ρ' ⊕ ρ → ZMod 2 := Sum.elim σ.1 σ.2

/-- Outcomes add up check by check. -/
theorem outcomeAt_add (σ τ : Syndrome ρ ρ') (c : ρ' ⊕ ρ) :
    outcomeAt (σ + τ) c = outcomeAt σ c + outcomeAt τ c := by
  rcases c with c | c <;> rfl

/-- The qubit on which the flip `k` acts. -/
def flipQubit : ι ⊕ ι → ι := Sum.elim id id

variable [Fintype ι]

/-- The Pauli label of one check. -/
def checkVec (Q : CSSCode ρ ρ' ι) : ρ' ⊕ ρ → PauliLabel ι :=
  Sum.elim (fun c => (0, Q.HZ c)) fun c => (Q.HX c, 0)

variable [DecidableEq ι] [Fintype ρ] [Fintype ρ']

/-- The checks that see the flip `k`, which are the checks that change their outcome. -/
def detecting (Q : CSSCode ρ ρ' ι) (k : ι ⊕ ι) : Finset (ρ' ⊕ ρ) :=
  univ.filter fun c => outcomeAt (Q.syndromeOf (flipLabel k)) c ≠ 0

/-- An `X` flip of the qubit `i` is seen by the `Z`-type checks that contain `i`. -/
theorem mem_detecting_inl (Q : CSSCode ρ ρ' ι) (i : ι) (c : ρ' ⊕ ρ) :
    c ∈ Q.detecting (.inl i) ↔ ∃ c', c = .inl c' ∧ Q.HZ c' i ≠ 0 := by
  rcases c with c | c <;> simp [detecting, outcomeAt, syndromeOf, flipLabel]

/-- A `Z` flip of the qubit `i` is seen by the `X`-type checks that contain `i`. -/
theorem mem_detecting_inr (Q : CSSCode ρ ρ' ι) (i : ι) (c : ρ' ⊕ ρ) :
    c ∈ Q.detecting (.inr i) ↔ ∃ c', c = .inr c' ∧ Q.HX c' i ≠ 0 := by
  rcases c with c | c <;> simp [detecting, outcomeAt, syndromeOf, flipLabel]

/-- The possible outcomes of the checks that see the flip `k`. -/
abbrev LocalPattern (Q : CSSCode ρ ρ' ι) (k : ι ⊕ ι) := {c // c ∈ Q.detecting k} → ZMod 2

/-- The part of the syndrome `σ` that the bath at the flip `k` resolves. -/
def localPattern (Q : CSSCode ρ ρ' ι) (k : ι ⊕ ι) (σ : Syndrome ρ ρ') : Q.LocalPattern k :=
  fun c => outcomeAt σ c

/-- The flip `k` changes the outcome of every check that sees it. -/
theorem localPattern_flip (Q : CSSCode ρ ρ' ι) (k : ι ⊕ ι) (σ : Syndrome ρ ρ') :
    Q.localPattern k (σ + Q.syndromeOf (flipLabel k)) = Q.localPattern k σ + 1 := by
  have h : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  funext c
  rw [localPattern, outcomeAt_add, h _ (mem_filter.1 c.2).2]
  rfl

/-- The energy of a syndrome: `-J` for each satisfied and `J` for each violated check. -/
def syndromeEnergy (J : ℝ) (σ : Syndrome ρ ρ') : ℝ :=
  -J * ∑ c, spin (σ.1 c) + -J * ∑ c, spin (σ.2 c)

omit [DecidableEq ι] in
/-- The energy of an error is the energy of its syndrome. -/
theorem codeEnergy_eq_syndromeEnergy (Q : CSSCode ρ ρ' ι) (J : ℝ) (e : PauliLabel ι) :
    Q.codeEnergy J e = syndromeEnergy J (Q.syndromeOf e) := rfl

/-- The Bohr frequency of the flip `k` at the local pattern `a`: each satisfied check that sees
the flip contributes `2J` and each violated one `-2J`. By `syndromeEnergy_flip` this is the
change of the energy. -/
def bohrFrequency (Q : CSSCode ρ ρ' ι) (J : ℝ) (k : ι ⊕ ι) (a : Q.LocalPattern k) : ℝ :=
  2 * J * ∑ c, spin (a c)

/-- **The energy change of a flip is a function of the local pattern.** -/
theorem syndromeEnergy_flip (Q : CSSCode ρ ρ' ι) (J : ℝ) (k : ι ⊕ ι) (σ : Syndrome ρ ρ') :
    syndromeEnergy J (σ + Q.syndromeOf (flipLabel k)) - syndromeEnergy J σ =
      Q.bohrFrequency J k (Q.localPattern k σ) := by
  have h0 : ∀ τ : Syndrome ρ ρ', syndromeEnergy J τ = -J * ∑ c, spin (outcomeAt τ c) := fun τ => by
    rw [Fintype.sum_sum_type, mul_add]; rfl
  have h1 : ∑ c : {c // c ∈ Q.detecting k}, spin (Q.localPattern k σ c) =
      ∑ c, if outcomeAt (Q.syndromeOf (flipLabel k)) c ≠ 0 then spin (outcomeAt σ c) else 0 := by
    rw [← sum_filter]
    exact sum_coe_sort (Q.detecting k) fun c => spin (outcomeAt σ c)
  rw [h0, h0, bohrFrequency, h1, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [outcomeAt_add, spin_add]
  by_cases h : outcomeAt (Q.syndromeOf (flipLabel k)) c = 0
  · simp [h, spin]
  · simp only [h, ne_eq, not_false_eq_true, ite_true]
    rw [show spin (outcomeAt (Q.syndromeOf (flipLabel k)) c) = -1 from ite_eq_right h]
    ring

/-- The reverse flip has the opposite frequency. -/
theorem bohrFrequency_flip (Q : CSSCode ρ ρ' ι) (J : ℝ) (k : ι ⊕ ι) (a : Q.LocalPattern k) :
    Q.bohrFrequency J k (a + 1) = -Q.bohrFrequency J k a := by
  have h : ∀ x : ZMod 2, spin (x + 1) = -spin x := fun x => by
    rw [spin_add, show spin 1 = -1 from ite_eq_right one_ne_zero, mul_neg_one]
  rw [bohrFrequency, bohrFrequency, ← mul_neg, ← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun c _ => h (a c))

end Checks

/-! ### Projectors on sets of outcomes -/

section Projectors

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρ']
  [DecidableEq ρ']

/-- A check has a definite sign on the outcome `σ`. -/
theorem pauliXZ_checkVec_mul_syndromeProjector (Q : CSSCode ρ ρ' ι) (c : ρ' ⊕ ρ)
    (σ : Syndrome ρ ρ') : pauliXZ (Q.checkVec c) * Q.syndromeProjector σ =
      bitSign (outcomeAt σ c) • Q.syndromeProjector σ := by
  rcases c with c | c
  · have h := Q.pauliXZ_checkLabel_mul_syndromeProjector (0, Pi.single c 1) σ
    have h1 : Q.checkLabel (0, Pi.single c 1) = (0, Q.HZ c) :=
      Prod.ext (Matrix.zero_vecMul _) (Matrix.single_one_vecMul _ _)
    rwa [h1, outcomeParity, zero_dotProduct, zero_add, single_one_dotProduct] at h
  · have h := Q.pauliXZ_checkLabel_mul_syndromeProjector (Pi.single c 1, 0) σ
    have h1 : Q.checkLabel (Pi.single c 1, 0) = (Q.HX c, 0) :=
      Prod.ext (Matrix.single_one_vecMul _ _) (Matrix.zero_vecMul _)
    rwa [h1, outcomeParity, zero_dotProduct, add_zero, single_one_dotProduct] at h

/-- The projector on a set of outcomes. -/
def outcomeProjector (Q : CSSCode ρ ρ' ι) (A : Finset (Syndrome ρ ρ')) :
    Matrix (Bits ι) (Bits ι) ℂ := ∑ σ ∈ A, Q.syndromeProjector σ

/-- The product of two such projectors belongs to the intersection of the sets. -/
theorem outcomeProjector_mul (Q : CSSCode ρ ρ' ι) (A B : Finset (Syndrome ρ ρ')) :
    Q.outcomeProjector A * Q.outcomeProjector B = Q.outcomeProjector (A ∩ B) := by
  unfold outcomeProjector
  rw [sum_mul_sum, ← sum_ite_mem]
  refine sum_congr rfl fun σ _ => ?_
  simp only [syndromeProjector_mul, sum_ite_eq]

omit [DecidableEq ι] in
/-- The projectors on sets of outcomes are Hermitian. -/
theorem outcomeProjector_isHermitian (Q : CSSCode ρ ρ' ι) (A : Finset (Syndrome ρ ρ')) :
    (Q.outcomeProjector A).IsHermitian := by
  unfold Matrix.IsHermitian outcomeProjector
  rw [Matrix.conjTranspose_sum]
  exact sum_congr rfl fun σ _ => (Q.syndromeProjector_isHermitian σ).eq

/-- A Pauli operator shifts the set of outcomes by its syndrome. -/
theorem outcomeProjector_mul_pauliXZ (Q : CSSCode ρ ρ' ι) (A : Finset (Syndrome ρ ρ'))
    (e : PauliLabel ι) : Q.outcomeProjector A * pauliXZ e =
      pauliXZ e * Q.outcomeProjector (univ.filter fun σ => σ + Q.syndromeOf e ∈ A) := by
  have h : ∀ σ : Syndrome ρ ρ', σ + Q.syndromeOf e + Q.syndromeOf e = σ := fun σ => by
    rw [add_assoc, syndrome_add_eq_zero.2 rfl, add_zero]
  unfold outcomeProjector
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine sum_nbij' (· + Q.syndromeOf e) (· + Q.syndromeOf e) (fun σ hσ => ?_) (fun σ hσ => ?_)
    (fun σ _ => h σ) (fun σ _ => h σ) fun σ _ => Q.syndromeProjector_mul_pauliXZ σ e
  · rw [mem_filter, h]; exact ⟨mem_univ _, hσ⟩
  · exact (mem_filter.1 hσ).2

/-- The projector `(1 ± S) / 2` on the outcome `b` of the single check `c` with the operator
`S`. -/
def checkFactor (Q : CSSCode ρ ρ' ι) (c : ρ' ⊕ ρ) (b : ZMod 2) : Matrix (Bits ι) (Bits ι) ℂ :=
  (2⁻¹ : ℂ) • (1 + bitSign b • pauliXZ (Q.checkVec c))

/-- The projector of one check is the sum over all syndromes with this outcome of the check. -/
theorem checkFactor_eq (Q : CSSCode ρ ρ' ι) (c : ρ' ⊕ ρ) (b : ZMod 2) :
    Q.checkFactor c b = Q.outcomeProjector (univ.filter fun σ => outcomeAt σ c = b) := by
  have h2 : ∀ x y : ZMod 2, (2⁻¹ : ℂ) * (1 + bitSign x * bitSign y) = if y = x then 1 else 0 := by
    intro x y
    have h : ∀ x y : ZMod 2, x + y = 0 ↔ y = x := by decide
    rw [← bitSign_add, bitSign, if_congr (h x y) rfl rfl]
    split <;> norm_num
  rw [← Matrix.mul_one (Q.checkFactor c b), ← Q.sum_syndromeProjector, Matrix.mul_sum,
    outcomeProjector, sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  rw [checkFactor, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    pauliXZ_checkVec_mul_syndromeProjector, smul_smul]
  nth_rw 1 [← one_smul ℂ (Q.syndromeProjector σ)]
  rw [← add_smul, smul_smul, h2]
  split <;> simp

/-- The projectors of single checks commute. -/
theorem checkFactor_commute (Q : CSSCode ρ ρ' ι) (c d : ρ' ⊕ ρ) (x y : ZMod 2) :
    Commute (Q.checkFactor c x) (Q.checkFactor d y) := by
  unfold Commute SemiconjBy
  rw [checkFactor_eq, checkFactor_eq, outcomeProjector_mul, outcomeProjector_mul, inter_comm]

/-- The projectors of the checks that see a flip commute, so their product has no order. -/
theorem checkFactor_pairwise (Q : CSSCode ρ ρ' ι) {k : ι ⊕ ι} (a : Q.LocalPattern k)
    (T : Finset {c // c ∈ Q.detecting k}) : (T : Set {c // c ∈ Q.detecting k}).Pairwise
      (Function.onFun Commute fun c => Q.checkFactor c (a c)) :=
  fun _ _ _ _ _ => Q.checkFactor_commute _ _ _ _

/-- **The local projector**: the sum of the projectors on all syndromes with the pattern `a` on
the checks that see the flip `k`. By `localProjector_eq_prod` it contains these checks only. -/
def localProjector (Q : CSSCode ρ ρ' ι) (k : ι ⊕ ι) (a : Q.LocalPattern k) :
    Matrix (Bits ι) (Bits ι) ℂ :=
  Q.outcomeProjector (univ.filter fun σ => Q.localPattern k σ = a)

/-- **Product formula.** The local projector is the product of the projectors `(1 ± S) / 2` of
the checks that see the flip `k`, with the signs of the pattern `a`. The other checks of the code
do not enter. -/
theorem localProjector_eq_prod (Q : CSSCode ρ ρ' ι) (k : ι ⊕ ι) (a : Q.LocalPattern k) :
    Q.localProjector k a = univ.noncommProd (fun c : {c // c ∈ Q.detecting k} =>
      Q.checkFactor c (a c)) (Q.checkFactor_pairwise a univ) := by
  have h : ∀ T : Finset {c // c ∈ Q.detecting k}, T.noncommProd (fun c => Q.checkFactor c (a c))
      (Q.checkFactor_pairwise a T) =
        Q.outcomeProjector (univ.filter fun σ => ∀ c ∈ T, outcomeAt σ c = a c) := fun T => by
    induction T using Finset.induction_on with
    | empty =>
      rw [noncommProd_empty, outcomeProjector]
      simp [Q.sum_syndromeProjector]
    | insert c T hc ih =>
      rw [noncommProd_insert_of_notMem _ _ _ _ hc, ih, checkFactor_eq, outcomeProjector_mul]
      congr 1
      ext σ
      simp
  rw [h, localProjector]
  congr 1
  ext σ
  simp [localPattern, funext_iff]

/-- Different patterns exclude each other, and a local projector is a projector. -/
theorem localProjector_mul (Q : CSSCode ρ ρ' ι) (k : ι ⊕ ι) (a b : Q.LocalPattern k) :
    Q.localProjector k a * Q.localProjector k b = if a = b then Q.localProjector k a else 0 := by
  rw [localProjector, localProjector, outcomeProjector_mul, ← filter_and]
  split
  · next h => subst h; simp
  · next h =>
    rw [filter_eq_empty_iff.2 fun σ _ h1 => h (h1.1.symm.trans h1.2), outcomeProjector, sum_empty]

omit [DecidableEq ι] in
private theorem outcomeProjector_univ (Q : CSSCode ρ ρ' ι) : Q.outcomeProjector univ = 1 :=
  Q.sum_syndromeProjector

/-- Some local pattern always occurs. -/
theorem sum_localProjector (Q : CSSCode ρ ρ' ι) (k : ι ⊕ ι) : ∑ a, Q.localProjector k a = 1 := by
  rw [← outcomeProjector_univ Q]
  exact sum_fiberwise univ (Q.localPattern k) Q.syndromeProjector

/-- The qubits on which the bath at the flip `k` acts: the flipped qubit and the qubits of the
checks that see the flip. -/
def localRegion (Q : CSSCode ρ ρ' ι) (k : ι ⊕ ι) : Finset ι :=
  insert (flipQubit k) ((Q.detecting k).biUnion fun c =>
    univ.filter fun j => (Q.checkVec c).1 j ≠ 0 ∨ (Q.checkVec c).2 j ≠ 0)

omit [DecidableEq ρ] [DecidableEq ρ'] in
private theorem outcomeAt_syndromeOf_eq_zero (Q : CSSCode ρ ρ' ι) {k : ι ⊕ ι} {e : PauliLabel ι}
    (he : ∀ j ∈ Q.localRegion k, e.1 j = 0 ∧ e.2 j = 0) {c : ρ' ⊕ ρ} (hc : c ∈ Q.detecting k) :
    outcomeAt (Q.syndromeOf e) c = 0 := by
  have h : ∀ j, (Q.checkVec c).1 j ≠ 0 ∨ (Q.checkVec c).2 j ≠ 0 → e.1 j = 0 ∧ e.2 j = 0 :=
    fun j hj => he j (mem_insert_of_mem (mem_biUnion.2 ⟨c, hc, by simpa using hj⟩))
  rcases c with c | c
  · refine sum_eq_zero fun j _ => ?_
    by_cases hj : Q.HZ c j = 0
    · simp [hj]
    · simp [(h j (.inr hj)).1]
  · refine sum_eq_zero fun j _ => ?_
    by_cases hj : Q.HX c j = 0
    · simp [hj]
    · simp [(h j (.inl hj)).2]

/-- **Support of the local projector.** It commutes with every Pauli operator on the qubits
outside `localRegion`. These operators generate all operators on the other qubits. -/
theorem localProjector_commute (Q : CSSCode ρ ρ' ι) (k : ι ⊕ ι) (a : Q.LocalPattern k)
    {e : PauliLabel ι} (he : ∀ j ∈ Q.localRegion k, e.1 j = 0 ∧ e.2 j = 0) :
    Commute (Q.localProjector k a) (pauliXZ e) := by
  unfold Commute SemiconjBy
  rw [localProjector, outcomeProjector_mul_pauliXZ]
  congr 2
  ext σ
  have h : Q.localPattern k (σ + Q.syndromeOf e) = Q.localPattern k σ := funext fun c => by
    rw [localPattern, outcomeAt_add, Q.outcomeAt_syndromeOf_eq_zero he c.2, add_zero]; rfl
  simp [h]

end Projectors

/-! ### Jump operators that resolve a part of the syndrome -/

section Jumps

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρ']
  [DecidableEq ρ'] {S : ι ⊕ ι → Type*} [∀ k, DecidableEq (S k)]

/-- Jump operators that resolve a function `lab k` of the syndrome: for each flip `k` and each
value `s` the operator `√(g k s) · (flip k) · (projector on the outcomes with lab k = s)`. The
local patterns and the Bohr frequencies are two cases, see `localJump` and `daviesJump`. -/
def labelJump (Q : CSSCode ρ ρ' ι) (lab : ∀ k, Syndrome ρ ρ' → S k) (g : ∀ k, S k → ℝ)
    (p : Σ k, S k) : Matrix (Bits ι) (Bits ι) ℂ :=
  ((√(g p.1 p.2) : ℝ) : ℂ) • (pauliXZ (flipLabel p.1) *
    Q.outcomeProjector (univ.filter fun σ => lab p.1 σ = p.2))

/-- **The local jump operators**, one for each flip `k` and each pattern `a` of the checks that
see it: `√(g k a) · (flip k) · (projector on the pattern a)`. -/
def localJump (Q : CSSCode ρ ρ' ι) (g : ∀ k, Q.LocalPattern k → ℝ)
    (p : Σ k, Q.LocalPattern k) : Matrix (Bits ι) (Bits ι) ℂ :=
  ((√(g p.1 p.2) : ℝ) : ℂ) • (pauliXZ (flipLabel p.1) * Q.localProjector p.1 p.2)

/-- The Bohr frequencies of the flip `k`. -/
def bohrFrequencies (Q : CSSCode ρ ρ' ι) (J : ℝ) (k : ι ⊕ ι) : Finset ℝ :=
  univ.image (Q.bohrFrequency J k)

/-- **The jump operators in Davies form**, one for each flip `k` and each Bohr frequency `ω`:
`√(γ k ω)` times the sum of `(flip k) · (projector on the pattern a)` over the patterns `a` of
frequency `ω`. -/
def daviesJump (Q : CSSCode ρ ρ' ι) (J : ℝ) (γ : ι ⊕ ι → ℝ → ℝ)
    (p : Σ k, {ω // ω ∈ Q.bohrFrequencies J k}) : Matrix (Bits ι) (Bits ι) ℂ :=
  ((√(γ p.1 p.2) : ℝ) : ℂ) • ∑ a with Q.bohrFrequency J p.1 a = p.2,
    pauliXZ (flipLabel p.1) * Q.localProjector p.1 a

/-- The Bohr frequency of a flip at a given syndrome. -/
def bohrLabel (Q : CSSCode ρ ρ' ι) (J : ℝ) (k : ι ⊕ ι) (σ : Syndrome ρ ρ') :
    {ω // ω ∈ Q.bohrFrequencies J k} :=
  ⟨Q.bohrFrequency J k (Q.localPattern k σ), mem_image_of_mem _ (mem_univ _)⟩

/-- The local jump operators resolve the local pattern. -/
theorem localJump_eq (Q : CSSCode ρ ρ' ι) (g : ∀ k, Q.LocalPattern k → ℝ) :
    Q.localJump g = Q.labelJump Q.localPattern g := rfl

/-- The Davies jump operators resolve the Bohr frequency. -/
theorem daviesJump_eq (Q : CSSCode ρ ρ' ι) (J : ℝ) (γ : ι ⊕ ι → ℝ → ℝ) :
    Q.daviesJump J γ = Q.labelJump (Q.bohrLabel J) fun k ω => γ k ω := by
  funext ⟨k, ω⟩
  rw [daviesJump, labelJump, ← Matrix.mul_sum]
  congr 2
  simp only [localProjector, outcomeProjector]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun σ => Q.bohrLabel J k σ = ω)
    (t := univ.filter fun a => Q.bohrFrequency J k a = ω) (g := Q.localPattern k) fun σ hσ =>
      mem_filter.2 ⟨mem_univ _, congrArg Subtype.val (mem_filter.1 hσ).2⟩]
  refine sum_congr rfl fun a ha => sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨Subtype.ext ((congrArg (Q.bohrFrequency J k) h).trans (mem_filter.1 ha).2), h⟩,
    fun h => h.2⟩

private theorem flip_mul_localProjector_commute (Q : CSSCode ρ ρ' ι) (k : ι ⊕ ι)
    (a : Q.LocalPattern k) {e : PauliLabel ι}
    (he : ∀ j ∈ Q.localRegion k, e.1 j = 0 ∧ e.2 j = 0) :
    Commute (pauliXZ (flipLabel k) * Q.localProjector k a) (pauliXZ e) := by
  have h1 : Commute (pauliXZ (flipLabel k)) (pauliXZ e) := by
    unfold Commute SemiconjBy
    obtain ⟨h2, h3⟩ := he (flipQubit k) (mem_insert_self _ _)
    have h4 : (flipLabel k).2 ⬝ᵥ e.1 = 0 ∧ e.2 ⬝ᵥ (flipLabel k).1 = 0 := by
      rcases k with i | i <;> simp_all [flipLabel, flipQubit]
    rw [pauliXZ_mul, pauliXZ_mul, h4.1, h4.2, add_comm e]
  exact h1.mul_left (Q.localProjector_commute k a he)

/-- **Support of the local jump operators.** They commute with every Pauli operator on the qubits
outside `localRegion`. -/
theorem localJump_commute (Q : CSSCode ρ ρ' ι) (g : ∀ k, Q.LocalPattern k → ℝ)
    (p : Σ k, Q.LocalPattern k) {e : PauliLabel ι}
    (he : ∀ j ∈ Q.localRegion p.1, e.1 j = 0 ∧ e.2 j = 0) :
    Commute (Q.localJump g p) (pauliXZ e) :=
  (Q.flip_mul_localProjector_commute p.1 p.2 he).smul_left _

/-- **Support of the Davies jump operators.** They commute with every Pauli operator on the qubits
outside `localRegion`, as the local jump operators do. -/
theorem daviesJump_commute (Q : CSSCode ρ ρ' ι) (J : ℝ) (γ : ι ⊕ ι → ℝ → ℝ)
    (p : Σ k, {ω // ω ∈ Q.bohrFrequencies J k}) {e : PauliLabel ι}
    (he : ∀ j ∈ Q.localRegion p.1, e.1 j = 0 ∧ e.2 j = 0) :
    Commute (Q.daviesJump J γ p) (pauliXZ e) :=
  (Commute.sum_left _ _ _ fun a _ => Q.flip_mul_localProjector_commute p.1 a he).smul_left _

variable [∀ k, Fintype (S k)] {lab : ∀ k, Syndrome ρ ρ' → S k} {g : ∀ k, S k → ℝ}

/-- **The Davies jump operators add up to the coupling.** For unit rates the sum over the Bohr
frequencies of the flip `k` is the Pauli operator of this flip. Together with
`daviesJump_commutator` these are the two defining properties of the Davies operators `A(ω)` of a
coupling `S`, which are `[H, A(ω)] = ω A(ω)` and `Σ_ω A(ω) = S`. -/
theorem sum_daviesJump_one (Q : CSSCode ρ ρ' ι) (J : ℝ) (k : ι ⊕ ι) :
    ∑ ω, Q.daviesJump J (fun _ _ => 1) ⟨k, ω⟩ = pauliXZ (flipLabel k) := by
  simp only [daviesJump_eq, labelJump, Real.sqrt_one, Complex.ofReal_one, one_smul,
    outcomeProjector]
  rw [← Matrix.mul_sum, sum_fiberwise univ (Q.bohrLabel J k) Q.syndromeProjector,
    Q.sum_syndromeProjector, Matrix.mul_one]

/-- The total decay operator: each syndrome decays with the sum of the rates of its flips. -/
theorem sum_labelJump_sq (Q : CSSCode ρ ρ' ι) (hg : ∀ k s, 0 ≤ g k s) :
    ∑ p, (Q.labelJump lab g p)ᴴ * Q.labelJump lab g p =
      ∑ k, ∑ σ, (g k (lab k σ) : ℂ) • Q.syndromeProjector σ := by
  have h1 : ∀ p : Σ k, S k, (Q.labelJump lab g p)ᴴ * Q.labelJump lab g p =
      ∑ σ with lab p.1 σ = p.2, (g p.1 (lab p.1 σ) : ℂ) • Q.syndromeProjector σ := fun p => by
    rw [labelJump, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliXZ _)ᴴ,
      pauliXZ_isometry, Matrix.one_mul, (Q.outcomeProjector_isHermitian _).eq,
      outcomeProjector_mul, inter_self, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hg _ _), outcomeProjector, smul_sum]
    exact sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2]
  rw [sum_congr rfl fun p _ => h1 p, Fintype.sum_sigma]
  exact sum_congr rfl fun k _ => sum_fiberwise univ (lab k) fun σ =>
    (g k (lab k σ) : ℂ) • Q.syndromeProjector σ

variable {n : ℕ} {V : Matrix (Bits ι) (Fin n) ℂ}

omit [∀ k, Fintype (S k)] in
/-- A jump acts on an encoded state with the error `e` only if its value belongs to the syndrome
of `e`, and then it adds one flip to the error. -/
theorem labelJump_mul_encoded (Q : CSSCode ρ ρ' ι)
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) (p : Σ k, S k) (e : PauliLabel ι) :
    Q.labelJump lab g p * (pauliXZ e * V) = if lab p.1 (Q.syndromeOf e) = p.2 then
      (((√(g p.1 p.2) : ℝ) : ℂ) * bitSign ((flipLabel p.1).2 ⬝ᵥ e.1)) •
        (pauliXZ (e + flipLabel p.1) * V) else 0 := by
  have h : Q.outcomeProjector (univ.filter fun σ => lab p.1 σ = p.2) * (pauliXZ e * V) =
      if lab p.1 (Q.syndromeOf e) = p.2 then pauliXZ e * V else 0 := by
    rw [outcomeProjector, Matrix.sum_mul]
    simp only [syndromeProjector_mul_encoded Q hV, sum_ite_eq', mem_filter, mem_univ, true_and]
  rw [labelJump, Matrix.smul_mul, Matrix.mul_assoc, h]
  split
  · rw [← Matrix.mul_assoc, pauliXZ_mul, Matrix.smul_mul, smul_smul, add_comm e]
  · rw [Matrix.mul_zero, smul_zero]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The jump part of the Lindblad generator on an encoded state with the error `e`. Jumps with
another value than that of `e` vanish, so no products of different patterns remain. -/
private theorem sum_labelJump_conj (Q : CSSCode ρ ρ' ι) (hg : ∀ k s, 0 ≤ g k s)
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) (τ : Matrix (Fin n × α) (Fin n × α) ℂ)
    (e : PauliLabel ι) :
    ∑ p, (Q.labelJump lab g p ⊗ₖ (1 : Matrix α α ℂ)) * applyLeft (pauliXZ e * V) τ *
        (Q.labelJump lab g p ⊗ₖ (1 : Matrix α α ℂ))ᴴ =
      ∑ k, (g k (lab k (Q.syndromeOf e)) : ℂ) • applyLeft (pauliXZ (e + flipLabel k) * V) τ := by
  have h1 : ∀ p : Σ k, S k, (Q.labelJump lab g p ⊗ₖ (1 : Matrix α α ℂ)) *
      applyLeft (pauliXZ e * V) τ * (Q.labelJump lab g p ⊗ₖ (1 : Matrix α α ℂ))ᴴ =
        if lab p.1 (Q.syndromeOf e) = p.2 then
          (g p.1 p.2 : ℂ) • applyLeft (pauliXZ (e + flipLabel p.1) * V) τ else 0 := fun p => by
    rw [conj_applyLeft, labelJump_mul_encoded Q hV]
    split
    · rw [applyLeft_smul, star_mul', star_bitSign, mul_mul_mul_comm, bitSign_mul_self, mul_one,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hg _ _)]
    · exact applyLeft_zero τ
  rw [sum_congr rfl fun p _ => h1 p, Fintype.sum_sigma]
  simp only [sum_ite_eq, mem_univ, ite_true]

private theorem sum_kronecker_sq {κ d : Type*} [Fintype κ] [Fintype d] (K : κ → Matrix d d ℂ) :
    ∑ p, (K p ⊗ₖ (1 : Matrix α α ℂ))ᴴ * (K p ⊗ₖ (1 : Matrix α α ℂ)) =
      (∑ p, (K p)ᴴ * K p) ⊗ₖ (1 : Matrix α α ℂ) := by
  have h1 : ∀ p, (K p ⊗ₖ (1 : Matrix α α ℂ))ᴴ * (K p ⊗ₖ (1 : Matrix α α ℂ)) =
      ((K p)ᴴ * K p) ⊗ₖ (1 : Matrix α α ℂ) := fun p => by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  rw [sum_congr rfl fun p _ => h1 p]
  ext x y
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, sum_mul]

private theorem bathJump_eq_labelJump (Q : CSSCode ρ ρ' ι) (γ : ι ⊕ ι → Syndrome ρ ρ' → ℝ)
    (k : ι ⊕ ι) (σ : Syndrome ρ ρ') :
    Q.bathJump γ (k, σ) = Q.labelJump (S := fun _ => Syndrome ρ ρ') (fun _ σ => σ) γ ⟨k, σ⟩ := by
  rw [bathJump, labelJump, outcomeProjector]
  simp [sum_filter]

/-- **The Lindblad generator on an encoded state with the error `e`.** With the code Hamiltonian
and jump operators that resolve the function `lab k` of the syndrome only, each flip `k` occurs
with the rate `g k (lab k σ)`, where `σ` is the syndrome of `e`. This is the action of the jump
operators `bathJump`, which resolve the full syndrome. -/
theorem lindbladGenerator_labelJump (Q : CSSCode ρ ρ' ι) (hg : ∀ k s, 0 ≤ g k s) (J : ℝ)
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) (τ : Matrix (Fin n × α) (Fin n × α) ℂ)
    (e : PauliLabel ι) :
    lindbladGenerator (Q.codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
        (fun p => Q.labelJump lab g p ⊗ₖ (1 : Matrix α α ℂ)) (applyLeft (pauliXZ e * V) τ) =
      ∑ e', (Q.labelGenerator (fun k σ => g k (lab k σ)) e e' : ℂ) •
        applyLeft (pauliXZ e' * V) τ := by
  set γ : ι ⊕ ι → Syndrome ρ ρ' → ℝ := fun k σ => g k (lab k σ) with hγdef
  have hγ : ∀ k σ, 0 ≤ γ k σ := fun k σ => hg _ _
  have hjump : ∑ p, (Q.bathJump γ p ⊗ₖ (1 : Matrix α α ℂ)) * applyLeft (pauliXZ e * V) τ *
      (Q.bathJump γ p ⊗ₖ (1 : Matrix α α ℂ))ᴴ =
        ∑ p, (Q.labelJump lab g p ⊗ₖ (1 : Matrix α α ℂ)) * applyLeft (pauliXZ e * V) τ *
          (Q.labelJump lab g p ⊗ₖ (1 : Matrix α α ℂ))ᴴ := by
    rw [Q.sum_labelJump_conj hg hV, Fintype.sum_prod_type]
    simp only [bathJump_eq_labelJump]
    rw [← Fintype.sum_sigma (fun p : Σ _ : ι ⊕ ι, Syndrome ρ ρ' =>
      (Q.labelJump (S := fun _ => Syndrome ρ ρ') (fun _ σ => σ) γ p ⊗ₖ (1 : Matrix α α ℂ)) *
        applyLeft (pauliXZ e * V) τ *
          (Q.labelJump (S := fun _ => Syndrome ρ ρ') (fun _ σ => σ) γ p ⊗ₖ
            (1 : Matrix α α ℂ))ᴴ), Q.sum_labelJump_conj hγ hV]
  have hsq : ∑ p, (Q.bathJump γ p)ᴴ * Q.bathJump γ p =
      ∑ p, (Q.labelJump lab g p)ᴴ * Q.labelJump lab g p := by
    rw [Q.sum_labelJump_sq hg, Fintype.sum_prod_type]
    simp only [bathJump_eq_labelJump]
    rw [← Fintype.sum_sigma (fun p : Σ _ : ι ⊕ ι, Syndrome ρ ρ' =>
      (Q.labelJump (S := fun _ => Syndrome ρ ρ') (fun _ σ => σ) γ p)ᴴ *
        Q.labelJump (S := fun _ => Syndrome ρ ρ') (fun _ σ => σ) γ p), Q.sum_labelJump_sq hγ]
  rw [← Q.lindbladGenerator_encoded hγ J hV τ e]
  simp only [lindbladGenerator, LinearMap.add_apply, lindbladJump_apply,
    lindbladAnticommPart_apply, sum_kronecker_sq, hjump, hsq]

/-- **The evolution with coarser jump operators is the classical flip process.** An encoded state
with a reference that carries the Pauli error `e` with probability `w e` stays such a state, and
the law of the error evolves with the classical generator of the rates `g k (lab k σ)`. -/
theorem propagator_labelJump (Q : CSSCode ρ ρ' ι) (hg : ∀ k s, 0 ≤ g k s) (J : ℝ)
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) (w : PauliLabel ι → ℝ)
    (τ : Matrix (Fin n × α) (Fin n × α) ℂ) (t : ℝ) :
    lindbladPropagatorAction (Q.codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
        (fun p => Q.labelJump lab g p ⊗ₖ (1 : Matrix α α ℂ)) t (recoveredState w V τ) =
      recoveredState (w ᵥ* NormedSpace.exp (t • Q.labelGenerator fun k σ => g k (lab k σ)))
        V τ := by
  unfold recoveredState
  rw [map_sum]
  simp only [map_smul, propagator_family (s := fun e' => applyLeft (pauliXZ e' * V) τ)
    (Q.lindbladGenerator_labelJump hg J hV τ) t, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun e' _ => ?_
  rw [← sum_smul]
  congr 1
  simp [vecMul, dotProduct]

/-- **The local master equation on encoded states.** With one jump operator for each flip and
each pattern of the checks that see it, the law of the Pauli error evolves with the classical
process in which the flip `k` has the rate `g k a` at the local pattern `a`. -/
theorem propagator_localJump (Q : CSSCode ρ ρ' ι) {g : ∀ k, Q.LocalPattern k → ℝ}
    (hg : ∀ k a, 0 ≤ g k a) (J : ℝ) (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    (w : PauliLabel ι → ℝ) (τ : Matrix (Fin n × α) (Fin n × α) ℂ) (t : ℝ) :
    lindbladPropagatorAction (Q.codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
        (fun p => Q.localJump g p ⊗ₖ (1 : Matrix α α ℂ)) t (recoveredState w V τ) =
      recoveredState (w ᵥ* NormedSpace.exp (t • Q.labelGenerator fun k σ =>
        g k (Q.localPattern k σ))) V τ :=
  Q.propagator_labelJump hg J hV w τ t

/-- **The Davies form on encoded states.** One jump operator for each flip and each Bohr
frequency gives the same evolution of these states as one for each local pattern, if the rate of
the pattern `a` is the rate of its frequency. These states have a definite syndrome for each
error, so products of different patterns vanish. Nothing is claimed for other states. -/
theorem propagator_daviesJump (Q : CSSCode ρ ρ' ι) {J : ℝ} {γ : ι ⊕ ι → ℝ → ℝ}
    (hγ : ∀ k ω, 0 ≤ γ k ω) (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    (w : PauliLabel ι → ℝ) (τ : Matrix (Fin n × α) (Fin n × α) ℂ) (t : ℝ) :
    lindbladPropagatorAction (Q.codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
        (fun p => Q.daviesJump J γ p ⊗ₖ (1 : Matrix α α ℂ)) t (recoveredState w V τ) =
      lindbladPropagatorAction (Q.codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
        (fun p => Q.localJump (fun k a => γ k (Q.bohrFrequency J k a)) p ⊗ₖ (1 : Matrix α α ℂ)) t
        (recoveredState w V τ) := by
  rw [Q.propagator_localJump (fun k a => hγ _ _) J hV, daviesJump_eq]
  exact Q.propagator_labelJump (fun k ω => hγ _ _) J hV w τ t

end Jumps

/-! ### Energies and the thermal state -/

section Thermal

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρ']
  [DecidableEq ρ']

/-- The projector on a syndrome belongs to one eigenvalue of the code Hamiltonian. -/
theorem codeHamiltonian_mul_syndromeProjector (Q : CSSCode ρ ρ' ι) (J : ℝ) (σ : Syndrome ρ ρ') :
    Q.codeHamiltonian J * Q.syndromeProjector σ =
      (syndromeEnergy J σ : ℂ) • Q.syndromeProjector σ := by
  have hZ : ∀ c, pauliXZ (0, Q.HZ c) * Q.syndromeProjector σ =
      (spin (σ.1 c) : ℂ) • Q.syndromeProjector σ := fun c => by
    rw [← bitSign_eq_spin]
    exact Q.pauliXZ_checkVec_mul_syndromeProjector (.inl c) σ
  have hX : ∀ c, pauliXZ (Q.HX c, 0) * Q.syndromeProjector σ =
      (spin (σ.2 c) : ℂ) • Q.syndromeProjector σ := fun c => by
    rw [← bitSign_eq_spin]
    exact Q.pauliXZ_checkVec_mul_syndromeProjector (.inr c) σ
  rw [codeHamiltonian, Matrix.smul_mul, Matrix.add_mul, Matrix.sum_mul, Matrix.sum_mul]
  simp only [hZ, hX]
  rw [← sum_smul, ← sum_smul, ← add_smul, smul_smul, syndromeEnergy]
  congr 1
  push_cast
  ring

/-- The same with the Hamiltonian on the right. -/
theorem syndromeProjector_mul_codeHamiltonian (Q : CSSCode ρ ρ' ι) (J : ℝ) (σ : Syndrome ρ ρ') :
    Q.syndromeProjector σ * Q.codeHamiltonian J =
      (syndromeEnergy J σ : ℂ) • Q.syndromeProjector σ := by
  have h := congrArg Matrix.conjTranspose (Q.codeHamiltonian_mul_syndromeProjector J σ)
  rwa [Matrix.conjTranspose_mul, (Q.syndromeProjector_isHermitian σ).eq,
    (Q.codeHamiltonian_isHermitian J).eq, Matrix.conjTranspose_smul,
    (Q.syndromeProjector_isHermitian σ).eq, Complex.star_def, Complex.conj_ofReal] at h

private theorem commutator_flip (Q : CSSCode ρ ρ' ι) (J : ℝ) (k : ι ⊕ ι)
    (A : Finset (Syndrome ρ ρ')) {ω : ℝ}
    (hA : ∀ σ ∈ A, Q.bohrFrequency J k (Q.localPattern k σ) = ω) :
    Q.codeHamiltonian J * (pauliXZ (flipLabel k) * Q.outcomeProjector A) -
      pauliXZ (flipLabel k) * Q.outcomeProjector A * Q.codeHamiltonian J =
        (ω : ℂ) • (pauliXZ (flipLabel k) * Q.outcomeProjector A) := by
  rw [outcomeProjector, Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul, ← sum_sub_distrib,
    smul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have h1 : pauliXZ (flipLabel k) * Q.syndromeProjector σ =
      Q.syndromeProjector (σ + Q.syndromeOf (flipLabel k)) * pauliXZ (flipLabel k) := by
    rw [syndromeProjector_mul_pauliXZ, add_assoc, syndrome_add_eq_zero.2 rfl, add_zero]
  have h2 : Q.codeHamiltonian J * (pauliXZ (flipLabel k) * Q.syndromeProjector σ) =
      (syndromeEnergy J (σ + Q.syndromeOf (flipLabel k)) : ℂ) •
        (pauliXZ (flipLabel k) * Q.syndromeProjector σ) := by
    rw [h1, ← Matrix.mul_assoc, codeHamiltonian_mul_syndromeProjector, Matrix.smul_mul]
  rw [h2, Matrix.mul_assoc, syndromeProjector_mul_codeHamiltonian, Matrix.mul_smul, ← sub_smul,
    ← Complex.ofReal_sub, syndromeEnergy_flip, hA σ hσ]

/-- **A local jump changes the energy by its Bohr frequency**, on all states of the qubits. -/
theorem localJump_commutator (Q : CSSCode ρ ρ' ι) (J : ℝ) (g : ∀ k, Q.LocalPattern k → ℝ)
    (p : Σ k, Q.LocalPattern k) :
    Q.codeHamiltonian J * Q.localJump g p - Q.localJump g p * Q.codeHamiltonian J =
      (Q.bohrFrequency J p.1 p.2 : ℂ) • Q.localJump g p := by
  rw [localJump, localProjector, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    Q.commutator_flip J p.1 _ fun σ hσ => congrArg _ (mem_filter.1 hσ).2, smul_comm]

/-- **The Davies jump operators are eigenoperators of the commutator with the code
Hamiltonian**, with the eigenvalue `ω`. This and the sum `sum_daviesJump_one` are the two defining
properties of the Davies form. Here `ω` is the energy that the flip costs; many texts use the
opposite sign. -/
theorem daviesJump_commutator (Q : CSSCode ρ ρ' ι) (J : ℝ) (γ : ι ⊕ ι → ℝ → ℝ)
    (p : Σ k, {ω // ω ∈ Q.bohrFrequencies J k}) :
    Q.codeHamiltonian J * Q.daviesJump J γ p - Q.daviesJump J γ p * Q.codeHamiltonian J =
      ((p.2 : ℝ) : ℂ) • Q.daviesJump J γ p := by
  rw [daviesJump_eq, labelJump, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    Q.commutator_flip J p.1 _ fun σ hσ => congrArg Subtype.val (mem_filter.1 hσ).2, smul_comm]

private theorem exp_mul_of_mul_eq {q m : Type*} [Fintype q] [DecidableEq q] {M : Matrix q q ℂ}
    {W : Matrix q m ℂ} {c : ℝ} (h : M * W = (c : ℂ) • W) :
    NormedSpace.exp M * W = (Real.exp c : ℂ) • W := by
  ext i j
  have h1 := exp_mulVec_family (M := M) (G := diagonal fun _ : Unit => c)
    (s := fun _ i => W i j) (fun _ => by
      funext i
      have h2 := congrFun (congrFun h i) j
      simpa [Matrix.mul_apply, mulVec, dotProduct] using h2) ()
  have h2 := congrFun h1 i
  rw [Matrix.exp_diagonal] at h2
  simpa [Matrix.mul_apply, mulVec, dotProduct, Pi.coe_exp, ← Real.exp_eq_exp_ℝ] using h2

/-- **The Boltzmann operator** `e^{-βH}` in terms of the syndromes. -/
theorem exp_codeHamiltonian (Q : CSSCode ρ ρ' ι) (β J : ℝ) :
    NormedSpace.exp (-(β : ℂ) • Q.codeHamiltonian J) =
      ∑ σ, (Real.exp (-(β * syndromeEnergy J σ)) : ℂ) • Q.syndromeProjector σ := by
  conv_lhs => rw [← Matrix.mul_one (NormedSpace.exp _), ← Q.sum_syndromeProjector, Matrix.mul_sum]
  refine sum_congr rfl fun σ _ => exp_mul_of_mul_eq ?_
  rw [Matrix.smul_mul, codeHamiltonian_mul_syndromeProjector, smul_smul]
  push_cast
  rw [neg_mul]

/-- **The thermal state** `e^{-βH} / Z` of the code Hamiltonian. -/
def thermalState (Q : CSSCode ρ ρ' ι) (β J : ℝ) : Matrix (Bits ι) (Bits ι) ℂ :=
  (NormedSpace.exp (-(β : ℂ) • Q.codeHamiltonian J)).trace⁻¹ •
    NormedSpace.exp (-(β : ℂ) • Q.codeHamiltonian J)

omit [DecidableEq ρ] [DecidableEq ρ'] [Fintype ρ] [Fintype ρ'] in
private theorem pauliXZ_mul_conjTranspose (e : PauliLabel ι) :
    pauliXZ e * (pauliXZ e)ᴴ = (1 : Matrix (Bits ι) (Bits ι) ℂ) :=
  mul_eq_one_comm.1 (pauliXZ_isometry e)

/-- A flip moves the projector on a syndrome to the projector on the flipped syndrome. -/
theorem flip_conj_syndromeProjector (Q : CSSCode ρ ρ' ι) (k : ι ⊕ ι) (σ : Syndrome ρ ρ') :
    pauliXZ (flipLabel k) * Q.syndromeProjector σ * (pauliXZ (flipLabel k))ᴴ =
      Q.syndromeProjector (σ + Q.syndromeOf (flipLabel k)) := by
  have h1 : pauliXZ (flipLabel k) * Q.syndromeProjector σ =
      Q.syndromeProjector (σ + Q.syndromeOf (flipLabel k)) * pauliXZ (flipLabel k) := by
    rw [syndromeProjector_mul_pauliXZ, add_assoc, syndrome_add_eq_zero.2 rfl, add_zero]
  rw [h1, Matrix.mul_assoc, pauliXZ_mul_conjTranspose, Matrix.mul_one]

private theorem outcomeProjector_conj_mixture (Q : CSSCode ρ ρ' ι) (A : Finset (Syndrome ρ ρ'))
    (w : Syndrome ρ ρ' → ℝ) :
    Q.outcomeProjector A * (∑ σ, (w σ : ℂ) • Q.syndromeProjector σ) * Q.outcomeProjector A =
      ∑ σ ∈ A, (w σ : ℂ) • Q.syndromeProjector σ := by
  have h2 : Q.outcomeProjector A * (∑ σ, (w σ : ℂ) • Q.syndromeProjector σ) =
      ∑ σ ∈ A, (w σ : ℂ) • Q.syndromeProjector σ := by
    rw [outcomeProjector, sum_mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Matrix.mul_smul, syndromeProjector_mul, smul_ite, smul_zero, sum_ite_eq, mem_univ,
      ite_true]
  rw [h2, outcomeProjector, sum_mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  simp only [Matrix.smul_mul, syndromeProjector_mul, smul_ite, smul_zero, sum_ite_eq, hσ, ite_true]

variable {S : ι ⊕ ι → Type*} [∀ k, DecidableEq (S k)]
  {lab : ∀ k, Syndrome ρ ρ' → S k} {g : ∀ k, S k → ℝ}

private theorem labelJump_conj_mixture (Q : CSSCode ρ ρ' ι) (hg : ∀ k s, 0 ≤ g k s)
    (w : Syndrome ρ ρ' → ℝ) (p : Σ k, S k) :
    Q.labelJump lab g p * (∑ σ, (w σ : ℂ) • Q.syndromeProjector σ) * (Q.labelJump lab g p)ᴴ =
      ∑ σ with lab p.1 σ = p.2, ((w σ * g p.1 (lab p.1 σ) : ℝ) : ℂ) •
        Q.syndromeProjector (σ + Q.syndromeOf (flipLabel p.1)) := by
  set G := ∑ σ, (w σ : ℂ) • Q.syndromeProjector σ with hG
  set A := univ.filter fun σ => lab p.1 σ = p.2 with hA
  have h3 : Q.labelJump lab g p * G * (Q.labelJump lab g p)ᴴ = (g p.1 p.2 : ℂ) •
      (pauliXZ (flipLabel p.1) * (Q.outcomeProjector A * G * Q.outcomeProjector A) *
        (pauliXZ (flipLabel p.1))ᴴ) := by
    rw [labelJump, ← hA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul,
      (Q.outcomeProjector_isHermitian _).eq, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hg _ _)]
    simp only [Matrix.mul_assoc]
  rw [h3, hG, outcomeProjector_conj_mixture, Matrix.mul_sum, Matrix.sum_mul, smul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, flip_conj_syndromeProjector, smul_smul,
    (mem_filter.1 hσ).2, ← Complex.ofReal_mul, mul_comm]

variable [∀ k, Fintype (S k)]

/-- **Detailed balance gives a stationary state.** If the weights `w` of the syndromes and the
rates are in detailed balance for every flip, the mixture of the syndrome projectors with these
weights is stationary. -/
theorem lindbladGenerator_labelJump_stationary (Q : CSSCode ρ ρ' ι) (hg : ∀ k s, 0 ≤ g k s)
    (J : ℝ) {w : Syndrome ρ ρ' → ℝ} (hw : ∀ k σ, w σ * g k (lab k σ) =
      w (σ + Q.syndromeOf (flipLabel k)) * g k (lab k (σ + Q.syndromeOf (flipLabel k)))) :
    lindbladGenerator (Q.codeHamiltonian J) (Q.labelJump lab g)
      (∑ σ, (w σ : ℂ) • Q.syndromeProjector σ) = 0 := by
  set G := ∑ σ, (w σ : ℂ) • Q.syndromeProjector σ with hG
  have hPG : ∀ τ, Q.syndromeProjector τ * G = (w τ : ℂ) • Q.syndromeProjector τ := fun τ => by
    rw [hG, Matrix.mul_sum]
    simp only [Matrix.mul_smul, syndromeProjector_mul, smul_ite, smul_zero, sum_ite_eq, mem_univ,
      ite_true]
  have hGP : ∀ τ, G * Q.syndromeProjector τ = (w τ : ℂ) • Q.syndromeProjector τ := fun τ => by
    rw [hG, Matrix.sum_mul]
    simp only [Matrix.smul_mul, syndromeProjector_mul, smul_ite, smul_zero, sum_ite_eq', mem_univ,
      ite_true]
  have hham : lindbladHamPart (Q.codeHamiltonian J) G = 0 := by
    rw [lindbladHamPart_apply, hG, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, codeHamiltonian_mul_syndromeProjector,
      syndromeProjector_mul_codeHamiltonian, sub_self, smul_zero]
  have hanti : lindbladAnticommPart (Q.labelJump lab g) G =
      -∑ k, ∑ σ, ((w σ * g k (lab k σ) : ℝ) : ℂ) • Q.syndromeProjector σ := by
    rw [lindbladAnticommPart_apply, Q.sum_labelJump_sq hg]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hPG, hGP,
      smul_smul]
    rw [← two_smul ℂ, smul_smul, neg_mul, inv_mul_cancel₀ two_ne_zero, neg_one_smul]
    refine congrArg _ (sum_congr rfl fun k _ => sum_congr rfl fun σ _ => ?_)
    rw [Complex.ofReal_mul, mul_comm]
  have hjump : lindbladJump (Q.labelJump lab g) G =
      ∑ k, ∑ σ, ((w σ * g k (lab k σ) : ℝ) : ℂ) • Q.syndromeProjector σ := by
    rw [lindbladJump_apply, sum_congr rfl fun p _ => Q.labelJump_conj_mixture hg w p,
      Fintype.sum_sigma]
    refine sum_congr rfl fun k _ => (sum_fiberwise univ (lab k) fun σ =>
      ((w σ * g k (lab k σ) : ℝ) : ℂ) •
        Q.syndromeProjector (σ + Q.syndromeOf (flipLabel k))).trans ?_
    refine Fintype.sum_equiv (Equiv.addRight (Q.syndromeOf (flipLabel k))) _ _ fun σ => ?_
    rw [Equiv.coe_addRight, hw]
  rw [lindbladGenerator, LinearMap.add_apply, LinearMap.add_apply, hham, hjump, hanti, zero_add,
    add_neg_cancel]

private theorem propagator_of_generator_eq_zero {d κ : Type*} [Fintype d] [DecidableEq d]
    [Fintype κ] {H : Matrix d d ℂ} {K : κ → Matrix d d ℂ} {M : Matrix d d ℂ}
    (h : lindbladGenerator H K M = 0) (t : ℝ) : lindbladPropagatorAction H K t M = M := by
  have h1 := propagator_family (H := H) (K := K) (G := (0 : Matrix Unit Unit ℝ))
    (s := fun _ => M) (fun _ => by simp [h]) t ()
  rw [h1, smul_zero, NormedSpace.exp_zero]
  simp

/-- **The thermal state is stationary for the local master equation.** The rates satisfy the KMS
condition `g k a = e^{-βω(a)} g k (a + 1)`, where `a + 1` is the pattern after the flip and `ω(a)`
the energy that the flip costs. -/
theorem propagator_localJump_thermalState (Q : CSSCode ρ ρ' ι) {β J : ℝ}
    {g : ∀ k, Q.LocalPattern k → ℝ} (hg : ∀ k a, 0 ≤ g k a)
    (hKMS : ∀ k a, g k a = Real.exp (-(β * Q.bohrFrequency J k a)) * g k (a + 1)) (t : ℝ) :
    lindbladPropagatorAction (Q.codeHamiltonian J) (Q.localJump g) t (Q.thermalState β J) =
      Q.thermalState β J := by
  rw [thermalState, map_smul, exp_codeHamiltonian, localJump_eq]
  refine congrArg _ (propagator_of_generator_eq_zero
    (Q.lindbladGenerator_labelJump_stationary hg J fun k σ => ?_) t)
  rw [hKMS, localPattern_flip, ← mul_assoc, ← Real.exp_add, ← syndromeEnergy_flip]
  congr 2
  ring

/-- **The thermal state is stationary for the Davies generator**, if the rates satisfy the KMS
condition `γ k ω = e^{-βω} γ k (-ω)`. Here `ω` is the energy that the flip costs; many texts use
the opposite sign. -/
theorem propagator_daviesJump_thermalState (Q : CSSCode ρ ρ' ι) {β J : ℝ} {γ : ι ⊕ ι → ℝ → ℝ}
    (hγ : ∀ k ω, 0 ≤ γ k ω) (hKMS : ∀ k ω, γ k ω = Real.exp (-(β * ω)) * γ k (-ω)) (t : ℝ) :
    lindbladPropagatorAction (Q.codeHamiltonian J) (Q.daviesJump J γ) t (Q.thermalState β J) =
      Q.thermalState β J := by
  rw [thermalState, map_smul, exp_codeHamiltonian, daviesJump_eq]
  refine congrArg _ (propagator_of_generator_eq_zero
    (Q.lindbladGenerator_labelJump_stationary (fun k ω => hγ _ _) J fun k σ => ?_) t)
  change _ * γ k (Q.bohrFrequency J k (Q.localPattern k σ)) =
    _ * γ k (Q.bohrFrequency J k (Q.localPattern k (σ + Q.syndromeOf (flipLabel k))))
  rw [hKMS, localPattern_flip, bohrFrequency_flip, ← mul_assoc,
    ← Real.exp_add, ← syndromeEnergy_flip]
  congr 2
  ring

open scoped ComplexOrder in
/-- The thermal state is a density operator. -/
theorem isDensityOperator_thermalState (Q : CSSCode ρ ρ' ι) (β J : ℝ) :
    IsDensityOperator (Q.thermalState β J) := by
  set E := NormedSpace.exp (-(β : ℂ) • Q.codeHamiltonian J) with hE
  have hP : ∀ σ, (Q.syndromeProjector σ).PosSemidef := fun σ => by
    have h := Matrix.posSemidef_conjTranspose_mul_self (Q.syndromeProjector σ)
    rwa [(Q.syndromeProjector_isHermitian σ).eq, syndromeProjector_mul, ite_eq_left rfl] at h
  have h1 : E.PosSemidef := by
    rw [hE, exp_codeHamiltonian]
    exact Matrix.posSemidef_sum _ fun σ _ =>
      (hP σ).smul (Complex.zero_le_real.2 (Real.exp_pos _).le)
  have h2 : E.trace ≠ 0 := fun h => by
    have h3 : E = 0 := h1.trace_eq_zero_iff.1 h
    have h4 := Matrix.isUnit_exp (-(β : ℂ) • Q.codeHamiltonian J)
    rw [← hE, h3] at h4
    exact not_isUnit_zero h4
  refine ⟨h1.smul (inv_nonneg.2 h1.trace_nonneg), ?_⟩
  rw [thermalState, ← hE, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ h2]

end Thermal

end CSSCode

/-! ### The classical flip process -/

namespace ThermalChecks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → (ι → ZMod 2) → ℝ}

/-- The generator of single flips: the bit `i` of the string `e` flips with the rate `g i e`. -/
def flipGenerator (g : ι → (ι → ZMod 2) → ℝ) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ := fun e e' =>
  ∑ i, g i e * ((if e' = e + Pi.single i 1 then 1 else 0) - if e' = e then 1 else 0)

omit [Fintype ι] in
private theorem add_single_ne (e : ι → ZMod 2) (i : ι) : e + Pi.single i 1 ≠ e := fun h => by
  have h1 := congrFun h i
  rw [Pi.add_apply, Pi.single_eq_same] at h1
  exact one_ne_zero (add_eq_left.1 h1)

omit [Fintype ι] in
private theorem add_single_inj {e : ι → ZMod 2} {i j : ι}
    (h : e + Pi.single i 1 = e + Pi.single j 1) : i = j := by
  have h1 := congrFun (add_left_cancel h) i
  rw [Pi.single_eq_same, Pi.single_apply] at h1
  by_contra hne
  rw [ite_eq_right hne] at h1
  exact one_ne_zero h1

/-- The rate of one flip. -/
theorem flipGenerator_flip (g : ι → (ι → ZMod 2) → ℝ) (e : ι → ZMod 2) (i : ι) :
    flipGenerator g e (e + Pi.single i 1) = g i e := by
  rw [flipGenerator, sum_eq_single_of_mem i (mem_univ i) fun j _ hj => ?_]
  · simp
  · rw [ite_eq_right fun h => hj (add_single_inj h).symm,
      ite_eq_right (add_single_ne e i), sub_zero, mul_zero]

private theorem flipGenerator_eq_zero (g : ι → (ι → ZMod 2) → ℝ) {e e' : ι → ZMod 2} (h : e ≠ e')
    (hi : ∀ i, e' ≠ e + Pi.single i 1) : flipGenerator g e e' = 0 :=
  sum_eq_zero fun i _ => by
    rw [ite_eq_right (hi i), ite_eq_right (Ne.symm h), sub_zero, mul_zero]

/-- Nonnegative rates give a generator. -/
theorem isGenerator_flipGenerator (hg : ∀ i e, 0 ≤ g i e) : IsGenerator (flipGenerator g) := by
  constructor
  · intro e e' h
    by_cases hi : ∃ i, e' = e + Pi.single i 1
    · obtain ⟨i, rfl⟩ := hi
      rw [flipGenerator_flip]
      exact hg i e
    · push Not at hi
      exact (flipGenerator_eq_zero g h hi).ge
  · intro e
    simp only [flipGenerator]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [← mul_sum, sum_sub_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left (mem_univ _),
      ite_eq_left (mem_univ _), sub_self, mul_zero]

/-- Rates at most `r` give a single-flip process in the sense of `IsSingleFlip`. -/
theorem isSingleFlip_flipGenerator {r : ℝ} (hr : ∀ i e, g i e ≤ r) :
    IsSingleFlip (flipGenerator g) r :=
  ⟨fun e i => (flipGenerator_flip g e i).trans_le (hr i e), fun _ _ h hi =>
    flipGenerator_eq_zero g h hi⟩

/-- Detailed balance for each flip gives detailed balance of the process. -/
theorem flipGenerator_balance {π : (ι → ZMod 2) → ℝ}
    (h : ∀ i e, π e * g i e = π (e + Pi.single i 1) * g i (e + Pi.single i 1)) (e e' : ι → ZMod 2) :
    π e * flipGenerator g e e' = π e' * flipGenerator g e' e := by
  have hinv : ∀ (e : ι → ZMod 2) i, e + Pi.single i 1 + Pi.single i 1 = e := fun e i => by
    rw [add_assoc, bits_add_self, add_zero]
  by_cases h0 : e = e'
  · rw [h0]
  by_cases hi : ∃ i, e' = e + Pi.single i 1
  · obtain ⟨i, rfl⟩ := hi
    have h1 := flipGenerator_flip g (e + Pi.single i 1) i
    rw [hinv] at h1
    rw [flipGenerator_flip, h1, h]
  · push Not at hi
    rw [flipGenerator_eq_zero g h0 hi, flipGenerator_eq_zero g (Ne.symm h0) fun i h1 =>
      hi i (by rw [h1, hinv]), mul_zero, mul_zero]

end ThermalChecks

namespace CSSCode

open ThermalChecks

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [Fintype ρ']

/-- The rate at which the local bath flips the bit `i` of the `X` part `x` of the error. -/
def xFlipRate (Q : CSSCode ρ ρ' ι) (g : ∀ k, Q.LocalPattern k → ℝ) (i : ι) (x : ι → ZMod 2) : ℝ :=
  g (.inl i) (Q.localPattern (.inl i) (Q.syndromeOf (x, 0)))

/-- The rate at which the local bath flips the bit `i` of the `Z` part `z` of the error. -/
def zFlipRate (Q : CSSCode ρ ρ' ι) (g : ∀ k, Q.LocalPattern k → ℝ) (i : ι) (z : ι → ZMod 2) : ℝ :=
  g (.inr i) (Q.localPattern (.inr i) (Q.syndromeOf (0, z)))

/-- **The local flip process is a pair of independent processes**: the `X` flips see only the `X`
part of the error and the `Z` flips only the `Z` part. -/
theorem jointGenerator_localFlips (Q : CSSCode ρ ρ' ι) {g : ∀ k, Q.LocalPattern k → ℝ} {r : ℝ}
    (hg : ∀ k a, 0 ≤ g k a) (hr : ∀ k a, g k a ≤ r) :
    jointGenerator (flipGenerator (Q.xFlipRate g)) (flipGenerator (Q.zFlipRate g)) =
      Q.labelGenerator fun k σ => g k (Q.localPattern k σ) := by
  refine Q.jointGenerator_eq_labelGenerator (isGenerator_flipGenerator fun _ _ => hg _ _)
    (isGenerator_flipGenerator fun _ _ => hg _ _) (isSingleFlip_flipGenerator fun _ _ => hr _ _)
    (isSingleFlip_flipGenerator fun _ _ => hr _ _) (fun e i => ?_) fun e i => ?_
  · rw [flipGenerator_flip, xFlipRate]
    refine congrArg _ (funext fun c => ?_)
    obtain ⟨c', hc, -⟩ := (Q.mem_detecting_inl i c).1 c.2
    rw [localPattern, localPattern, hc]
    rfl
  · rw [flipGenerator_flip, zFlipRate]
    refine congrArg _ (funext fun c => ?_)
    obtain ⟨c', hc, -⟩ := (Q.mem_detecting_inr i c).1 c.2
    rw [localPattern, localPattern, hc]
    rfl

private theorem boltzmann_flip (Q : CSSCode ρ ρ' ι) {β J : ℝ} {g : ∀ k, Q.LocalPattern k → ℝ}
    (hKMS : ∀ k a, g k a = Real.exp (-(β * Q.bohrFrequency J k a)) * g k (a + 1)) (k : ι ⊕ ι)
    (e : PauliLabel ι) :
    Real.exp (-β * Q.codeEnergy J e) * g k (Q.localPattern k (Q.syndromeOf e)) =
      Real.exp (-β * Q.codeEnergy J (e + flipLabel k)) *
        g k (Q.localPattern k (Q.syndromeOf (e + flipLabel k))) := by
  have h : Q.syndromeOf (e + flipLabel k) = Q.syndromeOf e + Q.syndromeOf (flipLabel k) :=
    Prod.ext (mulVec_add _ _ _) (mulVec_add _ _ _)
  rw [codeEnergy_eq_syndromeEnergy, codeEnergy_eq_syndromeEnergy, h, hKMS, localPattern_flip,
    ← mul_assoc, ← Real.exp_add, ← syndromeEnergy_flip]
  congr 2
  ring

/-- **The KMS condition of the local rates gives detailed balance** of the `X` flips for the
thermal law of the checks `HZ`. -/
theorem xFlipRate_balance (Q : CSSCode ρ ρ' ι) {β J : ℝ} {g : ∀ k, Q.LocalPattern k → ℝ}
    (hKMS : ∀ k a, g k a = Real.exp (-(β * Q.bohrFrequency J k a)) * g k (a + 1)) (i : ι)
    (x : ι → ZMod 2) :
    thermal Q.HZ β J x * Q.xFlipRate g i x =
      thermal Q.HZ β J (x + Pi.single i 1) * Q.xFlipRate g i (x + Pi.single i 1) := by
  have h := Q.boltzmann_flip hKMS (.inl i) (x, 0)
  have h1 : ((x, 0) : PauliLabel ι) + flipLabel (.inl i) = (x + Pi.single i 1, 0) :=
    Prod.ext rfl (add_zero _)
  rw [h1] at h
  simp only [codeEnergy, mul_add, Real.exp_add] at h
  have h2 := (Real.exp_pos (-β * energy Q.HX J 0)).ne'
  have h3 : Real.exp (-β * energy Q.HZ J x) * Q.xFlipRate g i x =
      Real.exp (-β * energy Q.HZ J (x + Pi.single i 1)) * Q.xFlipRate g i (x + Pi.single i 1) :=
    mul_left_cancel₀ h2 (by unfold xFlipRate; linear_combination h)
  rw [thermal, thermal, div_mul_eq_mul_div, div_mul_eq_mul_div, h3]

/-- The same for the `Z` flips and the checks `HX`. -/
theorem zFlipRate_balance (Q : CSSCode ρ ρ' ι) {β J : ℝ} {g : ∀ k, Q.LocalPattern k → ℝ}
    (hKMS : ∀ k a, g k a = Real.exp (-(β * Q.bohrFrequency J k a)) * g k (a + 1)) (i : ι)
    (z : ι → ZMod 2) :
    thermal Q.HX β J z * Q.zFlipRate g i z =
      thermal Q.HX β J (z + Pi.single i 1) * Q.zFlipRate g i (z + Pi.single i 1) := by
  have h := Q.boltzmann_flip hKMS (.inr i) (0, z)
  have h1 : ((0, z) : PauliLabel ι) + flipLabel (.inr i) = (0, z + Pi.single i 1) :=
    Prod.ext (add_zero _) rfl
  rw [h1] at h
  simp only [codeEnergy, mul_add, Real.exp_add] at h
  have h2 := (Real.exp_pos (-β * energy Q.HZ J 0)).ne'
  have h3 : Real.exp (-β * energy Q.HX J z) * Q.zFlipRate g i z =
      Real.exp (-β * energy Q.HX J (z + Pi.single i 1)) * Q.zFlipRate g i (z + Pi.single i 1) :=
    mul_left_cancel₀ h2 (by unfold zFlipRate; linear_combination h)
  rw [thermal, thermal, div_mul_eq_mul_div, div_mul_eq_mul_div, h3]

end CSSCode

/-! ### Heat-bath rates -/

/-- The heat-bath rate of a flip that costs the energy `ω`: `r / (1 + e^{βω})`. -/
def heatBathSpectrum (β r ω : ℝ) : ℝ := r / (1 + Real.exp (β * ω))

/-- The heat-bath rates lie between `0` and `r` and satisfy the KMS condition. So the hypotheses
on the rates in the theorems below can be met at every temperature. -/
theorem heatBathSpectrum_spec (β : ℝ) {r : ℝ} (hr : 0 ≤ r) (ω : ℝ) :
    0 ≤ heatBathSpectrum β r ω ∧ heatBathSpectrum β r ω ≤ r ∧
      heatBathSpectrum β r ω = Real.exp (-(β * ω)) * heatBathSpectrum β r (-ω) := by
  have h := Real.exp_pos (β * ω)
  refine ⟨by unfold heatBathSpectrum; positivity, div_le_self hr (by linarith), ?_⟩
  rw [heatBathSpectrum, heatBathSpectrum, mul_neg, Real.exp_neg]
  field_simp
  ring

/-- The heat-bath rate of `JointBath` in terms of the energy that the flip costs, which is `2J` for
each additional violated check. -/
theorem ThermalChecks.syndromeRate_eq {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    (H : Matrix ρ ι (ZMod 2)) (β J r : ℝ) (i : ι) (s : ρ → ZMod 2) :
    syndromeRate H β J r i s = heatBathSpectrum β r
      (2 * J * ((binSupp (s + H *ᵥ Pi.single i 1)).card - (binSupp s).card)) := by
  set m := (binSupp s).card
  set m' := (binSupp (s + H *ᵥ Pi.single i 1)).card
  have h : Real.exp (-(2 * β * J)) ^ m = Real.exp (-(2 * β * J)) ^ m' *
      Real.exp (β * (2 * J * ((m' : ℝ) - m))) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  have h1 := (pow_pos (Real.exp_pos (-(2 * β * J))) m').ne'
  change r * Real.exp (-(2 * β * J)) ^ m' /
    (Real.exp (-(2 * β * J)) ^ m + Real.exp (-(2 * β * J)) ^ m') = _
  rw [heatBathSpectrum, h, show ∀ x y : ℝ, x * y + x = x * (1 + y) from fun x y => by ring,
    mul_comm r, mul_div_mul_left _ _ h1]

namespace CSSCode

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρ']
  [DecidableEq ρ']

private theorem sum_spin_eq (s : ρ → ZMod 2) :
    ∑ c, spin (s c) = Fintype.card ρ - 2 * ((binSupp s).card : ℝ) := by
  have h := ThermalChecks.energy_eq (1 : Matrix ρ ρ (ZMod 2)) (-1) s
  rw [ThermalChecks.energy, Matrix.one_mulVec] at h
  linarith

/-- **The local and the nonlocal heat bath have the same rates.** The rate `r / (1 + e^{βω})` at
the Bohr frequency of the local pattern is the rate `heatBathRate`, which `JointBath` defines from
the numbers of violated checks before and after the flip. -/
theorem heatBathSpectrum_bohrFrequency (Q : CSSCode ρ ρ' ι) (β J r : ℝ) (k : ι ⊕ ι)
    (σ : Syndrome ρ ρ') :
    heatBathSpectrum β r (Q.bohrFrequency J k (Q.localPattern k σ)) =
      Q.heatBathRate β J r k σ := by
  have hE : ∀ τ : Syndrome ρ ρ', syndromeEnergy J τ =
      -J * (Fintype.card ρ' - 2 * ((binSupp τ.1).card : ℝ)) +
        -J * (Fintype.card ρ - 2 * ((binSupp τ.2).card : ℝ)) := fun τ => by
    rw [syndromeEnergy, sum_spin_eq, sum_spin_eq]
  rw [← syndromeEnergy_flip, hE, hE]
  rcases k with i | i
  · have h1 : (σ + Q.syndromeOf (flipLabel (.inl i))).2 = σ.2 := by
      simp [syndromeOf, flipLabel]
    have h2 : (σ + Q.syndromeOf (flipLabel (.inl i))).1 = σ.1 + Q.HZ *ᵥ Pi.single i 1 := rfl
    rw [h1, h2]
    refine Eq.trans ?_ (ThermalChecks.syndromeRate_eq Q.HZ β J r i σ.1).symm
    congr 1
    ring
  · have h1 : (σ + Q.syndromeOf (flipLabel (.inr i))).1 = σ.1 := by
      simp [syndromeOf, flipLabel]
    have h2 : (σ + Q.syndromeOf (flipLabel (.inr i))).2 = σ.2 + Q.HX *ᵥ Pi.single i 1 := rfl
    rw [h1, h2]
    refine Eq.trans ?_ (ThermalChecks.syndromeRate_eq Q.HX β J r i σ.2).symm
    congr 1
    ring

variable {n : ℕ} {V : Matrix (Bits ι) (Fin n) ℂ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **The local and the nonlocal heat bath give the same process** on mixtures of Pauli errors on
an encoded state: the Davies generator with the rates `r / (1 + e^{βω})` and the generator of
`JointBath`, whose jump operators resolve the full syndrome. Nothing is claimed for other
states. -/
theorem propagator_daviesJump_heatBath (Q : CSSCode ρ ρ' ι) (β J : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) (w : PauliLabel ι → ℝ)
    (τ : Matrix (Fin n × α) (Fin n × α) ℂ) (t : ℝ) :
    lindbladPropagatorAction (Q.codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
        (fun p => Q.daviesJump J (fun _ => heatBathSpectrum β r) p ⊗ₖ (1 : Matrix α α ℂ)) t
        (recoveredState w V τ) =
      lindbladPropagatorAction (Q.codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
        (fun p => Q.bathJump (Q.heatBathRate β J r) p ⊗ₖ (1 : Matrix α α ℂ)) t
        (recoveredState w V τ) := by
  have h0 : ∀ ω, 0 ≤ heatBathSpectrum β r ω := fun ω => (heatBathSpectrum_spec β hr ω).1
  have h : (fun k σ => heatBathSpectrum β r (Q.bohrFrequency J k (Q.localPattern k σ))) =
      Q.heatBathRate β J r :=
    funext fun k => funext fun σ => Q.heatBathSpectrum_bohrFrequency β J r k σ
  rw [Q.propagator_daviesJump (fun _ ω => h0 ω) hV, Q.propagator_localJump (fun _ _ => h0 _) J hV,
    Q.propagator_recoveredState (fun k σ => by rw [← h]; exact h0 _) J hV, h]

end CSSCode

/-! ### The four-dimensional toric code -/

namespace FourDToric

open TorusCells ThermalChecks

variable {L : ℕ} [NeZero L]

/-- **The bath at one qubit is local.** In the four-dimensional toric code the jump operators of
one flip act on at most `21` qubits, for every size `L`. -/
theorem card_localRegion_le (k : Face L ⊕ Face L) : ((code L).localRegion k).card ≤ 21 := by
  obtain ⟨hZ, hX, hZ', hX'⟩ := code_degrees (L := L)
  set F : Edge L ⊕ Cube L → Finset (Face L) := fun c =>
    univ.filter fun j => ((code L).checkVec c).1 j ≠ 0 ∨ ((code L).checkVec c).2 j ≠ 0 with hF
  have hF6 : ∀ c, (F c).card ≤ 6 := by
    rintro (c | c)
    · exact (card_le_card fun j hj => by simpa [hF, CSSCode.checkVec] using hj).trans (hZ c)
    · exact (card_le_card fun j hj => by simpa [hF, CSSCode.checkVec] using hj).trans (hX c)
  have hD : ((code L).detecting k).card ≤ 4 := by
    classical
    rcases k with i | i
    · refine (card_le_card (t := (univ.filter fun e => (code L).HZ e i ≠ 0).image Sum.inl)
        fun c hc => ?_).trans (card_image_le.trans (hZ' i))
      obtain ⟨c', rfl, h⟩ := ((code L).mem_detecting_inl i c).1 hc
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · refine (card_le_card (t := (univ.filter fun e => (code L).HX e i ≠ 0).image Sum.inr)
        fun c hc => ?_).trans (card_image_le.trans (hX' i))
      obtain ⟨c', rfl, h⟩ := ((code L).mem_detecting_inr i c).1 hc
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, h⟩)
  have hmem : ∀ c ∈ (code L).detecting k, CSSCode.flipQubit k ∈ F c := fun c hc => by
    rcases k with i | i
    · obtain ⟨c', rfl, h⟩ := ((code L).mem_detecting_inl i c).1 hc
      simpa [hF, CSSCode.checkVec, CSSCode.flipQubit] using h
    · obtain ⟨c', rfl, h⟩ := ((code L).mem_detecting_inr i c).1 hc
      simpa [hF, CSSCode.checkVec, CSSCode.flipQubit] using h
  have hsub : (code L).localRegion k ⊆ insert (CSSCode.flipQubit k)
      (((code L).detecting k).biUnion fun c => (F c).erase (CSSCode.flipQubit k)) := fun j hj => by
    by_cases h : j = CSSCode.flipQubit k
    · exact mem_insert.2 (.inl h)
    · obtain ⟨c, hc, hj⟩ := mem_biUnion.1 ((mem_insert.1 hj).resolve_left h)
      exact mem_insert_of_mem (mem_biUnion.2 ⟨c, hc, mem_erase.2 ⟨h, hj⟩⟩)
  have h5 : (((code L).detecting k).biUnion fun c => (F c).erase (CSSCode.flipQubit k)).card ≤
      ((code L).detecting k).card * 5 := card_biUnion_le_card_mul _ _ _ fun c hc => by
    rw [card_erase_of_mem (hmem c hc)]
    have := hF6 c
    omega
  have h6 := (card_le_card hsub).trans (card_insert_le _ _)
  omega

/-- The start: the thermal law of the code energy conditioned on errors of both types with
clusters of fewer than `ℓ` violated checks that the decoders correct. -/
def sectorThermal (L : ℕ) [NeZero L] (β J : ℝ) (ℓ : ℕ) (e : PauliLabel (Face L)) : ℝ :=
  (if e ∈ sectorX L ℓ 0 ×ˢ sectorZ L ℓ 0 then (code L).codeThermal β J e else 0) /
    ∑ e' ∈ sectorX L ℓ 0 ×ˢ sectorZ L ℓ 0, (code L).codeThermal β J e'

/-- At time zero `bathLaw` is the conditioned thermal law, for all rates. -/
theorem bathLaw_zero (QX QZ : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ) (β J : ℝ) (ℓ : ℕ) :
    bathLaw L QX QZ β J ℓ 0 = sectorThermal L β J ℓ := by
  funext e
  rw [bathLaw_eq_law, law_zero, sectorThermal]

/-- Equality of checks that see a flip is decidable. Instance search does not find this instance
for the concrete code, so it is named here and used as a local instance. -/
abbrev detectingDecidableEq (k : Face L ⊕ Face L) :
    DecidableEq {c // c ∈ (code L).detecting k} := Subtype.instDecidableEq

attribute [local instance] detectingDecidableEq

variable {κ α : Type*} [Fintype κ] [Fintype α] [DecidableEq α] {n : ℕ}
  {V : Matrix (Bits (Face L)) (Fin n) ℂ}

/-- The state after storage. The state `τ` of the system and a reference is encoded with `V` and
carries a Pauli error of the law `sectorThermal`. The Lindblad equation with the code Hamiltonian
and the jump operators `K` acts on the qubits for the time `t`. Then all checks are measured once
and the two decoders correct. -/
def storedOutput (K : κ → Matrix (Bits (Face L)) (Bits (Face L)) ℂ) (β J : ℝ) (ℓ : ℕ) (t : ℝ)
    (V : Matrix (Bits (Face L)) (Fin n) ℂ) (num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L))
    (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    Matrix (Fin (2 ^ Fintype.card (Face L)) × α) (Fin (2 ^ Fintype.card (Face L)) × α) ℂ :=
  stabOut ((code L).recoveryKraus num decode decodeZ)
    ((lindbladPropagatorAction ((code L).codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
      (fun p => K p ⊗ₖ (1 : Matrix α α ℂ)) t (recoveredState (sectorThermal L β J ℓ) V τ)).submatrix
        (bitsProdEquiv num α) (bitsProdEquiv num α))

/-- The error of the storage under the local master equation is at most the half diamond distance
for two classical flip processes with the local rates. -/
private theorem traceDist_localBath_le_rectDiamondDist {β J : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {r : ℝ}
    {g : ∀ k, (code L).LocalPattern k → ℝ} (hg : ∀ k a, 0 ≤ g k a) (hr : ∀ k a, g k a ≤ r)
    {t : ℝ} (ht : 0 ≤ t)
    (hV : IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V)
    (num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L))
    {τ : Matrix (Fin n × α) (Fin n × α) ℂ} (hτ : IsDensityOperator τ) :
    traceDist (storedOutput ((code L).localJump g) β J ℓ t V num τ) (stabOut (idealKraus num V) τ) ≤
      rectDiamondDist ((code L).recoveredStorageKraus num decode decodeZ
        (bathLaw L (flipGenerator ((code L).xFlipRate g)) (flipGenerator ((code L).zFlipRate g))
          β J ℓ t) V) (idealKraus num V) := by
  have hw := (bathLaw_spec (isGenerator_flipGenerator (g := (code L).xFlipRate g) fun _ _ => hg _ _)
    (isGenerator_flipGenerator (g := (code L).zFlipRate g) fun _ _ => hg _ _) β J hℓ ht).1
  rw [storedOutput, (code L).propagator_localJump hg J hV,
    ← bathLaw_zero (flipGenerator ((code L).xFlipRate g)) (flipGenerator ((code L).zFlipRate g)),
    bathLaw_eq_law, ← (code L).jointGenerator_localFlips hg hr, ← law_eq_vecMul _ _ _ t,
    ← bathLaw_eq_law, ← stabOut_noise_encode num hw,
    (code L).stabOut_recovery_noise_encode num decode decodeZ hV hw,
    ← (code L).stabOut_recoveredStorageKraus num decode decodeZ hV hw]
  exact (le_ancillaDiamondDist _ _ hτ).trans (ancillaDiamondDist_le_rectDiamondDist _ _)

/-- **Six qubits under a local quantum master equation.** Each bath couples to one qubit and its
jump operators resolve only the checks that see its flips. The rates `g k a` depend on the local
pattern `a`, lie between `0` and `r` and satisfy the KMS condition. Encode a state that is
entangled with any finite reference. Start with thermal Pauli errors conditioned on clusters of
fewer than `ℓ` violated checks and on the trivial class. Let the Lindblad equation with the code
Hamiltonian act for the time `t`, measure all checks once and correct.
For `x = exp (-2βJ)`, `7x < 1`, `1 ≤ ℓ < L` and `ε = clusterBound L ℓ x < 1` the trace distance
to the ideal encoded state is at most `768 r t L⁴ ε / (1 - ε)`. -/
theorem traceDist_localBath_le {β J : ℝ} (hx : 7 * Real.exp (-(2 * β * J)) < 1) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L) (hε : clusterBound L ℓ (Real.exp (-(2 * β * J))) < 1)
    {r : ℝ} {g : ∀ k, (code L).LocalPattern k → ℝ} (hg : ∀ k a, 0 ≤ g k a) (hr : ∀ k a, g k a ≤ r)
    (hKMS : ∀ k a, g k a = Real.exp (-(β * (code L).bohrFrequency J k a)) * g k (a + 1))
    {t : ℝ} (ht : 0 ≤ t)
    (hV : IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V)
    (num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L))
    {τ : Matrix (Fin n × α) (Fin n × α) ℂ} (hτ : IsDensityOperator τ) :
    traceDist (storedOutput ((code L).localJump g) β J ℓ t V num τ) (stabOut (idealKraus num V) τ) ≤
      768 * r * t * (L : ℝ) ^ 4 * (clusterBound L ℓ (Real.exp (-(2 * β * J))) /
        (1 - clusterBound L ℓ (Real.exp (-(2 * β * J))))) :=
  (traceDist_localBath_le_rectDiamondDist hℓ hg hr ht hV num hτ).trans
    (rectDiamondDist_recovered_le hx hℓ hℓL hε (isGenerator_flipGenerator fun _ _ => hg _ _)
      (isGenerator_flipGenerator fun _ _ => hg _ _)
      (flipGenerator_balance ((code L).xFlipRate_balance hKMS))
      (flipGenerator_balance ((code L).zFlipRate_balance hKMS))
      (isSingleFlip_flipGenerator fun _ _ => hr _ _) (isSingleFlip_flipGenerator fun _ _ => hr _ _)
      ht hV num)

/-- The Davies form and the local patterns give the same state after storage. -/
theorem storedOutput_daviesJump {β J : ℝ} {γ : Face L ⊕ Face L → ℝ → ℝ} (hγ : ∀ k ω, 0 ≤ γ k ω)
    (ℓ : ℕ) (t : ℝ)
    (hV : IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V)
    (num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L)) (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    storedOutput ((code L).daviesJump J γ) β J ℓ t V num τ =
      storedOutput ((code L).localJump fun k a => γ k ((code L).bohrFrequency J k a))
        β J ℓ t V num τ := by
  rw [storedOutput, storedOutput, (code L).propagator_daviesJump hγ hV]

/-- **Six qubits under the Davies generator.** The bound of `traceDist_localBath_le` for one jump
operator per flip and Bohr frequency `ω`, with rates `γ k ω` between `0` and `r` that satisfy the
KMS condition `γ k ω = e^{-βω} γ k (-ω)`. Each bath couples to one qubit. The start carries thermal
Pauli errors conditioned on clusters of fewer than `ℓ` violated checks and on the trivial class.
Here `ω` is the energy that the flip costs; many texts use the opposite sign. -/
theorem traceDist_daviesBath_le {β J : ℝ} (hx : 7 * Real.exp (-(2 * β * J)) < 1) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L) (hε : clusterBound L ℓ (Real.exp (-(2 * β * J))) < 1)
    {r : ℝ} {γ : Face L ⊕ Face L → ℝ → ℝ} (hγ : ∀ k ω, 0 ≤ γ k ω) (hr : ∀ k ω, γ k ω ≤ r)
    (hKMS : ∀ k ω, γ k ω = Real.exp (-(β * ω)) * γ k (-ω)) {t : ℝ} (ht : 0 ≤ t)
    (hV : IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V)
    (num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L))
    {τ : Matrix (Fin n × α) (Fin n × α) ℂ} (hτ : IsDensityOperator τ) :
    traceDist (storedOutput ((code L).daviesJump J γ) β J ℓ t V num τ)
        (stabOut (idealKraus num V) τ) ≤
      768 * r * t * (L : ℝ) ^ 4 * (clusterBound L ℓ (Real.exp (-(2 * β * J))) /
        (1 - clusterBound L ℓ (Real.exp (-(2 * β * J))))) := by
  rw [storedOutput_daviesJump hγ ℓ t hV]
  exact traceDist_localBath_le hx hℓ hℓL hε (fun _ _ => hγ _ _) (fun _ _ => hr _ _)
    (fun k a => by rw [(code L).bohrFrequency_flip]; exact hKMS _ _) ht hV num hτ

/-- **A numerical instance with the heat bath**: `60000` qubits on the `10⁴` torus,
`exp (-2βJ) = 10⁻³`, the Davies generator with the rates `1 / (1 + e^{βω})` and `ℓ = 9`. The
bound at time `t` is `t / (5 · 10⁹)`. By `single_mem_sectorX` the start contains errors. -/
theorem traceDist_daviesBath_ten_le {β J : ℝ} (hx : Real.exp (-(2 * β * J)) = 1 / 1000)
    {t : ℝ} (ht : 0 ≤ t) {V : Matrix (Bits (Face 10)) (Fin n) ℂ}
    (hV : IsCodeIsometry (CSSCode.rowSpace (code 10).HX) (CSSCode.rowSpace (code 10).HZ) V)
    (num : Fin (2 ^ Fintype.card (Face 10)) ≃ Bits (Face 10))
    {τ : Matrix (Fin n × α) (Fin n × α) ℂ} (hτ : IsDensityOperator τ) :
    traceDist (storedOutput ((code 10).daviesJump J fun _ => heatBathSpectrum β 1) β J 9 t V num τ)
        (stabOut (idealKraus num V) τ) ≤ t / (5 * 10 ^ 9) := by
  have h := heatBathSpectrum_spec β zero_le_one
  have hnum : 768 * 1 * t * ((10 : ℕ) : ℝ) ^ 4 * (clusterBound 10 9 (1 / 1000) /
      (1 - clusterBound 10 9 (1 / 1000))) ≤ t / (5 * 10 ^ 9) := by
    norm_num [clusterBound]
    linarith
  refine (traceDist_daviesBath_le (L := 10) (ℓ := 9) (by rw [hx]; norm_num) (by norm_num)
    (by norm_num) (by rw [hx]; norm_num [clusterBound]) (fun _ ω => (h ω).1) (fun _ ω => (h ω).2.1)
    (fun _ ω => (h ω).2.2) ht hV num hτ).trans ?_
  rw [hx]
  exact hnum

/-- **Exponential storage time under a local master equation**, for `kT < 2J / ln 7`, which reads
`ln 7 < 2βJ`. There is a growth factor `b > 1` such that for each `δ > 0`, on every sufficiently
large torus, every encoded input with every finite reference is within trace distance `δ` of ideal
storage at all times `t` with `r t ≤ b ^ L`. This holds for all local rates between `0` and `r`
that satisfy the KMS condition.

The start is not the perfect code state: the encoded state carries thermal Pauli errors conditioned
on clusters of fewer than `L - 1` violated checks and on the trivial class (`sectorThermal`). At
time `t` all checks are measured once, perfectly, and corrected. `L₀` does not depend on `r`, the
rates, `t`, `V` or the input. -/
theorem exists_exponential_localBath_storage {β J : ℝ} (hT : Real.log 7 < 2 * β * J) :
    ∃ b : ℝ, 1 < b ∧ ∀ {δ : ℝ}, 0 < δ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {r : ℝ} {g : ∀ k, (code L).LocalPattern k → ℝ}, (∀ k a, 0 ≤ g k a) → (∀ k a, g k a ≤ r) →
        (∀ k a, g k a = Real.exp (-(β * (code L).bohrFrequency J k a)) * g k (a + 1)) →
      ∀ {t : ℝ}, 0 ≤ t → r * t ≤ b ^ L →
      ∀ {n : ℕ} {V : Matrix (Bits (Face L)) (Fin n) ℂ},
        IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V →
      ∀ (num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L)) {α : Type*} [Fintype α]
        [DecidableEq α] {τ : Matrix (Fin n × α) (Fin n × α) ℂ}, IsDensityOperator τ →
        traceDist (storedOutput ((code L).localJump g) β J (L - 1) t V num τ)
          (stabOut (idealKraus num V) τ) ≤ δ := by
  obtain ⟨b, hb, h⟩ := exists_exponential_recovered_storage hT
  refine ⟨b, hb, fun {δ} hδ => ?_⟩
  obtain ⟨L₀, hL₀⟩ := h hδ
  refine ⟨max 2 L₀, fun L _ hL r g hg hr hKMS t ht hrt n V hV num α _ _ τ hτ => ?_⟩
  have h2 : 1 ≤ L - 1 := by have := (le_max_left _ _).trans hL; omega
  exact (traceDist_localBath_le_rectDiamondDist h2 hg hr ht hV num hτ).trans
    (hL₀ L ((le_max_right _ _).trans hL) (isGenerator_flipGenerator fun _ _ => hg _ _)
      (isGenerator_flipGenerator fun _ _ => hg _ _)
      (flipGenerator_balance ((code L).xFlipRate_balance hKMS))
      (flipGenerator_balance ((code L).zFlipRate_balance hKMS))
      (isSingleFlip_flipGenerator fun _ _ => hr _ _) (isSingleFlip_flipGenerator fun _ _ => hr _ _)
      ht hrt hV num)

/-- **Exponential storage time under the Davies generator.** The statement of
`exists_exponential_localBath_storage` for one jump operator per flip and Bohr frequency, with any
rates `γ k ω` between `0` and `r` that satisfy the KMS condition `γ k ω = e^{-βω} γ k (-ω)`. Here
`ω` is the energy that the flip costs; many texts use the opposite sign. By `heatBathSpectrum_spec`
the heat bath is an example.

The start is not the perfect code state: the encoded state carries thermal Pauli errors conditioned
on clusters of fewer than `L - 1` violated checks and on the trivial class (`sectorThermal`). At
time `t` all checks are measured once, perfectly, and corrected. `L₀` does not depend on `r`, the
rates, `t`, `V` or the input. -/
theorem exists_exponential_daviesBath_storage {β J : ℝ} (hT : Real.log 7 < 2 * β * J) :
    ∃ b : ℝ, 1 < b ∧ ∀ {δ : ℝ}, 0 < δ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {r : ℝ} {γ : Face L ⊕ Face L → ℝ → ℝ}, (∀ k ω, 0 ≤ γ k ω) → (∀ k ω, γ k ω ≤ r) →
        (∀ k ω, γ k ω = Real.exp (-(β * ω)) * γ k (-ω)) →
      ∀ {t : ℝ}, 0 ≤ t → r * t ≤ b ^ L →
      ∀ {n : ℕ} {V : Matrix (Bits (Face L)) (Fin n) ℂ},
        IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V →
      ∀ (num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L)) {α : Type*} [Fintype α]
        [DecidableEq α] {τ : Matrix (Fin n × α) (Fin n × α) ℂ}, IsDensityOperator τ →
        traceDist (storedOutput ((code L).daviesJump J γ) β J (L - 1) t V num τ)
          (stabOut (idealKraus num V) τ) ≤ δ := by
  obtain ⟨b, hb, h⟩ := exists_exponential_localBath_storage hT
  refine ⟨b, hb, fun {δ} hδ => ?_⟩
  obtain ⟨L₀, hL₀⟩ := h hδ
  refine ⟨L₀, fun L _ hL r γ hγ hr hKMS t ht hrt n V hV num α _ _ τ hτ => ?_⟩
  rw [storedOutput_daviesJump hγ (L - 1) t hV]
  exact hL₀ L hL (fun _ _ => hγ _ _) (fun _ _ => hr _ _)
    (fun k a => by rw [(code L).bohrFrequency_flip]; exact hKMS _ _) ht hrt hV num hτ

end FourDToric

end SKEFTHawking.FaultTolerance
