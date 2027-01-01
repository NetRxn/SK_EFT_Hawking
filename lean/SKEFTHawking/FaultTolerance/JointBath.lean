/-
Two independent baths as one process on pairs of error patterns, and as a quantum master equation.

`FourDToricStoredState` describes the noise by the product `bathLaw` of two classical laws, one
for `X` flips and one for `Z` flips. Here this product is obtained from one generator.

* `ReversibleExit.jointGenerator`: the generator `QA ⊗ 1 + 1 ⊗ QB` on pairs. Its exponential
  factorises (`exp_smul_jointGenerator`), and from a product start the law at time `t` is the
  product of the two laws (`law_jointGenerator`). Detailed balance and single flips carry over.
* `CSSCode.codeThermal`: the thermal law of the energy of both kinds of checks. It is the product
  of the two thermal laws, and the energy is the eigenvalue of the code Hamiltonian on the
  encoded states with a Pauli error (`CSSCode.codeHamiltonian_mul_encoded`).
* `FourDToric.bathLaw_eq_law`: `bathLaw` is the law of one process on pairs, for any `QX` and
  `QZ`. For generators `QX`, `QZ` with detailed balance this process is reversible for
  `codeThermal` (`CSSCode.codeThermal_balance`) and `codeThermal` is stationary
  (`CSSCode.codeThermal_stationary`).
* `CSSCode.propagator_recoveredState`: the Lindblad equation with the code Hamiltonian and the
  jump operators `√rate · (Pauli flip) · (syndrome projector)` maps mixtures of Pauli errors on
  an encoded state to such mixtures. The law of the error evolves with the classical generator
  `CSSCode.labelGenerator`.
* `FourDToric.propagator_bathLaw`: for the heat bath this is the law `bathLaw`.
  `FourDToric.traceDist_masterEquation_le` bounds the error of the stored state after this
  quantum evolution and one perfect recovery.

Scope. The jump operators contain the projector on the outcome of all checks, so each jump
resolves the full syndrome and is nonlocal. `LocalBath.lean` treats local jump operators. The
jump operators are written down here and not derived from a coupling to an environment. The start
is a thermal mixture of Pauli errors on the encoded state, conditioned on clusters of fewer than
`ℓ` violated checks and on the trivial class. The measurement and the corrections at the end are
perfect.

Prior work on the quantum dynamics: Alicki, Horodecki, Horodecki and Horodecki, Open Syst. Inf.
Dyn. 17, 1 (2010). The stabilizer theory is standard: Gottesman, quant-ph/9705052 (1997); Knill
and Laflamme, Phys. Rev. A 55, 900 (1997). Nothing here is claimed as new.
-/

import SKEFTHawking.FaultTolerance.SyndromeRecovery
import SKEFTHawking.LindbladSemigroup

noncomputable section

/-! ### One generator for two independent processes -/

namespace SKEFTHawking.ReversibleExit

open Finset Matrix
open scoped Kronecker

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- The generator of two independent processes: in each transition one of them moves. -/
def jointGenerator (QA : Matrix A A ℝ) (QB : Matrix B B ℝ) : Matrix (A × B) (A × B) ℝ :=
  QA ⊗ₖ (1 : Matrix B B ℝ) + (1 : Matrix A A ℝ) ⊗ₖ QB

/-- The rates of the joint process. -/
theorem jointGenerator_apply (QA : Matrix A A ℝ) (QB : Matrix B B ℝ) (p q : A × B) :
    jointGenerator QA QB p q =
      QA p.1 q.1 * (if p.2 = q.2 then 1 else 0) + (if p.1 = q.1 then 1 else 0) * QB p.2 q.2 := by
  simp [jointGenerator, Matrix.one_apply]

/-- Detailed balance carries over to the product law. -/
theorem jointGenerator_balance {QA : Matrix A A ℝ} {QB : Matrix B B ℝ} {πA : A → ℝ} {πB : B → ℝ}
    (hA : ∀ x y, πA x * QA x y = πA y * QA y x) (hB : ∀ x y, πB x * QB x y = πB y * QB y x)
    (p q : A × B) :
    πA p.1 * πB p.2 * jointGenerator QA QB p q = πA q.1 * πB q.2 * jointGenerator QA QB q p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  rw [jointGenerator_apply, jointGenerator_apply]
  by_cases h1 : a = a' <;> by_cases h2 : b = b'
  · subst h1; subst h2; rfl
  · subst h1
    simp only [h2, Ne.symm h2, ite_true, ite_false]
    linear_combination πA a * hB b b'
  · subst h2
    simp only [h1, Ne.symm h1, ite_true, ite_false]
    linear_combination πB b * hA a a'
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

variable [Fintype A] [Fintype B]

/-- The joint process has a generator. -/
theorem isGenerator_jointGenerator {QA : Matrix A A ℝ} {QB : Matrix B B ℝ} (hA : IsGenerator QA)
    (hB : IsGenerator QB) : IsGenerator (jointGenerator QA QB) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    rw [jointGenerator_apply]
    by_cases h1 : a = a' <;> by_cases h2 : b = b'
    · exact absurd (Prod.ext h1 h2) h
    · simpa [h1, h2] using hB.rate_nonneg b b' h2
    · simpa [h1, h2] using hA.rate_nonneg a a' h1
    · simp [h1, h2]
  · rintro ⟨a, b⟩
    simp only [jointGenerator_apply]
    rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : ∑ x, ∑ y, QA a x * (if b = y then (1 : ℝ) else 0) = 0 :=
      (sum_congr rfl fun x _ => by simp).trans (hA.row_sum a)
    have h2 : ∑ x, ∑ y, (if a = x then (1 : ℝ) else 0) * QB b y = 0 :=
      sum_eq_zero fun x _ => by rw [← mul_sum, hB.row_sum, mul_zero]
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)

private theorem exp_kronecker_one (M : Matrix A A ℝ) :
    NormedSpace.exp (M ⊗ₖ (1 : Matrix B B ℝ)) = NormedSpace.exp M ⊗ₖ (1 : Matrix B B ℝ) := by
  have hp : ∀ k : ℕ, (M ⊗ₖ (1 : Matrix B B ℝ)) ^ k = (M ^ k) ⊗ₖ (1 : Matrix B B ℝ) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_kronecker_one]
    | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, mul_one, pow_succ]
  ext ⟨a, b⟩ ⟨a', b'⟩
  have h := hasSum_exp_apply (M ⊗ₖ (1 : Matrix B B ℝ)) (a, b) (a', b')
  simp only [hp, kroneckerMap_apply, ← mul_assoc] at h
  exact h.unique ((hasSum_exp_apply M a a').mul_right _)

private theorem exp_one_kronecker (M : Matrix B B ℝ) :
    NormedSpace.exp ((1 : Matrix A A ℝ) ⊗ₖ M) = (1 : Matrix A A ℝ) ⊗ₖ NormedSpace.exp M := by
  have hp : ∀ k : ℕ, ((1 : Matrix A A ℝ) ⊗ₖ M) ^ k = (1 : Matrix A A ℝ) ⊗ₖ (M ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_kronecker_one]
    | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, mul_one, pow_succ]
  ext ⟨a, b⟩ ⟨a', b'⟩
  have h := hasSum_exp_apply ((1 : Matrix A A ℝ) ⊗ₖ M) (a, b) (a', b')
  simp only [hp, kroneckerMap_apply, mul_left_comm _ ((1 : Matrix A A ℝ) a a')] at h
  exact h.unique ((hasSum_exp_apply M b b').mul_left _)

/-- **The two processes evolve independently**: the transition probabilities factorise. -/
theorem exp_smul_jointGenerator (QA : Matrix A A ℝ) (QB : Matrix B B ℝ) (t : ℝ) :
    NormedSpace.exp (t • jointGenerator QA QB) =
      NormedSpace.exp (t • QA) ⊗ₖ NormedSpace.exp (t • QB) := by
  have hc : Commute ((t • QA) ⊗ₖ (1 : Matrix B B ℝ)) ((1 : Matrix A A ℝ) ⊗ₖ (t • QB)) := by
    unfold Commute SemiconjBy
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]
  rw [jointGenerator, smul_add, ← smul_kronecker, ← kronecker_smul,
    Matrix.exp_add_of_commute _ _ hc, exp_kronecker_one, exp_one_kronecker, ← mul_kronecker_mul,
    mul_one, one_mul]

/-- **Independence at all times.** Started from a product law conditioned on a product set, the
joint process has at time `t` the product of the two laws. -/
theorem law_jointGenerator (QA : Matrix A A ℝ) (QB : Matrix B B ℝ) (πA : A → ℝ) (πB : B → ℝ)
    (GA : Finset A) (GB : Finset B) (t : ℝ) (p : A × B) :
    law (jointGenerator QA QB) (fun q => πA q.1 * πB q.2) (GA ×ˢ GB) t p =
      law QA πA GA t p.1 * law QB πB GB t p.2 := by
  rw [law, law, law, div_mul_div_comm, exp_smul_jointGenerator, sum_product, sum_product,
    sum_mul_sum, sum_mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [kroneckerMap_apply]
  ring

omit [DecidableEq B] [Fintype B] in
/-- At time zero the law is `π` conditioned on `G`, for every matrix `Q`. -/
theorem law_zero (Q : Matrix A A ℝ) (π : A → ℝ) (G : Finset A) (x : A) :
    law Q π G 0 x = (if x ∈ G then π x else 0) / ∑ x ∈ G, π x := by
  rw [law, zero_smul, NormedSpace.exp_zero]
  congr 1
  simp [Matrix.one_apply]

omit [DecidableEq B] [Fintype B] in
/-- The law at time `t` is the law at time zero times the transition probabilities. -/
theorem law_eq_vecMul (Q : Matrix A A ℝ) (π : A → ℝ) (G : Finset A) (t : ℝ) :
    law Q π G t = law Q π G 0 ᵥ* NormedSpace.exp (t • Q) := by
  funext y
  simp only [vecMul, dotProduct, law_zero]
  rw [law, sum_div, ← sum_filter_add_sum_filter_not univ (· ∈ G)]
  have h1 : ∑ x with x ∉ G, (if x ∈ G then π x else 0) / (∑ x ∈ G, π x) *
      NormedSpace.exp (t • Q) x y = 0 := sum_eq_zero fun x hx => by simp [(mem_filter.1 hx).2]
  rw [h1, add_zero, filter_univ_mem]
  refine sum_congr rfl fun x hx => ?_
  rw [ite_eq_left hx]
  ring

end SKEFTHawking.ReversibleExit

namespace SKEFTHawking.FaultTolerance

open Finset Matrix ReversibleExit SKEFTHawking.QuantumNetwork SKEFTHawking.OpenSystems
open scoped Kronecker

/-! ### Single flips of pairs -/

section Flips

variable {ι : Type*} [DecidableEq ι]

/-- The label of a single flip: `X` on a qubit or `Z` on a qubit. -/
def flipLabel : ι ⊕ ι → PauliLabel ι :=
  Sum.elim (fun i => (Pi.single i 1, 0)) fun i => (0, Pi.single i 1)

private theorem single_ne_zero' (i : ι) : (Pi.single i 1 : ι → ZMod 2) ≠ 0 := fun h => by
  have h1 := congrFun h i
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

private theorem flipLabel_ne_zero (k : ι ⊕ ι) : flipLabel k ≠ 0 := by
  rcases k with i | i
  · exact fun h => single_ne_zero' i (congrArg Prod.fst h)
  · exact fun h => single_ne_zero' i (congrArg Prod.snd h)

private theorem single_injective {i j : ι}
    (h : (Pi.single i 1 : ι → ZMod 2) = Pi.single j 1) : i = j := by
  have h1 := congrFun h i
  rw [Pi.single_eq_same, Pi.single_apply] at h1
  by_contra hne
  rw [ite_eq_right hne] at h1
  exact one_ne_zero h1

private theorem flipLabel_injective : Function.Injective (flipLabel : ι ⊕ ι → PauliLabel ι) := by
  rintro (i | i) (j | j) h
  · exact congrArg _ (single_injective (congrArg Prod.fst h))
  · exact absurd (congrArg Prod.fst h) (single_ne_zero' i)
  · exact absurd (congrArg Prod.snd h) (single_ne_zero' i)
  · exact congrArg _ (single_injective (congrArg Prod.snd h))

open ThermalChecks in
/-- **Single flips carry over**: the joint process applies one `X` or one `Z` in each transition,
with the rate of the process that moves. -/
theorem jointGenerator_flip [Fintype ι] {QX QZ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ} {r r' : ℝ}
    (hX : IsSingleFlip QX r) (hZ : IsSingleFlip QZ r') (e : PauliLabel ι) :
    (∀ i, jointGenerator QX QZ e (e + flipLabel (.inl i)) = QX e.1 (e.1 + Pi.single i 1)) ∧
    (∀ i, jointGenerator QX QZ e (e + flipLabel (.inr i)) = QZ e.2 (e.2 + Pi.single i 1)) ∧
    ∀ e', e ≠ e' → (∀ k, e' ≠ e + flipLabel k) → jointGenerator QX QZ e e' = 0 := by
  have hne : ∀ (x : ι → ZMod 2) i, x ≠ x + Pi.single i 1 := fun x i h =>
    single_ne_zero' i (left_eq_add.1 h)
  refine ⟨fun i => ?_, fun i => ?_, fun e' h hk => ?_⟩
  · rw [jointGenerator_apply]
    simp [flipLabel, hne]
  · rw [jointGenerator_apply]
    simp [flipLabel, hne]
  · rw [jointGenerator_apply]
    by_cases h1 : e.1 = e'.1 <;> by_cases h2 : e.2 = e'.2
    · exact absurd (Prod.ext h1 h2) h
    · rw [hZ.eq_zero _ _ h2 fun i hi => hk (.inr i) (Prod.ext (by simp [flipLabel, h1]) hi)]
      simp [h2]
    · rw [hX.eq_zero _ _ h1 fun i hi => hk (.inl i) (Prod.ext hi (by simp [flipLabel, h2]))]
      simp [h1]
    · simp [h1, h2]

end Flips

/-! ### The thermal law of the code -/

namespace CSSCode

open ThermalChecks

variable {ι ρ ρ' : Type*} [Fintype ι] [Fintype ρ] [Fintype ρ']

/-- The energy of a Pauli error: every check of either kind contributes `-J` if it is satisfied
and `J` if it is violated. -/
def codeEnergy (Q : CSSCode ρ ρ' ι) (J : ℝ) (e : PauliLabel ι) : ℝ :=
  energy Q.HZ J e.1 + energy Q.HX J e.2

variable [DecidableEq ι]

/-- The thermal law of the Pauli errors for the energy of both kinds of checks. -/
def codeThermal (Q : CSSCode ρ ρ' ι) (β J : ℝ) (e : PauliLabel ι) : ℝ :=
  Real.exp (-β * Q.codeEnergy J e) / ∑ e', Real.exp (-β * Q.codeEnergy J e')

/-- The `X` part and the `Z` part of a thermal error are independent. -/
theorem codeThermal_eq (Q : CSSCode ρ ρ' ι) (β J : ℝ) (e : PauliLabel ι) :
    Q.codeThermal β J e = thermal Q.HZ β J e.1 * thermal Q.HX β J e.2 := by
  simp only [codeThermal, thermal, codeEnergy, mul_add, Real.exp_add]
  rw [div_mul_div_comm, Fintype.sum_prod_type, sum_mul_sum]

/-- The joint process of two reversible processes is reversible for the thermal law of the code. -/
theorem codeThermal_balance (Q : CSSCode ρ ρ' ι) {β J : ℝ}
    {QX QZ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ}
    (hX : ∀ e e', thermal Q.HZ β J e * QX e e' = thermal Q.HZ β J e' * QX e' e)
    (hZ : ∀ e e', thermal Q.HX β J e * QZ e e' = thermal Q.HX β J e' * QZ e' e)
    (e e' : PauliLabel ι) :
    Q.codeThermal β J e * jointGenerator QX QZ e e' =
      Q.codeThermal β J e' * jointGenerator QX QZ e' e := by
  rw [codeThermal_eq, codeThermal_eq]
  exact jointGenerator_balance hX hZ e e'

/-- **The thermal law of the code is stationary** for two independent reversible baths. -/
theorem codeThermal_stationary (Q : CSSCode ρ ρ' ι) {β J : ℝ}
    {QX QZ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ} (hQX : IsGenerator QX) (hQZ : IsGenerator QZ)
    (hX : ∀ e e', thermal Q.HZ β J e * QX e e' = thermal Q.HZ β J e' * QX e' e)
    (hZ : ∀ e e', thermal Q.HX β J e * QZ e e' = thermal Q.HX β J e' * QZ e' e) :
    Q.codeThermal β J ᵥ* jointGenerator QX QZ = 0 :=
  stationary_of_balance (isGenerator_jointGenerator hQX hQZ).row_sum (Q.codeThermal_balance hX hZ)

/-- The code Hamiltonian: `-J` times the sum of all checks. -/
def codeHamiltonian (Q : CSSCode ρ ρ' ι) (J : ℝ) : Matrix (Bits ι) (Bits ι) ℂ :=
  -(J : ℂ) • (∑ c, pauliXZ (0, Q.HZ c) + ∑ c, pauliXZ (Q.HX c, 0))

/-- The complex sign and the real sign of a bit agree. -/
theorem bitSign_eq_spin (c : ZMod 2) : bitSign c = (spin c : ℂ) := by
  unfold bitSign spin; split <;> simp

variable [DecidableEq ρ] [DecidableEq ρ'] {n : ℕ} {V : Matrix (Bits ι) (Fin n) ℂ}

/-- **The energy is the eigenvalue of the code Hamiltonian** on the encoded states with a Pauli
error. -/
theorem codeHamiltonian_mul_encoded (Q : CSSCode ρ ρ' ι)
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) (J : ℝ) (e : PauliLabel ι) :
    Q.codeHamiltonian J * (pauliXZ e * V) = (Q.codeEnergy J e : ℂ) • (pauliXZ e * V) := by
  have key : ∀ m : CheckProduct ρ ρ', pauliXZ (Q.checkLabel m) * (pauliXZ e * V) =
      bitSign (outcomeParity (Q.syndromeOf e) m) • (pauliXZ e * V) := fun m => by
    rw [← Matrix.mul_assoc, pauliXZ_checkLabel_mul, Matrix.smul_mul, Matrix.mul_assoc,
      hV.pauliXZ_mul Q.rowSpace_orthogonal (Q.mem_stabilizer_iff.2 ⟨m, rfl⟩)]
  have hZ : ∀ c, pauliXZ (0, Q.HZ c) * (pauliXZ e * V) =
      (spin ((Q.HZ *ᵥ e.1) c) : ℂ) • (pauliXZ e * V) := fun c => by
    have h := key (0, Pi.single c 1)
    have h1 : Q.checkLabel (0, Pi.single c 1) = (0, Q.HZ c) :=
      Prod.ext (Matrix.zero_vecMul _) (Matrix.single_one_vecMul _ _)
    rwa [h1, outcomeParity, zero_dotProduct, zero_add, single_one_dotProduct, bitSign_eq_spin] at h
  have hX : ∀ c, pauliXZ (Q.HX c, 0) * (pauliXZ e * V) =
      (spin ((Q.HX *ᵥ e.2) c) : ℂ) • (pauliXZ e * V) := fun c => by
    have h := key (Pi.single c 1, 0)
    have h1 : Q.checkLabel (Pi.single c 1, 0) = (Q.HX c, 0) :=
      Prod.ext (Matrix.single_one_vecMul _ _) (Matrix.zero_vecMul _)
    rwa [h1, outcomeParity, zero_dotProduct, add_zero, single_one_dotProduct, bitSign_eq_spin] at h
  rw [codeHamiltonian, Matrix.smul_mul, Matrix.add_mul, Matrix.sum_mul, Matrix.sum_mul]
  simp only [hZ, hX]
  rw [← sum_smul, ← sum_smul, ← add_smul, smul_smul, codeEnergy, energy, energy]
  congr 1
  push_cast
  ring

omit [DecidableEq ι] [DecidableEq ρ] [DecidableEq ρ'] in
/-- The code Hamiltonian is Hermitian. -/
theorem codeHamiltonian_isHermitian (Q : CSSCode ρ ρ' ι) (J : ℝ) :
    (Q.codeHamiltonian J).IsHermitian := by
  unfold Matrix.IsHermitian codeHamiltonian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_sum]
  simp [pauliXZ_conjTranspose]

/-! ### The Lindblad equation on Pauli errors -/

/-- The classical generator on Pauli labels: the flip `k` occurs with the rate `γ k σ`, where `σ`
is the syndrome of the present error. -/
def labelGenerator (Q : CSSCode ρ ρ' ι) (γ : ι ⊕ ι → Syndrome ρ ρ' → ℝ) :
    Matrix (PauliLabel ι) (PauliLabel ι) ℝ := fun e e' =>
  ∑ k, γ k (Q.syndromeOf e) * ((if e' = e + flipLabel k then 1 else 0) - if e' = e then 1 else 0)

/-- The jump operators `√(γ k σ) · (flip k) · (projector on the syndrome σ)`. -/
def bathJump (Q : CSSCode ρ ρ' ι) (γ : ι ⊕ ι → Syndrome ρ ρ' → ℝ)
    (p : (ι ⊕ ι) × Syndrome ρ ρ') : Matrix (Bits ι) (Bits ι) ℂ :=
  ((√(γ p.1 p.2) : ℝ) : ℂ) • (pauliXZ (flipLabel p.1) * Q.syndromeProjector p.2)

variable {γ : ι ⊕ ι → Syndrome ρ ρ' → ℝ}

/-- A jump acts on an encoded state with the error `e` only if it belongs to the syndrome of `e`,
and then it adds one flip to the error. -/
theorem bathJump_mul_encoded (Q : CSSCode ρ ρ' ι)
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) (p : (ι ⊕ ι) × Syndrome ρ ρ')
    (e : PauliLabel ι) :
    Q.bathJump γ p * (pauliXZ e * V) = if p.2 = Q.syndromeOf e then
      (((√(γ p.1 p.2) : ℝ) : ℂ) * bitSign ((flipLabel p.1).2 ⬝ᵥ e.1)) •
        (pauliXZ (e + flipLabel p.1) * V) else 0 := by
  rw [bathJump, Matrix.smul_mul, Matrix.mul_assoc, syndromeProjector_mul_encoded Q hV]
  split
  · rw [← Matrix.mul_assoc, pauliXZ_mul, Matrix.smul_mul, smul_smul, add_comm e]
  · rw [Matrix.mul_zero, smul_zero]

private theorem bathJump_sq (Q : CSSCode ρ ρ' ι) (hγ : ∀ k σ, 0 ≤ γ k σ)
    (p : (ι ⊕ ι) × Syndrome ρ ρ') :
    (Q.bathJump γ p)ᴴ * Q.bathJump γ p = (γ p.1 p.2 : ℂ) • Q.syndromeProjector p.2 := by
  rw [bathJump, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliXZ _)ᴴ, pauliXZ_isometry,
    Matrix.one_mul, (Q.syndromeProjector_isHermitian _).eq, syndromeProjector_mul,
    ite_eq_left rfl, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hγ _ _)]

end CSSCode

section Eigen

variable {κ α : Type*} [Fintype κ] [Fintype α] [DecidableEq α] {n : ℕ}
  {W : Matrix κ (Fin n) ℂ} {M : Matrix κ κ ℂ} {c : ℂ}

private theorem kronecker_mul_applyLeft (h : M * W = c • W) (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    (M ⊗ₖ (1 : Matrix α α ℂ)) * applyLeft W τ = c • applyLeft W τ := by
  unfold applyLeft
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, h, Matrix.one_mul,
    Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul]

private theorem applyLeft_mul_kronecker (hM : M.IsHermitian) (h : M * W = c • W)
    (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    applyLeft W τ * (M ⊗ₖ (1 : Matrix α α ℂ)) = star c • applyLeft W τ := by
  have h1 : (W ⊗ₖ (1 : Matrix α α ℂ))ᴴ * (M ⊗ₖ (1 : Matrix α α ℂ))
      = star c • (W ⊗ₖ (1 : Matrix α α ℂ))ᴴ := by
    have h2 : M ⊗ₖ (1 : Matrix α α ℂ) = (M ⊗ₖ (1 : Matrix α α ℂ))ᴴ := by
      rw [Matrix.conjTranspose_kronecker, hM.eq, Matrix.conjTranspose_one]
    rw [h2, ← Matrix.conjTranspose_mul, ← Matrix.mul_kronecker_mul, h, Matrix.one_mul,
      Matrix.smul_kronecker, Matrix.conjTranspose_smul]
  unfold applyLeft
  rw [Matrix.mul_assoc, h1, Matrix.mul_smul]

end Eigen

/-! ### Exponentials of generators that act on a family of vectors -/

section Intertwine

variable {q E : Type*} [Fintype q] [DecidableEq q] [Fintype E] [DecidableEq E]

private theorem pow_mulVec_family {M : Matrix q q ℂ} {G : Matrix E E ℝ} {s : E → q → ℂ}
    (h : ∀ e, M *ᵥ s e = ∑ e', (G e e' : ℂ) • s e') (k : ℕ) (e : E) :
    (M ^ k) *ᵥ s e = ∑ e', ((G ^ k) e e' : ℂ) • s e' := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero, pow_zero, one_mulVec, sum_eq_single_of_mem e (mem_univ e) fun e' _ he => by
      simp [Ne.symm he]]
    simp
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec, h, mulVec_sum]
    simp only [mulVec_smul, ih, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun e' _ => ?_
    rw [← sum_smul, pow_succ', Matrix.mul_apply]
    push_cast
    rfl

/-- The entry `i` of `M *ᵥ v`, as a linear functional of the matrix. -/
private def mulVecEntry (v : q → ℂ) (i : q) : Matrix q q ℂ →ₗ[ℂ] ℂ where
  toFun M := (M *ᵥ v) i
  map_add' M N := by rw [add_mulVec]; rfl
  map_smul' r M := by rw [smul_mulVec]; rfl

open scoped Matrix.Norms.Operator in
/-- If a matrix acts on a family of vectors like a real matrix on the labels, so do the
exponentials. -/
theorem exp_mulVec_family {M : Matrix q q ℂ} {G : Matrix E E ℝ} {s : E → q → ℂ}
    (h : ∀ e, M *ᵥ s e = ∑ e', (G e e' : ℂ) • s e') (e : E) :
    NormedSpace.exp M *ᵥ s e = ∑ e', (NormedSpace.exp G e e' : ℂ) • s e' := by
  funext i
  have h1 := (LinearMap.toContinuousLinearMap (mulVecEntry (s e) i)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M)
  have h2 : HasSum (fun k : ℕ => ∑ e', (((k.factorial : ℝ)⁻¹ * (G ^ k) e e' : ℝ) : ℂ) * s e' i)
      (∑ e', (NormedSpace.exp G e e' : ℂ) * s e' i) :=
    hasSum_sum fun e' _ => (Complex.hasSum_ofReal.2 (hasSum_exp_apply G e e')).mul_right _
  have h3 : (∑ e', (NormedSpace.exp G e e' : ℂ) • s e') i =
      ∑ e', (NormedSpace.exp G e e' : ℂ) * s e' i := by
    rw [Finset.sum_apply]; rfl
  rw [h3]
  refine HasSum.unique h1 (h2.congr_fun fun k => ?_)
  change (((k.factorial : ℂ)⁻¹ • M ^ k) *ᵥ s e) i = _
  rw [smul_mulVec, pow_mulVec_family h, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun e' _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

variable {d κ : Type*} [Fintype d] [DecidableEq d] [Fintype κ]

/-- If the Lindblad generator acts on a family of matrices like a classical generator on the
labels, the evolution is the classical one. -/
theorem propagator_family {H : Matrix d d ℂ} {K : κ → Matrix d d ℂ} {G : Matrix E E ℝ}
    {s : E → Matrix d d ℂ} (h : ∀ e, lindbladGenerator H K (s e) = ∑ e', (G e e' : ℂ) • s e')
    (t : ℝ) (e : E) :
    lindbladPropagatorAction H K t (s e) =
      ∑ e', (NormedSpace.exp (t • G) e e' : ℂ) • s e' := by
  set b := Matrix.stdBasis ℂ d d with hb
  have h1 : ∀ e, ((t : ℂ) • lindbladLiouvillian H K) *ᵥ (b.repr (s e) : d × d → ℂ) =
      ∑ e', ((t • G) e e' : ℂ) • (b.repr (s e') : d × d → ℂ) := fun e => by
    rw [smul_mulVec, lindbladLiouvillian, LinearMap.toMatrix_mulVec_repr, h, map_sum]
    funext x
    simp [Finset.sum_apply, mul_sum, mul_assoc, hb, -Complex.coe_smul]
  refine b.repr.injective (DFunLike.coe_injective ?_)
  have h2 := LinearMap.toMatrix_mulVec_repr b b (lindbladPropagatorAction H K t) (s e)
  rw [← h2, lindbladPropagatorAction, LinearMap.toMatrix_toLin, lindbladPropagator,
    exp_mulVec_family h1, map_sum]
  funext x
  simp [Finset.sum_apply, -Complex.coe_smul]

end Intertwine

/-! ### The evolution of Pauli errors on an encoded state -/

namespace CSSCode

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρ']
  [DecidableEq ρ'] {n : ℕ} {V : Matrix (Bits ι) (Fin n) ℂ} {γ : ι ⊕ ι → Syndrome ρ ρ' → ℝ}
  {α : Type*} [Fintype α] [DecidableEq α]

/-- **The Lindblad generator on an encoded state with the error `e`.** With the code Hamiltonian
and the jump operators `bathJump`, each flip `k` occurs with the rate `γ k σ`, where `σ` is the
syndrome of `e`. The Hamiltonian does not contribute. -/
theorem lindbladGenerator_encoded (Q : CSSCode ρ ρ' ι) (hγ : ∀ k σ, 0 ≤ γ k σ) (J : ℝ)
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) (τ : Matrix (Fin n × α) (Fin n × α) ℂ)
    (e : PauliLabel ι) :
    lindbladGenerator (Q.codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
        (fun p => Q.bathJump γ p ⊗ₖ (1 : Matrix α α ℂ)) (applyLeft (pauliXZ e * V) τ) =
      ∑ e', (Q.labelGenerator γ e e' : ℂ) • applyLeft (pauliXZ e' * V) τ := by
  set S : PauliLabel ι → Matrix (Bits ι × α) (Bits ι × α) ℂ := fun e' =>
    applyLeft (pauliXZ e' * V) τ with hS
  set g : ℂ := ∑ k, (γ k (Q.syndromeOf e) : ℂ) with hg
  have hham : lindbladHamPart (Q.codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ)) (S e) = 0 := by
    rw [lindbladHamPart_apply, kronecker_mul_applyLeft (Q.codeHamiltonian_mul_encoded hV J e),
      applyLeft_mul_kronecker (Q.codeHamiltonian_isHermitian J)
        (Q.codeHamiltonian_mul_encoded hV J e), Complex.star_def, Complex.conj_ofReal, sub_self,
      smul_zero]
  have hjump : lindbladJump (fun p => Q.bathJump γ p ⊗ₖ (1 : Matrix α α ℂ)) (S e) =
      ∑ k, (γ k (Q.syndromeOf e) : ℂ) • S (e + flipLabel k) := by
    have h1 : ∀ p : (ι ⊕ ι) × Syndrome ρ ρ', (Q.bathJump γ p ⊗ₖ (1 : Matrix α α ℂ)) * S e *
        (Q.bathJump γ p ⊗ₖ (1 : Matrix α α ℂ))ᴴ = if p.2 = Q.syndromeOf e then
          (γ p.1 p.2 : ℂ) • S (e + flipLabel p.1) else 0 := fun p => by
      rw [hS, conj_applyLeft, bathJump_mul_encoded Q hV]
      split
      · rw [applyLeft_smul, star_mul', star_bitSign, mul_mul_mul_comm, bitSign_mul_self, mul_one,
          Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hγ _ _)]
      · exact applyLeft_zero τ
    rw [lindbladJump_apply, sum_congr rfl fun p _ => h1 p, Fintype.sum_prod_type]
    simp only [sum_ite_eq', mem_univ, ite_true]
  have hN : ∑ p, (Q.bathJump γ p ⊗ₖ (1 : Matrix α α ℂ))ᴴ * (Q.bathJump γ p ⊗ₖ (1 : Matrix α α ℂ)) =
      (∑ p : (ι ⊕ ι) × Syndrome ρ ρ', (γ p.1 p.2 : ℂ) • Q.syndromeProjector p.2) ⊗ₖ
        (1 : Matrix α α ℂ) := by
    have h1 : ∀ p, (Q.bathJump γ p ⊗ₖ (1 : Matrix α α ℂ))ᴴ * (Q.bathJump γ p ⊗ₖ
        (1 : Matrix α α ℂ)) = ((γ p.1 p.2 : ℂ) • Q.syndromeProjector p.2) ⊗ₖ
          (1 : Matrix α α ℂ) := fun p => by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, bathJump_sq Q hγ]
    rw [sum_congr rfl fun p _ => h1 p]
    ext x y
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, sum_mul]
  have hDh : (∑ p : (ι ⊕ ι) × Syndrome ρ ρ',
      (γ p.1 p.2 : ℂ) • Q.syndromeProjector p.2).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_smul, (Q.syndromeProjector_isHermitian _).eq, Complex.star_def,
      Complex.conj_ofReal]
  have hD : (∑ p : (ι ⊕ ι) × Syndrome ρ ρ', (γ p.1 p.2 : ℂ) • Q.syndromeProjector p.2) *
      (pauliXZ e * V) = g • (pauliXZ e * V) := by
    rw [Matrix.sum_mul]
    have h1 : ∀ p : (ι ⊕ ι) × Syndrome ρ ρ', ((γ p.1 p.2 : ℂ) • Q.syndromeProjector p.2) *
        (pauliXZ e * V) = if p.2 = Q.syndromeOf e then (γ p.1 p.2 : ℂ) • (pauliXZ e * V)
          else 0 := fun p => by
      rw [Matrix.smul_mul, syndromeProjector_mul_encoded Q hV]
      split
      · rfl
      · exact smul_zero _
    rw [sum_congr rfl fun p _ => h1 p, Fintype.sum_prod_type]
    simp only [sum_ite_eq', mem_univ, ite_true]
    rw [← sum_smul]
  have hgstar : star g = g := by
    rw [hg, star_sum]
    exact sum_congr rfl fun k _ => Complex.conj_ofReal _
  have hanti : lindbladAnticommPart (fun p => Q.bathJump γ p ⊗ₖ (1 : Matrix α α ℂ)) (S e) =
      -(g • S e) := by
    rw [lindbladAnticommPart_apply, hN, kronecker_mul_applyLeft hD, applyLeft_mul_kronecker hDh hD,
      hgstar, ← two_smul ℂ, smul_smul, neg_mul, inv_mul_cancel₀ two_ne_zero, neg_one_smul]
  have hright : ∑ e', (Q.labelGenerator γ e e' : ℂ) • S e' =
      ∑ k, (γ k (Q.syndromeOf e) : ℂ) • S (e + flipLabel k) - g • S e := by
    have h1 : ∀ e', (Q.labelGenerator γ e e' : ℂ) • S e' = ∑ k, ((if e' = e + flipLabel k then
        (γ k (Q.syndromeOf e) : ℂ) • S e' else 0) -
          if e' = e then (γ k (Q.syndromeOf e) : ℂ) • S e' else 0) := fun e' => by
      rw [labelGenerator, Complex.ofReal_sum, sum_smul]
      refine sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [sum_congr rfl fun e' _ => h1 e', sum_comm, hg, sum_smul, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left (mem_univ _),
      ite_eq_left (mem_univ _)]
  have hL : lindbladGenerator (Q.codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
      (fun p => Q.bathJump γ p ⊗ₖ (1 : Matrix α α ℂ)) (S e) =
        ∑ e', (Q.labelGenerator γ e e' : ℂ) • S e' := by
    rw [hright, lindbladGenerator, LinearMap.add_apply, LinearMap.add_apply, hham, hjump, hanti,
      zero_add, sub_eq_add_neg]
  exact hL

/-- **The quantum evolution of Pauli errors is the classical one.** Let an encoded state with a
reference carry the Pauli error `e` with probability `w e`. Under the Lindblad equation with the
code Hamiltonian and the jump operators `bathJump` it is at time `t` the same encoded state with
a random Pauli error, whose law is `w` evolved with the classical generator `labelGenerator`. The
bath acts on the system only. -/
theorem propagator_recoveredState (Q : CSSCode ρ ρ' ι) (hγ : ∀ k σ, 0 ≤ γ k σ) (J : ℝ)
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) (w : PauliLabel ι → ℝ)
    (τ : Matrix (Fin n × α) (Fin n × α) ℂ) (t : ℝ) :
    lindbladPropagatorAction (Q.codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
        (fun p => Q.bathJump γ p ⊗ₖ (1 : Matrix α α ℂ)) t (recoveredState w V τ) =
      recoveredState (w ᵥ* NormedSpace.exp (t • Q.labelGenerator γ)) V τ := by
  unfold recoveredState
  rw [map_sum]
  simp only [map_smul, propagator_family (s := fun e' => applyLeft (pauliXZ e' * V) τ)
    (Q.lindbladGenerator_encoded hγ J hV τ) t, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun e' _ => ?_
  rw [← sum_smul]
  congr 1
  simp [vecMul, dotProduct]

omit [Fintype ρ] [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] in
/-- Two independent single-flip processes whose rates depend on the syndrome only have the
generator `labelGenerator`. -/
theorem jointGenerator_eq_labelGenerator (Q : CSSCode ρ ρ' ι)
    {QX QZ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ} (hQX : IsGenerator QX) (hQZ : IsGenerator QZ)
    {r r' : ℝ} (hX : ThermalChecks.IsSingleFlip QX r) (hZ : ThermalChecks.IsSingleFlip QZ r')
    (hrX : ∀ e i, QX e.1 (e.1 + Pi.single i 1) = γ (.inl i) (Q.syndromeOf e))
    (hrZ : ∀ e i, QZ e.2 (e.2 + Pi.single i 1) = γ (.inr i) (Q.syndromeOf e)) :
    jointGenerator QX QZ = Q.labelGenerator γ := by
  have hoff : ∀ e e', e ≠ e' → jointGenerator QX QZ e e' = Q.labelGenerator γ e e' := by
    intro e e' h
    obtain ⟨h1, h2, h3⟩ := jointGenerator_flip hX hZ e
    by_cases hk : ∃ k, e' = e + flipLabel k
    · obtain ⟨k, rfl⟩ := hk
      have h4 : Q.labelGenerator γ e (e + flipLabel k) = γ k (Q.syndromeOf e) := by
        rw [labelGenerator, sum_eq_single_of_mem k (mem_univ k) fun k' _ hk' => ?_]
        · simp [Ne.symm h]
        · have h5 : e + flipLabel k ≠ e + flipLabel k' := fun h5 =>
            hk' (flipLabel_injective (add_left_cancel h5)).symm
          rw [ite_eq_right h5, ite_eq_right (Ne.symm h), sub_zero, mul_zero]
      rw [h4]
      rcases k with i | i
      · rw [h1, hrX]
      · rw [h2, hrZ]
    · push Not at hk
      rw [h3 e' h hk, labelGenerator]
      exact (sum_eq_zero fun k _ => by
        rw [ite_eq_right (hk k), ite_eq_right (Ne.symm h), sub_zero, mul_zero]).symm
  have hrow : ∀ e, ∑ e', Q.labelGenerator γ e e' = 0 := fun e => by
    simp only [labelGenerator]
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    rw [← mul_sum, sum_sub_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left (mem_univ _),
      ite_eq_left (mem_univ _), sub_self, mul_zero]
  ext e e'
  by_cases h : e = e'
  · subst h
    have h1 := (isGenerator_jointGenerator hQX hQZ).row_sum e
    have h2 := hrow e
    rw [← add_sum_erase _ _ (mem_univ e)] at h1 h2
    rw [sum_congr rfl fun e' he' => hoff e e' (ne_of_mem_erase he').symm] at h1
    linarith
  · exact hoff e e' h

end CSSCode

/-! ### The heat bath -/

namespace ThermalChecks

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

/-- The heat-bath rate of the flip `i` as a function of the violated checks `s`, with
`x = exp (-2βJ)`: `r x^m' / (x^m + x^m')`, where `m` and `m'` are the numbers of violated checks
before and after the flip. -/
def syndromeRate (H : Matrix ρ ι (ZMod 2)) (β J r : ℝ) (i : ι) (s : ρ → ZMod 2) : ℝ :=
  r * Real.exp (-(2 * β * J)) ^ (binSupp (s + H *ᵥ Pi.single i 1)).card /
    (Real.exp (-(2 * β * J)) ^ (binSupp s).card +
      Real.exp (-(2 * β * J)) ^ (binSupp (s + H *ᵥ Pi.single i 1)).card)

omit [DecidableEq ρ] in
/-- The heat-bath rates are nonnegative. -/
theorem syndromeRate_nonneg (H : Matrix ρ ι (ZMod 2)) (β J : ℝ) {r : ℝ} (hr : 0 ≤ r) (i : ι)
    (s : ρ → ZMod 2) : 0 ≤ syndromeRate H β J r i s := by
  unfold syndromeRate
  positivity

/-- The rates of `heatBath` are `syndromeRate`. -/
theorem heatBath_flip_eq (H : Matrix ρ ι (ZMod 2)) (β J r : ℝ) (e : ι → ZMod 2) (i : ι) :
    heatBath H β J r e (e + Pi.single i 1) = syndromeRate H β J r i (H *ᵥ e) := by
  have hZ : 0 < ∑ e', Real.exp (-(2 * β * J)) ^ (binSupp (H *ᵥ e')).card :=
    sum_pos (fun _ _ => pow_pos (Real.exp_pos _) _) univ_nonempty
  rw [heatBath_flip, thermal_eq, thermal_eq, ← add_div, mul_div_assoc', div_div_div_cancel_right₀
    hZ.ne', mulVec_add, syndromeRate]

end ThermalChecks

/-- The rates of two heat baths, one for `X` flips and one for `Z` flips, as functions of the
outcome of all checks. -/
def CSSCode.heatBathRate {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [Fintype ρ'] [DecidableEq ρ'] (Q : CSSCode ρ ρ' ι) (β J r : ℝ) :
    ι ⊕ ι → CSSCode.Syndrome ρ ρ' → ℝ :=
  Sum.elim (fun i σ => ThermalChecks.syndromeRate Q.HZ β J r i σ.1)
    fun i σ => ThermalChecks.syndromeRate Q.HX β J r i σ.2

/-! ### The four-dimensional toric code -/

namespace FourDToric

open TorusCells ThermalChecks

variable {L : ℕ} [NeZero L]

/-- **The two baths are one process.** `bathLaw` is the law at time `t` of the process with the
matrix `jointGenerator QX QZ` on pairs of error patterns. It starts from the thermal law of the
full code energy conditioned on the product of the two sectors. The identity holds for any `QX`
and `QZ`. For generators `QX`, `QZ` with detailed balance the process is reversible for this
thermal law by `CSSCode.codeThermal_balance`, and the thermal law is stationary by
`CSSCode.codeThermal_stationary`. -/
theorem bathLaw_eq_law (QX QZ : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ) (β J : ℝ) (ℓ : ℕ)
    (t : ℝ) : bathLaw L QX QZ β J ℓ t =
      law (jointGenerator QX QZ) ((code L).codeThermal β J) (sectorX L ℓ 0 ×ˢ sectorZ L ℓ 0) t := by
  have h : (code L).codeThermal β J =
      fun q => thermal (code L).HZ β J q.1 * thermal (code L).HX β J q.2 :=
    funext ((code L).codeThermal_eq β J)
  funext p
  rw [h, law_jointGenerator, bathLaw]

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
  {V : Matrix (Bits (Face L)) (Fin n) ℂ}

/-- **The law of the two heat baths from a quantum master equation.** Start with an encoded state
with a reference that carries a Pauli error of the law `bathLaw` at time zero. Under the Lindblad
equation with the code Hamiltonian and the heat-bath jump operators the error has at time `t` the
law `bathLaw` at time `t`. -/
theorem propagator_bathLaw (β J : ℝ) {r : ℝ} (hr : 0 ≤ r) (ℓ : ℕ)
    (hV : IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V)
    (τ : Matrix (Fin n × α) (Fin n × α) ℂ) (t : ℝ) :
    lindbladPropagatorAction ((code L).codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
        (fun p => (code L).bathJump ((code L).heatBathRate β J r) p ⊗ₖ (1 : Matrix α α ℂ)) t
        (recoveredState (bathLaw L (heatBath (code L).HZ β J r) (heatBath (code L).HX β J r)
          β J ℓ 0) V τ) =
      recoveredState (bathLaw L (heatBath (code L).HZ β J r) (heatBath (code L).HX β J r)
        β J ℓ t) V τ := by
  obtain ⟨h1, -, h3⟩ := heatBath_spec (code L).HZ β J hr
  obtain ⟨h4, -, h6⟩ := heatBath_spec (code L).HX β J hr
  have hγ : ∀ k σ, 0 ≤ (code L).heatBathRate β J r k σ := by
    rintro (i | i) σ
    · exact syndromeRate_nonneg _ β J hr i _
    · exact syndromeRate_nonneg _ β J hr i _
  rw [(code L).propagator_recoveredState hγ J hV, bathLaw_eq_law, bathLaw_eq_law, law_eq_vecMul _ _
    _ t, (code L).jointGenerator_eq_labelGenerator (γ := (code L).heatBathRate β J r) h1 h4 h3 h6
      (fun e i => heatBath_flip_eq _ β J r e.1 i) fun e i => heatBath_flip_eq _ β J r e.2 i]

/-- **Six qubits under a quantum master equation.** Encode a state that is entangled with any
finite reference. Start with thermal Pauli errors conditioned on clusters of fewer than `ℓ`
violated checks and on the trivial class. Let the heat-bath Lindblad equation with the code
Hamiltonian act for the time `t`, measure all checks once and correct. For `x = exp (-2βJ)`,
`7x < 1`, `1 ≤ ℓ < L` and `ε = clusterBound L ℓ x < 1` the trace distance to the ideal encoded
state is at most `768 r t L⁴ ε / (1 - ε)`. Each jump operator here contains the projector on the
full syndrome, so it is not local. For local jump operators see `LocalBath.lean`. -/
theorem traceDist_masterEquation_le {β J : ℝ} (hx : 7 * Real.exp (-(2 * β * J)) < 1) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L) (hε : clusterBound L ℓ (Real.exp (-(2 * β * J))) < 1)
    {r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : 0 ≤ t)
    (hV : IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V)
    (num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L))
    {τ : Matrix (Fin n × α) (Fin n × α) ℂ} (hτ : IsDensityOperator τ) :
    traceDist (stabOut ((code L).recoveryKraus num decode decodeZ)
        ((lindbladPropagatorAction ((code L).codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
          (fun p => (code L).bathJump ((code L).heatBathRate β J r) p ⊗ₖ (1 : Matrix α α ℂ)) t
          (recoveredState (bathLaw L (heatBath (code L).HZ β J r) (heatBath (code L).HX β J r)
            β J ℓ 0) V τ)).submatrix (bitsProdEquiv num α) (bitsProdEquiv num α)))
        (stabOut (idealKraus num V) τ) ≤
      768 * r * t * (L : ℝ) ^ 4 * (clusterBound L ℓ (Real.exp (-(2 * β * J))) /
        (1 - clusterBound L ℓ (Real.exp (-(2 * β * J))))) := by
  obtain ⟨h1, h2, h3⟩ := heatBath_spec (code L).HZ β J hr
  obtain ⟨h4, h5, h6⟩ := heatBath_spec (code L).HX β J hr
  have hw := (bathLaw_spec h1 h4 β J hℓ ht).1
  rw [propagator_bathLaw β J hr ℓ hV, ← stabOut_noise_encode num hw,
    (code L).stabOut_recovery_noise_encode num decode decodeZ hV hw,
    ← (code L).stabOut_recoveredStorageKraus num decode decodeZ hV hw]
  exact (le_ancillaDiamondDist _ _ hτ).trans ((ancillaDiamondDist_le_rectDiamondDist _ _).trans
    (rectDiamondDist_recovered_le hx hℓ hℓL hε h1 h4 h2 h5 h3 h6 ht hV num))

/-- **A numerical instance** of `traceDist_masterEquation_le`: `60000` qubits on the `10⁴` torus,
`exp (-2βJ) = 10⁻³`, heat-bath rates at most `1` and `ℓ = 9`. The bound at time `t` is
`t / (5 · 10⁹)`, as in `heatBath_ten_rectDiamondDist_le`. -/
theorem traceDist_masterEquation_ten_le {β J : ℝ} (hx : Real.exp (-(2 * β * J)) = 1 / 1000)
    {t : ℝ} (ht : 0 ≤ t) {V : Matrix (Bits (Face 10)) (Fin n) ℂ}
    (hV : IsCodeIsometry (CSSCode.rowSpace (code 10).HX) (CSSCode.rowSpace (code 10).HZ) V)
    (num : Fin (2 ^ Fintype.card (Face 10)) ≃ Bits (Face 10))
    {τ : Matrix (Fin n × α) (Fin n × α) ℂ} (hτ : IsDensityOperator τ) :
    traceDist (stabOut ((code 10).recoveryKraus num decode decodeZ)
        ((lindbladPropagatorAction ((code 10).codeHamiltonian J ⊗ₖ (1 : Matrix α α ℂ))
          (fun p => (code 10).bathJump ((code 10).heatBathRate β J 1) p ⊗ₖ (1 : Matrix α α ℂ)) t
          (recoveredState (bathLaw 10 (heatBath (code 10).HZ β J 1) (heatBath (code 10).HX β J 1)
            β J 9 0) V τ)).submatrix (bitsProdEquiv num α) (bitsProdEquiv num α)))
        (stabOut (idealKraus num V) τ) ≤ t / (5 * 10 ^ 9) := by
  have hnum : 768 * 1 * t * ((10 : ℕ) : ℝ) ^ 4 * (clusterBound 10 9 (1 / 1000) /
      (1 - clusterBound 10 9 (1 / 1000))) ≤ t / (5 * 10 ^ 9) := by
    norm_num [clusterBound]
    linarith
  refine (traceDist_masterEquation_le (L := 10) (ℓ := 9) (by rw [hx]; norm_num) (by norm_num)
    (by norm_num) (by rw [hx]; norm_num [clusterBound]) zero_le_one ht hV num hτ).trans ?_
  rw [hx]
  exact hnum

end FourDToric

end SKEFTHawking.FaultTolerance
