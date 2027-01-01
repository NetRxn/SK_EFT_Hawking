import SKEFTHawking.QuantumNetwork.PauliStringDiamond
import SKEFTHawking.QuantumNetwork.DiamondBudget
import SKEFTHawking.QuantumNetwork.DiamondKrausCount
import SKEFTHawking.QuantumNetwork.UnitaryDiamondExact

/-!
# Worst-case error of a chain of Pauli channels

Elementary two-sided bounds for the diamond distance of a composition of Pauli channels, also when
Clifford gates stand between them. The value of one Pauli channel is known
(`PauliStringDiamond.lean`); the rest is the law of a product of independent Pauli strings. No
novelty is claimed.

Write `εⱼ` for the diamond distance of step `j` to the identity, in the convention
`diamondDist = ½‖·‖_◇`. For independent Pauli noise on `N` qubits,

`(1 − ∏ⱼ (1 − 2εⱼ))/2 ≤ ε ≤ 1 − ∏ⱼ (1 − εⱼ)`,

the lower bound when every `εⱼ ≤ 1/2`, the upper bound always.

* `pauliString_mul` : Pauli strings multiply, up to a phase, by adding labels in `(ℤ/2 × ℤ/2)ᴺ`.
* `krausMap_pauliStringKraus_comp` : Pauli channels compose by convolution of their laws.
* `diamondDistGen_comp_unitary`, `diamondDistGen_unitary_comp` : a common unitary before or after
  leaves the distance unchanged.
* `diamondDistGen_pauliChain_eq` : the exact distance of a chain to the identity.
* `le_diamondDistGen_pauliChain`, `diamondDistGen_pauliChain_le` : the two bounds.
* `le_diamondDistGen_noisyCircuit`, `diamondDistGen_noisyCircuit_le` : the same bounds for a
  Clifford circuit with Pauli noise after every gate, against the ideal circuit.
* `isClifford_hadamard`, `isClifford_sGate`, `isClifford_cnotGate` : `H`, `S`, `CNOT` on any qubits.
* `diamondDistGen_dephasingChain` : dephasing attains the lower bound for every number of steps.
* `diamondDist_bitFlip_after_dephasing_eq` : the upper bound is attained for two steps.
* `diamondDistGen_depolarizing_replicate`, `diamondDist_dephasing_after_depolarizing_eq` : exact
  values for depolarizing noise.
* `pauliChain_lower_fails_of_large_error` : the condition `εⱼ ≤ 1/2` cannot be
  dropped. It is not necessary for every step: the two-step bound `pauliError_conv_mem_Icc` needs none.
* `exists_coherent_errors_cancel` : no positive lower bound of this kind for general channels.

Scope. The noise of different steps is independent and its law does not depend on earlier outcomes;
each noise step follows its gate; the gates are Clifford. Attainment of the upper bound is shown
here for two steps only; `PauliSpreadChannel.lean` decides it for every chain and allows two steps
with error above `1/2` in the lower bound. Distances are stated with `diamondDistGen`, which allows
different numbers of Kraus operators, depends only on the two maps (`diamondDistGen_congr`) and is
`diamondDist` for equal numbers (`diamondDistGen_eq_diamondDist`).

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker

variable {N n : ℕ}

/-! ## Products of Pauli strings -/

/-- The group law on the labels `0, 1, 2, 3` of `1, X, Y, Z`: the label of the product of two Pauli
matrices up to a phase. -/
def pauliLabelAdd (i j : Fin 4) : Fin 4 :=
  (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) i j

/-- The labels as pairs of bits: `1 ↦ (0,0)`, `X ↦ (1,0)`, `Y ↦ (1,1)`, `Z ↦ (0,1)`. -/
def pauliBits : Fin 4 ≃ ZMod 2 × ZMod 2 where
  toFun := ![(0, 0), (1, 0), (1, 1), (0, 1)]
  invFun b := if b = (0, 0) then 0 else if b = (1, 0) then 1 else if b = (1, 1) then 2 else 3
  left_inv := by decide
  right_inv := by decide

/-- The law on labels is addition in `ℤ/2 × ℤ/2`. -/
theorem pauliBits_labelAdd :
    ∀ i j, pauliBits (pauliLabelAdd i j) = pauliBits i + pauliBits j := by decide

/-- The phase in `σᵢ σⱼ = phase • σ_{i+j}`. -/
noncomputable def pauliPhase (i j : Fin 4) : ℂ :=
  (![![1, 1, 1, 1], ![1, 1, Complex.I, -Complex.I], ![1, -Complex.I, 1, Complex.I],
    ![1, Complex.I, -Complex.I, 1]] : Fin 4 → Fin 4 → ℂ) i j

/-- The phase has modulus one. -/
theorem norm_pauliPhase (i j : Fin 4) : ‖pauliPhase i j‖ = 1 := by
  fin_cases i <;> fin_cases j <;> simp [pauliPhase]

/-- Two Pauli matrices multiply to a phase times the Pauli matrix of the sum of the labels. -/
theorem pauliOp_mul (i j : Fin 4) :
    pauliOp i * pauliOp j = pauliPhase i j • pauliOp (pauliLabelAdd i j) := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauliOp, pauliX, pauliY, pauliZ, pauliPhase, pauliLabelAdd, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The group law on Pauli strings, site by site: `(ℤ/2 × ℤ/2)ᴺ`. -/
def pauliStringAdd (s t : Fin N → Fin 4) : Fin N → Fin 4 := fun k => pauliLabelAdd (s k) (t k)

/-- The identity string is neutral. -/
theorem pauliStringAdd_zero (s : Fin N → Fin 4) : pauliStringAdd s (fun _ => 0) = s := by
  funext k
  exact (by decide : ∀ i, pauliLabelAdd i 0 = i) (s k)

/-- Every string is its own inverse: `s + (s + t) = t`. -/
theorem pauliStringAdd_add_cancel (s t : Fin N → Fin 4) :
    pauliStringAdd s (pauliStringAdd s t) = t := by
  funext k
  exact (by decide : ∀ i j, pauliLabelAdd i (pauliLabelAdd i j) = j) (s k) (t k)

/-- Scalars come out of a tensor product of one-site operators. -/
theorem siteTensor_smul {d : ℕ} (c : Fin N → ℂ) (A : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    siteTensor (fun k => c k • A k) = (∏ k, c k) • siteTensor A := by
  ext x y
  simp only [siteTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- **Two Pauli strings multiply to a phase times the string of the sum.** -/
theorem pauliString_mul (s t : Fin N → Fin 4) :
    pauliString s * pauliString t
      = (∏ k, pauliPhase (s k) (t k)) • pauliString (pauliStringAdd s t) := by
  unfold pauliString
  rw [reindex_mul_eq, siteTensor_mul]
  simp only [pauliOp_mul]
  rw [siteTensor_smul]
  rfl

/-- The phase of a product of two strings has modulus one. -/
theorem norm_prod_pauliPhase (s t : Fin N → Fin 4) : ‖∏ k, pauliPhase (s k) (t k)‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun k _ => norm_pauliPhase _ _

/-- The string with all labels `0` is the identity matrix. -/
theorem pauliString_zeroLabel : pauliString (fun _ : Fin N => 0) = 1 := by
  unfold pauliString
  rw [show (fun _ : Fin N => pauliOp 0) = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl,
    siteTensor_one, reindex_one_eq]

/-- A phase drops out of a conjugation. -/
theorem phase_smul_conj {ι : Type*} [Fintype ι] {c : ℂ} (hc : ‖c‖ = 1) (A ρ : Matrix ι ι ℂ) :
    (c • A) * ρ * (c • A)ᴴ = A * ρ * Aᴴ := by
  have h : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h,
    one_smul]

/-! ## The law of a composition -/

/-- A probability law on the Pauli strings. -/
structure IsPauliLaw (p : (Fin N → Fin 4) → ℝ) : Prop where
  /-- The weights are nonnegative. -/
  nonneg : ∀ s, 0 ≤ p s
  /-- The weights sum to one. -/
  sum_eq_one : ∑ s, p s = 1

/-- The convolution `(p ∗ q)(u) = ∑ₛ p(s) q(s + u)`. In `(ℤ/2 × ℤ/2)ᴺ` the difference `u − s` is
`s + u`. -/
noncomputable def pauliConv (p q : (Fin N → Fin 4) → ℝ) : (Fin N → Fin 4) → ℝ :=
  fun u => ∑ s, p s * q (pauliStringAdd s u)

/-- Sums over strings are invariant under adding a fixed string. -/
theorem sum_pauliStringAdd {M : Type*} [AddCommMonoid M] (s : Fin N → Fin 4)
    (f : (Fin N → Fin 4) → M) : ∑ u, f (pauliStringAdd s u) = ∑ u, f u :=
  Equiv.sum_comp (Function.Involutive.toPerm _ (pauliStringAdd_add_cancel s)) f

/-- The convolution of two laws is a law. -/
theorem IsPauliLaw.conv {p q : (Fin N → Fin 4) → ℝ} (hp : IsPauliLaw p) (hq : IsPauliLaw q) :
    IsPauliLaw (pauliConv p q) := by
  refine ⟨fun u => Finset.sum_nonneg fun s _ => mul_nonneg (hp.nonneg _) (hq.nonneg _), ?_⟩
  unfold pauliConv
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_pauliStringAdd, hq.sum_eq_one, mul_one, hp.sum_eq_one]

/-- **The composition of two Pauli channels with laws `p` and `q` is the Pauli channel with law
`p ∗ q`.** -/
theorem krausMap_pauliStringKraus_comp {p q : (Fin N → Fin 4) → ℝ} (hp : ∀ s, 0 ≤ p s)
    (hq : ∀ s, 0 ≤ q s) (ρ : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) :
    krausMap (pauliStringKraus N p) (krausMap (pauliStringKraus N q) ρ)
      = krausMap (pauliStringKraus N (pauliConv p q)) ρ := by
  have hpq : ∀ u, 0 ≤ pauliConv p q u := fun u =>
    Finset.sum_nonneg fun s _ => mul_nonneg (hp _) (hq _)
  rw [krausMap_pauliStringKraus hp, krausMap_pauliStringKraus hq, krausMap_pauliStringKraus hpq]
  have hterm : ∀ s t, pauliString s * (pauliString t * ρ * (pauliString t)ᴴ) * (pauliString s)ᴴ
      = pauliString (pauliStringAdd s t) * ρ * (pauliString (pauliStringAdd s t))ᴴ := by
    intro s t
    rw [← phase_smul_conj (norm_prod_pauliPhase s t) (pauliString (pauliStringAdd s t)) ρ,
      ← pauliString_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [pauliConv, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← sum_pauliStringAdd s, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hterm, pauliStringAdd_add_cancel, smul_smul]

/-- The error of a Pauli law: one minus the weight of the identity string. By
`diamondDistGen_pauliStringKraus_id` this is the diamond distance of the channel to the identity. -/
def pauliError (p : (Fin N → Fin 4) → ℝ) : ℝ := 1 - p fun _ => 0

/-- The weight of the identity in a composition is `∑ₛ p(s) q(s)`. -/
theorem pauliConv_zeroLabel (p q : (Fin N → Fin 4) → ℝ) :
    pauliConv p q (fun _ => 0) = ∑ s, p s * q s := by
  simp only [pauliConv, pauliStringAdd_zero]

/-- **Two steps:** `ε₁ + ε₂ − 2ε₁ε₂ ≤ ε ≤ ε₁ + ε₂ − ε₁ε₂`, without a condition on the sizes. -/
theorem pauliError_conv_mem_Icc {p q : (Fin N → Fin 4) → ℝ} (hp : IsPauliLaw p)
    (hq : IsPauliLaw q) :
    pauliError (pauliConv p q)
      ∈ Set.Icc (pauliError p + pauliError q - 2 * pauliError p * pauliError q)
        (pauliError p + pauliError q - pauliError p * pauliError q) := by
  set z : Fin N → Fin 4 := fun _ => 0 with hz
  have hsplit := Finset.add_sum_erase Finset.univ (fun s => p s * q s) (Finset.mem_univ z)
  have hps := Finset.add_sum_erase Finset.univ p (Finset.mem_univ z)
  have hqs := Finset.add_sum_erase Finset.univ q (Finset.mem_univ z)
  rw [hp.sum_eq_one] at hps
  rw [hq.sum_eq_one] at hqs
  have h0 : 0 ≤ ∑ s ∈ Finset.univ.erase z, p s * q s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hp.nonneg _) (hq.nonneg _)
  have h1 : ∑ s ∈ Finset.univ.erase z, p s * q s ≤ (1 - p z) * (1 - q z) := by
    rw [← eq_sub_of_add_eq' hps, Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (hp.nonneg s)
    rw [← eq_sub_of_add_eq' hqs]
    exact Finset.single_le_sum (fun s _ => hq.nonneg s) hs
  have hw := pauliConv_zeroLabel p q
  rw [← hz, ← hsplit] at hw
  simp only [pauliError, ← hz, hw, Set.mem_Icc]
  constructor <;> nlinarith

/-! ## The diamond distance: dependence on the map, unitary invariance, value -/

/-- A fixed channel applied first does not increase the distance. This generalises
`diamondDist_composeKraus_right` to different numbers of Kraus operators. -/
theorem diamondDistGen_composeKraus_right_le {a b c : ℕ} (K : Fin a → Matrix (Fin n) (Fin n) ℂ)
    (L : Fin b → Matrix (Fin n) (Fin n) ℂ) {V : Fin c → Matrix (Fin n) (Fin n) ℂ}
    (hV : IsKrausChannel V) :
    diamondDistGen (composeKraus K V) (composeKraus L V) ≤ diamondDistGen K L := by
  refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
  · rintro d ⟨ρ, hρ, rfl⟩
    rw [tensorKraus_composeKraus, tensorKraus_composeKraus, krausMap_composeKraus,
      krausMap_composeKraus]
    exact le_diamondDistGen K L (krausMap_isDensityOperator (isKrausChannel_tensorKraus hV) hρ)
  · rintro d ⟨ρ, _, rfl⟩
    exact traceDist_nonneg _ _

/-- The unitary channel is `ρ ↦ U ρ Uᴴ`. -/
theorem krausMap_unitaryKraus (U ρ : Matrix (Fin n) (Fin n) ℂ) :
    krausMap (unitaryKraus U) ρ = U * ρ * Uᴴ := by
  simp [krausMap, unitaryKraus]

/-- **The same unitary before both channels leaves the distance unchanged.** -/
theorem diamondDistGen_comp_unitary {a b : ℕ} (K : Fin a → Matrix (Fin n) (Fin n) ℂ)
    (L : Fin b → Matrix (Fin n) (Fin n) ℂ) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    diamondDistGen (composeKraus K (unitaryKraus U)) (composeKraus L (unitaryKraus U))
      = diamondDistGen K L := by
  have hU2 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hUH : Uᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hU2]
  refine le_antisymm
    (diamondDistGen_composeKraus_right_le K L (isKrausChannel_unitaryKraus hU)) ?_
  have hback : ∀ {m : ℕ} (M : Fin m → Matrix (Fin n) (Fin n) ℂ),
      krausMap M = krausMap (composeKraus (composeKraus M (unitaryKraus U)) (unitaryKraus Uᴴ)) := by
    intro m M
    funext ρ
    rw [krausMap_composeKraus, krausMap_composeKraus, krausMap_unitaryKraus,
      krausMap_unitaryKraus, Matrix.conjTranspose_conjTranspose,
      show U * (Uᴴ * ρ * U) * Uᴴ = (U * Uᴴ) * ρ * (U * Uᴴ) by simp only [Matrix.mul_assoc], hU2,
      Matrix.one_mul, Matrix.mul_one]
  rw [diamondDistGen_congr (hback K) (hback L)]
  exact diamondDistGen_composeKraus_right_le _ _ (isKrausChannel_unitaryKraus hUH)

/-- **The same unitary after both channels leaves the distance unchanged.** -/
theorem diamondDistGen_unitary_comp {a b : ℕ} (K : Fin a → Matrix (Fin n) (Fin n) ℂ)
    (L : Fin b → Matrix (Fin n) (Fin n) ℂ) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    diamondDistGen (composeKraus (unitaryKraus U) K) (composeKraus (unitaryKraus U) L)
      = diamondDistGen K L := by
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hW := kronecker_one_unitary hU'
  have hpt : ∀ ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ,
      traceDist (krausMap (tensorKraus (composeKraus (unitaryKraus U) K)) ρ)
          (krausMap (tensorKraus (composeKraus (unitaryKraus U) L)) ρ)
        = traceDist (krausMap (tensorKraus K) ρ) (krausMap (tensorKraus L) ρ) := by
    intro ρ
    rw [tensorKraus_composeKraus, tensorKraus_composeKraus, krausMap_composeKraus,
      krausMap_composeKraus, krausMap_tensorKraus_unitaryKraus, krausMap_tensorKraus_unitaryKraus]
    unfold traceDist
    rw [← Matrix.sub_mul, ← Matrix.mul_sub,
      traceNorm_mul_unitary (by rw [Matrix.conjTranspose_conjTranspose]; exact hW),
      traceNorm_unitary_mul hW]
  unfold diamondDistGen
  simp only [hpt]

/-- **The diamond distance of a Pauli channel to the identity is its error `1 − p(1)`.** -/
theorem diamondDistGen_pauliStringKraus_id {p : (Fin N → Fin 4) → ℝ} (hp : IsPauliLaw p) :
    diamondDistGen (pauliStringKraus N p)
      (unitaryKraus (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)) = pauliError p := by
  have h := diamondDist_errorBasisKraus_eq_of_pair (pauliStringUEB N)
    (p := fun i => p (pauliIdx N i)) (fun i => hp.nonneg _)
    (by rw [(pauliIdx N).sum_comp p]; exact hp.sum_eq_one)
  rw [← diamondDistGen_eq_diamondDist, pauliIdx_zero] at h
  rw [pauliError, ← h]
  refine diamondDistGen_congr rfl ?_
  funext ρ
  rw [krausMap_unitaryKraus, krausMap_idKrausPad]
  simp

/-! ## Chains of steps -/

/-- One step of a chain: a Kraus family with its number of operators. -/
abbrev KrausStep (n : ℕ) : Type := Σ m : ℕ, Fin m → Matrix (Fin n) (Fin n) ℂ

/-- The number of Kraus operators of a chain. -/
def chainCount : List (KrausStep n) → ℕ
  | [] => 1
  | K :: l => chainCount l * K.1

/-- The chain of the steps of a list, the head of the list acting first. The empty chain is the
identity channel. -/
noncomputable def chainKraus : (l : List (KrausStep n)) →
    Fin (chainCount l) → Matrix (Fin n) (Fin n) ℂ
  | [] => unitaryKraus 1
  | K :: l => composeKraus (chainKraus l) K.2

/-- The empty chain does nothing. -/
theorem krausMap_chainKraus_nil (ρ : Matrix (Fin n) (Fin n) ℂ) :
    krausMap (chainKraus []) ρ = ρ :=
  (krausMap_unitaryKraus 1 ρ).trans (by simp)

/-- The head of the list acts first. -/
theorem krausMap_chainKraus_cons (K : KrausStep n) (l : List (KrausStep n))
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    krausMap (chainKraus (K :: l)) ρ = krausMap (chainKraus l) (krausMap K.2 ρ) :=
  krausMap_composeKraus (chainKraus l) K.2 ρ

/-- Steps with the same maps give chains with the same map. -/
theorem krausMap_chainKraus_map_congr {α : Type*} {f g : α → KrausStep n} {l : List α}
    (h : ∀ x ∈ l, krausMap (f x).2 = krausMap (g x).2) :
    krausMap (chainKraus (l.map f)) = krausMap (chainKraus (l.map g)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    funext ρ
    rw [List.map_cons, List.map_cons, krausMap_chainKraus_cons, krausMap_chainKraus_cons,
      h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The law of a chain of Pauli channels: the iterated convolution of the laws of its steps. -/
noncomputable def pauliChainLaw : List ((Fin N → Fin 4) → ℝ) → (Fin N → Fin 4) → ℝ
  | [] => fun s => if s = fun _ => 0 then 1 else 0
  | p :: l => pauliConv (pauliChainLaw l) p

/-- The law of a chain is a law. -/
theorem isPauliLaw_pauliChainLaw {l : List ((Fin N → Fin 4) → ℝ)} (hl : ∀ p ∈ l, IsPauliLaw p) :
    IsPauliLaw (pauliChainLaw l) := by
  induction l with
  | nil => exact ⟨fun s => by unfold pauliChainLaw; split_ifs <;> norm_num, by simp [pauliChainLaw]⟩
  | cons p l ih =>
    exact (ih fun q hq => hl q (List.mem_cons_of_mem _ hq)).conv (hl p List.mem_cons_self)

/-- The point mass at the identity string gives the identity channel. -/
theorem krausMap_pauliStringKraus_point (ρ : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) :
    krausMap (pauliStringKraus N fun s => if s = fun _ => 0 then 1 else 0) ρ = ρ := by
  rw [krausMap_pauliStringKraus fun s => by split_ifs <;> norm_num,
    Finset.sum_eq_single (fun _ => 0) (fun s _ hs => by simp [hs]) (by simp)]
  simp [pauliString_zeroLabel]

/-- A chain of Pauli channels is the Pauli channel whose law is the convolution of the laws. -/
theorem krausMap_pauliChain {l : List ((Fin N → Fin 4) → ℝ)} (hl : ∀ p ∈ l, IsPauliLaw p)
    (ρ : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) :
    krausMap (chainKraus (l.map fun p => ⟨_, pauliStringKraus N p⟩)) ρ
      = krausMap (pauliStringKraus N (pauliChainLaw l)) ρ := by
  induction l generalizing ρ with
  | nil =>
    rw [List.map_nil, krausMap_chainKraus_nil]
    exact (krausMap_pauliStringKraus_point ρ).symm
  | cons p l ih =>
    have hl' : ∀ q ∈ l, IsPauliLaw q := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, krausMap_chainKraus_cons, ih hl', pauliChainLaw]
    exact krausMap_pauliStringKraus_comp (isPauliLaw_pauliChainLaw hl').nonneg
      (hl p List.mem_cons_self).nonneg ρ

/-- **The diamond distance of a chain of Pauli channels to the identity, exactly:** one minus the
weight of the identity in the convolution of the laws. -/
theorem diamondDistGen_pauliChain_eq {l : List ((Fin N → Fin 4) → ℝ)}
    (hl : ∀ p ∈ l, IsPauliLaw p) :
    diamondDistGen (chainKraus (l.map fun p => ⟨_, pauliStringKraus N p⟩)) (unitaryKraus 1)
      = pauliError (pauliChainLaw l) := by
  rw [← diamondDistGen_pauliStringKraus_id (isPauliLaw_pauliChainLaw hl)]
  exact diamondDistGen_congr (funext fun ρ => krausMap_pauliChain hl ρ) rfl

/-- The upper bound passes through one more step. -/
theorem pauliError_conv_le_of_le {r q : (Fin N → Fin 4) → ℝ} (hr : IsPauliLaw r)
    (hq : IsPauliLaw q) {P : ℝ} (h : pauliError r ≤ 1 - P) :
    pauliError (pauliConv r q) ≤ 1 - (1 - pauliError q) * P := by
  have h1 := (pauliError_conv_mem_Icc hr hq).2
  have h2 : 0 ≤ 1 - pauliError q := by
    have := hq.nonneg fun _ => 0
    unfold pauliError
    linarith
  nlinarith

/-- The lower bound passes through one more step of error at most `1/2`. -/
theorem le_pauliError_conv_of_le {r q : (Fin N → Fin 4) → ℝ} (hr : IsPauliLaw r)
    (hq : IsPauliLaw q) (hq2 : pauliError q ≤ 1 / 2) {P : ℝ} (h : (1 - P) / 2 ≤ pauliError r) :
    (1 - (1 - 2 * pauliError q) * P) / 2 ≤ pauliError (pauliConv r q) := by
  have h1 := (pauliError_conv_mem_Icc hr hq).1
  nlinarith

/-- The empty chain has error zero. -/
theorem pauliError_pauliChainLaw_nil :
    pauliError (pauliChainLaw ([] : List ((Fin N → Fin 4) → ℝ))) = 0 := by
  simp [pauliError, pauliChainLaw]

/-- **Upper bound for a chain of Pauli channels:** the distance to the identity is at most
`1 − ∏ⱼ (1 − εⱼ)`. -/
theorem diamondDistGen_pauliChain_le {l : List ((Fin N → Fin 4) → ℝ)}
    (hl : ∀ p ∈ l, IsPauliLaw p) :
    diamondDistGen (chainKraus (l.map fun p => ⟨_, pauliStringKraus N p⟩)) (unitaryKraus 1)
      ≤ 1 - (l.map fun p => 1 - pauliError p).prod := by
  rw [diamondDistGen_pauliChain_eq hl]
  induction l with
  | nil => simp [pauliError_pauliChainLaw_nil]
  | cons p l ih =>
    have hl' : ∀ q ∈ l, IsPauliLaw q := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, List.prod_cons]
    exact pauliError_conv_le_of_le (isPauliLaw_pauliChainLaw hl') (hl p List.mem_cons_self) (ih hl')

/-- **Lower bound for a chain of Pauli channels:** if every step has error at most `1/2`, the
distance to the identity is at least `(1 − ∏ⱼ (1 − 2εⱼ))/2`. -/
theorem le_diamondDistGen_pauliChain {l : List ((Fin N → Fin 4) → ℝ)}
    (hl : ∀ p ∈ l, IsPauliLaw p) (hhalf : ∀ p ∈ l, pauliError p ≤ 1 / 2) :
    (1 - (l.map fun p => 1 - 2 * pauliError p).prod) / 2
      ≤ diamondDistGen (chainKraus (l.map fun p => ⟨_, pauliStringKraus N p⟩))
          (unitaryKraus 1) := by
  rw [diamondDistGen_pauliChain_eq hl]
  induction l with
  | nil => simp [pauliError_pauliChainLaw_nil]
  | cons p l ih =>
    have hl' : ∀ q ∈ l, IsPauliLaw q := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, List.prod_cons]
    exact le_pauliError_conv_of_le (isPauliLaw_pauliChainLaw hl') (hl p List.mem_cons_self)
      (hhalf p List.mem_cons_self) (ih hl' fun q hq => hhalf q (List.mem_cons_of_mem _ hq))

/-! ## Clifford unitaries -/

/-- **Clifford unitary on `N` qubits:** conjugation maps every Pauli string to a phase times a
Pauli string. -/
structure IsClifford (U : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) : Prop where
  /-- The matrix is unitary. -/
  unitary : U ∈ Matrix.unitaryGroup (Fin (2 ^ N)) ℂ
  /-- Pauli strings go to phases times Pauli strings. -/
  conj : ∀ s : Fin N → Fin 4, ∃ (t : Fin N → Fin 4) (c : ℂ), ‖c‖ = 1 ∧
    U * pauliString s * Uᴴ = c • pauliString t

/-- The identity matrix is Clifford. -/
theorem IsClifford.one : IsClifford (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) :=
  ⟨one_mem _, fun s => ⟨s, 1, norm_one, by simp⟩⟩

/-- The product of two Clifford unitaries is Clifford. -/
theorem IsClifford.mul {U V : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hU : IsClifford U)
    (hV : IsClifford V) : IsClifford (U * V) := by
  refine ⟨mul_mem hU.unitary hV.unitary, fun s => ?_⟩
  obtain ⟨t, c, hc, h⟩ := hV.conj s
  obtain ⟨t', c', hc', h'⟩ := hU.conj t
  refine ⟨t', c * c', by rw [norm_mul, hc, hc', one_mul], ?_⟩
  rw [Matrix.conjTranspose_mul, show U * V * pauliString s * (Vᴴ * Uᴴ)
    = U * (V * pauliString s * Vᴴ) * Uᴴ by simp only [Matrix.mul_assoc], h, Matrix.mul_smul,
    Matrix.smul_mul, h', smul_smul]

/-- The strings are permuted, and the identity string is fixed. -/
theorem IsClifford.exists_perm {U : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hU : IsClifford U) :
    ∃ π : Equiv.Perm (Fin N → Fin 4), π (fun _ => 0) = (fun _ => 0) ∧
      ∀ s, ∃ c : ℂ, ‖c‖ = 1 ∧ U * pauliString s * Uᴴ = c • pauliString (π s) := by
  choose t c hc h using hU.conj
  have hU1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.unitary
  have hU2 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU.unitary
  have hc0 : ∀ s, c s ≠ 0 := fun s hs => by simpa [hs] using hc s
  have hdim : ((2 ^ N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by norm_num) N).ne'
  have htr : ∀ A B : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ,
      ((U * A * Uᴴ)ᴴ * (U * B * Uᴴ)).trace = (Aᴴ * B).trace := by
    intro A B
    rw [show (U * A * Uᴴ)ᴴ * (U * B * Uᴴ) = U * (Aᴴ * (Uᴴ * U) * B) * Uᴴ by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc],
      Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.mul_one]
  have hinj : Function.Injective t := by
    intro s s' hs
    by_contra hne
    have h2 := htr (pauliString s) (pauliString s')
    rw [h s, h s', hs, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, pauliString_trace_orthonormal, ite_eq_left rfl,
      pauliString_trace_orthonormal, ite_eq_right hne, smul_eq_mul, smul_eq_mul] at h2
    exact mul_ne_zero (star_ne_zero.mpr (hc0 s)) (mul_ne_zero (hc0 s') hdim) h2
  refine ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp hinj), ?_,
    fun s => ⟨c s, hc s, h s⟩⟩
  show t (fun _ => 0) = fun _ => 0
  by_contra hne
  have h0 := h fun _ => 0
  rw [pauliString_zeroLabel, Matrix.mul_one, hU2, ← pauliString_zeroLabel] at h0
  have h2 := pauliString_trace_orthonormal (N := N) (fun _ => 0) (fun _ => 0)
  rw [ite_eq_left rfl] at h2
  nth_rewrite 2 [h0] at h2
  rw [Matrix.mul_smul, Matrix.trace_smul, pauliString_trace_orthonormal,
    ite_eq_right (Ne.symm hne), smul_zero] at h2
  exact hdim h2.symm

/-- Permuting the strings keeps a law a law. -/
theorem IsPauliLaw.comp_perm {p : (Fin N → Fin 4) → ℝ} (hp : IsPauliLaw p)
    (π : Equiv.Perm (Fin N → Fin 4)) : IsPauliLaw fun s => p (π s) :=
  ⟨fun s => hp.nonneg _, by rw [Equiv.sum_comp π p]; exact hp.sum_eq_one⟩

/-- If `U P Uᴴ` is a phase times `Q`, then `U (P ρ Pᴴ) Uᴴ = Q (U ρ Uᴴ) Qᴴ`. -/
theorem conj_conj_of_phase {ι : Type*} [Fintype ι] [DecidableEq ι] {U P Q : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) {c : ℂ} (hc : ‖c‖ = 1) (h : U * P * Uᴴ = c • Q) (ρ : Matrix ι ι ℂ) :
    U * (P * ρ * Pᴴ) * Uᴴ = Q * (U * ρ * Uᴴ) * Qᴴ := by
  have h1 : U * P * Uᴴ * (U * ρ * Uᴴ) * (U * P * Uᴴ)ᴴ
      = U * P * (Uᴴ * U) * ρ * (Uᴴ * U) * Pᴴ * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h, phase_smul_conj hc, hU] at h1
  rw [h1]
  simp only [Matrix.mul_assoc, Matrix.one_mul]

/-- **A Clifford unitary permutes the law of a Pauli channel and fixes the weight of the
identity:** `U ∘ 𝒫_p = 𝒫_{p ∘ π⁻¹} ∘ U` with a permutation `π` of the strings that fixes the
identity string and does not depend on `p`. -/
theorem IsClifford.exists_perm_krausMap {U : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ}
    (hU : IsClifford U) :
    ∃ π : Equiv.Perm (Fin N → Fin 4), π (fun _ => 0) = (fun _ => 0) ∧
      ∀ p : (Fin N → Fin 4) → ℝ, (∀ s, 0 ≤ p s) → ∀ ρ,
        U * krausMap (pauliStringKraus N p) ρ * Uᴴ
          = krausMap (pauliStringKraus N fun s => p (π.symm s)) (U * ρ * Uᴴ) := by
  obtain ⟨π, h0, hπ⟩ := hU.exists_perm
  have hU1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.unitary
  refine ⟨π, h0, fun p hp ρ => ?_⟩
  rw [krausMap_pauliStringKraus hp, krausMap_pauliStringKraus fun s => hp _,
    ← Equiv.sum_comp π fun s => (p (π.symm s) : ℂ) •
      (pauliString s * (U * ρ * Uᴴ) * (pauliString s)ᴴ), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨c, hc, h⟩ := hπ s
  rw [Equiv.symm_apply_apply, Matrix.mul_smul, Matrix.smul_mul, conj_conj_of_phase hU1 hc h]

/-! ## Clifford circuits with Pauli noise after every gate -/

/-- A gate of a noisy circuit: the unitary and the law of the Pauli noise that follows it. -/
abbrev NoisyPauliGate (N : ℕ) : Type :=
  Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ × ((Fin N → Fin 4) → ℝ)

/-- The step `𝒫 ∘ U` of a noisy gate. -/
noncomputable def noisyGateStep (g : NoisyPauliGate N) : KrausStep (2 ^ N) :=
  ⟨_, composeKraus (pauliStringKraus N g.2) (unitaryKraus g.1)⟩

/-- The ideal unitary `U_n ⋯ U₁` of a circuit `U₁, …, U_n`, the head of the list acting first. -/
noncomputable def idealUnitary : List (NoisyPauliGate N) → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ
  | [] => 1
  | g :: l => idealUnitary l * g.1

/-- The ideal unitary of a circuit of Clifford gates is Clifford. -/
theorem isClifford_idealUnitary {l : List (NoisyPauliGate N)} (hl : ∀ g ∈ l, IsClifford g.1) :
    IsClifford (idealUnitary l) := by
  induction l with
  | nil => exact IsClifford.one
  | cons g l ih =>
    exact (ih fun q hq => hl q (List.mem_cons_of_mem _ hq)).mul (hl g List.mem_cons_self)

/-- All the noise of a Clifford circuit can be moved to the end: the circuit is the ideal unitary
followed by one Pauli channel, whose error obeys both product bounds. -/
theorem exists_pauliLaw_noisyCircuit {l : List (NoisyPauliGate N)}
    (hU : ∀ g ∈ l, IsClifford g.1) (hp : ∀ g ∈ l, IsPauliLaw g.2) :
    ∃ r : (Fin N → Fin 4) → ℝ, IsPauliLaw r ∧
      (∀ ρ, krausMap (chainKraus (l.map noisyGateStep)) ρ
        = krausMap (pauliStringKraus N r) (idealUnitary l * ρ * (idealUnitary l)ᴴ)) ∧
      pauliError r ≤ 1 - (l.map fun g => 1 - pauliError g.2).prod ∧
      ((∀ g ∈ l, pauliError g.2 ≤ 1 / 2) →
        (1 - (l.map fun g => 1 - 2 * pauliError g.2).prod) / 2 ≤ pauliError r) := by
  induction l with
  | nil =>
    refine ⟨pauliChainLaw [], isPauliLaw_pauliChainLaw (by simp), fun ρ => ?_, ?_, fun _ => ?_⟩
    · rw [List.map_nil, krausMap_chainKraus_nil]
      refine Eq.trans ?_ (krausMap_pauliStringKraus_point _).symm
      simp [idealUnitary]
    · simp [pauliError_pauliChainLaw_nil]
    · simp [pauliError_pauliChainLaw_nil]
  | cons g l ih =>
    have hU' : ∀ q ∈ l, IsClifford q.1 := fun q hq => hU q (List.mem_cons_of_mem _ hq)
    have hg := hp g List.mem_cons_self
    obtain ⟨r, hr, hmap, hup, hlow⟩ := ih hU' fun q hq => hp q (List.mem_cons_of_mem _ hq)
    obtain ⟨π, h0, hπ⟩ := (isClifford_idealUnitary hU').exists_perm_krausMap
    have hq := hg.comp_perm π.symm
    have he : pauliError (fun s => g.2 (π.symm s)) = pauliError g.2 := by
      change 1 - g.2 (π.symm fun _ => 0) = 1 - g.2 fun _ => 0
      rw [(Equiv.symm_apply_eq π).mpr h0.symm]
    refine ⟨pauliConv r fun s => g.2 (π.symm s), hr.conv hq, fun ρ => ?_, ?_, fun hhalf => ?_⟩
    · rw [List.map_cons, krausMap_chainKraus_cons, hmap, noisyGateStep, krausMap_composeKraus,
        krausMap_unitaryKraus, hπ _ hg.nonneg, krausMap_pauliStringKraus_comp hr.nonneg hq.nonneg,
        idealUnitary, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    · rw [List.map_cons, List.prod_cons, ← he]
      exact pauliError_conv_le_of_le hr hq hup
    · rw [List.map_cons, List.prod_cons, ← he]
      exact le_pauliError_conv_of_le hr hq (he.trans_le (hhalf g List.mem_cons_self))
        (hlow fun q hq => hhalf q (List.mem_cons_of_mem _ hq))

/-- A unitary followed by a Pauli channel is at distance `1 − p(1)` from the unitary. -/
theorem diamondDistGen_eq_pauliError_of_map {m : ℕ}
    {K : Fin m → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} {V : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ N)) ℂ) {r : (Fin N → Fin 4) → ℝ} (hr : IsPauliLaw r)
    (h : ∀ ρ, krausMap K ρ = krausMap (pauliStringKraus N r) (V * ρ * Vᴴ)) :
    diamondDistGen K (unitaryKraus V) = pauliError r := by
  have hcomp : diamondDistGen K (unitaryKraus V)
      = diamondDistGen (composeKraus (pauliStringKraus N r) (unitaryKraus V))
          (composeKraus (unitaryKraus 1) (unitaryKraus V)) := by
    refine diamondDistGen_congr (funext fun ρ => ?_) (funext fun ρ => ?_)
    · rw [h, krausMap_composeKraus, krausMap_unitaryKraus]
    · rw [krausMap_composeKraus, krausMap_unitaryKraus, krausMap_unitaryKraus,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [hcomp, diamondDistGen_comp_unitary _ _ hV, diamondDistGen_pauliStringKraus_id hr]

/-- **Upper bound for a Clifford circuit with Pauli noise after every gate:** the noisy circuit
`𝒫_n ∘ U_n ∘ ⋯ ∘ 𝒫₁ ∘ U₁` is at distance at most `1 − ∏ⱼ (1 − εⱼ)` from the ideal unitary
`U_n ⋯ U₁`. -/
theorem diamondDistGen_noisyCircuit_le {l : List (NoisyPauliGate N)}
    (hU : ∀ g ∈ l, IsClifford g.1) (hp : ∀ g ∈ l, IsPauliLaw g.2) :
    diamondDistGen (chainKraus (l.map noisyGateStep)) (unitaryKraus (idealUnitary l))
      ≤ 1 - (l.map fun g => 1 - pauliError g.2).prod := by
  obtain ⟨r, hr, hmap, hup, -⟩ := exists_pauliLaw_noisyCircuit hU hp
  rwa [diamondDistGen_eq_pauliError_of_map (isClifford_idealUnitary hU).unitary hr hmap]

/-- **Lower bound for a Clifford circuit with Pauli noise after every gate:** if every noise step
has error at most `1/2`, the noisy circuit is at distance at least `(1 − ∏ⱼ (1 − 2εⱼ))/2` from the
ideal unitary. -/
theorem le_diamondDistGen_noisyCircuit {l : List (NoisyPauliGate N)}
    (hU : ∀ g ∈ l, IsClifford g.1) (hp : ∀ g ∈ l, IsPauliLaw g.2)
    (hhalf : ∀ g ∈ l, pauliError g.2 ≤ 1 / 2) :
    (1 - (l.map fun g => 1 - 2 * pauliError g.2).prod) / 2
      ≤ diamondDistGen (chainKraus (l.map noisyGateStep)) (unitaryKraus (idealUnitary l)) := by
  obtain ⟨r, hr, hmap, -, hlow⟩ := exists_pauliLaw_noisyCircuit hU hp
  rw [diamondDistGen_eq_pauliError_of_map (isClifford_idealUnitary hU).unitary hr hmap]
  exact hlow hhalf

/-! ## `H`, `S` and `CNOT` on chosen qubits -/

/-- The one-qubit gate `A` on qubit `k` of `N`, the identity on the others. -/
noncomputable def siteGate (k : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv
    (siteTensor fun j => if j = k then A else 1)

/-- A one-qubit unitary that maps each Pauli matrix to a phase times a Pauli matrix is a Clifford
unitary on any qubit of `N`. -/
theorem isClifford_siteGate (k : Fin N) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : Aᴴ * A = 1)
    (h : ∀ i, ∃ (j : Fin 4) (c : ℂ), ‖c‖ = 1 ∧ A * pauliOp i * Aᴴ = c • pauliOp j) :
    IsClifford (siteGate k A) := by
  refine ⟨?_, fun s => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    unfold siteGate
    rw [reindex_conjTranspose_eq, reindex_mul_eq, siteTensor_conjTranspose, siteTensor_mul,
      ← reindex_one_eq finFunctionFinEquiv, ← siteTensor_one]
    congr 2
    funext j
    split_ifs
    · exact hA
    · simp
  · obtain ⟨t, c, hc, ht⟩ := h (s k)
    refine ⟨fun j => if j = k then t else s j, ∏ j : Fin N, if j = k then c else 1, ?_, ?_⟩
    · rw [norm_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      split_ifs
      · exact hc
      · exact norm_one
    · unfold siteGate pauliString
      rw [reindex_conjTranspose_eq, reindex_mul_eq, reindex_mul_eq, siteTensor_conjTranspose,
        siteTensor_mul, siteTensor_mul,
        show (fun j => (if j = k then A else 1) * pauliOp (s j) * (if j = k then A else 1)ᴴ)
          = fun j => (if j = k then c else 1) • pauliOp (if j = k then t else s j) from ?_,
        siteTensor_smul]
      · rfl
      · funext j
        by_cases hj : j = k
        · subst hj
          simp only [↓reduceIte]
          exact ht
        · simp [hj]

/-- The Hadamard gate `(1/√2) [[1, 1], [1, −1]]`. -/
noncomputable def hadamardGate : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![1, 1; 1, -1]

/-- Conjugation by the Hadamard gate without square roots. -/
theorem hadamardGate_conj (B : Matrix (Fin 2) (Fin 2) ℂ) :
    hadamardGate * B * hadamardGateᴴ
      = (1 / 2 : ℂ) • (!![1, 1; 1, -1] * B * !![1, 1; 1, -1]) := by
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hH : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![1, 1; 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  unfold hadamardGate
  rw [Matrix.conjTranspose_smul, hH, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs]

/-- **The Hadamard gate on any qubit is Clifford:** `X ↦ Z`, `Y ↦ −Y`, `Z ↦ X`. -/
theorem isClifford_hadamard (k : Fin N) : IsClifford (siteGate k hadamardGate) := by
  have hH : hadamardGateᴴ = hadamardGate := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hadamardGate]
  refine isClifford_siteGate k ?_ fun i => ?_
  · have h := hadamardGate_conj 1
    rw [Matrix.mul_one] at h
    rw [hH]
    nth_rewrite 2 [← hH]
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · refine ⟨(![0, 3, 2, 1] : Fin 4 → Fin 4) i, (![1, 1, -1, 1] : Fin 4 → ℂ) i, ?_, ?_⟩
    · fin_cases i <;> simp
    · rw [hadamardGate_conj]
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [pauliOp, pauliX, pauliY, pauliZ] <;> ring

/-- **The phase gate `S = diag(1, i)` on any qubit is Clifford:** `X ↦ Y`, `Y ↦ −X`, `Z ↦ Z`. -/
theorem isClifford_sGate (k : Fin N) : IsClifford (siteGate k (phaseGate Complex.I)) := by
  refine isClifford_siteGate k ?_ fun i => ?_
  · simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (phaseGate_mem_unitaryGroup Complex.norm_I)
  · refine ⟨(![0, 2, 1, 3] : Fin 4 → Fin 4) i, (![1, 1, -1, 1] : Fin 4 → ℂ) i, ?_, ?_⟩
    · fin_cases i <;> simp
    · fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [phaseGate, pauliOp, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.diagonal_apply]

/-- The action of `CNOT` with control `a` and target `b` on bit configurations. -/
def cnotFlip (a b : Fin N) (x : Fin N → Fin 2) : Fin N → Fin 2 :=
  Function.update x b (x a + x b)

/-- The `CNOT` gate with control qubit `a` and target qubit `b`. -/
noncomputable def cnotGate (a b : Fin N) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv
    (Matrix.of fun x y => if cnotFlip a b x = y then 1 else 0)

/-- `CNOT` is its own inverse on configurations. -/
theorem cnotFlip_cnotFlip {a b : Fin N} (hab : a ≠ b) (x : Fin N → Fin 2) :
    cnotFlip a b (cnotFlip a b x) = x := by
  funext k
  by_cases hk : k = b
  · subst hk
    simp only [cnotFlip, Function.update_self, Function.update_of_ne hab]
    exact (by decide : ∀ i j : Fin 2, i + (i + j) = j) _ _
  · simp [cnotFlip, hk]

/-- Conjugation by `CNOT` relabels rows and columns. -/
theorem cnot_conj_apply (a b : Fin N) (B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (x y : Fin N → Fin 2) :
    ((Matrix.of fun x y => if cnotFlip a b x = y then (1 : ℂ) else 0) * B
        * (Matrix.of fun x y => if cnotFlip a b x = y then (1 : ℂ) else 0)ᴴ) x y
      = B (cnotFlip a b x) (cnotFlip a b y) := by
  simp [Matrix.mul_apply, apply_ite]

/-- The sign of `CNOT (σᵢ ⊗ σⱼ) CNOT`: negative for `X ⊗ Z` and `Y ⊗ Y`. -/
def cnotPauliSign (i j : Fin 4) : ℂ := if (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 2) then -1 else 1

/-- The label on the control qubit after conjugation by `CNOT`: a `Z` part on the target is copied
to the control. -/
def cnotControlLabel (i j : Fin 4) : Fin 4 := if j = 2 ∨ j = 3 then pauliLabelAdd i 3 else i

/-- The label on the target qubit after conjugation by `CNOT`: an `X` part on the control is copied
to the target. -/
def cnotTargetLabel (i j : Fin 4) : Fin 4 := if i = 1 ∨ i = 2 then pauliLabelAdd j 1 else j

/-- The two-qubit table of `CNOT`, entry by entry. -/
theorem cnot_pauliOp_table (i j : Fin 4) : ∀ x x' y y' : Fin 2,
    pauliOp i x y * pauliOp j (x + x') (y + y')
      = cnotPauliSign i j * (pauliOp (cnotControlLabel i j) x y
          * pauliOp (cnotTargetLabel i j) x' y') := by
  fin_cases i <;> fin_cases j <;> intro x x' y y' <;>
    fin_cases x <;> fin_cases x' <;> fin_cases y <;> fin_cases y' <;>
      simp [cnotPauliSign, cnotControlLabel, cnotTargetLabel, pauliLabelAdd, pauliOp, pauliX,
        pauliY, pauliZ, Matrix.one_apply]

/-- **`CNOT` between any two distinct qubits is Clifford.** -/
theorem isClifford_cnotGate {a b : Fin N} (hab : a ≠ b) : IsClifford (cnotGate a b) := by
  have hinj : Function.Injective (cnotFlip a b) :=
    (Function.LeftInverse.injective (cnotFlip_cnotFlip hab))
  refine ⟨?_, fun s => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    unfold cnotGate
    rw [reindex_conjTranspose_eq, reindex_mul_eq, ← reindex_one_eq finFunctionFinEquiv]
    congr 1
    ext x y
    have h := cnot_conj_apply a b 1 x y
    rw [Matrix.mul_one] at h
    rw [h, Matrix.one_apply, Matrix.one_apply]
    simp only [hinj.eq_iff]
  · refine ⟨Function.update (Function.update s a (cnotControlLabel (s a) (s b))) b
      (cnotTargetLabel (s a) (s b)), cnotPauliSign (s a) (s b), ?_, ?_⟩
    · unfold cnotPauliSign
      split_ifs <;> simp
    · unfold cnotGate pauliString
      rw [reindex_conjTranspose_eq, reindex_mul_eq, reindex_mul_eq]
      refine Eq.trans (congrArg _ ?_) (rfl : Matrix.reindex finFunctionFinEquiv
        finFunctionFinEquiv (cnotPauliSign (s a) (s b) • siteTensor fun k => pauliOp
          (Function.update (Function.update s a (cnotControlLabel (s a) (s b))) b
            (cnotTargetLabel (s a) (s b)) k)) = _)
      ext x y
      rw [cnot_conj_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [siteTensor, Matrix.of_apply]
      have hsplit : ∀ g : Fin N → ℂ,
          ∏ k, g k = g a * g b * ∏ k ∈ (Finset.univ.erase a).erase b, g k := by
        intro g
        rw [← Finset.mul_prod_erase _ g (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ g (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          mul_assoc]
      rw [hsplit, hsplit]
      have hrest : ∏ k ∈ (Finset.univ.erase a).erase b,
            pauliOp (s k) (cnotFlip a b x k) (cnotFlip a b y k)
          = ∏ k ∈ (Finset.univ.erase a).erase b,
            pauliOp (Function.update (Function.update s a (cnotControlLabel (s a) (s b))) b
              (cnotTargetLabel (s a) (s b)) k) (x k) (y k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
        have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [cnotFlip, hkb, hka]
      rw [hrest, ← mul_assoc]
      congr 1
      simp only [cnotFlip, Function.update_self, Function.update_of_ne hab]
      exact cnot_pauliOp_table (s a) (s b) (x a) (x b) (y a) (y b)

/-! ## Exact values and sharpness -/

/-- The law with weight `1 − x` on the identity and `x` on the string `t`. -/
def pauliTwoPoint (t : Fin N → Fin 4) (x : ℝ) : (Fin N → Fin 4) → ℝ :=
  fun s => if s = fun _ => 0 then 1 - x else if s = t then x else 0

/-- The mean of a function under a two-point law. -/
theorem sum_pauliTwoPoint_mul {t : Fin N → Fin 4} (ht : t ≠ fun _ => 0) (x : ℝ)
    (f : (Fin N → Fin 4) → ℝ) :
    ∑ s, pauliTwoPoint t x s * f s = (1 - x) * f (fun _ => 0) + x * f t := by
  have h : ∀ s, pauliTwoPoint t x s * f s
      = (if s = fun _ => 0 then (1 - x) * f s else 0) + if s = t then x * f s else 0 := by
    intro s
    unfold pauliTwoPoint
    by_cases h0 : s = fun _ => 0
    · have hst : s ≠ t := fun h => ht (h ▸ h0)
      rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right hst, add_zero]
    · rw [ite_eq_right h0, ite_eq_right h0, zero_add]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib]
  simp

/-- A two-point law with `0 ≤ x ≤ 1` is a law. -/
theorem isPauliLaw_pauliTwoPoint {t : Fin N → Fin 4} (ht : t ≠ fun _ => 0) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ 1) : IsPauliLaw (pauliTwoPoint t x) := by
  refine ⟨fun s => ?_, ?_⟩
  · unfold pauliTwoPoint
    split_ifs <;> linarith
  · have h := sum_pauliTwoPoint_mul ht x fun _ => 1
    simpa using h

/-- Composition with a two-point law: `(r ∗ q)(u) = (1 − x) r(u) + x r(u + t)`. -/
theorem pauliConv_pauliTwoPoint (r : (Fin N → Fin 4) → ℝ) {t : Fin N → Fin 4}
    (ht : t ≠ fun _ => 0) (x : ℝ) (u : Fin N → Fin 4) :
    pauliConv r (pauliTwoPoint t x) u = (1 - x) * r u + x * r (pauliStringAdd u t) := by
  have hadd : ∀ s, pauliStringAdd (pauliStringAdd u s) u = s := by
    intro s
    funext k
    exact (by decide : ∀ i j, pauliLabelAdd (pauliLabelAdd i j) i = j) (u k) (s k)
  unfold pauliConv
  rw [← sum_pauliStringAdd u, Finset.sum_congr rfl fun s _ => by rw [hadd, mul_comm],
    sum_pauliTwoPoint_mul ht, pauliStringAdd_zero]

/-- Repeated flips with the same string stay two-point, with error `(1 − ∏ⱼ (1 − 2xⱼ))/2`. -/
theorem pauliChainLaw_pauliTwoPoint {t : Fin N → Fin 4} (ht : t ≠ fun _ => 0) (l : List ℝ) :
    pauliChainLaw (l.map (pauliTwoPoint t))
      = pauliTwoPoint t ((1 - (l.map fun x => 1 - 2 * x).prod) / 2) := by
  have htt : pauliStringAdd t t = fun _ => 0 := by
    funext k
    exact (by decide : ∀ i, pauliLabelAdd i i = 0) (t k)
  have hz : pauliStringAdd (fun _ => 0) t = t := by
    funext k
    exact (by decide : ∀ i, pauliLabelAdd 0 i = i) (t k)
  induction l with
  | nil =>
    funext s
    simp [pauliChainLaw, pauliTwoPoint]
  | cons x l ih =>
    funext u
    rw [List.map_cons, pauliChainLaw, ih, pauliConv_pauliTwoPoint _ ht, List.map_cons,
      List.prod_cons]
    by_cases h0 : u = fun _ => 0
    · subst h0
      rw [hz]
      simp only [pauliTwoPoint, ↓reduceIte, ht]
      ring
    · by_cases h1 : u = t
      · subst h1
        rw [htt]
        simp only [pauliTwoPoint, ↓reduceIte, h0]
        ring
      · have h2 : pauliStringAdd u t ≠ fun _ => 0 := by
          intro h
          refine h1 ?_
          have h3 := pauliStringAdd_add_cancel u t
          rw [h, pauliStringAdd_zero] at h3
          exact h3
        have h3 : pauliStringAdd u t ≠ t := by
          intro h
          refine h0 ?_
          funext k
          exact (by decide : ∀ i j, pauliLabelAdd i j = j → i = 0) (u k) (t k) (congrFun h k)
        simp [pauliTwoPoint, h0, h1, h2, h3]

/-- On one qubit the string channel is `ρ ↦ ∑ᵢ pᵢ σᵢ ρ σᵢᴴ`. -/
theorem krausMap_pauliStringKraus_single {p : (Fin 1 → Fin 4) → ℝ} (hp : ∀ s, 0 ≤ p s)
    (ρ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) :
    krausMap (pauliStringKraus 1 p) ρ
      = ∑ i : Fin 4, (p (fun _ => i) : ℂ) •
        ((pauliOp i : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) * ρ
          * (pauliOp i : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)ᴴ) := by
  have hop : ∀ i : Fin 4, pauliString (fun _ : Fin 1 => i)
      = (pauliOp i : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) := by
    intro i
    ext a b
    obtain ⟨x, rfl⟩ := finFunctionFinEquiv.surjective a
    obtain ⟨y, rfl⟩ := finFunctionFinEquiv.surjective b
    rw [pauliString_one]
    have hx : ∀ x : Fin 1 → Fin 2, (finFunctionFinEquiv x : Fin (2 ^ 1)) = x 0 := by
      intro x
      apply Fin.ext
      simp [finFunctionFinEquiv]
    rw [hx, hx]
  rw [krausMap_pauliStringKraus hp]
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)).symm _ _ fun i => ?_).symm
  rw [← hop]
  rfl

/-- The law of the one-qubit depolarizing channel: `1 − p` on the identity and `p/3` on each of
`X, Y, Z`. -/
noncomputable def depolarizingLaw (p : ℝ) : (Fin 1 → Fin 4) → ℝ :=
  fun s => if s = fun _ => 0 then 1 - p else p / 3

/-- The depolarizing law with `0 ≤ p ≤ 1` is a law. -/
theorem isPauliLaw_depolarizingLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsPauliLaw (depolarizingLaw p) := by
  refine ⟨fun s => ?_, ?_⟩
  · unfold depolarizingLaw
    split_ifs <;> linarith
  · rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 4)).symm, Fin.sum_univ_four]
    simp [depolarizingLaw, funext_iff]
    ring

/-- A Kraus operator `√x A` contributes `x A ρ Aᴴ`. -/
theorem sqrt_smul_conj {ι : Type*} [Fintype ι] {x : ℝ} (hx : 0 ≤ x) (A ρ : Matrix ι ι ℂ) :
    ((Real.sqrt x : ℂ) • A) * ρ * ((Real.sqrt x : ℂ) • A)ᴴ = (x : ℂ) • (A * ρ * Aᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- On one qubit the string channel is the single-qubit Pauli channel `pauliKraus`. -/
theorem krausMap_pauliStringKraus_eq_pauliKraus {p : (Fin 1 → Fin 4) → ℝ} (hp : ∀ s, 0 ≤ p s) :
    krausMap (pauliStringKraus 1 p) = krausMap
      (pauliKraus (fun i => p fun _ => i) : Fin 4 → Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) := by
  funext ρ
  rw [krausMap_pauliStringKraus_single hp]
  exact Finset.sum_congr rfl fun i _ => (sqrt_smul_conj (hp _) _ ρ).symm

/-- A nonzero label gives a one-qubit string other than the identity. -/
theorem constLabel_ne_zero {i : Fin 4} (hi : i ≠ 0) :
    (fun _ : Fin 1 => i) ≠ fun _ => 0 := fun h => hi (congrFun h 0)

/-- The library's dephasing channel is the Pauli channel with weight `γ` on `Z`. -/
theorem krausMap_pauliTwoPoint_Z {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    krausMap (pauliStringKraus 1 (pauliTwoPoint (fun _ => 3) γ))
      = krausMap (dephasingKraus γ : Fin 2 → Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) := by
  funext ρ
  have hs : krausMap (dephasingKraus γ : Fin 2 → Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) ρ
      = ((1 - γ : ℝ) : ℂ) • ((pauliOp 0 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) * ρ
          * (pauliOp 0 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)ᴴ)
        + (γ : ℂ) • ((pauliOp 3 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) * ρ
          * (pauliOp 3 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)ᴴ) := by
    rw [← sqrt_smul_conj (sub_nonneg.mpr h1), ← sqrt_smul_conj h0]
    exact Fin.sum_univ_two _
  rw [krausMap_pauliStringKraus_single
    (isPauliLaw_pauliTwoPoint (constLabel_ne_zero (by decide)) h0 h1).nonneg,
    Fin.sum_univ_four, hs]
  simp [pauliTwoPoint, funext_iff]

/-- The single-qubit bit flip, `pauliKraus` with weights `1 − q, q, 0, 0`, is the string channel
with weight `q` on `X`. -/
theorem krausMap_pauliTwoPoint_X {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    krausMap (pauliStringKraus 1 (pauliTwoPoint (fun _ => 1) q))
      = krausMap (pauliKraus (fun i => if i = 0 then 1 - q else if i = 1 then q else 0) :
          Fin 4 → Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) := by
  rw [krausMap_pauliStringKraus_eq_pauliKraus
    (isPauliLaw_pauliTwoPoint (constLabel_ne_zero (by decide)) h0 h1).nonneg]
  have hw : (fun i : Fin 4 => pauliTwoPoint (fun _ : Fin 1 => (1 : Fin 4)) q fun _ => i)
      = fun i => if i = 0 then 1 - q else if i = 1 then q else 0 := by
    funext i
    simp [pauliTwoPoint, funext_iff]
  rw [hw]

/-- The library's depolarizing channel is the Pauli channel with the law `depolarizingLaw`. -/
theorem krausMap_depolarizingLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    krausMap (pauliStringKraus 1 (depolarizingLaw p))
      = krausMap (depolarizingKraus p : Fin 4 → Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) := by
  rw [krausMap_pauliStringKraus_eq_pauliKraus (isPauliLaw_depolarizingLaw h0 h1).nonneg]
  have hw : (pauliKraus fun i => depolarizingLaw p fun _ => i) = depolarizingKraus p := by
    funext i
    fin_cases i <;> simp [pauliKraus, depolarizingLaw, depolarizingKraus, pauliOp, funext_iff]
  exact congrArg krausMap hw

/-- The error of a two-point law is its weight off the identity. -/
theorem pauliError_pauliTwoPoint (t : Fin N → Fin 4) (x : ℝ) :
    pauliError (pauliTwoPoint t x) = x := by
  simp [pauliError, pauliTwoPoint]

/-- **The lower bound is attained by dephasing, for every number of steps:** dephasing steps of
strengths `γ₁, …, γ_n` are together at distance exactly `(1 − ∏ⱼ (1 − 2γⱼ))/2` from the
identity. -/
theorem diamondDistGen_dephasingChain {l : List ℝ} (hl : ∀ γ ∈ l, 0 ≤ γ ∧ γ ≤ 1) :
    diamondDistGen (chainKraus (l.map fun γ => (⟨2, dephasingKraus γ⟩ : KrausStep 2)))
        (unitaryKraus 1) = (1 - (l.map fun γ => 1 - 2 * γ).prod) / 2 := by
  have hZ : (fun _ : Fin 1 => (3 : Fin 4)) ≠ fun _ => 0 := constLabel_ne_zero (by decide)
  have h := diamondDistGen_pauliChain_eq (N := 1) (l := l.map (pauliTwoPoint fun _ => 3)) (by
    intro p hp
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hp
    exact isPauliLaw_pauliTwoPoint hZ (hl γ hγ).1 (hl γ hγ).2)
  rw [pauliChainLaw_pauliTwoPoint hZ, pauliError_pauliTwoPoint, List.map_map] at h
  have hmap := krausMap_chainKraus_map_congr (l := l)
    (f := fun γ => (⟨2, dephasingKraus γ⟩ : KrausStep (2 ^ 1)))
    (g := fun γ => (⟨_, pauliStringKraus 1 (pauliTwoPoint (fun _ => 3) γ)⟩ : KrausStep (2 ^ 1)))
    fun γ hγ => (krausMap_pauliTwoPoint_Z (hl γ hγ).1 (hl γ hγ).2).symm
  simp only [Function.comp_def] at h
  have h2 := diamondDistGen_congr hmap
    (rfl : krausMap (unitaryKraus (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) = _)
  rw [h] at h2
  exact h2

/-- `n` equal dephasing steps: `(1 − (1 − 2γ)ⁿ)/2`. -/
theorem diamondDistGen_dephasing_replicate {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (n : ℕ) :
    diamondDistGen (chainKraus (List.replicate n (⟨2, dephasingKraus γ⟩ : KrausStep 2)))
        (unitaryKraus 1) = (1 - (1 - 2 * γ) ^ n) / 2 := by
  have h := diamondDistGen_dephasingChain (l := List.replicate n γ) fun x hx => by
    rw [List.eq_of_mem_replicate hx]
    exact ⟨h0, h1⟩
  rw [List.map_replicate, List.map_replicate, List.prod_replicate] at h
  exact h

/-- The error of a Pauli law composed with depolarizing noise. -/
theorem pauliError_conv_depolarizingLaw {r : (Fin 1 → Fin 4) → ℝ} (hr : IsPauliLaw r) (p : ℝ) :
    pauliError (pauliConv r (depolarizingLaw p))
      = pauliError r + p - 4 / 3 * pauliError r * p := by
  have h : ∀ s, r s * depolarizingLaw p s
      = p / 3 * r s + if s = fun _ => 0 then (1 - 4 / 3 * p) * r s else 0 := by
    intro s
    unfold depolarizingLaw
    split_ifs <;> ring
  rw [pauliError, pauliConv_zeroLabel, Finset.sum_congr rfl fun s _ => h s,
    Finset.sum_add_distrib, ← Finset.mul_sum, hr.sum_eq_one]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pauliError]
  ring

/-- **Depolarizing steps on one qubit, exactly:** strengths `p₁, …, p_n` (the library's `p`, the
total weight of `X, Y, Z`) give the distance `(3/4)(1 − ∏ⱼ (1 − 4pⱼ/3))`. -/
theorem diamondDistGen_depolarizingChain {l : List ℝ} (hl : ∀ p ∈ l, 0 ≤ p ∧ p ≤ 1) :
    diamondDistGen (chainKraus (l.map fun p => (⟨4, depolarizingKraus p⟩ : KrausStep 2)))
        (unitaryKraus 1) = 3 / 4 * (1 - (l.map fun p => 1 - 4 * p / 3).prod) := by
  have hlaw : ∀ l : List ℝ, (∀ p ∈ l, 0 ≤ p ∧ p ≤ 1) →
      ∀ q ∈ l.map depolarizingLaw, IsPauliLaw q := by
    intro l hl q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact isPauliLaw_depolarizingLaw (hl p hp).1 (hl p hp).2
  have hval : pauliError (pauliChainLaw (l.map depolarizingLaw))
      = 3 / 4 * (1 - (l.map fun p => 1 - 4 * p / 3).prod) := by
    induction l with
    | nil => simp [pauliError_pauliChainLaw_nil]
    | cons p l ih =>
      have hl' : ∀ q ∈ l, 0 ≤ q ∧ q ≤ 1 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      rw [List.map_cons, pauliChainLaw,
        pauliError_conv_depolarizingLaw (isPauliLaw_pauliChainLaw (hlaw l hl')), ih hl',
        List.map_cons, List.prod_cons]
      ring
  have h := diamondDistGen_pauliChain_eq (hlaw l hl)
  rw [hval, List.map_map] at h
  have hmap := krausMap_chainKraus_map_congr (l := l)
    (f := fun p => (⟨4, depolarizingKraus p⟩ : KrausStep (2 ^ 1)))
    (g := fun p => (⟨_, pauliStringKraus 1 (depolarizingLaw p)⟩ : KrausStep (2 ^ 1)))
    fun p hp => (krausMap_depolarizingLaw (hl p hp).1 (hl p hp).2).symm
  simp only [Function.comp_def] at h
  have h2 := diamondDistGen_congr hmap
    (rfl : krausMap (unitaryKraus (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) = _)
  rw [h] at h2
  exact h2

/-- **`n` equal depolarizing steps on one qubit:** `(3/4)(1 − (1 − 4p/3)ⁿ)`. -/
theorem diamondDistGen_depolarizing_replicate {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    diamondDistGen (chainKraus (List.replicate n (⟨4, depolarizingKraus p⟩ : KrausStep 2)))
        (unitaryKraus 1) = 3 / 4 * (1 - (1 - 4 * p / 3) ^ n) := by
  have h := diamondDistGen_depolarizingChain (l := List.replicate n p) fun x hx => by
    rw [List.eq_of_mem_replicate hx]
    exact ⟨h0, h1⟩
  rw [List.map_replicate, List.map_replicate, List.prod_replicate] at h
  exact h

/-- Two steps with known laws, compared with two identity steps. -/
theorem diamondDist_composeKraus_eq_pauliError {a b : ℕ}
    {K : Fin (b + 1) → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ}
    {L : Fin (a + 1) → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} {p q : (Fin N → Fin 4) → ℝ}
    (hp : IsPauliLaw p) (hq : IsPauliLaw q) (hK : krausMap (pauliStringKraus N p) = krausMap K)
    (hL : krausMap (pauliStringKraus N q) = krausMap L) :
    diamondDist (composeKraus K L) (composeKraus (idKrausPad b (2 ^ N)) (idKrausPad a (2 ^ N)))
      = pauliError (pauliConv p q) := by
  rw [← diamondDistGen_eq_diamondDist, ← diamondDistGen_pauliStringKraus_id (hp.conv hq)]
  refine diamondDistGen_congr (funext fun ρ => ?_) (funext fun ρ => ?_)
  · rw [krausMap_composeKraus, ← hK, ← hL, krausMap_pauliStringKraus_comp hp.nonneg hq.nonneg]
  · rw [krausMap_composeKraus, krausMap_idKrausPad, krausMap_idKrausPad, krausMap_unitaryKraus,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **Exact companion of `diamondDist_dephasing_after_depolarizing_le`:** depolarizing noise of
strength `p` followed by dephasing of strength `γ` is at distance `γ + p − (4/3)γp` from the
identity. The sum `γ + p` of that theorem exceeds the value by `(4/3)γp`. -/
theorem diamondDist_dephasing_after_depolarizing_eq {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    diamondDist (composeKraus (dephasingKraus γ) (depolarizingKraus p))
        (composeKraus (idKrausPad 1 2) (idKrausPad 3 2)) = γ + p - 4 / 3 * γ * p := by
  have hZ := isPauliLaw_pauliTwoPoint (constLabel_ne_zero (i := 3) (by decide)) hγ0 hγ1
  have h := diamondDist_composeKraus_eq_pauliError (N := 1) hZ
    (isPauliLaw_depolarizingLaw hp0 hp1) (krausMap_pauliTwoPoint_Z hγ0 hγ1)
    (krausMap_depolarizingLaw hp0 hp1)
  rw [pauliError_conv_depolarizingLaw hZ, pauliError_pauliTwoPoint] at h
  exact h

/-- **The upper bound is attained for two steps:** dephasing of strength `γ` followed by a bit flip
of probability `q` is at distance `γ + q − γq = 1 − (1 − γ)(1 − q)` from the identity. -/
theorem diamondDist_bitFlip_after_dephasing_eq {γ q : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    diamondDist
        (composeKraus (pauliKraus fun i => if i = 0 then 1 - q else if i = 1 then q else 0)
          (dephasingKraus γ))
        (composeKraus (idKrausPad 3 2) (idKrausPad 1 2)) = 1 - (1 - γ) * (1 - q) := by
  have hX := isPauliLaw_pauliTwoPoint (constLabel_ne_zero (i := 1) (by decide)) hq0 hq1
  have hZ0 := constLabel_ne_zero (i := 3) (by decide)
  have h := diamondDist_composeKraus_eq_pauliError (N := 1) hX
    (isPauliLaw_pauliTwoPoint hZ0 hγ0 hγ1) (krausMap_pauliTwoPoint_X hq0 hq1)
    (krausMap_pauliTwoPoint_Z hγ0 hγ1)
  have hv : pauliError (pauliConv (pauliTwoPoint (fun _ : Fin 1 => (1 : Fin 4)) q)
      (pauliTwoPoint (fun _ => 3) γ)) = 1 - (1 - γ) * (1 - q) := by
    rw [pauliError, pauliConv_pauliTwoPoint _ hZ0]
    simp [pauliTwoPoint, pauliStringAdd, pauliLabelAdd, funext_iff]
  rw [hv] at h
  exact h

/-- **The condition `εⱼ ≤ 1/2` in the lower bound cannot be dropped:** the three certain flips
`X, Y, Z` on one qubit, each with error `1`, compose to the identity, while the expression
`(1 − ∏ⱼ (1 − 2εⱼ))/2` equals `1`. -/
theorem pauliChain_lower_fails_of_large_error :
    ∃ l : List ((Fin 1 → Fin 4) → ℝ), (∀ p ∈ l, IsPauliLaw p) ∧
      diamondDistGen (chainKraus (l.map fun p => ⟨_, pauliStringKraus 1 p⟩)) (unitaryKraus 1) = 0 ∧
      (1 - (l.map fun p => 1 - 2 * pauliError p).prod) / 2 = 1 := by
  have h1 := constLabel_ne_zero (i := 1) (by decide)
  have h2 := constLabel_ne_zero (i := 2) (by decide)
  have h3 := constLabel_ne_zero (i := 3) (by decide)
  have hl : ∀ p ∈ [pauliTwoPoint (fun _ : Fin 1 => (1 : Fin 4)) 1, pauliTwoPoint (fun _ => 2) 1,
      pauliTwoPoint (fun _ => 3) 1], IsPauliLaw p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact isPauliLaw_pauliTwoPoint h1 zero_le_one le_rfl
    · exact isPauliLaw_pauliTwoPoint h2 zero_le_one le_rfl
    · exact isPauliLaw_pauliTwoPoint h3 zero_le_one le_rfl
  refine ⟨_, hl, ?_, ?_⟩
  · rw [diamondDistGen_pauliChain_eq hl]
    simp only [pauliChainLaw, pauliError, pauliConv_pauliTwoPoint _ h1,
      pauliConv_pauliTwoPoint _ h2, pauliConv_pauliTwoPoint _ h3]
    have hs : pauliStringAdd (pauliStringAdd (pauliStringAdd (fun _ : Fin 1 => (0 : Fin 4))
        fun _ => 1) fun _ => 2) (fun _ => 3) = fun _ => 0 := by
      funext k
      rfl
    simp [hs]
  · simp only [List.map_cons, List.map_nil, pauliError_pauliTwoPoint]
    norm_num

/-- **A worked circuit:** Hadamard on qubit `0`, then `CNOT` from qubit `0` to qubit `1`, each
followed by the flip `t` with probability `x ≤ 1/2`. The distance to the ideal circuit is between
`(1 − (1 − 2x)²)/2` and `1 − (1 − x)²`. -/
theorem diamondDistGen_bellCircuit_mem_Icc {t : Fin 2 → Fin 4} (ht : t ≠ fun _ => 0) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    diamondDistGen
        (chainKraus ([(siteGate 0 hadamardGate, pauliTwoPoint t x),
          (cnotGate 0 1, pauliTwoPoint t x)].map noisyGateStep))
        (unitaryKraus (cnotGate 0 1 * siteGate (0 : Fin 2) hadamardGate))
      ∈ Set.Icc ((1 - (1 - 2 * x) ^ 2) / 2) (1 - (1 - x) ^ 2) := by
  set l : List (NoisyPauliGate 2) := [(siteGate 0 hadamardGate, pauliTwoPoint t x),
    (cnotGate 0 1, pauliTwoPoint t x)] with hldef
  have hU : ∀ g ∈ l, IsClifford g.1 := by
    intro g hg
    simp only [hldef, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact isClifford_hadamard 0
    · exact isClifford_cnotGate (by decide)
  have hsnd : ∀ g ∈ l, g.2 = pauliTwoPoint t x := by
    intro g hg
    simp only [hldef, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  have hp : ∀ g ∈ l, IsPauliLaw g.2 := fun g hg =>
    hsnd g hg ▸ isPauliLaw_pauliTwoPoint ht h0 (by linarith)
  have hid : idealUnitary l = cnotGate 0 1 * siteGate (0 : Fin 2) hadamardGate := by
    simp [hldef, idealUnitary]
  have hup := diamondDistGen_noisyCircuit_le hU hp
  have hlow := le_diamondDistGen_noisyCircuit hU hp fun g hg => by
    rw [hsnd g hg, pauliError_pauliTwoPoint]
    exact h1
  rw [hid] at hup hlow
  simp only [hldef, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    pauliError_pauliTwoPoint, ← pow_two] at hup hlow
  exact ⟨hlow, hup⟩

/-! ## Coherent errors -/

/-- **Coherent errors can cancel:** for every `δ ∈ [0, 1]` there is a rotation `U = diag(1, e^{iθ})`
such that `U` and its inverse are each at distance `δ` from the identity, while `U` followed by its
inverse is at distance `0`. So for general channels the errors of the steps give no positive lower
bound on the error of the composition. -/
theorem exists_coherent_errors_cancel {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ θ : ℝ,
      diamondDist (unitaryKraus (phaseGate (Complex.exp (θ * Complex.I)))) (unitaryKraus 1) = δ ∧
      diamondDist (unitaryKraus (phaseGate (Complex.exp ((-θ : ℝ) * Complex.I))))
        (unitaryKraus 1) = δ ∧
      diamondDist (composeKraus (unitaryKraus (phaseGate (Complex.exp ((-θ : ℝ) * Complex.I))))
          (unitaryKraus (phaseGate (Complex.exp (θ * Complex.I)))))
        (composeKraus (unitaryKraus 1) (unitaryKraus 1)) = 0 := by
  have hval : ∀ θ : ℝ,
      diamondDist (unitaryKraus (phaseGate (Complex.exp (θ * Complex.I)))) (unitaryKraus 1)
        = |Real.sin (θ / 2)| := by
    intro θ
    rw [diamondDist_phaseGate_id (Complex.norm_exp_ofReal_mul_I θ), Complex.exp_ofReal_mul_I_re,
      Real.abs_sin_half]
  refine ⟨2 * Real.arcsin δ, ?_, ?_, ?_⟩
  · rw [hval, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) h1,
      abs_of_nonneg h0]
  · rw [hval, neg_div, Real.sin_neg, abs_neg, mul_div_cancel_left₀ _ two_ne_zero,
      Real.sin_arcsin (by linarith) h1, abs_of_nonneg h0]
  · set θ := 2 * Real.arcsin δ
    have hmul : phaseGate (Complex.exp ((-θ : ℝ) * Complex.I))
        * phaseGate (Complex.exp (θ * Complex.I)) = 1 := by
      unfold phaseGate
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      fin_cases i
      · simp
      · simp [← Complex.exp_add]
    have hK : composeKraus (unitaryKraus (phaseGate (Complex.exp ((-θ : ℝ) * Complex.I))))
          (unitaryKraus (phaseGate (Complex.exp (θ * Complex.I))))
        = composeKraus (unitaryKraus 1) (unitaryKraus 1) := by
      funext i
      simp only [composeKraus, unitaryKraus, hmul, Matrix.mul_one]
    rw [hK, diamondDist_self]

end SKEFTHawking.QuantumNetwork
