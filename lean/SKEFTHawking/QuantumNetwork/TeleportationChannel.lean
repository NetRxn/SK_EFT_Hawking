import SKEFTHawking.QuantumNetwork.ErrorBasisDiamond
import SKEFTHawking.QuantumNetwork.HaarPauli
import SKEFTHawking.QuantumNetwork.QutritWeyl
import SKEFTHawking.QuantumNetwork.RBCertificate

/-!
# The teleportation channel, derived from the protocol

The standard teleportation protocol in dimension `d ≥ 1`, with an arbitrary shared state `ρ` on
`ℂᵈ ⊗ ℂᵈ`. Alice holds the input system and the first half of `ρ`, Bob holds the second half.

1. Alice measures the input and her half in the orthonormal basis `Φ_k = (U_k ⊗ 1) Φ`, where
   `Φ = d^{-1/2} ∑ᵢ |ii⟩` and `U_k` is a complete orthogonal family of `d²` unitaries
   (`IsCompleteUnitaryBasis`). The shift and clock matrices give such a family for every `d`
   (`clockShift_isCompleteUnitaryBasis`; for `d = 3` they are the Weyl operators of
   `QutritWeyl.lean`, `clockShift_three`), the Pauli matrices for `d = 2`
   (`pauliUEB_isCompleteUnitaryBasis`).
2. Bob applies `U_k` for the outcome `k`. With this order of the two systems the correction is `U_k`
   itself: for `ρ = ΦΦ†` Bob holds `U_k† σ U_k / d²` before the correction.
3. The outcome is forgotten: `teleportMap` is the sum over `k`.

Results, for every density matrix `ρ` and with `F = ⟨Φ|ρ|Φ⟩` (`maxEntangledOverlap`):

* `teleportMap_isChannel`: the protocol is a channel in Kraus form;
* `entanglementFidelity_teleport`: its entanglement fidelity is `F`;
* `teleportFidelity_eq`: the fidelity averaged over pure inputs is `(d F + 1) / (d + 1)`;
* `teleportFidelity_qubit`: for `d = 2` this is `teleportAvgFidelity F`;
* `teleportMap_eq_id_iff`: the protocol is the identity channel iff `ρ = ΦΦ†`;
* `teleportFidelity_le_of_isSeparableState`: a separable state gives at most `2 / (d + 1)`, and
  `exists_isSeparableState_teleportFidelity_eq` shows that the value is attained;
* `teleportFidelity_gt_iff`: the protocol exceeds this classical value iff `F > 1/d`;
* `teleportFidelity_isotropicState`, `teleportFidelity_repeaterChain`,
  `teleportFidelity_repeaterChain_gt_iff`: isotropic (Werner) states.

No twirling of `ρ` is used. `F` is the overlap with the fixed state `Φ`, and the theorems describe
this fixed protocol. That no protocol with local operations does better than the maximal overlap
over all maximally entangled states is not treated here.

The results are standard: C. H. Bennett et al., Phys. Rev. Lett. 70, 1895 (1993);
M. Horodecki, P. Horodecki and R. Horodecki, Phys. Rev. A 60, 1888 (1999).
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix MeasureTheory Metric
open scoped Kronecker ComplexOrder

variable {d : ℕ} {κ ι : Type*}

/-! ## The measurement -/

/-- A family of `d²` unitary matrices on `ℂᵈ` that is orthogonal for the Hilbert-Schmidt product:
`tr(U_k† U_l) = d δ_kl`. These are the data of a teleportation protocol in dimension `d`. -/
structure IsCompleteUnitaryBasis [Fintype κ] [DecidableEq κ]
    (U : κ → Matrix (Fin d) (Fin d) ℂ) : Prop where
  /-- Each operator is unitary. -/
  unitary : ∀ k, (U k)ᴴ * U k = 1
  /-- Hilbert-Schmidt orthogonality. -/
  orthogonal : ∀ k l, ((U k)ᴴ * U l).trace = if k = l then (d : ℂ) else 0
  /-- There are `d²` outcomes. -/
  card_eq : Fintype.card κ = d * d

/-- The measurement vector `Φ_k = (U_k ⊗ 1) Φ` with `Φ = d^{-1/2} ∑ᵢ |ii⟩`, as a column. -/
noncomputable def bellKet (U : κ → Matrix (Fin d) (Fin d) ℂ) (k : κ) :
    Matrix (Fin d × Fin d) (Fin 1) ℂ :=
  ((Real.sqrt d : ℝ) : ℂ)⁻¹ • ((U k ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * omegaVec d)

/-- Components of the measurement vector: `Φ_k(a, b) = d^{-1/2} U_k(a, b)`. -/
theorem bellKet_apply (U : κ → Matrix (Fin d) (Fin d) ℂ) (k : κ) (a b : Fin d) :
    bellKet U k (a, b) 0 = ((Real.sqrt d : ℝ) : ℂ)⁻¹ * U k a b := by
  simp [bellKet, Matrix.mul_apply, omegaVec, Fintype.sum_prod_type, Matrix.one_apply]

private theorem sqrt_inv_mul_self (d : ℕ) :
    ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  simp

/-- Completeness relation: `d²` orthogonal unitaries satisfy
`∑_k conj(U_k(a,b)) U_k(a',b') = d δ_aa' δ_bb'`. -/
theorem IsCompleteUnitaryBasis.completeness [Fintype κ] [DecidableEq κ] [NeZero d]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U) (a b a' b' : Fin d) :
    ∑ k, star (U k a b) * U k a' b' = if a = a' ∧ b = b' then (d : ℂ) else 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  let A : Matrix κ (Fin d × Fin d) ℂ := fun k p => star (U k p.1 p.2)
  let B : Matrix (Fin d × Fin d) κ ℂ := fun p k => (d : ℂ)⁻¹ * U k p.1 p.2
  have hAB : A * B = 1 := by
    ext k l
    have h := hU.orthogonal k l
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply] at h
    rw [Finset.sum_comm] at h
    change ∑ p : Fin d × Fin d, star (U k p.1 p.2) * ((d : ℂ)⁻¹ * U l p.1 p.2) = _
    rw [Fintype.sum_prod_type, Matrix.one_apply]
    calc ∑ x, ∑ y, star (U k x y) * ((d : ℂ)⁻¹ * U l x y)
        = (d : ℂ)⁻¹ * ∑ x, ∑ y, star (U k x y) * U l x y := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h]; split_ifs <;> simp [hd]
  have hBA : B * A = 1 :=
    (mul_eq_one_comm_of_card_eq _ _ _ (by simp [hU.card_eq])).1 hAB
  have h : ∑ k, (d : ℂ)⁻¹ * U k a' b' * star (U k a b) =
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (a', b') (a, b) :=
    congrFun (congrFun hBA (a', b')) (a, b)
  have h2 : ∑ k, star (U k a b) * U k a' b'
      = d * ∑ k, (d : ℂ)⁻¹ * U k a' b' * star (U k a b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by field_simp
  rw [h2, h, Matrix.one_apply]
  by_cases h3 : a = a' ∧ b = b'
  · simp [h3.1, h3.2]
  · have h4 : ¬ ((a', b') = (a, b)) := fun h4 => h3 (by simpa [eq_comm] using h4)
    simp only [h3, h4, ite_false, mul_zero]

/-- The measurement vectors are orthonormal. -/
theorem bellKet_orthonormal [Fintype κ] [DecidableEq κ] [NeZero d]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U) (k l : κ) :
    ((bellKet U k)ᴴ * bellKet U l) 0 0 = if k = l then 1 else 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h := hU.orthogonal k l
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply] at h
  rw [Finset.sum_comm] at h
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, bellKet_apply]
  calc _ = ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹ *
        ∑ x, ∑ y, star (U k x y) * U l x y := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
        ring
    _ = _ := by rw [sqrt_inv_mul_self, h]; split_ifs <;> simp [hd]

/-- The operator `⟨Φ_k| ⊗ 1`: it contracts the input system and the first half of the shared state
with the measurement vector and leaves the second half. Indices are `(input, (first, second))`. -/
noncomputable def bellContract (U : κ → Matrix (Fin d) (Fin d) ℂ) (k : κ) :
    Matrix (Fin d) (Fin d × (Fin d × Fin d)) ℂ :=
  fun c p => star (bellKet U k (p.1, p.2.1) 0) * if c = p.2.2 then 1 else 0

/-- The measurement is complete: `∑_k |Φ_k⟩⟨Φ_k| ⊗ 1 = 1`. -/
theorem bellContract_complete [Fintype κ] [DecidableEq κ] [NeZero d]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U) :
    ∑ k, (bellContract U k)ᴴ * bellContract U k = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  have h := hU.completeness a' b' a b
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, bellContract, bellKet_apply]
  calc _ = ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹ *
        ((∑ k, star (U k a' b') * U k a b) * if c = c' then 1 else 0) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single c (fun x _ hx => by simp [hx]) (by simp)]
        simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
        by_cases hc : c = c'
        · simp [hc]; ring
        · simp [hc]
    _ = _ := by
        rw [sqrt_inv_mul_self, h]
        simp only [Matrix.one_apply, Prod.mk.injEq]
        by_cases h1 : a = a'
        · subst h1
          by_cases h2 : b = b'
          · subst h2
            by_cases h3 : c = c' <;> simp [h3, hd]
          · simp [h2, Ne.symm h2]
        · simp [h1, Ne.symm h1]

/-! ## The protocol and its Kraus operators -/

/-- **The teleportation protocol** with shared state `ρ`, applied to the input `σ`: measure the
input and the first half of `ρ` in the basis `Φ_k`, apply `U_k` to the second half, and sum over the
outcomes. The term for `k` carries the probability of that outcome. -/
noncomputable def teleportMap [Fintype κ] (U : κ → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (σ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ k, U k * (bellContract U k * (σ ⊗ₖ ρ) * (bellContract U k)ᴴ) * (U k)ᴴ

/-- The operator `1 ⊗ S_j` that appends the column `S_j` to the input system. -/
def appendColumn (S : Matrix (Fin d × Fin d) ι ℂ) (j : ι) :
    Matrix (Fin d × (Fin d × Fin d)) (Fin d) ℂ :=
  fun p a => if p.1 = a then S p.2 j else 0

/-- Appending the columns of `S` prepares the product of the input with `S S†`. -/
theorem sum_appendColumn [Fintype ι] (S : Matrix (Fin d × Fin d) ι ℂ)
    (σ : Matrix (Fin d) (Fin d) ℂ) :
    ∑ j, appendColumn S j * σ * (appendColumn S j)ᴴ = σ ⊗ₖ (S * Sᴴ) := by
  ext ⟨a, p⟩ ⟨a', p'⟩
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, appendColumn, kroneckerMap_apply,
    Finset.mul_sum, apply_ite star, star_zero, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Normalization of the appended columns: `∑_j (1 ⊗ S_j)† (1 ⊗ S_j) = tr(S S†) 1`. -/
theorem sum_appendColumn_norm [Fintype ι] (S : Matrix (Fin d × Fin d) ι ℂ) :
    ∑ j, (appendColumn S j)ᴴ * appendColumn S j = (S * Sᴴ).trace • 1 := by
  ext a a'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, appendColumn, Matrix.smul_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type (α₁ := Fin d)
      (α₂ := Fin d × Fin d), apply_ite star, star_zero, mul_ite, ite_mul, mul_zero, zero_mul,
    mul_one]
  by_cases h : a = a'
  · subst h
    simp only [ite_true]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    rw [Finset.sum_comm]
    simp only [ite_true]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun x _ =>
      Finset.sum_eq_zero fun _ _ => ?_
    split_ifs with h1 h2
    · exact absurd (h2.symm.trans h1) h
    · rfl
    · rfl

/-- The Kraus operators `K_kj = U_k (⟨Φ_k| ⊗ 1) (1 ⊗ S_j)` of the protocol, for a factorization
`ρ = S S†` of the shared state. -/
noncomputable def teleportOp (U : κ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d × Fin d) ι ℂ) (q : κ × ι) : Matrix (Fin d) (Fin d) ℂ :=
  U q.1 * bellContract U q.1 * appendColumn S q.2

/-- The protocol in Kraus form. -/
theorem teleportMap_eq_sum [Fintype κ] [Fintype ι] (U : κ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d × Fin d) ι ℂ) (σ : Matrix (Fin d) (Fin d) ℂ) :
    teleportMap U (S * Sᴴ) σ = ∑ q, teleportOp U S q * σ * (teleportOp U S q)ᴴ := by
  rw [Fintype.sum_prod_type, teleportMap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_appendColumn S σ]
  simp only [Matrix.mul_sum, Matrix.sum_mul, teleportOp, conjTranspose_mul, Matrix.mul_assoc]

/-- The Kraus operators satisfy `∑ K† K = tr(ρ) 1`. -/
theorem sum_teleportOp [Fintype κ] [DecidableEq κ] [NeZero d] [Fintype ι]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U)
    (S : Matrix (Fin d × Fin d) ι ℂ) :
    ∑ q, (teleportOp U S q)ᴴ * teleportOp U S q = (S * Sᴴ).trace • 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← sum_appendColumn_norm S]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ k, (teleportOp U S (k, j))ᴴ * teleportOp U S (k, j)
      = (appendColumn S j)ᴴ * (∑ k, (bellContract U k)ᴴ * bellContract U k) *
          appendColumn S j := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [teleportOp, conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U k)ᴴ, hU.unitary, Matrix.one_mul]
    _ = _ := by rw [bellContract_complete hU, Matrix.mul_one]

/-- Entries of the Kraus operators. -/
theorem teleportOp_apply (U : κ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d × Fin d) ι ℂ) (k : κ) (j : ι) (x a : Fin d) :
    teleportOp U S (k, j) x a =
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ∑ c, ∑ b, U k x c * star (U k a b) * S (b, c) j := by
  have h1 : ∀ c, (bellContract U k * appendColumn S j) c a =
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ∑ b, star (U k a b) * S (b, c) j := by
    intro c
    simp only [Matrix.mul_apply, bellContract, appendColumn, bellKet_apply, Fintype.sum_prod_type,
      mul_ite, ite_mul, mul_one, mul_zero, zero_mul, star_mul', star_inv₀, Complex.star_def,
      Complex.conj_ofReal, Finset.mul_sum]
    rw [Finset.sum_eq_single a (fun y _ hy => by simp [hy]) (by simp)]
    simp [mul_assoc]
  rw [teleportOp, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The trace of a Kraus operator does not depend on the outcome:
`tr K_kj = d^{-1/2} ∑_b S_j(b, b)`. Only the unitarity of `U_k` is used. -/
theorem trace_teleportOp {U : κ → Matrix (Fin d) (Fin d) ℂ} {k : κ} (hU : (U k)ᴴ * U k = 1)
    (S : Matrix (Fin d × Fin d) ι ℂ) (j : ι) :
    (teleportOp U S (k, j)).trace = ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ∑ b, S (b, b) j := by
  have hu : ∀ b c, ∑ x, star (U k x b) * U k x c = if b = c then (1 : ℂ) else 0 := by
    intro b c
    have h := congrFun (congrFun hU b) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp only [Matrix.trace, Matrix.diag_apply, teleportOp_apply, ← Finset.mul_sum]
  congr 1
  calc ∑ x, ∑ c, ∑ b, U k x c * star (U k x b) * S (b, c) j
      = ∑ c, ∑ b, (∑ x, star (U k x b) * U k x c) * S (b, c) j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The Kraus operators of the protocol, numbered by `Fin`. -/
noncomputable def teleportKraus [Fintype κ] [Fintype ι] (U : κ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d × Fin d) ι ℂ) :
    Fin (Fintype.card (κ × ι)) → Matrix (Fin d) (Fin d) ℂ :=
  fun i => teleportOp U S ((Fintype.equivFin (κ × ι)).symm i)

/-- The protocol with shared state `S S†` is the Kraus map of `teleportKraus`. -/
theorem krausMap_teleportKraus [Fintype κ] [Fintype ι] (U : κ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d × Fin d) ι ℂ) (σ : Matrix (Fin d) (Fin d) ℂ) :
    krausMap (teleportKraus U S) σ = teleportMap U (S * Sᴴ) σ := by
  rw [teleportMap_eq_sum]
  exact Equiv.sum_comp (Fintype.equivFin (κ × ι)).symm
    fun q => teleportOp U S q * σ * (teleportOp U S q)ᴴ

/-- For a normalized shared state the Kraus operators preserve the trace. -/
theorem isKrausChannel_teleportKraus [Fintype κ] [DecidableEq κ] [NeZero d] [Fintype ι]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U)
    {S : Matrix (Fin d × Fin d) ι ℂ} (hS : (S * Sᴴ).trace = 1) :
    IsKrausChannel (teleportKraus U S) := by
  have h := sum_teleportOp hU S
  rw [hS, one_smul] at h
  rw [IsKrausChannel, ← h]
  exact Equiv.sum_comp (Fintype.equivFin (κ × ι)).symm
    fun q => (teleportOp U S q)ᴴ * teleportOp U S q

private theorem exists_eq_mul_conjTranspose [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ∃ S : Matrix ι ι ℂ, A = S * Sᴴ :=
  ⟨psdSqrt hA, by rw [(psdSqrt_isHermitian hA).eq, psdSqrt_mul_self hA]⟩

/-- **The teleportation protocol is a channel**, for every shared density matrix `ρ`: it has a
trace-preserving Kraus form. -/
theorem teleportMap_isChannel [Fintype κ] [DecidableEq κ] [NeZero d]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U)
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hρ : IsDensityOperator ρ) :
    ∃ (m : ℕ) (K : Fin m → Matrix (Fin d) (Fin d) ℂ), IsKrausChannel K ∧
      krausMap K = teleportMap U ρ := by
  obtain ⟨S, rfl⟩ := exists_eq_mul_conjTranspose hρ.1
  exact ⟨_, teleportKraus U S, isKrausChannel_teleportKraus hU hρ.2,
    funext (krausMap_teleportKraus U S)⟩

/-! ## Entanglement fidelity -/

/-- The overlap `F = ⟨Φ|ρ|Φ⟩ = tr(ΦΦ† ρ)` of the shared state with the maximally entangled state
`Φ = d^{-1/2} ∑ᵢ |ii⟩`. -/
noncomputable def maxEntangledOverlap (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  ((maxEntangled d * ρ).trace).re

/-- `⟨Φ|ρ|Φ⟩ = d^{-1} ∑_{b,b'} ρ((b,b),(b',b'))`. -/
theorem trace_maxEntangled_mul (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (maxEntangled d * ρ).trace = (d : ℂ)⁻¹ * ∑ b, ∑ b', ρ (b, b) (b', b') := by
  rw [maxEntangled, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.mul_apply, omegaVec, Fintype.sum_prod_type, apply_ite star]
  exact Finset.sum_comm

/-- The overlap of `S S†` with `Φ` is a sum of squares. -/
theorem trace_maxEntangled_mul_self [Fintype ι] (S : Matrix (Fin d × Fin d) ι ℂ) :
    (maxEntangled d * (S * Sᴴ)).trace =
      (((d : ℝ)⁻¹ * ∑ j, Complex.normSq (∑ b, S (b, b) j) : ℝ) : ℂ) := by
  rw [trace_maxEntangled_mul]
  push_cast
  congr 1
  simp only [Matrix.mul_apply, conjTranspose_apply, ← Complex.mul_conj, map_sum, Finset.sum_mul,
    Finset.mul_sum, Complex.star_def]
  calc ∑ b, ∑ b', ∑ j, S (b, b) j * (starRingEnd ℂ) (S (b', b') j)
      = ∑ b, ∑ j, ∑ b', S (b, b) j * (starRingEnd ℂ) (S (b', b') j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ b, ∑ b', S (b, b) j * (starRingEnd ℂ) (S (b', b') j) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The entanglement fidelity of the Kraus family of the protocol is the overlap of the shared state
with `Φ`. -/
theorem entanglementFidelity_teleportKraus [Fintype κ] [DecidableEq κ] [NeZero d] [Fintype ι]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U)
    (S : Matrix (Fin d × Fin d) ι ℂ) :
    entanglementFidelity (teleportKraus U S) = maxEntangledOverlap (S * Sᴴ) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h1 : ∑ i, Complex.normSq (teleportKraus U S i).trace =
      ∑ q : κ × ι, Complex.normSq (teleportOp U S q).trace :=
    Equiv.sum_comp (Fintype.equivFin (κ × ι)).symm
      fun q => Complex.normSq (teleportOp U S q).trace
  have h2 : ∀ q : κ × ι, Complex.normSq (teleportOp U S q).trace =
      (d : ℝ)⁻¹ * Complex.normSq (∑ b, S (b, b) q.2) := by
    rintro ⟨k, j⟩
    rw [trace_teleportOp (hU.unitary k), Complex.normSq_mul, Complex.normSq_inv,
      Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  rw [entanglementFidelity, h1, maxEntangledOverlap, trace_maxEntangled_mul_self,
    Complex.ofReal_re]
  simp only [h2, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, hU.card_eq,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  field_simp

/-- The entanglement fidelity depends only on the map, not on the choice of Kraus operators:
`F_e = d^{-2} ∑_{ij} Λ(|i⟩⟨j|)_{ij}`. -/
theorem entanglementFidelity_eq_krausMap {m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    entanglementFidelity K =
      (1 / (d : ℝ) ^ 2) * (∑ i, ∑ j, krausMap K (Matrix.single i j 1) i j).re := by
  rw [entanglementFidelity]
  congr 1
  have h : ∑ i, ∑ j, krausMap K (Matrix.single i j 1) i j =
      ((∑ k, Complex.normSq (K k).trace : ℝ) : ℂ) := by
    have h1 : ∀ i j, krausMap K (Matrix.single i j 1) i j =
        ∑ k, K k i i * (starRingEnd ℂ) (K k j j) := by
      intro i j
      rw [krausMap, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
    simp only [h1]
    push_cast
    simp only [← Complex.mul_conj, Matrix.trace, Matrix.diag_apply, map_sum, Finset.sum_mul_sum]
    calc _ = ∑ i, ∑ k, ∑ j, K k i i * (starRingEnd ℂ) (K k j j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [h, Complex.ofReal_re]

/-- **The entanglement fidelity of teleportation is `⟨Φ|ρ|Φ⟩`**, for every Kraus family `K` of the
protocol. Such a family exists by `teleportMap_isChannel`. -/
theorem entanglementFidelity_teleport [Fintype κ] [DecidableEq κ] [NeZero d]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U)
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hρ : ρ.PosSemidef)
    {m : ℕ} {K : Fin m → Matrix (Fin d) (Fin d) ℂ} (hK : krausMap K = teleportMap U ρ) :
    entanglementFidelity K = maxEntangledOverlap ρ := by
  obtain ⟨S, rfl⟩ := exists_eq_mul_conjTranspose hρ
  rw [← entanglementFidelity_teleportKraus hU S, entanglementFidelity_eq_krausMap,
    entanglementFidelity_eq_krausMap, hK, ← funext (krausMap_teleportKraus U S)]

/-! ## Average fidelity -/

/-- **The average teleportation fidelity** `∫ ⟨ψ| Λ(|ψ⟩⟨ψ|) |ψ⟩ dψ`, where `Λ` is the protocol
`teleportMap U ρ` and `ψ` runs over the unit sphere of `ℂᵈ` with the normalized uniform measure. -/
noncomputable def teleportFidelity [Fintype κ] (U : κ → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) 1,
      (star (psiC (ω : EuclideanSpace ℝ (Fin d ⊕ Fin d))) ⬝ᵥ
        (teleportMap U ρ (vecMulVec (psiC (ω : EuclideanSpace ℝ (Fin d ⊕ Fin d)))
          (star (psiC (ω : EuclideanSpace ℝ (Fin d ⊕ Fin d))))) *ᵥ
            psiC (ω : EuclideanSpace ℝ (Fin d ⊕ Fin d)))).re ∂volume.toSphere) / sphereTotal d

/-- The input-output overlap of a Kraus map: `⟨ψ| Λ(|ψ⟩⟨ψ|) |ψ⟩ = ∑_k |⟨ψ|K_k|ψ⟩|²`. -/
theorem krausMap_overlap {m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → ℂ) :
    (star ψ ⬝ᵥ (krausMap K (vecMulVec ψ (star ψ)) *ᵥ ψ)).re =
      ∑ k, Complex.normSq (∑ p, ∑ q, (starRingEnd ℂ) (ψ p) * K k p q * ψ q) := by
  have h1 : ∀ k, star ψ ⬝ᵥ ((K k * vecMulVec ψ (star ψ) * (K k)ᴴ) *ᵥ ψ) =
      ((Complex.normSq (star ψ ⬝ᵥ (K k *ᵥ ψ)) : ℝ) : ℂ) := by
    intro k
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mulVec, ← Complex.mul_conj]
    have h2 : (star ψ ᵥ* (K k)ᴴ) ⬝ᵥ ψ = (starRingEnd ℂ) (star ψ ⬝ᵥ (K k *ᵥ ψ)) := by
      rw [← Matrix.star_mulVec, ← Complex.star_def, Matrix.star_dotProduct]
    rw [h2]
    simp [dotProduct_smul, mul_comm]
  rw [krausMap, Matrix.sum_mulVec, dotProduct_sum]
  simp only [h1]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- The average teleportation fidelity is the average gate fidelity of every Kraus family of the
protocol. -/
theorem teleportFidelity_eq_avgGateFidelity [Fintype κ] {U : κ → Matrix (Fin d) (Fin d) ℂ}
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {m : ℕ}
    {K : Fin m → Matrix (Fin d) (Fin d) ℂ} (hK : krausMap K = teleportMap U ρ) :
    teleportFidelity U ρ = avgGateFidelity K := by
  rw [teleportFidelity, avgGateFidelity, ← hK]
  simp only [krausMap_overlap, braKet]

/-- **Average fidelity of teleportation.** For every shared density matrix `ρ` on `ℂᵈ ⊗ ℂᵈ` the
protocol has average fidelity `(d F + 1) / (d + 1)` with `F = ⟨Φ|ρ|Φ⟩`. -/
theorem teleportFidelity_eq [Fintype κ] [DecidableEq κ] [NeZero d]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U)
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hρ : IsDensityOperator ρ) :
    teleportFidelity U ρ = (d * maxEntangledOverlap ρ + 1) / (d + 1) := by
  obtain ⟨m, K, hK, h⟩ := teleportMap_isChannel hU hρ
  rw [teleportFidelity_eq_avgGateFidelity h, avgGateFidelity_eq K hK,
    entanglementFidelity_teleport hU hρ.1 h]

/-- **Threshold in dimension `d`.** The protocol exceeds `2 / (d + 1)`, the best value with a
separable shared state (`teleportFidelity_le_of_isSeparableState`), iff `⟨Φ|ρ|Φ⟩ > 1/d`. -/
theorem teleportFidelity_gt_iff [Fintype κ] [DecidableEq κ] [NeZero d]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U)
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hρ : IsDensityOperator ρ) :
    2 / ((d : ℝ) + 1) < teleportFidelity U ρ ↔ 1 / (d : ℝ) < maxEntangledOverlap ρ := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [teleportFidelity_eq hU hρ, div_lt_div_iff_of_pos_right (by positivity), div_lt_iff₀ hd]
  constructor <;> intro h <;> linarith

/-- **The qubit formula is a theorem about the protocol.** For `d = 2` the average fidelity is
`teleportAvgFidelity F = (2F + 1)/3` with `F = ⟨Φ|ρ|Φ⟩`, for every two-qubit state `ρ`. -/
theorem teleportFidelity_qubit [Fintype κ] [DecidableEq κ]
    {U : κ → Matrix (Fin 2) (Fin 2) ℂ} (hU : IsCompleteUnitaryBasis U)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : IsDensityOperator ρ) :
    teleportFidelity U ρ = teleportAvgFidelity (maxEntangledOverlap ρ) := by
  rw [teleportFidelity_eq hU hρ, teleportAvgFidelity_horodecki]
  norm_num

/-- For qubits the protocol beats the classical value `2/3` iff `⟨Φ|ρ|Φ⟩ > 1/2`. -/
theorem teleportFidelity_qubit_gt_iff [Fintype κ] [DecidableEq κ]
    {U : κ → Matrix (Fin 2) (Fin 2) ℂ} (hU : IsCompleteUnitaryBasis U)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : IsDensityOperator ρ) :
    2 / 3 < teleportFidelity U ρ ↔ 1 / 2 < maxEntangledOverlap ρ := by
  rw [teleportFidelity_qubit hU hρ, teleport_beats_classical_iff]

/-! ## Perfect teleportation -/

/-- `⟨Φ|ρ|Φ⟩ = 1` holds only for `ρ = ΦΦ†`. -/
theorem maxEntangledOverlap_eq_one_iff [NeZero d]
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hρ : IsDensityOperator ρ) :
    maxEntangledOverlap ρ = 1 ↔ ρ = maxEntangled d := by
  have hP := maxEntangled_projector d
  have hPh : (maxEntangled d)ᴴ = maxEntangled d :=
    (isDensityOperator_maxEntangled (n := d)).1.isHermitian.eq
  constructor
  · intro h
    obtain ⟨S, rfl⟩ := exists_eq_mul_conjTranspose hρ.1
    have h1 : (maxEntangled d * (S * Sᴴ)).trace = 1 := by
      rw [maxEntangledOverlap, trace_maxEntangled_mul_self, Complex.ofReal_re] at h
      rw [trace_maxEntangled_mul_self, h, Complex.ofReal_one]
    have h2 : ((S - maxEntangled d * S) * (S - maxEntangled d * S)ᴴ).trace = 0 := by
      have h3 : (S - maxEntangled d * S) * (S - maxEntangled d * S)ᴴ =
          S * Sᴴ - maxEntangled d * (S * Sᴴ) - S * Sᴴ * maxEntangled d +
            maxEntangled d * (S * Sᴴ) * maxEntangled d := by
        rw [conjTranspose_sub, conjTranspose_mul, hPh]
        noncomm_ring
      rw [h3, trace_add, trace_sub, trace_sub, trace_mul_comm (S * Sᴴ) (maxEntangled d),
        trace_mul_comm _ (maxEntangled d), ← Matrix.mul_assoc (maxEntangled d) (maxEntangled d),
        hP, h1, hρ.2]
      ring
    have h4 : S = maxEntangled d * S :=
      sub_eq_zero.1 (trace_mul_conjTranspose_self_eq_zero_iff.1 h2)
    have h5 : S * Sᴴ = maxEntangled d * (S * Sᴴ) * maxEntangled d := by
      conv_lhs => rw [h4, conjTranspose_mul, hPh]
      noncomm_ring
    obtain ⟨c, hc⟩ : ∃ c : ℂ, maxEntangled d * (S * Sᴴ) * maxEntangled d = c • maxEntangled d := by
      set M := (omegaVec d)ᴴ * (S * Sᴴ) * omegaVec d with hM
      have hM1 : M = M 0 0 • 1 := by
        ext a b
        fin_cases a
        fin_cases b
        simp
      refine ⟨(d : ℂ)⁻¹ * M 0 0, ?_⟩
      calc _ = ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) • (omegaVec d * M * (omegaVec d)ᴴ) := by
            simp only [maxEntangled, hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              Matrix.mul_assoc]
        _ = _ := by
            rw [hM1]
            simp only [maxEntangled, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]
            congr 1
            simp
            ring
    have h6 := h5.trans hc
    have h7 := congrArg Matrix.trace h6
    rw [hρ.2, trace_smul, (isDensityOperator_maxEntangled (n := d)).2, smul_eq_mul, mul_one] at h7
    rw [h6, ← h7, one_smul]
  · rintro rfl
    rw [maxEntangledOverlap, hP, (isDensityOperator_maxEntangled (n := d)).2, Complex.one_re]

/-- The average fidelity is `1` only for the maximally entangled state. -/
theorem teleportFidelity_eq_one_iff [Fintype κ] [DecidableEq κ] [NeZero d]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U)
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hρ : IsDensityOperator ρ) :
    teleportFidelity U ρ = 1 ↔ ρ = maxEntangled d := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [← maxEntangledOverlap_eq_one_iff hρ, teleportFidelity_eq hU hρ,
    div_eq_one_iff_eq (by positivity)]
  constructor
  · intro h
    exact mul_left_cancel₀ hd.ne' (by linarith)
  · intro h
    rw [h, mul_one]

/-- With the maximally entangled state the protocol returns the input: every outcome contributes
`σ / d²`. -/
theorem teleportMap_maxEntangled [Fintype κ] [DecidableEq κ] [NeZero d]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U)
    (σ : Matrix (Fin d) (Fin d) ℂ) : teleportMap U (maxEntangled d) σ = σ := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  set S : Matrix (Fin d × Fin d) (Fin 1) ℂ := ((Real.sqrt d : ℝ) : ℂ)⁻¹ • omegaVec d with hS
  have h1 : maxEntangled d = S * Sᴴ := by
    rw [hS, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_inv₀,
      Complex.star_def, Complex.conj_ofReal, sqrt_inv_mul_self, maxEntangled]
  have h2 : ∀ q : κ × Fin 1, teleportOp U S q = (d : ℂ)⁻¹ • 1 := by
    rintro ⟨k, j⟩
    have hu := mul_eq_one_comm.1 (hU.unitary k)
    ext x a
    have h3 := congrFun (congrFun hu x) a
    simp only [Matrix.mul_apply, conjTranspose_apply] at h3
    rw [teleportOp_apply, Matrix.smul_apply, ← h3, smul_eq_mul, ← sqrt_inv_mul_self, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [hS, omegaVec]
    ring
  rw [h1, teleportMap_eq_sum]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    hU.card_eq, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  have h3 : ((d * d * 1 : ℕ) : ℂ) * (star (d : ℂ)⁻¹ * (d : ℂ)⁻¹) = 1 := by
    rw [star_inv₀, Complex.star_def, Complex.conj_natCast]
    push_cast
    field_simp
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, h3, one_smul]

/-- **Teleportation is the identity channel iff the shared state is `ΦΦ†`.** -/
theorem teleportMap_eq_id_iff [Fintype κ] [DecidableEq κ] [NeZero d]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U)
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hρ : IsDensityOperator ρ) :
    teleportMap U ρ = id ↔ ρ = maxEntangled d := by
  have h0 : teleportMap U (maxEntangled d) = id := funext (teleportMap_maxEntangled hU)
  constructor
  · intro h
    rw [← teleportFidelity_eq_one_iff hU hρ, teleportFidelity, h, ← h0, ← teleportFidelity,
      teleportFidelity_eq_one_iff hU isDensityOperator_maxEntangled]
  · rintro rfl
    exact h0

/-! ## Separable states -/

/-- A separable state of two `d`-level systems: a convex combination of products of density
matrices. -/
def IsSeparableState (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (α β : Fin n → Matrix (Fin d) (Fin d) ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityOperator (α i)) ∧
      (∀ i, IsDensityOperator (β i)) ∧ ρ = ∑ i, (p i : ℂ) • (α i ⊗ₖ β i)

/-- A separable state is a density matrix. -/
theorem IsSeparableState.isDensityOperator {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (h : IsSeparableState ρ) : IsDensityOperator ρ := by
  obtain ⟨n, p, α, β, hp, hs, hα, hβ, rfl⟩ := h
  refine ⟨posSemidef_sum _ fun i _ =>
    ((hα i).1.kronecker (hβ i).1).smul (Complex.zero_le_real.2 (hp i)), ?_⟩
  rw [trace_sum]
  simp only [trace_smul, trace_kronecker, (hα _).2, (hβ _).2, mul_one, smul_eq_mul]
  exact_mod_cast hs

/-- `tr(AB) ≤ tr(A) tr(B)` for positive semidefinite matrices. -/
theorem re_trace_mul_le_of_posSemidef [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace.re ≤ A.trace.re * B.trace.re := by
  obtain ⟨S, rfl⟩ := exists_eq_mul_conjTranspose hA
  obtain ⟨T, rfl⟩ := exists_eq_mul_conjTranspose hB
  have hsq : ∀ M : Matrix ι ι ℂ, (M * Mᴴ).trace.re = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
    intro M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have h1 : (S * Sᴴ * (T * Tᴴ)).trace = ((Sᴴ * T) * (Sᴴ * T)ᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc S, trace_mul_comm S]
    simp only [Matrix.mul_assoc]
  rw [h1, hsq, hsq, hsq]
  calc ∑ i, ∑ j, ‖(Sᴴ * T) i j‖ ^ 2
      ≤ ∑ i, ∑ j, (∑ x, ‖S x i‖ ^ 2) * ∑ x, ‖T x j‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h2 : ‖(Sᴴ * T) i j‖ ≤ ∑ x, ‖S x i‖ * ‖T x j‖ := by
          rw [Matrix.mul_apply]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp
        exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
          (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    _ = (∑ i, ∑ x, ‖S x i‖ ^ 2) * ∑ j, ∑ x, ‖T x j‖ ^ 2 := by rw [Finset.sum_mul_sum]
    _ = _ := by rw [Finset.sum_comm, Finset.sum_comm (f := fun j x => ‖T x j‖ ^ 2)]

/-- `⟨Φ|α ⊗ β|Φ⟩ = d^{-1} tr(α βᵀ)`. -/
theorem maxEntangledOverlap_kronecker (α β : Matrix (Fin d) (Fin d) ℂ) :
    maxEntangledOverlap (α ⊗ₖ β) = (d : ℝ)⁻¹ * (α * βᵀ).trace.re := by
  have h : (maxEntangled d * (α ⊗ₖ β)).trace = ((d : ℝ)⁻¹ : ℝ) * (α * βᵀ).trace := by
    rw [trace_maxEntangled_mul]
    simp [Matrix.trace, Matrix.mul_apply]
  rw [maxEntangledOverlap, h, Complex.re_ofReal_mul]

/-- A separable state has overlap at most `1/d` with the maximally entangled state. -/
theorem maxEntangledOverlap_le_of_isSeparableState
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (h : IsSeparableState ρ) :
    maxEntangledOverlap ρ ≤ 1 / d := by
  obtain ⟨n, p, α, β, hp, hs, hα, hβ, rfl⟩ := h
  have h1 : maxEntangledOverlap (∑ i, (p i : ℂ) • (α i ⊗ₖ β i)) =
      ∑ i, p i * maxEntangledOverlap (α i ⊗ₖ β i) := by
    simp only [maxEntangledOverlap, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
      smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
  have h2 : ∀ i, maxEntangledOverlap (α i ⊗ₖ β i) ≤ 1 / d := by
    intro i
    have h3 := re_trace_mul_le_of_posSemidef (hα i).1 (hβ i).1.transpose
    rw [trace_transpose, (hα i).2, (hβ i).2, Complex.one_re, mul_one] at h3
    rw [maxEntangledOverlap_kronecker, one_div]
    exact mul_le_of_le_one_right (by positivity) h3
  rw [h1]
  calc ∑ i, p i * maxEntangledOverlap (α i ⊗ₖ β i) ≤ ∑ i, p i * (1 / d) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (hp i)
    _ = 1 / d := by rw [← Finset.sum_mul, hs, one_mul]

/-- **Classical bound.** With a separable shared state the average fidelity of the protocol is at
most `2 / (d + 1)`; for qubits this is `2/3`. -/
theorem teleportFidelity_le_of_isSeparableState [Fintype κ] [DecidableEq κ] [NeZero d]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U)
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (h : IsSeparableState ρ) :
    teleportFidelity U ρ ≤ 2 / (d + 1) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1 := maxEntangledOverlap_le_of_isSeparableState h
  rw [le_div_iff₀ hd] at h1
  rw [teleportFidelity_eq hU h.isDensityOperator]
  gcongr
  linarith

/-- The classical bound is attained by the product state `|00⟩⟨00|`. -/
theorem exists_isSeparableState_teleportFidelity_eq [Fintype κ] [DecidableEq κ] [NeZero d]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U) :
    ∃ ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      IsSeparableState ρ ∧ teleportFidelity U ρ = 2 / (d + 1) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  set E : Matrix (Fin d) (Fin d) ℂ := Matrix.single 0 0 1 with hE
  have hEE : E * Eᴴ = E := by simp [hE]
  have hE1 : IsDensityOperator E :=
    ⟨hEE ▸ posSemidef_self_mul_conjTranspose E, by simp [hE]⟩
  have hsep : IsSeparableState (E ⊗ₖ E) :=
    ⟨1, fun _ => 1, fun _ => E, fun _ => E, fun _ => zero_le_one, by simp, fun _ => hE1,
      fun _ => hE1, by simp⟩
  refine ⟨E ⊗ₖ E, hsep, ?_⟩
  rw [teleportFidelity_eq hU hsep.isDensityOperator, maxEntangledOverlap_kronecker]
  have h1 : (E * Eᵀ).trace.re = 1 := by simp [hE]
  rw [h1]
  field_simp
  norm_num

/-! ## Isotropic states and the repeater chain -/

/-- The isotropic state `p ΦΦ† + (1 - p) 1/d²`. For `d = 2` it is a Werner state up to a local
unitary, `p = 0` is the maximally mixed state. -/
noncomputable def isotropicState (d : ℕ) (p : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (p : ℂ) • maxEntangled d + (((1 - p) / (d : ℝ) ^ 2 : ℝ) : ℂ) • 1

/-- For `0 ≤ p ≤ 1` the isotropic state is a density matrix. -/
theorem isDensityOperator_isotropicState [NeZero d] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsDensityOperator (isotropicState d p) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h2 : 0 ≤ (1 - p) / (d : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
  refine ⟨((isDensityOperator_maxEntangled (n := d)).1.smul (Complex.zero_le_real.2 h0)).add
    (PosSemidef.one.smul (Complex.zero_le_real.2 h2)), ?_⟩
  rw [isotropicState, trace_add, trace_smul, trace_smul,
    (isDensityOperator_maxEntangled (n := d)).2, trace_one]
  simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- The isotropic state has overlap `p + (1 - p)/d²` with `Φ`. -/
theorem maxEntangledOverlap_isotropicState [NeZero d] (p : ℝ) :
    maxEntangledOverlap (isotropicState d p) = p + (1 - p) / (d : ℝ) ^ 2 := by
  rw [maxEntangledOverlap, isotropicState, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    maxEntangled_projector, Matrix.mul_one, trace_add, trace_smul, trace_smul,
    (isDensityOperator_maxEntangled (n := d)).2]
  simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]

/-- With an isotropic state the average fidelity is `p + (1 - p)/d`. At `p = 0`, the maximally mixed
state, it is `1/d`, the value of a guess. -/
theorem teleportFidelity_isotropicState [Fintype κ] [DecidableEq κ] [NeZero d]
    {U : κ → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    teleportFidelity U (isotropicState d p) = p + (1 - p) / d := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [teleportFidelity_eq hU (isDensityOperator_isotropicState h0 h1),
    maxEntangledOverlap_isotropicState]
  field_simp
  ring

/-- The formula for the repeater chain, as a statement about the protocol: with the qubit isotropic
state of parameter `w^k`, where `w = wernerParam F`, the overlap is `endToEndFidelity F k` and the
average fidelity is `teleportAvgFidelity (endToEndFidelity F k)`. The hypotheses say that the link
state of fidelity `F` has `0 ≤ w ≤ 1`.

The isotropic state with parameter `w^k` is taken as given. That swapping `k` links yields it is not
proved here. `RepeaterChain.lean` uses the singlet as target state, which equals `Φ` up to a local
unitary. -/
theorem teleportFidelity_repeaterChain [Fintype κ] [DecidableEq κ]
    {U : κ → Matrix (Fin 2) (Fin 2) ℂ} (hU : IsCompleteUnitaryBasis U) {F : ℝ}
    (h0 : 1 / 4 ≤ F) (h1 : F ≤ 1) (k : ℕ) :
    teleportFidelity U (isotropicState 2 (wernerParam F ^ k)) =
      teleportAvgFidelity (endToEndFidelity F k) := by
  have hw0 : 0 ≤ wernerParam F := by unfold wernerParam; linarith
  have hw1 : wernerParam F ≤ 1 := by unfold wernerParam; linarith
  rw [teleportFidelity_qubit hU
    (isDensityOperator_isotropicState (pow_nonneg hw0 k) (pow_le_one₀ hw0 hw1)),
    maxEntangledOverlap_isotropicState]
  congr 1
  unfold endToEndFidelity
  push_cast
  ring

/-- With the isotropic state of parameter `w^k`, `w = wernerParam F`, the protocol exceeds the
classical value `2/3` iff `w^k > 1/3`. As in `teleportFidelity_repeaterChain` the state is taken as
given. -/
theorem teleportFidelity_repeaterChain_gt_iff [Fintype κ] [DecidableEq κ]
    {U : κ → Matrix (Fin 2) (Fin 2) ℂ} (hU : IsCompleteUnitaryBasis U) {F : ℝ}
    (h0 : 1 / 4 ≤ F) (h1 : F ≤ 1) (k : ℕ) :
    2 / 3 < teleportFidelity U (isotropicState 2 (wernerParam F ^ k)) ↔
      1 / 3 < wernerParam F ^ k := by
  rw [teleportFidelity_repeaterChain hU h0 h1, teleport_useful_over_chain]

/-! ## Examples of measurement bases -/

/-- A unitary error basis of the library with `d²` elements is a measurement basis. -/
theorem UnitaryErrorBasis.isCompleteUnitaryBasis {M : ℕ} (E : UnitaryErrorBasis d M)
    (h : M + 1 = d * d) : IsCompleteUnitaryBasis E.op :=
  ⟨E.op_unitary, E.op_orthonormal, by rw [Fintype.card_fin, h]⟩

/-- The Pauli matrices are a measurement basis for qubits: this is the protocol of
Bennett et al. -/
theorem pauliUEB_isCompleteUnitaryBasis : IsCompleteUnitaryBasis pauliUEB.op :=
  pauliUEB.isCompleteUnitaryBasis (by norm_num)

/-- The shift and clock matrices `X^a Z^b` on `ℂᵈ`:
`(X^a Z^b)(i, j) = δ_{i, j + a} ζ^{b j}` with `ζ = exp(2πi/d)`. -/
noncomputable def clockShift (d : ℕ) [NeZero d] (q : Fin d × Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if i = j + q.1 then
    Complex.exp (2 * Real.pi * Complex.I / d) ^ ((q.2 : ℕ) * (j : ℕ)) else 0

/-- For `d = 3` the shift and clock matrices are the Weyl operators of `QutritWeyl.lean`. -/
theorem clockShift_three (a b : Fin 3) : clockShift 3 (a, b) = weylOp a b := by
  ext i j
  simp [clockShift, weylOp, omega3]

private theorem clock_phase_sum (d : ℕ) [NeZero d] (b b' : Fin d) :
    ∑ x : Fin d, star (Complex.exp (2 * Real.pi * Complex.I / d) ^ ((b : ℕ) * (x : ℕ))) *
      Complex.exp (2 * Real.pi * Complex.I / d) ^ ((b' : ℕ) * (x : ℕ)) =
        if b = b' then (d : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp d (NeZero.ne d)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (NeZero.ne d)
  have hz : ζ ≠ 0 := by
    intro h
    simp [h] at hn
  have hs : star ζ = ζ⁻¹ := (Complex.inv_eq_conj hn).symm
  have h1 : ∀ x : Fin d, star (ζ ^ ((b : ℕ) * (x : ℕ))) * ζ ^ ((b' : ℕ) * (x : ℕ)) =
      (ζ⁻¹ ^ (b : ℕ) * ζ ^ (b' : ℕ)) ^ (x : ℕ) := by
    intro x
    rw [star_pow, hs, mul_pow, pow_mul, pow_mul]
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun x => (ζ⁻¹ ^ (b : ℕ) * ζ ^ (b' : ℕ)) ^ x) d]
  by_cases h : b = b'
  · subst h
    have h2 : ζ⁻¹ ^ (b : ℕ) * ζ ^ (b : ℕ) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
    simp only [h2, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ite_true]
  · have h2 : ζ⁻¹ ^ (b : ℕ) * ζ ^ (b' : ℕ) ≠ 1 := by
      intro h3
      rw [inv_pow, inv_mul_eq_one₀ (pow_ne_zero _ hz)] at h3
      exact h (Fin.ext (hζ.pow_inj b.isLt b'.isLt h3))
    have h3 := geom_sum_mul (ζ⁻¹ ^ (b : ℕ) * ζ ^ (b' : ℕ)) d
    have h4 : (ζ⁻¹ ^ (b : ℕ) * ζ ^ (b' : ℕ)) ^ d = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (b : ℕ), mul_comm (b' : ℕ), pow_mul, pow_mul,
        inv_pow, hζ.pow_eq_one, inv_one, one_pow, one_pow, one_mul]
    rw [h4, sub_self] at h3
    simp only [h, ite_false]
    exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h2)

/-- **The `d²` shift and clock matrices are a measurement basis for every `d ≥ 1`.** So the theorems
of this file apply in every dimension. -/
theorem clockShift_isCompleteUnitaryBasis (d : ℕ) [NeZero d] :
    IsCompleteUnitaryBasis (clockShift d) := by
  have hn : ∀ n : ℕ, star (Complex.exp (2 * Real.pi * Complex.I / d) ^ n) *
      Complex.exp (2 * Real.pi * Complex.I / d) ^ n = 1 := by
    intro n
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I / d)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one
        (Complex.isPrimitiveRoot_exp d (NeZero.ne d)).pow_eq_one (NeZero.ne d)
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, h1]
    simp
  refine ⟨fun q => ?_, fun q q' => ?_, by simp⟩
  · ext j j'
    rw [Matrix.mul_apply, Finset.sum_eq_single (j + q.1)
      (fun i _ hi => by simp [conjTranspose_apply, clockShift, hi]) (by simp), Matrix.one_apply]
    by_cases h : j = j'
    · subst h
      simpa [conjTranspose_apply, clockShift] using hn ((q.2 : ℕ) * (j : ℕ))
    · simp [conjTranspose_apply, clockShift, h]
  · obtain ⟨a, b⟩ := q
    obtain ⟨a', b'⟩ := q'
    have h1 : ((clockShift d (a, b))ᴴ * clockShift d (a', b')).trace =
        ∑ j : Fin d, if a = a' then
          star (Complex.exp (2 * Real.pi * Complex.I / d) ^ ((b : ℕ) * (j : ℕ))) *
            Complex.exp (2 * Real.pi * Complex.I / d) ^ ((b' : ℕ) * (j : ℕ)) else 0 := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single (j + a)
        (fun i _ hi => by simp [conjTranspose_apply, clockShift, hi]) (by simp)]
      by_cases h : a = a' <;> simp [conjTranspose_apply, clockShift, h]
    rw [h1]
    by_cases h : a = a'
    · simp only [h, ite_true, clock_phase_sum, Prod.mk.injEq, true_and]
    · simp [h]

end SKEFTHawking.QuantumNetwork
