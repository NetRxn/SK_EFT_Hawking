import SKEFTHawking.ADW.FiniteGrassmannCoframe

/-!
# Charge exchange on simplicial frame coefficients

With independent barred and unbarred coordinates the exchange reverses the
endpoints of a bilinear. Its action on the matrix is complex linear. The separate
quaternionic reality operation also conjugates scalars. These identities concern
fixed links and give no statement about integration.
-/

namespace SKEFTHawking.ADW.SimplicialSelection

open FiniteGrassmannCoframe Matrix
noncomputable section

private abbrev Block := Matrix (Fin 2) (Fin 2) ℂ

/-- Paired spin components in the two chiral blocks. -/
def mate : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![1, 0, 3, 2] (by decide)

/-- Sign of the unique nonzero entry in each row of the exchange matrix. -/
def signJ : Fin 4 → ℂ := ![1, -1, 1, -1]

private def ε : Block := !![0, 1; -1, 0]

/-- The same symplectic form on the two independent Weyl blocks. -/
def J : Matrix (Fin 4) (Fin 4) ℂ :=
  reindex diracIndex diracIndex (fromBlocks ε 0 0 ε)

theorem J_blocks : J = reindex diracIndex diracIndex
    (fromBlocks (Complex.I • σ_y) 0 0 (Complex.I • σ_y)) := by
  have h : ε = Complex.I • σ_y := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [ε, σ_y]
  rw [J, h]

theorem J_apply (i j : Fin 4) : J i j = if mate i = j then signJ i else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem mate_mate (i : Fin 4) : mate (mate i) = i := by
  fin_cases i <;> rfl

theorem signJ_mate (i : Fin 4) : signJ (mate i) = -signJ i := by
  fin_cases i <;> first | rfl | exact (neg_neg _).symm

theorem signJ_mul_self (i : Fin 4) : signJ i * signJ i = 1 := by
  fin_cases i <;> norm_num [signJ]

theorem J_transpose : Jᵀ = -J := by
  ext i j
  rw [transpose_apply, Matrix.neg_apply, J_apply, J_apply]
  by_cases h : mate i = j
  · subst j
    simp [mate_mate, signJ_mate]
  · have h' : mate j ≠ i := fun e ↦ h (e ▸ mate_mate j)
    simp [h, h']

theorem J_mul_J : J * J = -1 := by
  ext i j
  rw [Matrix.neg_apply, Matrix.one_apply]
  simp only [↓Matrix.mul_apply, J_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, mate_mate, signJ_mate]
  split <;> simp [signJ_mul_self]

/-- Complex-linear coefficient operation for a charge exchange that swaps endpoints. -/
def sharp (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := -J * Xᵀ * J

theorem sharp_entry (X : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    sharp X (mate j) (mate i) = signJ i * signJ j * X i j := by
  rw [sharp, ← J_transpose]
  simp [↓Matrix.mul_apply, J_apply, mul_ite, mul_comm, mul_left_comm, mul_assoc]

theorem sharp_one : sharp 1 = 1 := by
  simp [sharp, J_mul_J]

theorem sharp_add (X Y : Matrix (Fin 4) (Fin 4) ℂ) : sharp (X + Y) = sharp X + sharp Y := by
  simp only [sharp, transpose_add, mul_add, add_mul]

theorem sharp_smul (c : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) : sharp (c • X) = c • sharp X := by
  simp only [sharp, transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem sharp_mul (X Y : Matrix (Fin 4) (Fin 4) ℂ) : sharp (X * Y) = sharp Y * sharp X := by
  simp only [sharp, transpose_mul]
  rw [mul_assoc (-J * Yᵀ) J, ← mul_assoc J, ← mul_assoc J, mul_neg, J_mul_J,
    neg_neg, one_mul]
  simp only [mul_assoc]

theorem sharp_involutive : Function.Involutive sharp := by
  intro X
  simp only [sharp, transpose_mul, transpose_neg, J_transpose, transpose_transpose, neg_neg]
  rw [← mul_assoc, neg_mul, mul_neg, J_mul_J, neg_neg, neg_mul, one_mul, neg_mul,
    mul_assoc, J_mul_J, mul_neg, mul_one, neg_neg]

/- On one Weyl block the operation is exactly the two-dimensional adjugate. -/
private theorem symplectic_adjugate (A : Block) : -ε * Aᵀ * ε = A.adjugate := by
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ε, ↓Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]

private theorem sharp_blocks (A B C D : Block) :
    sharp (reindex diracIndex diracIndex (fromBlocks A B C D)) =
      reindex diracIndex diracIndex
        (fromBlocks A.adjugate C.adjugate B.adjugate D.adjugate) := by
  rw [sharp, J, transpose_reindex, fromBlocks_transpose]
  let E := reindexAlgEquiv ℂ ℂ diracIndex
  change -E (fromBlocks ε 0 0 ε) * E (fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ) *
      E (fromBlocks ε 0 0 ε) = E _
  rw [← map_neg, ← map_mul, ← map_mul]
  simp only [fromBlocks_neg, fromBlocks_multiply, neg_zero, mul_zero, zero_mul, add_zero,
    zero_add, symplectic_adjugate]

private theorem q_adjugate (C : Fin 4) : (q C).adjugate = (q C)ᴴ := by
  rw [adjugate_fin_two]
  ext i j
  fin_cases C <;> fin_cases i <;> fin_cases j <;>
    norm_num [q, σ_x, σ_y, σ_z, conjTranspose_apply]

theorem sharp_gamma (C : Fin 4) : sharp (gamma C) = gamma C := by
  simp only [gamma, sharp_blocks, adjugate_zero, ← adjugate_conjTranspose, q_adjugate,
    conjTranspose_conjTranspose]

private theorem su2_adjugate (A : SU2) : A.val.adjugate = A.valᴴ := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.mp A.property
  apply left_inv_eq_right_inv
  · rw [adjugate_mul, hd, one_smul]
  · exact mem_unitaryGroup_iff.mp hu

/-- The two SU(2) factors are independent. Reversing a link takes its adjoint. -/
theorem sharp_dirac (U : Spin4) : sharp (dirac U) = (dirac U)ᴴ := by
  simp only [dirac, sharp_blocks, adjugate_zero, su2_adjugate, conjTranspose_reindex,
    fromBlocks_conjTranspose, conjTranspose_zero]

theorem sharp_dirac_dagger (U : Spin4) : sharp (dirac U)ᴴ = dirac U := by
  rw [← sharp_dirac, sharp_involutive]

/-- The transported coefficient in the endpoint difference is fixed. -/
theorem sharp_transport (C : Fin 4) (U : Spin4) :
    sharp ((dirac U)ᴴ * gamma C * dirac U) = (dirac U)ᴴ * gamma C * dirac U := by
  rw [sharp_mul, sharp_mul, sharp_dirac, sharp_gamma, sharp_dirac_dagger, mul_assoc]

/-- After exchanging endpoints the forward coefficient is the reverse coefficient. -/
theorem sharp_forward (C : Fin 4) (U : Spin4) :
    sharp (gamma C * dirac U) = (dirac U)ᴴ * gamma C := by
  rw [sharp_mul, sharp_gamma, sharp_dirac]

/-- The opposite exchange gives the forward coefficient, reversing the hop difference. -/
theorem sharp_reverse (C : Fin 4) (U : Spin4) :
    sharp ((dirac U)ᴴ * gamma C) = gamma C * dirac U := by
  rw [sharp_mul, sharp_gamma, sharp_dirac_dagger]

/-- The separate antilinear operation, acting without any exchange of endpoints. -/
def quaternionic (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := sharp Xᴴ

theorem quaternionic_add (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    quaternionic (X + Y) = quaternionic X + quaternionic Y := by
  simp only [quaternionic, conjTranspose_add, sharp_add]

theorem quaternionic_smul (c : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    quaternionic (c • X) = star c • quaternionic X := by
  simp only [quaternionic, conjTranspose_smul, sharp_smul]

theorem quaternionic_mul (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    quaternionic (X * Y) = quaternionic X * quaternionic Y := by
  simp only [quaternionic, conjTranspose_mul, sharp_mul]

theorem quaternionic_involutive : Function.Involutive quaternionic := by
  have h : Jᴴ = -J := by
    rw [← J_transpose]
    ext i j
    rw [conjTranspose_apply, transpose_apply, J_apply]
    split <;> simp [signJ]
    fin_cases j <;> simp
  have commute (X : Matrix (Fin 4) (Fin 4) ℂ) : (sharp X)ᴴ = sharp Xᴴ := by
    simp only [sharp, conjTranspose_mul, conjTranspose_neg, h, neg_neg,
      conjTranspose_transpose, transpose_conjTranspose, mul_assoc]
  intro X
  simp only [quaternionic, commute, conjTranspose_conjTranspose]
  exact sharp_involutive X

theorem quaternionic_gamma (C : Fin 4) : quaternionic (gamma C) = gamma C := by
  rw [quaternionic, gamma_hermitian, sharp_gamma]

theorem quaternionic_dirac (U : Spin4) : quaternionic (dirac U) = dirac U :=
  sharp_dirac_dagger U

/-- Conjugating the imaginary scalar in an endpoint coefficient reverses its sign. -/
theorem quaternionic_transport_I (C : Fin 4) (U : Spin4) :
    quaternionic (Complex.I • ((dirac U)ᴴ * gamma C * dirac U)) =
      -(Complex.I • ((dirac U)ᴴ * gamma C * dirac U)) := by
  rw [quaternionic_smul, quaternionic, conjTranspose_mul, conjTranspose_mul,
    gamma_hermitian, conjTranspose_conjTranspose, ← mul_assoc, sharp_transport]
  simp

end

end SKEFTHawking.ADW.SimplicialSelection
