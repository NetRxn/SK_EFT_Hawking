import SKEFTHawking.AlgebraicRokhlin
import SKEFTHawking.UnitCancellationEichler

/-!
# Characteristic squares and the lattice signature

Adjoining the plane with Gram matrix `diag(1, -1)` makes any unimodular form odd and
indefinite. Extending a characteristic vector by `(1, 1)` preserves its square exactly.
The classification of odd indefinite unimodular forms then reduces the congruence to
the square of an odd integer modulo eight.
-/

namespace SKEFTHawking

open Matrix

variable {n : ℕ}

/-- On a signed unit diagonal every characteristic coordinate is odd. -/
private theorem charSquare_pmDiagonal (d : Fin n → ℤ) (hd : ∀ i, d i = 1 ∨ d i = -1)
    (b : Fin n → ℤ) (hb : IsCharQ (diagonal d) b) :
    (b ⬝ᵥ diagonal d *ᵥ b) % 8 = latticeSig (diagonal d) % 8 := by
  rw [latticeSig_pmDiagonal d hd]
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  rw [dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have hi := hb.diag i
  rw [mulVec_diagonal, diagonal_apply_eq] at hi
  have hodd : Odd (b i) := by
    apply Int.odd_iff.mpr
    rcases hd i with h | h <;> rw [h] at hi <;> omega
  rw [mulVec_diagonal, show b i * (d i * b i) - d i = d i * (b i ^ 2 - 1) by ring]
  exact dvd_mul_of_dvd_right (Int.eight_dvd_sq_sub_one_of_odd hodd) _

/-- Transport the characteristic vector and its quadratic value in the same direction. -/
private theorem charSquare_indefinite (T : Matrix (Fin n) (Fin n) ℤ) (hs : Tᵀ = T)
    (hu : IsUnimodular T) (ho : ∃ i, ¬ 2 ∣ T i i) (hlt : (latticeSig T).natAbs < n)
    (c : Fin n → ℤ) (hc : IsCharQ T c) :
    (c ⬝ᵥ T *ᵥ c) % 8 = latticeSig T % 8 := by
  obtain ⟨hp, hn⟩ := indefinite_of_abs_sig_lt T hs hu hlt
  obtain ⟨_, ⟨d, hd, rfl⟩, hcongr⟩ := odd_indefinite_pmDiagonal_unconditional T hs hu ho hp hn
  -- Choose P with Pᵀ (diagonal d) P = T, so the diagonal coordinates of c are P c.
  obtain ⟨P, hP, hPT⟩ := hcongr.symm
  have h := charSquare_pmDiagonal d hd (P *ᵥ c) (IsCharQ.congr hP hPT hc)
  rw [bil_congr_matrix, hPT, hcongr.latticeSig] at h
  exact h

/-- Adjoin a diagonal block and extend the vector by ones. The new rows satisfy the
characteristic congruence with equality, and their contribution to the square is the trace. -/
private theorem charSquare_extend {m k : ℕ} (e : Fin n ⊕ Fin m ≃ Fin k)
    (M : Matrix (Fin n) (Fin n) ℤ) (d : Fin m → ℤ) (c : Fin n → ℤ) (hc : IsCharacteristic M c) :
    let T := reindex e e (fromBlocks M 0 0 (diagonal d))
    let C := Sum.elim c (fun _ : Fin m ↦ (1 : ℤ)) ∘ e.symm
    Tᵀ = T → IsCharQ T C ∧ C ⬝ᵥ T *ᵥ C = selfPairing M c + ∑ i, d i := by
  intro T C hs
  have hmul : T *ᵥ C = Sum.elim (M *ᵥ c) d ∘ e.symm := by
    have hC : C ∘ e = Sum.elim c (fun _ : Fin m ↦ (1 : ℤ)) := by
      funext i
      simp [C]
    unfold T
    rw [reindex_apply, submatrix_mulVec_equiv _ _ _ e.symm,
      Equiv.symm_symm, hC, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    have hdiag : diagonal d *ᵥ (fun _ : Fin m ↦ (1 : ℤ)) = d := by
      funext i
      rw [mulVec_diagonal, mul_one]
    exact congrArg (fun y ↦ Sum.elim (M *ᵥ c) y ∘ e.symm) hdiag
  constructor
  · apply isCharQ_of_diag hs
    intro i
    rw [hmul, Function.comp_apply]
    unfold T
    rw [reindex_apply, submatrix_apply]
    rcases e.symm i with j | j
    · exact Int.modEq_iff_dvd.mp (Int.ModEq.symm (show (M *ᵥ c) j ≡ M j j [ZMOD 2] from hc j))
    · simp
  · rw [hmul]
    unfold C
    rw [comp_equiv_dotProduct_comp_equiv, sumElim_dotProduct_sumElim]
    simp only [dotProduct, mulVec, selfPairing, one_mul, Finset.mul_sum, mul_assoc]

/-- Every characteristic vector of a symmetric unimodular integral form has square
congruent modulo eight to its signature. This includes definite forms and rank zero. -/
theorem characteristicSquareModEight_latticeSig (M : Matrix (Fin n) (Fin n) ℤ)
    (hsymm : Mᵀ = M) (hunim : IsUnimodular M) : CharacteristicSquareModEight M (latticeSig M) := by
  let e : Fin n ⊕ Fin 2 ≃ Fin (n + 2) := finSumFinEquiv
  let d : Fin 2 → ℤ := ![1, -1]
  have hd : ∀ i, d i = 1 ∨ d i = -1 := by
    intro i
    fin_cases i <;> simp [d]
  have hsum : ∑ i, d i = 0 := by simp [Fin.sum_univ_two, d]
  let T := reindex e e (fromBlocks M 0 0 (diagonal d))
  have hs : Tᵀ = T := by
    unfold T
    rw [reindex_apply, transpose_submatrix, fromBlocks_transpose, transpose_zero,
      transpose_zero, hsymm, diagonal_transpose]
  have hu : IsUnimodular T := by
    unfold IsUnimodular T
    rw [det_reindex_self, det_fromBlocks_zero₂₁]
    rcases hunim with h | h <;> rcases pmDiagonal_det d hd with h' | h' <;>
      rw [h, h'] <;> norm_num
  have ho : ∃ i, ¬ 2 ∣ T i i := by
    refine ⟨e (Sum.inr 0), ?_⟩
    simp [T, reindex_apply, d]
  have hsig : latticeSig T = latticeSig M := by
    unfold T
    rw [latticeSig_reindexBlocks e M _ (unimodular_radical_eq_bot M hsymm hunim)
      (pmDiagonal_radical d hd), latticeSig_pmDiagonal d hd, hsum, add_zero]
  have hlt : (latticeSig T).natAbs < n + 2 := by
    rw [hsig]
    have := latticeSig_ge M
    have := latticeSig_le M
    omega
  intro c hc
  obtain ⟨hC, hsq⟩ := charSquare_extend e M d c hc hs
  have h := charSquare_indefinite T hs hu ho hlt _ hC
  rw [hsq, hsum, add_zero, hsig] at h
  exact h

/-- The signature of every even unimodular integral form is divisible by eight. -/
theorem serre_even_unimodular_mod8_latticeSig (M : Matrix (Fin n) (Fin n) ℤ)
    (h : IsEvenUnimodular M) : 8 ∣ latticeSig M :=
  serre_even_unimodular_mod8 M (latticeSig M) h
    (characteristicSquareModEight_latticeSig M h.1 h.2.1)

end SKEFTHawking
