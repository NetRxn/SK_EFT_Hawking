import SKEFTHawking.FKLW.MukhopadhyayCCZChannelRep

/-!
# Integral rank correction for the three-qubit CCZ channel

Conjugation by the reflection at basis state seven changes only the coherence
between that state and the other seven. Their real and imaginary parts give
fourteen integral columns in the Hermitian Pauli basis.
-/

namespace SKEFTHawking.FKLW.MukhopadhyayCCZ

open CliffordCCZSU8 TrappedIonSU4 CliffordCCZ
open scoped Matrix
noncomputable section

private abbrev Label := Fin 4 × Fin 4 × Fin 4

private theorem column_integral (r : Label) (i : Fin 8) :
    IsGaussianInt (kronK8 r i 7) := by
  obtain ⟨a, rfl⟩ := bitIso8.surjective i
  rw [← bitIso8_one_one_one, kronK8_bitIso8_apply]
  exact isGaussianInt_mul
    (isGaussianInt_mul (pauli4_entry_isGaussianInt _ _ _) (pauli4_entry_isGaussianInt _ _ _))
    (pauli4_entry_isGaussianInt _ _ _)

private theorem column_swap (r : Label) (i : Fin 8) :
    kronK8 r 7 i = starRingEnd ℂ (kronK8 r i 7) := by
  obtain ⟨a, rfl⟩ := bitIso8.surjective i
  have h (b : Fin 4) (j : Fin 2) : pauli4 b 1 j = starRingEnd ℂ (pauli4 b j 1) := by
    simpa only [Matrix.conjTranspose_apply, starRingEnd_apply] using
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 j) (pauli4_hermitian b)).symm
  rw [← bitIso8_one_one_one, kronK8_bitIso8_apply, kronK8_bitIso8_apply]
  simp only [map_mul, h]

private theorem real_pair (a b c d : ℤ) :
    starRingEnd ℂ ((a : ℂ) + b * Complex.I) * (c + d * Complex.I) +
    starRingEnd ℂ ((c : ℂ) + d * Complex.I) * (a + b * Complex.I) =
      2 * ((a : ℂ) * c + b * d) := by
  simp only [map_add, map_mul, map_intCast, Complex.conj_I]
  linear_combination (-2 * (b : ℂ) * d) * Complex.I_sq

/-- The doubled CCZ transfer matrix is twice the identity minus an integral
Gram matrix with fourteen columns. -/
theorem channelRep_CCZ_gram :
    ∃ V : Matrix (Fin 4 × Fin 4 × Fin 4) (Fin 14) ℤ,
      ((-V) * Vᵀ + (2 : ℤ) • (1 : Matrix _ _ ℤ)).map (Int.castRingHom ℂ) =
        (2 : ℂ) • channelRep CCZ_mat := by
  classical
  have col (r : Label) (i : Fin 7) :
      ∃ a b : ℤ, kronK8 r i.castSucc 7 = (a : ℂ) + b * Complex.I :=
    column_integral r i.castSucc
  choose a b hab using col
  let e : Fin 7 ⊕ Fin 7 ≃ Fin 14 := finSumFinEquiv
  let V : Matrix Label (Fin 14) ℤ := Matrix.of fun r k ↦ Sum.elim (a r) (b r) (e.symm k)
  refine ⟨V, ?_⟩
  ext r s
  have gram : (V * Vᵀ) r s = ∑ i, (a r i * a s i + b r i * b s i) := by
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp [V]
  have cross : (kronK8 r * kronK8 s) 7 7 + (kronK8 s * kronK8 r) 7 7 =
      2 * ((↑((V * Vᵀ) r s) : ℂ) + kronK8 r 7 7 * kronK8 s 7 7) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc (n := 7) (fun i ↦ kronK8 s 7 i * kronK8 r i 7),
      show Fin.last 7 = 7 from rfl, add_add_add_comm, gram, Int.cast_sum, mul_add,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [column_swap r, column_swap s, hab, hab, Int.cast_add, Int.cast_mul, Int.cast_mul]
      exact real_pair _ _ _ _
    · ring
  rw [Matrix.map_apply, Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, channelRep_eq_trace,
    CCZ_mat_conjTranspose, trace_kronK8_CCZ_conj]
  simp only [Int.coe_castRingHom, Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
    apply_ite (Int.cast (R := ℂ)), Int.cast_one, Int.cast_zero]
  linear_combination (1 / 2 : ℂ) * cross

end
end SKEFTHawking.FKLW.MukhopadhyayCCZ
