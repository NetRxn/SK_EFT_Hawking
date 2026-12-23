/-
Copyright (c) 2026 John Roehm. All rights reserved.
-/

import SKEFTHawking.FKLW.MukhopadhyayToffoliUnconditional
import QuantumInfo.ForMathlib.Majorization

/-!
# A transfer-minor certificate for three-qubit Clifford+CCZ words

A factorization of twice the CCZ channel through fourteen columns modulo two
forces every twenty-two row minor of the integral gate matrix to be divisible
by 2⁸. Cauchy–Binet propagates this through the actual ordered circuit. Thus
a marked minor of four times the target channel can exclude every word using
at most two CCZ gates. The finite factorization and target witness are inputs.
-/

set_option autoImplicit false

noncomputable section

namespace SKEFTHawking.FKLW.MukhopadhyayCCZ.ToffoliMinor

open Matrix
open SKEFTHawking.FKLW.CliffordCCZ (CCZ_mat)

/-- Index order of the three-qubit Hermitian Pauli channel. -/
abbrev Pauli := Fin 4 × Fin 4 × Fin 4

/-- A common divisor of fixed-size minors, allowing repeated row or column indices. -/
def MinorDvd {ι κ : Type} (m : ℕ) (d : ℤ) (M : Matrix ι κ ℤ) : Prop :=
  ∀ r : Fin m → ι, ∀ c : Fin m → κ, d ∣ (M.submatrix r c).det

/-- The common divisors multiply, even for rectangular factors. -/
theorem minorDvd_mul {ι κ ν : Type} [Fintype κ] {m : ℕ} {a b : ℤ}
    {X : Matrix ι κ ℤ} {Y : Matrix κ ν ℤ}
    (hX : MinorDvd m a X) (hY : MinorDvd m b Y) :
    MinorDvd m (a * b) (X * Y) := by
  let _ : LinearOrder κ := LinearOrder.lift' _ (Fintype.equivFin κ).injective
  intro r c
  rw [Matrix.submatrix_mul X Y r id c Function.bijective_id, cauchyBinet]
  refine Finset.dvd_sum fun s _ ↦ ?_
  rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
  exact mul_dvd_mul (hX _ _) (hY _ _)

private theorem tail_count {m d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : Fin m ↪ Fin d ⊕ ι) :
    m - d ≤ (Finset.univ.filter fun i ↦ (r i).isRight).card := by
  let t := Finset.univ.filter fun i ↦ ¬(r i).isRight
  have h : t.card ≤ (Finset.univ.image (Sum.inl : Fin d → Fin d ⊕ ι)).card := by
    apply Finset.card_le_card_of_injOn r _ r.injective.injOn
    intro i hi
    change i ∈ t at hi
    have hi' := (Finset.mem_filter.mp hi).2
    change r i ∈ Finset.univ.image (Sum.inl : Fin d → Fin d ⊕ ι)
    cases he : r i with
    | inl j => exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    | inr j => simp [he] at hi'
  have ht : t.card ≤ d := h.trans (by simpa using
    (Finset.card_image_le (s := Finset.univ) (f := (Sum.inl : Fin d → Fin d ⊕ ι))))
  have hc := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i ↦ (r i).isRight)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  dsimp [t] at ht
  omega

/-- Appending even rows forces a power of two into every sufficiently large minor. -/
private theorem even_rows {m d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (Q : Matrix (Fin d) κ ℤ) (R : Matrix ι κ ℤ) :
    MinorDvd m ((2 : ℤ) ^ (m - d)) (fromRows Q ((2 : ℤ) • R)) := by
  intro r c
  by_cases hr : Function.Injective r
  · let v : Fin m → ℤ := fun i ↦ if (r i).isRight then 2 else 1
    have heq : (fromRows Q ((2 : ℤ) • R)).submatrix r c =
        Matrix.of (fun i j ↦ v i * ((fromRows Q R).submatrix r c) i j) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, v]
      cases r i <;> simp [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    rw [heq, Matrix.det_mul_column]
    apply dvd_mul_of_dvd_left
    have hv : (∏ i, v i) =
        (2 : ℤ) ^ (Finset.univ.filter fun i ↦ (r i).isRight).card := by
      simp only [v, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
    rw [hv]
    exact pow_dvd_pow _ (tail_count ⟨r, hr⟩)
  · unfold Function.Injective at hr
    push Not at hr
    obtain ⟨i, j, hij, hne⟩ := hr
    rw [Matrix.det_zero_of_row_eq hne (by ext k; simp [hij])]
    exact dvd_zero _

/-- A short factorization modulo two yields a common divisor for all the minors. -/
theorem minorDvd_of_factor {m d : ℕ} {ι κ : Type} [Fintype κ] [DecidableEq κ]
    (P : Matrix ι (Fin d) ℤ) (Q : Matrix (Fin d) κ ℤ) (R : Matrix ι κ ℤ) :
    MinorDvd m ((2 : ℤ) ^ (m - d)) (P * Q + (2 : ℤ) • R) := by
  have h := minorDvd_mul (X := fromCols P R) (a := 1) (fun _ _ ↦ one_dvd _)
    (even_rows (m := m) Q (1 : Matrix κ κ ℤ))
  rwa [one_mul, Matrix.fromCols_mul_fromRows, Matrix.mul_smul, Matrix.mul_one] at h

/-- The actual Clifford generator has an integral channel, with no denominator cost. -/
theorem clifford_integral (c : Fin 9) :
    ∃ A : Matrix Pauli Pauli ℤ,
      A.map (Int.castRingHom ℂ) = channelRep (gateMatrix (.clifford c)) := by
  obtain ⟨σ, ε, hε, heq⟩ := gateMatrix_clifford_channelRep_isSignedPerm c
  have h : ∀ i j, ∃ z : ℤ, (z : ℂ) = signedPermMatrix σ ε i j := by
    intro i j
    by_cases hij : i = σ j
    · rcases hε j with hj | hj
      · exact ⟨1, by simp [signedPermMatrix, hij, hj]⟩
      · exact ⟨-1, by simp [signedPermMatrix, hij, hj]⟩
    · exact ⟨0, by simp [signedPermMatrix, hij]⟩
  choose f hf using h
  refine ⟨Matrix.of f, ?_⟩
  rw [heq]
  ext i j
  exact hf i j

/-- Doubling the channel of the literal CCZ gives an integral matrix. -/
theorem ccz_integral :
    ∃ B : Matrix Pauli Pauli ℤ, B.map (Int.castRingHom ℂ) = (2 : ℂ) • channelRep CCZ_mat := by
  choose f hf using channelRep_CCZ_isHalfInt
  refine ⟨Matrix.of f, ?_⟩
  ext i j
  change (f i j : ℂ) = 2 * channelRep CCZ_mat i j
  rw [hf]
  ring

/-- One integer representative for each gate. The product is ordered as in `interp`. -/
def wordMatrix (A : Fin 9 → Matrix Pauli Pauli ℤ) (B : Matrix Pauli Pauli ℤ) :
    List CliffordCCZGate → Matrix Pauli Pauli ℤ
  | [] => 1
  | .clifford c :: gs => A c * wordMatrix A B gs
  | .ccz :: gs => B * wordMatrix A B gs

/-- The ordered product of the integral representatives clears exactly one factor
of two per CCZ, whether or not the final entries admit additional cancellation. -/
theorem wordMatrix_cast (A : Fin 9 → Matrix Pauli Pauli ℤ) (B : Matrix Pauli Pauli ℤ)
    (hA : ∀ c, (A c).map (Int.castRingHom ℂ) = channelRep (gateMatrix (.clifford c)))
    (hB : B.map (Int.castRingHom ℂ) = (2 : ℂ) • channelRep CCZ_mat)
    (gs : List CliffordCCZGate) :
    (wordMatrix A B gs).map (Int.castRingHom ℂ) =
      (2 : ℂ) ^ toffoliCount gs • channelRep (interp gs) := by
  induction gs with
  | nil =>
    rw [wordMatrix, Matrix.map_one _ (map_zero _) (map_one _), interp_nil, channelRep_one]
    simp [toffoliCount]
  | cons g gs ih =>
    rw [interp_cons, channelRep_mul]
    cases g with
    | clifford c =>
      rw [wordMatrix, Matrix.map_mul, hA, ih, Matrix.mul_smul, toffoliCount_clifford]
    | ccz =>
      rw [wordMatrix, Matrix.map_mul, hB, ih, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, toffoliCount_ccz, pow_succ]
      rfl

/-- Each CCZ contributes eight factors of two to every marked integral minor. -/
theorem wordMatrix_minor (A : Fin 9 → Matrix Pauli Pauli ℤ) (B : Matrix Pauli Pauli ℤ)
    (hB : MinorDvd 22 ((2 : ℤ) ^ 8) B) (gs : List CliffordCCZGate) :
    MinorDvd 22 ((2 : ℤ) ^ (8 * toffoliCount gs)) (wordMatrix A B gs) := by
  induction gs with
  | nil =>
    change MinorDvd 22 ((2 : ℤ) ^ (8 * 0)) _
    simp only [mul_zero, pow_zero]
    exact fun _ _ ↦ one_dvd _
  | cons g gs ih =>
    cases g with
    | clifford c =>
      rw [wordMatrix, toffoliCount_clifford]
      simpa only [one_mul] using
        minorDvd_mul (X := A c) (a := 1) (fun _ _ ↦ one_dvd _) ih
    | ccz =>
      rw [wordMatrix, toffoliCount_ccz, Nat.mul_add, Nat.mul_one, Nat.add_comm, pow_add]
      exact minorDvd_mul hB ih

/-- If a word costs at most two, clearing four times its channel always yields a
multiple of 2¹⁶ in the marked determinant, including words costing zero or one. -/
theorem scaled_minor_dvd_of_count_le_two
    (P : Matrix Pauli (Fin 14) ℤ) (Q : Matrix (Fin 14) Pauli ℤ) (R : Matrix Pauli Pauli ℤ)
    (T : Matrix (Fin 22) (Fin 22) ℤ) (rows cols : Fin 22 → Pauli)
    (hB : (P * Q + (2 : ℤ) • R).map (Int.castRingHom ℂ) = (2 : ℂ) • channelRep CCZ_mat)
    (gs : List CliffordCCZGate)
    (hT : T.map (Int.castRingHom ℂ) = (4 : ℂ) • ((channelRep (interp gs)).submatrix rows cols))
    (hk : toffoliCount gs ≤ 2) :
    (2 : ℤ) ^ 16 ∣ T.det := by
  choose A hA using clifford_integral
  let B := P * Q + (2 : ℤ) • R
  let k := toffoliCount gs
  let W := (wordMatrix A B gs).submatrix rows cols
  have hW : (2 : ℤ) ^ (8 * k) ∣ W.det :=
    wordMatrix_minor A B (minorDvd_of_factor P Q R) gs rows cols
  have ht : T = ((2 : ℤ) ^ (2 - k)) • W := by
    ext i j
    apply Int.cast_injective (α := ℂ)
    have htij := congrArg (fun M : Matrix (Fin 22) (Fin 22) ℂ ↦ M i j) hT
    have hwij := congrArg (fun M : Matrix Pauli Pauli ℂ ↦ M (rows i) (cols j))
      (wordMatrix_cast A B hA hB gs)
    change (T i j : ℂ) = 4 * channelRep (interp gs) (rows i) (cols j) at htij
    change (W i j : ℂ) = 2 ^ k * channelRep (interp gs) (rows i) (cols j) at hwij
    change (T i j : ℂ) = (↑((2 : ℤ) ^ (2 - k) * W i j) : ℂ)
    push_cast
    rw [htij, hwij, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    norm_num
  rw [ht, Matrix.det_smul, Fintype.card_fin, ← pow_mul]
  have hpow : 16 ≤ (2 - k) * 22 + 8 * k := by
    change k ≤ 2 at hk
    omega
  apply dvd_trans (pow_dvd_pow (2 : ℤ) hpow)
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) hW

/-- A finite transfer certificate gives a lower bound for every channel-equivalent
three-qubit implementation, independently of its global phase. -/
theorem three_le_toffoliCount (U : Matrix (Fin 8) (Fin 8) ℂ)
    (P : Matrix Pauli (Fin 14) ℤ) (Q : Matrix (Fin 14) Pauli ℤ) (R : Matrix Pauli Pauli ℤ)
    (T : Matrix (Fin 22) (Fin 22) ℤ) (rows cols : Fin 22 → Pauli)
    (hB : (P * Q + (2 : ℤ) • R).map (Int.castRingHom ℂ) = (2 : ℂ) • channelRep CCZ_mat)
    (hT : T.map (Int.castRingHom ℂ) = (4 : ℂ) • ((channelRep U).submatrix rows cols))
    (hdet : ¬(2 : ℤ) ^ 16 ∣ T.det)
    (gs : List CliffordCCZGate) (heq : channelRep (interp gs) = channelRep U) :
    3 ≤ toffoliCount gs := by
  by_contra h
  apply hdet
  apply scaled_minor_dvd_of_count_le_two P Q R T rows cols hB gs _ (by omega)
  rwa [heq]

/-- The minor certificate also bounds the repository's exact Toffoli cost. -/
theorem three_le_toffoliCost (U : Matrix (Fin 8) (Fin 8) ℂ) (hU : IsExactlyCliffordCCZ U)
    (P : Matrix Pauli (Fin 14) ℤ) (Q : Matrix (Fin 14) Pauli ℤ) (R : Matrix Pauli Pauli ℤ)
    (T : Matrix (Fin 22) (Fin 22) ℤ) (rows cols : Fin 22 → Pauli)
    (hB : (P * Q + (2 : ℤ) • R).map (Int.castRingHom ℂ) = (2 : ℂ) • channelRep CCZ_mat)
    (hT : T.map (Int.castRingHom ℂ) = (4 : ℂ) • ((channelRep U).submatrix rows cols))
    (hdet : ¬(2 : ℤ) ^ 16 ∣ T.det) : 3 ≤ toffoliCost U := by
  apply le_csInf
  · obtain ⟨gs, hgs⟩ := hU
    exact ⟨toffoliCount gs, gs, hgs, rfl⟩
  · rintro b ⟨gs, hgs, rfl⟩
    exact three_le_toffoliCount U P Q R T rows cols hB hT hdet gs (congrArg channelRep hgs)

end SKEFTHawking.FKLW.MukhopadhyayCCZ.ToffoliMinor

end
