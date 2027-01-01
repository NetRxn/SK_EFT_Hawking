import Mathlib
import SKEFTHawking.EvenUnimodularTheta
import SKEFTHawking.HyperbolicNormalForm

/-!
# The even unimodular form `D₁₆⁺` of rank 16

The lattice `D₁₆⁺` consists of the vectors of `ℤ¹⁶` with even coordinate sum and of their translates
by `(1/2, ..., 1/2)`. This file gives a Gram matrix `D16plus` of it and compares it with two copies
of `E₈`.

* `D16plus`: the Gram matrix in the basis `b₀ = (1, -1, ..., -1, 1) / 2`, `b₁ = e₁ + e₂` and
  `b_k = e_k - e_{k-1}` for `2 ≤ k ≤ 15`. The matrix `D16basis` has the vectors `2 b_k` as columns,
  and `D16basisᵀ * D16basis = 4 • D16plus` (`D16basis_gram`).
* `D16plus_evenUnimodular`, `D16plus_posDef`: the form is even, unimodular and positive definite.
* `theta_D16plus`: its theta function is that of `E₈ ⊕ E₈`. Both have 480 vectors of norm 2.
* `even_coord_of_norm_two`: a vector of norm 2 has an even coefficient at `b₀`. So the vectors of
  norm 2 do not generate the lattice. In `E₈ ⊕ E₈` they do, since all basis vectors of `e8Sum 2`
  have norm 2.
* `not_intCongr_D16plus_e8Sum`: the two forms are not integrally equivalent.
* `exists_same_theta_not_intCongr`: so for positive-definite even unimodular forms of rank 16 the
  theta function does not determine the form.

All of this is classical (Witt; see Serre, *A Course in Arithmetic*, Ch. V, §1.4 and Ch. VII, §6.6).
No novelty is claimed. Not proved here: that the 16 basis vectors generate all of the lattice
described above (the theorems are about the matrix `D16plus`), and that there are no other forms of
rank 16.
-/

namespace SKEFTHawking.EvenUnimodularD16

open Matrix UpperHalfPlane EvenUnimodularRanks EvenUnimodularTheta

/-! ## The Gram matrix -/

/-- A Gram matrix of `D₁₆⁺`. The diagonal is `4, 2, ..., 2`. The entries `-1` are those of a tree:
the chain `2 - 3 - ... - 15`, with `0` joined to `2` and `1` joined to `3`. All other entries
are `0`. With diagonal entry `2` in place of `4` and eight vertices this is the pattern of
`E8lit`. -/
def D16plus : Matrix (Fin 16) (Fin 16) ℤ := fun i j =>
  if i = j then (if i = 0 then 4 else 2)
  else if (i.val + 1 = j.val ∧ 2 ≤ i.val) ∨ (j.val + 1 = i.val ∧ 2 ≤ j.val) ∨
    (i.val + 2 = j.val ∧ i.val ≤ 1) ∨ (j.val + 2 = i.val ∧ j.val ≤ 1) then -1
  else 0

/-- The columns are `2 b_k` for the basis `b₀ = (1, -1, ..., -1, 1) / 2`, `b₁ = e₁ + e₂`,
`b_k = e_k - e_{k-1}`. Row `r` is the coordinate `r + 1`. -/
def D16basis : Matrix (Fin 16) (Fin 16) ℤ := fun r k =>
  if k.val = 0 then (if r.val = 0 ∨ r.val = 15 then 1 else -1)
  else if k.val = 1 then (if r.val ≤ 1 then 2 else 0)
  else if r.val + 1 = k.val then 2 else if r.val + 2 = k.val then -2 else 0

/-- The inverse of `D16plus`, which is the Gram matrix of the dual basis. -/
def D16inv : Matrix (Fin 16) (Fin 16) ℤ := fun i j =>
  let a := min i.val j.val
  let b := max i.val j.val
  if a = 0 then (if b = 0 then 4 else if b = 1 then 13 else if b = 2 then 15 else 2 * (16 - b))
  else if a = 1 then (if b = 1 then 46 else if b = 2 then 52 else 7 * (16 - b))
  else if a = 2 then (if b = 2 then 60 else 8 * (16 - b))
  else (17 - a) * (16 - b)

/-- `D16plus` is the Gram matrix of the basis in `D16basis`, which carries a factor `2`. -/
theorem D16basis_gram : D16basisᵀ * D16basis = (4 : ℤ) • D16plus := by decide +kernel

/-- `D16inv` is the inverse of `D16plus`. -/
theorem D16plus_mul_inv : D16plus * D16inv = 1 := by decide +kernel

/-- **`D₁₆⁺` is even and unimodular.** -/
theorem D16plus_evenUnimodular : IsEvenUnimodular D16plus := by
  refine ⟨by unfold IsSymmetricInt; decide +kernel, ?_, by unfold IsEven; decide +kernel⟩
  have hdet : D16plus.det * D16inv.det = 1 := by rw [← det_mul, D16plus_mul_inv, det_one]
  exact (Int.eq_one_or_neg_one_of_mul_eq_one' hdet).imp And.left And.left

/-- Four times the form is the sum of the squares of the coordinates, each taken twice. -/
theorem four_mul_quad (v : Fin 16 → ℤ) :
    4 * (v ⬝ᵥ D16plus *ᵥ v) = ∑ r, (D16basis *ᵥ v) r ^ 2 := by
  have h : v ⬝ᵥ (D16basisᵀ * D16basis) *ᵥ v = (D16basis *ᵥ v) ⬝ᵥ (D16basis *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [D16basis_gram, smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  rw [h]
  simp only [dotProduct, sq]

/-- **`D₁₆⁺` is positive definite.** -/
theorem D16plus_posDef : (D16plus.map (Int.cast : ℤ → ℝ)).PosDef := by
  set B : Matrix (Fin 16) (Fin 16) ℝ := D16basis.map (Int.cast : ℤ → ℝ) with hB
  have hgram : Bᴴ * B = (4 : ℝ) • D16plus.map (Int.cast : ℤ → ℝ) := by
    have h := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℤ => M.map (Int.castRingHom ℝ))
      D16basis_gram
    rw [Matrix.map_mul, transpose_map] at h
    rw [conjTranspose_eq_transpose_of_trivial]
    refine h.trans ?_
    ext i j
    simp only [Int.coe_castRingHom, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rfl
  have hdet : B.det ≠ 0 := by
    have h1 : D16basis.det * D16basis.det = 4 ^ 16 * D16plus.det := by
      have h := congrArg det D16basis_gram
      rwa [det_mul, det_transpose, det_smul, Fintype.card_fin] at h
    have h2 : D16basis.det ≠ 0 := by
      intro h0
      rw [h0] at h1
      rcases D16plus_evenUnimodular.2.1 with h | h <;> rw [h] at h1 <;> norm_num at h1
    rw [hB, ← Int.cast_det]
    exact_mod_cast h2
  have hpd : ((4 : ℝ) • D16plus.map (Int.cast : ℤ → ℝ)).PosDef := by
    rw [← hgram]
    exact PosDef.conjTranspose_mul_self B
      (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hdet)))
  have h := hpd.smul (a := (1 / 4 : ℝ)) (by norm_num)
  rwa [smul_smul, (by norm_num : (1 / 4 : ℝ) * 4 = 1), one_smul] at h

/-! ## The theta function -/

/-- **`D₁₆⁺` and `E₈ ⊕ E₈` have the same theta function.** -/
theorem theta_D16plus (τ : ℍ) :
    latticeTheta (D16plus.map (Int.cast : ℤ → ℝ)) τ =
      latticeTheta (d := 16) ((e8Sum 2).map (Int.cast : ℤ → ℝ)) τ :=
  theta_rank_sixteen_unique D16plus_evenUnimodular D16plus_posDef
    (B := e8Sum 2) (e8Sum_evenUnimodular 2) (e8Sum_posDef 2) τ

/-- `D₁₆⁺` has 480 vectors of norm 2, as many as `E₈ ⊕ E₈`. -/
theorem vectorCount_two_D16plus : vectorCount D16plus 2 = 480 :=
  vectorCount_two_rank_sixteen D16plus_evenUnimodular D16plus_posDef

/-! ## The two forms are not equivalent -/

/-- All coordinates, taken twice, have the parity of the coefficient at `b₀`. -/
theorem D16basis_mulVec_emod (v : Fin 16 → ℤ) (r : Fin 16) :
    (D16basis *ᵥ v) r % 2 = v 0 % 2 := by
  have h : ∀ r k, D16basis r k % 2 = if k = 0 then 1 else 0 := by decide +kernel
  rw [mulVec, dotProduct, Finset.sum_int_mod]
  have h1 : ∀ k, D16basis r k * v k % 2 = if k = 0 then v 0 % 2 else 0 := by
    intro k
    rw [Int.mul_emod, h]
    split_ifs with hk
    · subst hk; simp
    · simp
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Int.emod_emod_of_dvd _ dvd_rfl

/-- **The vectors of norm 2 lie in a proper sublattice:** their coefficient at `b₀` is even. If it
is odd, all 16 coordinates are half-integers, and the norm is at least `16 / 4 = 4`. -/
theorem even_coord_of_norm_two {v : Fin 16 → ℤ} (hv : v ⬝ᵥ D16plus *ᵥ v = 2) : 2 ∣ v 0 := by
  by_contra hodd
  have h1 : ∀ r, 1 ≤ (D16basis *ᵥ v) r ^ 2 := by
    intro r
    have h := D16basis_mulVec_emod v r
    have h0 : (D16basis *ᵥ v) r ≠ 0 := by omega
    have := sq_pos_of_ne_zero h0
    omega
  have h2 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => h1 r
  rw [← four_mul_quad, hv] at h2
  simp at h2

/-- No integer matrix, unimodular or not, transforms `D16plus` into `E₈ ⊕ E₈`. -/
theorem transpose_mul_D16plus_mul_ne (P : Matrix (Fin 16) (Fin 16) ℤ) :
    Pᵀ * D16plus * P ≠ e8Sum 2 := by
  intro hP
  -- every column of `P` has norm 2
  have hcol : ∀ j, 2 ∣ P 0 j := by
    intro j
    refine even_coord_of_norm_two (v := P.col j) ?_
    have h1 : (Pᵀ * D16plus * P) j j = P.col j ⬝ᵥ D16plus *ᵥ P.col j := by
      rw [Matrix.mul_assoc, Matrix.mul_apply']
      rfl
    have h2 : ∀ j : Fin 16, (e8Sum 2 : Matrix (Fin 16) (Fin 16) ℤ) j j = 2 := by decide +kernel
    rw [← h1, hP, h2]
  -- so `det P` is even, although its square is a unit
  have hdet : 2 ∣ P.det := by
    rw [det_succ_row_zero]
    exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (Dvd.dvd.mul_left (hcol j) _) _
  have h3 := congrArg det hP
  rw [det_mul, det_mul, det_transpose] at h3
  have h4 : 2 ∣ (e8Sum 2 : Matrix (Fin 16) (Fin 16) ℤ).det := by
    rw [← h3]
    exact Dvd.dvd.mul_left hdet _
  have h5 : (e8Sum 2 : Matrix (Fin 16) (Fin 16) ℤ).det = 1 ∨
      (e8Sum 2 : Matrix (Fin 16) (Fin 16) ℤ).det = -1 := e8Sum_unimodular 2
  omega

/-- **`D₁₆⁺` and `E₈ ⊕ E₈` are not integrally equivalent.** -/
theorem not_intCongr_D16plus_e8Sum : ¬ IntCongr (n := 16) D16plus (e8Sum 2) :=
  fun ⟨P, _, hP⟩ => transpose_mul_D16plus_mul_ne P hP

/-- **The theta function does not determine the form.** There are two positive-definite even
unimodular forms of rank 16 with the same theta function that are not integrally equivalent. -/
theorem exists_same_theta_not_intCongr :
    ∃ A B : Matrix (Fin 16) (Fin 16) ℤ, IsEvenUnimodular A ∧ IsEvenUnimodular B ∧
      (A.map (Int.cast : ℤ → ℝ)).PosDef ∧ (B.map (Int.cast : ℤ → ℝ)).PosDef ∧
      (∀ τ : ℍ, latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ =
        latticeTheta (B.map (Int.cast : ℤ → ℝ)) τ) ∧ ¬ IntCongr A B :=
  ⟨D16plus, e8Sum 2, D16plus_evenUnimodular, e8Sum_evenUnimodular 2, D16plus_posDef,
    e8Sum_posDef 2, theta_D16plus, not_intCongr_D16plus_e8Sum⟩

end SKEFTHawking.EvenUnimodularD16
