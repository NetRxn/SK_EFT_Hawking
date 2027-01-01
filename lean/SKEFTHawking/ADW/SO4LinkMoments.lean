import SKEFTHawking.ADW.QuaternionSU2HaarAnchored
import SKEFTHawking.Spin4VectorCarrier
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Exact moments of an SO(4) link

A pair `(A, B)` of unit quaternions acts on `ℝ⁴` by `x ↦ A x B†`. This file computes the integrals
of powers of `O · M = ∑ O_ab M_ab` over the matrix `O` of this map, for a fixed real matrix `M` and
the normalized product Haar measure `spin4Haar` of the library. With `T = tr MᵀM` and
`Q = tr (MᵀM)²`:

* `linkSource_odd`: `⟨(O·M)ⁿ⟩ = 0` for every odd `n`;
* `linkSource_second`: `⟨(O·M)²⟩ = T/4`, and `linkSource_mul` for two sources;
* `linkSource_fourth`: `⟨(O·M)⁴⟩ = (5/24) T² - (1/12) Q + det M`;
* `pairWeight_diagonal`, `pairWeight_offDiagonal`, `epsilonWeight`: single entries give the weights
  `5/72`, `-1/72` of two equal and two different pairings, and `1/24` of the two `ε` tensors. The
  sum over pairings turns them into `5/24 = 3 · 5/72` and `1/12 = 6 · 1/72`;
* `log_linkSource_second`, `log_linkSource_fourth`: the derivatives at zero of
  `t ↦ log ⟨exp(t O·M)⟩`, so that `log ⟨exp(O·M)⟩ = T/8 + (T²/48 - Q/12 + det M)/24 + ...`. The
  terms of order one and three vanish (`log_linkSource_odd`).

For a source `M = z u vᵀ` with unit vectors the quartic term of the logarithm is `-z⁴/384`
(`log_linkSource_rankOne`), opposite in sign to the quadratic term `z²/8`. This is not a rule for
all sources: for `M = 1` it is `+1/24` (`log_linkSource_one`).

**The measure.** `so4OfPair_mem` and `exists_so4OfPair_eq` show that the matrices of the pairs are
exactly the special orthogonal matrices, and `integral_so4_mul_left` that the integral over the
pairs does not change when `O` is multiplied from the left by a fixed special orthogonal matrix.

**Scope.** `M` is a matrix of real numbers. In the lattice model of the tetrad condensation the
source is a bilinear in Grassmann variables, whose powers stop at a finite order; the integrals here
do not treat that case.

**Credit.** The integrals are classical. Weights of this kind are in B. Collins and P. Śniady,
Commun. Math. Phys. 264, 773 (2006) (page number from memory). No novelty is claimed.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Matrix

namespace SKEFTHawking.ADW.SO4LinkMoments

open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin QuaternionSU2Sphere
open FiniteDiracQuaternionSpecialization

/-! ## Coordinate moments of one unit quaternion -/

private theorem continuous_coordinate (i : Fin 4) :
    Continuous fun A : SU2 ↦ coordinates A.val i := by
  have h : Continuous fun A : SU2 ↦ (sphereHomeomorphSU2.symm A).val.ofLp i := by fun_prop
  exact h

private theorem integrable_su2 {f : SU2 → ℝ} (hf : Continuous f) : Integrable f su2Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integrable_spin4 {f : Spin4 → ℝ} (hf : Continuous f) : Integrable f spin4Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- `chiralMoment` over the rational numbers, where it can be evaluated. -/
private def momentQ (p : Fin 4 → ℕ) : ℚ :=
  if ∀ i, Even (p i) then
    (∏ i, ∏ j ∈ Finset.range (p i / 2), (2 * (j : ℚ) + 1)) /
      (∏ j ∈ Finset.range (∑ i, p i / 2), (4 + 2 * (j : ℚ)))
  else 0

private theorem chiralMoment_eq_cast (p : Fin 4 → ℕ) : chiralMoment p = (momentQ p : ℝ) := by
  classical
  unfold chiralMoment momentQ
  split_ifs <;> push_cast <;> rfl

private abbrev cnt (i m : Fin 4) : ℕ := if m = i then 1 else 0

private theorem prod_cnt (x : Fin 4 → ℝ) (i : Fin 4) : ∏ m, x m ^ cnt i m = x i := by
  simp [cnt, pow_ite]

private theorem momentQ_two : ∀ i j : Fin 4,
    momentQ (fun m ↦ cnt i m + cnt j m) = if i = j then 1 / 4 else 0 := by
  decide +kernel

private theorem momentQ_four : ∀ i j k l : Fin 4,
    momentQ (fun m ↦ cnt i m + cnt j m + cnt k m + cnt l m) =
      ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
        (if i = k then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) / 24 := by
  decide +kernel

/-- The second moments of the coordinates of a Haar distributed unit quaternion. -/
theorem su2Haar_coordinate_two (i j : Fin 4) :
    ∫ A : SU2, coordinates A.val i * coordinates A.val j ∂su2Haar =
      if i = j then 1 / 4 else 0 := by
  have h := chiralMoment_eq_integral (fun m ↦ cnt i m + cnt j m)
  simp only [pow_add, Finset.prod_mul_distrib, prod_cnt] at h
  rw [← h, chiralMoment_eq_cast, momentQ_two]
  split_ifs <;> norm_num

/-- The fourth moments of the coordinates of a Haar distributed unit quaternion: one twenty-fourth
of the sum over the three pairings. -/
theorem su2Haar_coordinate_four (i j k l : Fin 4) :
    ∫ A : SU2, coordinates A.val i * coordinates A.val j * coordinates A.val k *
        coordinates A.val l ∂su2Haar =
      ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
        (if i = k then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) / 24 := by
  have h := chiralMoment_eq_integral (fun m ↦ cnt i m + cnt j m + cnt k m + cnt l m)
  simp only [pow_add, Finset.prod_mul_distrib, prod_cnt] at h
  rw [← h, chiralMoment_eq_cast, momentQ_four]
  push_cast [apply_ite (Rat.cast : ℚ → ℝ)]
  rfl

private theorem quad_mean (H : Fin 4 → Fin 4 → ℝ) :
    ∫ A : SU2, ∑ i, ∑ j, H i j * (coordinates A.val i * coordinates A.val j) ∂su2Haar =
      (∑ i, H i i) / 4 := by
  have hc := continuous_coordinate
  simp_rw [← Fintype.sum_prod_type' (f := fun i j ↦ H i j * (coordinates _ i * coordinates _ j))]
  rw [integral_finsetSum _ fun x _ ↦ integrable_su2 (by fun_prop)]
  simp_rw [integral_const_mul, su2Haar_coordinate_two, Fintype.sum_prod_type]
  simp [Finset.sum_mul, div_eq_mul_inv]

private theorem quad_sq_mean (H : Fin 4 → Fin 4 → ℝ) (hH : ∀ i j, H i j = H j i) :
    ∫ A : SU2, (∑ i, ∑ j, H i j * (coordinates A.val i * coordinates A.val j)) ^ 2 ∂su2Haar =
      ((∑ i, H i i) ^ 2 + 2 * ∑ i, ∑ j, H i j ^ 2) / 24 := by
  have hc := continuous_coordinate
  have hex (A : SU2) : (∑ i, ∑ j, H i j * (coordinates A.val i * coordinates A.val j)) ^ 2 =
      ∑ x : (Fin 4 × Fin 4) × (Fin 4 × Fin 4), H x.1.1 x.1.2 * H x.2.1 x.2.2 *
        (coordinates A.val x.1.1 * coordinates A.val x.1.2 * coordinates A.val x.2.1 *
          coordinates A.val x.2.2) := by
    rw [← Fintype.sum_prod_type', sq, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  simp_rw [hex]
  rw [integral_finsetSum _ fun i _ ↦ integrable_su2 (by fun_prop)]
  simp_rw [integral_const_mul, su2Haar_coordinate_four, Fintype.sum_prod_type]
  simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  rw [hH 1 0, hH 2 0, hH 3 0, hH 2 1, hH 3 1, hH 3 2]
  ring

private theorem lin_sq (w x : Fin 4 → ℝ) :
    (∑ j, w j * x j) ^ 2 = ∑ i, ∑ j, w i * w j * (x i * x j) := by
  rw [sq, Fintype.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem lin_two (w : Fin 4 → ℝ) :
    ∫ A : SU2, (∑ j, w j * coordinates A.val j) ^ 2 ∂su2Haar = (∑ j, w j ^ 2) / 4 := by
  simp_rw [lin_sq, quad_mean, sq]

private theorem lin_four (w : Fin 4 → ℝ) :
    ∫ A : SU2, (∑ j, w j * coordinates A.val j) ^ 4 ∂su2Haar = (∑ j, w j ^ 2) ^ 2 / 8 := by
  have h (A : SU2) : (∑ j, w j * coordinates A.val j) ^ 4 =
      (∑ i, ∑ j, w i * w j * (coordinates A.val i * coordinates A.val j)) ^ 2 := by
    rw [← lin_sq]; ring
  simp_rw [h]
  rw [quad_sq_mean _ fun i j ↦ mul_comm _ _]
  simp only [Fin.sum_univ_four]
  ring

/-! ## The matrix of a pair of unit quaternions -/

/-- The matrix of `x ↦ A x B†` in the coordinates `p` of `A` and `q` of `B`, for the convention of
`quaternionBlock`. -/
def so4Poly (p q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3,
     -p 1 * q 0 + p 0 * q 1 - p 3 * q 2 + p 2 * q 3,
     -p 2 * q 0 + p 3 * q 1 + p 0 * q 2 - p 1 * q 3,
     -p 3 * q 0 - p 2 * q 1 + p 1 * q 2 + p 0 * q 3;
     p 1 * q 0 - p 0 * q 1 - p 3 * q 2 + p 2 * q 3,
     p 0 * q 0 + p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
     p 3 * q 0 + p 2 * q 1 + p 1 * q 2 + p 0 * q 3,
     -p 2 * q 0 + p 3 * q 1 - p 0 * q 2 + p 1 * q 3;
     p 2 * q 0 + p 3 * q 1 - p 0 * q 2 - p 1 * q 3,
     -p 3 * q 0 + p 2 * q 1 + p 1 * q 2 - p 0 * q 3,
     p 0 * q 0 - p 1 * q 1 + p 2 * q 2 - p 3 * q 3,
     p 1 * q 0 + p 0 * q 1 + p 3 * q 2 + p 2 * q 3;
     p 3 * q 0 - p 2 * q 1 + p 1 * q 2 - p 0 * q 3,
     p 2 * q 0 + p 3 * q 1 + p 0 * q 2 + p 1 * q 3,
     -p 1 * q 0 - p 0 * q 1 + p 3 * q 2 + p 2 * q 3,
     p 0 * q 0 - p 1 * q 1 - p 2 * q 2 + p 3 * q 3]

/-- The matrix of a pair of unit quaternions: column `b` holds the real coordinates of `A e_b B†`
with the quaternion block `e_b` of the basis vector `b`. -/
def so4OfPair (U : Spin4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b ↦ coordinates (U.1.val * realBlock (Pi.single b 1) * star U.2.val) a

/-- The entries of `so4OfPair` are bilinear in the coordinates of the two quaternions. -/
theorem so4OfPair_eq_poly (U : Spin4) :
    so4OfPair U = so4Poly (coordinates U.1.val) (coordinates U.2.val) := by
  have h1 := block_coordinates U.1
  have h2 := block_coordinates U.2
  generalize coordinates U.1.val = p at h1 ⊢
  generalize coordinates U.2.val = q at h2 ⊢
  ext a b
  rw [so4OfPair, Matrix.of_apply, ← h1, ← h2]
  fin_cases a <;> fin_cases b <;>
    simp [coordinates, quaternionBlock, so4Poly, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Complex.mul_re, Complex.mul_im] <;> ring

/-- `so4OfPair (A, B)` is the matrix of `x ↦ A x B†`, which is the action
`Spin4VectorCarrier.vectorAction`, see `realBlock_so4OfPair_eq_vectorAction`. -/
theorem realBlock_so4OfPair_mulVec (U : Spin4) (x : Fin 4 → ℝ) :
    realBlock (so4OfPair U *ᵥ x) = U.1.val * realBlock x * star U.2.val := by
  rw [so4OfPair_eq_poly]
  have h1 := block_coordinates U.1
  have h2 := block_coordinates U.2
  generalize coordinates U.1.val = p at h1 ⊢
  generalize coordinates U.2.val = q at h2 ⊢
  rw [← h1, ← h2]
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [quaternionBlock, so4Poly, Matrix.mul_apply, Fin.sum_univ_two,
      dotProduct, Fin.sum_univ_four, Matrix.star_eq_conjTranspose, Complex.mul_re,
      Complex.mul_im] <;> ring

/-- The map of `so4OfPair U` is the action `Spin4VectorCarrier.vectorAction` of the library on the
quaternion blocks. -/
theorem realBlock_so4OfPair_eq_vectorAction (U : Spin4) (x : Fin 4 → ℝ) :
    realBlock (so4OfPair U *ᵥ x) = Spin4VectorCarrier.vectorAction U (realBlock x) :=
  realBlock_so4OfPair_mulVec U x

/-- Products of pairs go to products of matrices. -/
theorem so4OfPair_mul (U V : Spin4) : so4OfPair (U * V) = so4OfPair U * so4OfPair V := by
  refine Matrix.ext_of_mulVec_single fun b ↦ ?_
  have h : realBlock (so4OfPair (U * V) *ᵥ Pi.single b 1) =
      realBlock ((so4OfPair U * so4OfPair V) *ᵥ Pi.single b 1) := by
    rw [← Matrix.mulVec_mulVec, realBlock_so4OfPair_mulVec, realBlock_so4OfPair_mulVec,
      realBlock_so4OfPair_mulVec]
    change U.1.val * V.1.val * _ * star (U.2.val * V.2.val) = _
    rw [star_mul]
    simp only [mul_assoc]
  exact (coordinates_block _).symm.trans ((congrArg coordinates h).trans (coordinates_block _))

private theorem so4Poly_factor (p q : Fin 4 → ℝ) :
    so4Poly p q = so4Poly p ![1, 0, 0, 0] * so4Poly ![1, 0, 0, 0] q := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [so4Poly, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem so4Poly_det_left (p : Fin 4 → ℝ) :
    (so4Poly p ![1, 0, 0, 0]).det = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [so4Poly, Matrix.det_fin_three, Fin.sum_univ_four, Fin.succAbove]
  ring

private theorem so4Poly_det_right (q : Fin 4 → ℝ) :
    (so4Poly ![1, 0, 0, 0] q).det = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [so4Poly, Matrix.det_fin_three, Fin.sum_univ_four, Fin.succAbove]
  ring

private theorem so4Poly_transpose_mul (p q : Fin 4 → ℝ) :
    (so4Poly p q)ᵀ * so4Poly p q = ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) *
      (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2)) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [so4Poly, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The matrix of a pair of unit quaternions is orthogonal with determinant one. -/
theorem so4OfPair_mem (U : Spin4) : so4OfPair U ∈ specialOrthogonalGroup (Fin 4) ℝ := by
  have h1 : _ = (1 : ℝ) := unit_coordinates U.1
  have h2 : _ = (1 : ℝ) := unit_coordinates U.2
  rw [so4OfPair_eq_poly, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff',
    so4Poly_transpose_mul, h1, h2, so4Poly_factor, det_mul, so4Poly_det_left, so4Poly_det_right,
    h1, h2]
  norm_num

/-! ## The source `O · M` -/

/-- The source `O · M = ∑ O_ab M_ab` for the matrix `O` of a pair of unit quaternions. -/
def linkSource (M : Matrix (Fin 4) (Fin 4) ℝ) (U : Spin4) : ℝ :=
  ∑ a, ∑ b, so4OfPair U a b * M a b

/-- The matrix `K` with `O · M = ∑ p_i K_ij q_j` for the coordinates `p`, `q` of the two
quaternions, see `linkSource_eq`. -/
def pairKernel (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![M 0 0 + M 1 1 + M 2 2 + M 3 3, M 0 1 - M 1 0 + M 2 3 - M 3 2,
     M 0 2 - M 2 0 + M 3 1 - M 1 3, M 0 3 - M 3 0 + M 1 2 - M 2 1;
     M 1 0 - M 0 1 + M 2 3 - M 3 2, M 0 0 + M 1 1 - M 2 2 - M 3 3,
     M 3 0 + M 2 1 + M 1 2 + M 0 3, M 3 1 + M 1 3 - M 2 0 - M 0 2;
     M 2 0 + M 3 1 - M 0 2 - M 1 3, M 2 1 + M 1 2 - M 3 0 - M 0 3,
     M 0 0 - M 1 1 + M 2 2 - M 3 3, M 1 0 + M 0 1 + M 3 2 + M 2 3;
     M 3 0 - M 2 1 + M 1 2 - M 0 3, M 2 0 + M 3 1 + M 0 2 + M 1 3,
     M 3 2 + M 2 3 - M 1 0 - M 0 1, M 0 0 - M 1 1 - M 2 2 + M 3 3]

/-- The source is a bilinear form in the coordinates of the two quaternions. -/
theorem linkSource_eq (M : Matrix (Fin 4) (Fin 4) ℝ) (U : Spin4) :
    linkSource M U = ∑ j, (∑ i, coordinates U.1.val i * pairKernel M i j) *
      coordinates U.2.val j := by
  rw [linkSource, so4OfPair_eq_poly]
  simp only [Fin.sum_univ_four, so4Poly, pairKernel, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val]
  ring

/-- `tr KᵀK = 4 tr MᵀM`. -/
theorem pairKernel_quadratic (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ i, ∑ j, pairKernel M i j ^ 2 = 4 * (Mᵀ * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four, pairKernel, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val]
  ring

/-- `tr (KKᵀ)² = 12 (tr MᵀM)² - 8 tr (MᵀM)² + 96 det M`. The determinant of `M` enters here. -/
theorem pairKernel_quartic (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ i, ∑ k, (∑ j, pairKernel M i j * pairKernel M k j) ^ 2 =
      12 * (Mᵀ * M).trace ^ 2 - 8 * ((Mᵀ * M) * (Mᵀ * M)).trace + 96 * M.det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.sum_univ_four, pairKernel,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val]
  norm_num [Fin.ext_iff]
  ring

/-! ## Every special orthogonal matrix comes from a pair -/

private theorem eq_so4Poly_of_kernel {R : Matrix (Fin 4) (Fin 4) ℝ} {p q : Fin 4 → ℝ}
    (h : ∀ i j, pairKernel R i j = 4 * (p i * q j)) : R = so4Poly p q := by
  simp only [Fin.forall_fin_succ, pairKernel, Fin.isValue, of_apply, cons_val', cons_val_zero,
    cons_val_fin_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, cons_val_succ,
    IsEmpty.forall_iff, and_true] at h
  ext a b
  fin_cases a <;> fin_cases b <;> simp [so4Poly] <;> linarith

private theorem sum_sub_sq (u v : Fin 4 → ℝ) (a b : ℝ) :
    ∑ j, (a * u j - b * v j) ^ 2 =
      a ^ 2 * ∑ j, u j ^ 2 - 2 * a * b * ∑ j, u j * v j + b ^ 2 * ∑ j, v j ^ 2 := by
  simp only [Fin.sum_univ_four]
  ring

/-- **Every special orthogonal matrix is the matrix of a pair of unit quaternions.** For such a
matrix `R` the kernel `K` satisfies `(tr KKᵀ)² = tr (KKᵀ)²`, so it has rank one, and its two factors
are the quaternions. -/
theorem exists_so4OfPair_eq {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 4) ℝ) : ∃ U : Spin4, so4OfPair U = R := by
  obtain ⟨hO, hdet⟩ := mem_specialOrthogonalGroup_iff.1 hR
  rw [mem_orthogonalGroup_iff'] at hO
  have h2 := pairKernel_quadratic R
  have h4 := pairKernel_quartic R
  rw [hO] at h2 h4
  rw [hdet, mul_one] at h4
  norm_num [Matrix.trace_one] at h2 h4
  set K := pairKernel R with hK
  let H : Fin 4 → Fin 4 → ℝ := fun i k ↦ ∑ j, K i j * K k j
  have hdiag (i : Fin 4) : H i i = ∑ j, K i j ^ 2 := Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  have hsymm (i k : Fin 4) : H i k = H k i := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hCS (i k : Fin 4) : 0 ≤ H i i * H k k - H i k ^ 2 := by
    rw [hdiag, hdiag, sub_nonneg]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have htr : ∑ i, H i i = 16 := by simp_rw [hdiag]; exact h2
  have hsum : ∑ i, ∑ k, (H i i * H k k - H i k ^ 2) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [← Fintype.sum_mul_sum, htr]
    change _ - ∑ i, ∑ k, (∑ j, K i j * K k j) ^ 2 = 0
    rw [h4]; norm_num
  have heq (i k : Fin 4) : H i k ^ 2 = H i i * H k k := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun k _ ↦ hCS i k).1 hsum i (Finset.mem_univ i)
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hCS i k).1 h k (Finset.mem_univ k)
    linarith
  obtain ⟨o, ho⟩ : ∃ o, 0 < H o o := by
    by_contra! hn
    have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hn i
    linarith
  have hrow (i j : Fin 4) : H o o * K i j = H i o * K o j := by
    have hz : ∑ j, (H o o * K i j - H i o * K o j) ^ 2 = 0 := by
      have : ∑ j, (H o o * K i j - H i o * K o j) ^ 2 =
          H o o ^ 2 * H i i - 2 * H o o * H i o * H i o + H i o ^ 2 * H o o := by
        refine (sum_sub_sq (K i) (K o) (H o o) (H i o)).trans ?_
        rw [← hdiag i, ← hdiag o]
      rw [this]
      linear_combination (-H o o) * heq i o
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 hz j (Finset.mem_univ j)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  have hs : √(H o o) ^ 2 = H o o := Real.sq_sqrt ho.le
  have hs0 : √(H o o) ≠ 0 := (Real.sqrt_pos.2 ho).ne'
  let p : Fin 4 → ℝ := fun i ↦ H i o / (4 * √(H o o))
  let q : Fin 4 → ℝ := fun j ↦ K o j / √(H o o)
  have hp : UnitQuaternion p := by
    have h : ∑ i, p i ^ 2 = 1 := by
      have : ∀ i, p i ^ 2 = H i i / 16 := fun i ↦ by
        simp only [p]
        rw [div_pow, mul_pow, hs, heq]
        field_simp
        norm_num
      rw [Finset.sum_congr rfl fun i _ ↦ this i, ← Finset.sum_div, htr]
      norm_num
    rwa [Fin.sum_univ_four] at h
  have hq : UnitQuaternion q := by
    have h : ∑ j, q j ^ 2 = 1 := by
      simp only [q, div_pow, hs]
      rw [← Finset.sum_div, ← hdiag, div_self ho.ne']
    rwa [Fin.sum_univ_four] at h
  refine ⟨(quaternionSU2 p hp, quaternionSU2 q hq), ?_⟩
  rw [so4OfPair_eq_poly]
  change so4Poly (coordinates (realBlock p)) (coordinates (realBlock q)) = R
  rw [coordinates_block, coordinates_block]
  refine (eq_so4Poly_of_kernel fun i j ↦ ?_).symm
  rw [← hK]
  simp only [p, q]
  have h := hrow i j
  field_simp
  rw [hs]
  linarith

/-- **Invariance of the link integral.** The integral over the pairs does not change when the matrix
of the link is multiplied from the left by a fixed special orthogonal matrix. -/
theorem integral_so4_mul_left {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 4) ℝ) (f : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    ∫ U, f (R * so4OfPair U) ∂spin4Haar = ∫ U, f (so4OfPair U) ∂spin4Haar := by
  obtain ⟨V, rfl⟩ := exists_so4OfPair_eq hR
  simp_rw [← so4OfPair_mul]
  exact integral_mul_left_eq_self (fun U ↦ f (so4OfPair U)) V

/-! ## The moments -/

private theorem continuous_left (i : Fin 4) :
    Continuous fun U : Spin4 ↦ coordinates U.1.val i :=
  (continuous_coordinate i).comp continuous_fst

private theorem continuous_right (i : Fin 4) :
    Continuous fun U : Spin4 ↦ coordinates U.2.val i :=
  (continuous_coordinate i).comp continuous_snd

private theorem continuous_linkSource (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Continuous (linkSource M) := by
  have h1 := continuous_left
  have h2 := continuous_right
  rw [funext (linkSource_eq M)]
  fun_prop

private theorem neg_one_mem : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  simp [Matrix.det_neg]

/-- **The odd moments of a link vanish**, since `O` and `-O` have the same weight. -/
theorem linkSource_odd (M : Matrix (Fin 4) (Fin 4) ℝ) {n : ℕ} (hn : Odd n) :
    ∫ U, linkSource M U ^ n ∂spin4Haar = 0 := by
  let V : Spin4 := (⟨-1, neg_one_mem⟩, 1)
  have hV (U : Spin4) : linkSource M (V * U) = -linkSource M U := by
    have hc (i : Fin 4) : coordinates (V * U).1.val i = -coordinates U.1.val i := by
      change coordinates (-1 * U.1.val) i = _
      rw [neg_one_mul]
      fin_cases i <;> simp [coordinates]
    have hc' : (V * U).2 = U.2 := one_mul _
    rw [linkSource_eq, linkSource_eq, hc']
    simp_rw [hc, neg_mul, Finset.sum_neg_distrib, neg_mul, Finset.sum_neg_distrib]
  have h := integral_mul_left_eq_self (μ := spin4Haar) (fun U ↦ linkSource M U ^ n) V
  simp_rw [hV, hn.neg_pow, integral_neg] at h
  linarith

private theorem sum_sq_eq (x : Fin 4 → ℝ) (K : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ j, (∑ i, x i * K i j) ^ 2 = ∑ i, ∑ k, (∑ j, K i j * K k j) * (x i * x k) := by
  simp only [Fin.sum_univ_four]
  ring

/-- **Second moment of a link**: `⟨(O·M)²⟩ = tr MᵀM / 4`. -/
theorem linkSource_second (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∫ U, linkSource M U ^ 2 ∂spin4Haar = (Mᵀ * M).trace / 4 := by
  have hi : Integrable (fun U ↦ linkSource M U ^ 2) (su2Haar.prod su2Haar) :=
    integrable_spin4 ((continuous_linkSource M).pow 2)
  rw [spin4Haar, integral_prod _ hi]
  simp_rw [linkSource_eq, lin_two, integral_div, sum_sq_eq, quad_mean, ← sq, pairKernel_quadratic]
  ring

/-- **Second moment of a link for two sources**: `⟨(O·M) (O·N)⟩ = tr MᵀN / 4`. -/
theorem linkSource_mul (M N : Matrix (Fin 4) (Fin 4) ℝ) :
    ∫ U, linkSource M U * linkSource N U ∂spin4Haar = (Mᵀ * N).trace / 4 := by
  have hi (K : Matrix (Fin 4) (Fin 4) ℝ) : Integrable (fun U ↦ linkSource K U ^ 2) spin4Haar :=
    integrable_spin4 ((continuous_linkSource K).pow 2)
  have he (U : Spin4) : linkSource M U * linkSource N U =
      (linkSource (M + N) U ^ 2 - linkSource M U ^ 2 - linkSource N U ^ 2) / 2 := by
    have : linkSource (M + N) U = linkSource M U + linkSource N U := by
      simp [linkSource, mul_add, Finset.sum_add_distrib]
    rw [this]
    ring
  have ht : (Nᵀ * M).trace = (Mᵀ * N).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hi' : Integrable (fun U ↦ linkSource (M + N) U ^ 2 - linkSource M U ^ 2) spin4Haar :=
    (hi _).sub (hi _)
  simp_rw [he]
  rw [integral_div, integral_sub hi' (hi _), integral_sub (hi _) (hi _),
    linkSource_second, linkSource_second, linkSource_second, Matrix.transpose_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, ht]
  ring

/-- **Fourth moment of a link**: `⟨(O·M)⁴⟩ = (5/24) (tr MᵀM)² - (1/12) tr (MᵀM)² + det M`. -/
theorem linkSource_fourth (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∫ U, linkSource M U ^ 4 ∂spin4Haar =
      5 / 24 * (Mᵀ * M).trace ^ 2 - 1 / 12 * ((Mᵀ * M) * (Mᵀ * M)).trace + M.det := by
  have hi : Integrable (fun U ↦ linkSource M U ^ 4) (su2Haar.prod su2Haar) :=
    integrable_spin4 ((continuous_linkSource M).pow 4)
  rw [spin4Haar, integral_prod _ hi]
  simp_rw [linkSource_eq, lin_four, integral_div, sum_sq_eq]
  rw [quad_sq_mean (fun i k ↦ ∑ j, pairKernel M i j * pairKernel M k j)
    fun i k ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _, pairKernel_quartic]
  simp_rw [← sq, pairKernel_quadratic]
  ring

/-- One link of a finite lattice, under the library's product measure of all links, has the
distribution `spin4Haar`. The moments above are therefore moments of a lattice link. -/
theorem measurePreserving_link (L : Torus) (x : Site L) (μ : Fin 4) :
    MeasurePreserving (fun U : Links L ↦ U x μ) (linkHaar L) spin4Haar :=
  (measurePreserving_eval (fun _ : Fin 4 ↦ spin4Haar) μ).comp
    (measurePreserving_eval (fun _ : Site L ↦ Measure.pi fun _ : Fin 4 ↦ spin4Haar) x)

/-! ## The weights of the pairings -/

private def blockSource (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, b, 0, 0; c, d, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

private def diagSource (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, 0, 0, 0; 0, b, 0, 0; 0, 0, c, 0; 0, 0, 0, d]

private theorem linkSource_block (a b c d : ℝ) (U : Spin4) :
    linkSource (blockSource a b c d) U = so4OfPair U 0 0 * a + so4OfPair U 0 1 * b +
      so4OfPair U 1 0 * c + so4OfPair U 1 1 * d := by
  simp [linkSource, blockSource, Fin.sum_univ_four]
  ring

private theorem linkSource_diag (a b c d : ℝ) (U : Spin4) :
    linkSource (diagSource a b c d) U = so4OfPair U 0 0 * a + so4OfPair U 1 1 * b +
      so4OfPair U 2 2 * c + so4OfPair U 3 3 * d := by
  simp [linkSource, diagSource, Fin.sum_univ_four]

private theorem block_fourth (a b c d : ℝ) :
    ∫ U, linkSource (blockSource a b c d) U ^ 4 ∂spin4Haar =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 / 8 + (a * d - b * c) ^ 2 / 6 := by
  have hdet : (blockSource a b c d).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 2 fun j ↦ by fin_cases j <;> rfl
  rw [linkSource_fourth, hdet]
  simp [blockSource, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]
  ring

private theorem diag_fourth (a b c d : ℝ) :
    ∫ U, linkSource (diagSource a b c d) U ^ 4 ∂spin4Haar =
      5 / 24 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 12 +
        a * b * c * d := by
  have hdet : (diagSource a b c d).det = a * b * c * d := by
    have h : diagSource a b c d = Matrix.diagonal ![a, b, c, d] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h, Matrix.det_diagonal, Fin.prod_univ_four]
    rfl
  rw [linkSource_fourth, hdet]
  simp [diagSource, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]
  ring

private theorem comb_mean {ι : Type} [Fintype ι] (c : ι → ℝ)
    (N : ι → Matrix (Fin 4) (Fin 4) ℝ) :
    ∫ U, ∑ s, c s * linkSource (N s) U ^ 4 ∂spin4Haar =
      ∑ s, c s * ∫ U, linkSource (N s) U ^ 4 ∂spin4Haar := by
  have hi (s : ι) : Integrable (fun U ↦ c s * linkSource (N s) U ^ 4) spin4Haar :=
    integrable_spin4 (continuous_const.mul ((continuous_linkSource (N s)).pow 4))
  rw [integral_finsetSum _ fun s _ ↦ hi s]
  simp_rw [integral_const_mul]

/-- **The weight of two equal pairings is `5/72`.** In `⟨O₀₀² O₁₁²⟩` the row indices `0,0,1,1` and
the column indices `0,0,1,1` allow one pairing each, and it is the same one. -/
theorem pairWeight_diagonal :
    ∫ U, so4OfPair U 0 0 ^ 2 * so4OfPair U 1 1 ^ 2 ∂spin4Haar = 5 / 72 := by
  have h := comb_mean ![1 / 12, 1 / 12, -1 / 6, -1 / 6]
    fun s ↦ blockSource (![1, 1, 1, 0] s) 0 0 (![1, -1, 0, 1] s)
  simp_rw [block_fourth, linkSource_block, Fin.sum_univ_four] at h
  simp only [cons_val_zero, cons_val_one, cons_val] at h
  calc _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by ring)
    _ = _ := h
    _ = _ := by norm_num

/-- **The weight of two different pairings is `-1/72`.** In `⟨O₀₀ O₀₁ O₁₀ O₁₁⟩` the row indices
`0,0,1,1` allow the pairing of the first two and the last two factors, the column indices `0,1,0,1`
another one. -/
theorem pairWeight_offDiagonal :
    ∫ U, so4OfPair U 0 0 * so4OfPair U 0 1 * so4OfPair U 1 0 * so4OfPair U 1 1 ∂spin4Haar =
      -1 / 72 := by
  have h := comb_mean (fun s ↦ ![1, -1, -1, 1, -1, 1, 1, -1] s / 192)
    fun s ↦ blockSource 1 (![1, 1, 1, 1, -1, -1, -1, -1] s) (![1, 1, -1, -1, 1, 1, -1, -1] s)
      (![1, -1, 1, -1, 1, -1, 1, -1] s)
  simp_rw [block_fourth, linkSource_block, Fin.sum_univ_eight] at h
  simp only [cons_val_zero, cons_val_one, cons_val] at h
  calc _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by ring)
    _ = _ := h
    _ = _ := by norm_num

/-- **The weight of the two `ε` tensors is `1/24`.** In `⟨O₀₀ O₁₁ O₂₂ O₃₃⟩` no two indices agree, so
there is no pairing, and the integral does not vanish. -/
theorem epsilonWeight :
    ∫ U, so4OfPair U 0 0 * so4OfPair U 1 1 * so4OfPair U 2 2 * so4OfPair U 3 3 ∂spin4Haar =
      1 / 24 := by
  have h := comb_mean (fun s ↦ ![1, -1, -1, 1, -1, 1, 1, -1] s / 192)
    fun s ↦ diagSource 1 (![1, 1, 1, 1, -1, -1, -1, -1] s) (![1, 1, -1, -1, 1, 1, -1, -1] s)
      (![1, -1, 1, -1, 1, -1, 1, -1] s)
  simp_rw [diag_fourth, linkSource_diag, Fin.sum_univ_eight] at h
  simp only [cons_val_zero, cons_val_one, cons_val] at h
  calc _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by ring)
    _ = _ := h
    _ = _ := by norm_num

/-! ## The logarithm of the generating function -/

private theorem log_recursion {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 1) (n : ℕ) :
    iteratedDeriv (n + 1) f 0 = ∑ i ∈ Finset.range (n + 1), n.choose i * iteratedDeriv i f 0 *
      iteratedDeriv (n - i + 1) (fun t ↦ Real.log (f t)) 0 := by
  have hg : AnalyticAt ℝ (fun t ↦ Real.log (f t)) 0 := hf.log (by rw [h0]; exact one_pos)
  have hev : deriv f =ᶠ[nhds 0] f * deriv fun t ↦ Real.log (f t) := by
    filter_upwards [hf.eventually_analyticAt,
      hf.continuousAt.eventually_ne (by rw [h0]; exact one_ne_zero)] with t h1 h2
    rw [Pi.mul_apply, (h1.differentiableAt.hasDerivAt.log h2).deriv, mul_div_cancel₀ _ h2]
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_mul hf.contDiffAt
    hg.deriv.contDiffAt]
  simp_rw [iteratedDeriv_succ']

private theorem log_derivatives {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 1)
    (h1 : iteratedDeriv 1 f 0 = 0) (h3 : iteratedDeriv 3 f 0 = 0) :
    iteratedDeriv 1 (fun t ↦ Real.log (f t)) 0 = 0 ∧
      iteratedDeriv 2 (fun t ↦ Real.log (f t)) 0 = iteratedDeriv 2 f 0 ∧
      iteratedDeriv 3 (fun t ↦ Real.log (f t)) 0 = 0 ∧
      iteratedDeriv 4 (fun t ↦ Real.log (f t)) 0 =
        iteratedDeriv 4 f 0 - 3 * iteratedDeriv 2 f 0 ^ 2 := by
  have e0 := log_recursion hf h0 0
  have e1 := log_recursion hf h0 1
  have e2 := log_recursion hf h0 2
  have e3 := log_recursion hf h0 3
  simp [Finset.sum_range_succ, h0, h1, h3, -iteratedDeriv_one] at e0 e1 e2 e3
  have g1 := e0.symm
  rw [g1] at e2
  refine ⟨g1, by linarith, by linarith, ?_⟩
  have g2 : iteratedDeriv 2 (fun t ↦ Real.log (f t)) 0 = iteratedDeriv 2 f 0 := by linarith
  rw [g2] at e3
  linarith

private theorem integrableExpSet_linkSource (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (linkSource M) spin4Haar) := by
  have h : ProbabilityTheory.integrableExpSet (linkSource M) spin4Haar = Set.univ :=
    Set.eq_univ_of_forall fun t ↦ integrable_spin4
      (Real.continuous_exp.comp (continuous_const.mul (continuous_linkSource M)))
  rw [h, interior_univ]
  trivial

private theorem generating_derivative (M : Matrix (Fin 4) (Fin 4) ℝ) (n : ℕ) :
    iteratedDeriv n (fun t ↦ ∫ U, Real.exp (t * linkSource M U) ∂spin4Haar) 0 =
      ∫ U, linkSource M U ^ n ∂spin4Haar :=
  ProbabilityTheory.iteratedDeriv_mgf_zero (integrableExpSet_linkSource M) n

private theorem log_linkSource (M : Matrix (Fin 4) (Fin 4) ℝ) :
    let g : ℝ → ℝ := fun t ↦ Real.log (∫ U, Real.exp (t * linkSource M U) ∂spin4Haar)
    iteratedDeriv 1 g 0 = 0 ∧ iteratedDeriv 2 g 0 = ∫ U, linkSource M U ^ 2 ∂spin4Haar ∧
      iteratedDeriv 3 g 0 = 0 ∧ iteratedDeriv 4 g 0 =
        ∫ U, linkSource M U ^ 4 ∂spin4Haar - 3 * (∫ U, linkSource M U ^ 2 ∂spin4Haar) ^ 2 := by
  have h := log_derivatives
    (f := fun t ↦ ∫ U, Real.exp (t * linkSource M U) ∂spin4Haar)
    (ProbabilityTheory.analyticAt_mgf (integrableExpSet_linkSource M)) (by simp)
    (by rw [generating_derivative]; exact linkSource_odd M (by decide))
    (by rw [generating_derivative]; exact linkSource_odd M (by decide))
  rwa [generating_derivative, generating_derivative] at h

/-- The first and the third derivative at zero of `t ↦ log ⟨exp(t O·M)⟩` vanish. -/
theorem log_linkSource_odd (M : Matrix (Fin 4) (Fin 4) ℝ) :
    iteratedDeriv 1 (fun t ↦ Real.log (∫ U, Real.exp (t * linkSource M U) ∂spin4Haar)) 0 = 0 ∧
      iteratedDeriv 3 (fun t ↦ Real.log (∫ U, Real.exp (t * linkSource M U) ∂spin4Haar)) 0 = 0 :=
  ⟨(log_linkSource M).1, (log_linkSource M).2.2.1⟩

/-- **Quadratic term of the logarithm**: the second derivative at zero of `t ↦ log ⟨exp(t O·M)⟩` is
`tr MᵀM / 4`, so the term is `tr MᵀM / 8`. It is quadratic in the source and never negative. -/
theorem log_linkSource_second (M : Matrix (Fin 4) (Fin 4) ℝ) :
    iteratedDeriv 2 (fun t ↦ Real.log (∫ U, Real.exp (t * linkSource M U) ∂spin4Haar)) 0 =
      (Mᵀ * M).trace / 4 :=
  (log_linkSource M).2.1.trans (linkSource_second M)

/-- **Quartic term of the logarithm**: the fourth derivative at zero of `t ↦ log ⟨exp(t O·M)⟩` is
`T²/48 - Q/12 + det M` with `T = tr MᵀM` and `Q = tr (MᵀM)²`. The quartic term of the expansion is
this number over `24`. -/
theorem log_linkSource_fourth (M : Matrix (Fin 4) (Fin 4) ℝ) :
    iteratedDeriv 4 (fun t ↦ Real.log (∫ U, Real.exp (t * linkSource M U) ∂spin4Haar)) 0 =
      (Mᵀ * M).trace ^ 2 / 48 - ((Mᵀ * M) * (Mᵀ * M)).trace / 12 + M.det := by
  rw [(log_linkSource M).2.2.2, linkSource_second, linkSource_fourth]
  ring

private theorem rankOne_invariants (z : ℝ) {u v : Fin 4 → ℝ} (hu : ∑ i, u i ^ 2 = 1)
    (hv : ∑ i, v i ^ 2 = 1) :
    ((z • vecMulVec u v)ᵀ * (z • vecMulVec u v)).trace = z ^ 2 ∧
      (((z • vecMulVec u v)ᵀ * (z • vecMulVec u v)) *
        ((z • vecMulVec u v)ᵀ * (z • vecMulVec u v))).trace = z ^ 4 ∧
      (z • vecMulVec u v).det = 0 := by
  have h : (z • vecMulVec u v)ᵀ * (z • vecMulVec u v) = z ^ 2 • vecMulVec v v := by
    ext i j
    have : ∑ k, z * (v i * u k) * (z * (u k * v j)) = z ^ 2 * (v i * v j) * ∑ k, u k ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simpa [Matrix.mul_apply, vecMulVec_apply, hu] using this
  have hv' : v ⬝ᵥ v = 1 := by simpa [dotProduct, sq] using hv
  refine ⟨?_, ?_, ?_⟩
  · rw [h, trace_smul, trace_vecMulVec, hv', smul_eq_mul, mul_one]
  · rw [h, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, hv', one_smul, trace_smul,
      trace_vecMulVec, hv', smul_eq_mul, mul_one]
    ring
  · rw [det_smul, det_vecMulVec, mul_zero]

/-- **Fourth moment of a rank-one source** `M = z u vᵀ` with unit vectors: `⟨(O·M)⁴⟩ = z⁴/8`. -/
theorem linkSource_fourth_rankOne (z : ℝ) {u v : Fin 4 → ℝ} (hu : ∑ i, u i ^ 2 = 1)
    (hv : ∑ i, v i ^ 2 = 1) :
    ∫ U, linkSource (z • vecMulVec u v) U ^ 4 ∂spin4Haar = 1 / 8 * z ^ 4 := by
  obtain ⟨h1, h2, h3⟩ := rankOne_invariants z hu hv
  rw [linkSource_fourth, h1, h2, h3]
  ring

/-- **For a rank-one source the quartic term of the logarithm is `-z⁴/384`**, the fourth derivative
over `4! = 24`, and the quadratic term is `z²/8`. The two terms have opposite signs. -/
theorem log_linkSource_rankOne (z : ℝ) {u v : Fin 4 → ℝ} (hu : ∑ i, u i ^ 2 = 1)
    (hv : ∑ i, v i ^ 2 = 1) :
    iteratedDeriv 2 (fun t ↦ Real.log
        (∫ U, Real.exp (t * linkSource (z • vecMulVec u v) U) ∂spin4Haar)) 0 / 2 = z ^ 2 / 8 ∧
      iteratedDeriv 4 (fun t ↦ Real.log
        (∫ U, Real.exp (t * linkSource (z • vecMulVec u v) U) ∂spin4Haar)) 0 / 24 =
          -z ^ 4 / 384 := by
  obtain ⟨h1, h2, h3⟩ := rankOne_invariants z hu hv
  rw [log_linkSource_second, log_linkSource_fourth, h1, h2, h3]
  constructor <;> ring

/-- **The sign of the quartic term depends on the source.** For `M = 1` it is `+1/24`. -/
theorem log_linkSource_one :
    iteratedDeriv 4 (fun t ↦ Real.log
      (∫ U, Real.exp (t * linkSource 1 U) ∂spin4Haar)) 0 / 24 = 1 / 24 := by
  rw [log_linkSource_fourth]
  norm_num [Matrix.trace_one]

end SKEFTHawking.ADW.SO4LinkMoments
