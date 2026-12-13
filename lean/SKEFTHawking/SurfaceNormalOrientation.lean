import SKEFTHawking.SurfaceNormal
import SKEFTHawking.SurfaceMeridian

/-!
# The tangent determinant on the equatorial projective plane

Compare oriented orthonormal frames on the two-sphere over a common
projective point. The radial column is fixed in frame coordinates under
deck transport. The remaining two-dimensional determinant therefore gives
the sign on each ordered normal axis. This is a pointwise calculation.
-/

namespace SKEFTHawking.SurfaceNormalOrientation
open RP2PointSet RP2EquatorialInclusion SurfaceNormal Matrix
noncomputable section

/-- Columns are the outward radius followed by two oriented tangent vectors. -/
structure Frame (x : S2) where
  basis : Matrix (Fin 3) (Fin 3) ℝ
  radial : ∀ i, basis i 0 = x.val i
  orthogonal : basisᵀ * basis = 1
  oriented : basis.det = 1

variable {x y : S2}

/-- Deck transport expressed in the coordinates of the destination frame. -/
def comparison (F : Frame x) (G : Frame y) (s : ℝ) :=
  G.basisᵀ * (s • F.basis)

/-- Tangent block, with the radial coordinate deleted. -/
def transition (F : Frame x) (G : Frame y) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (comparison F G s).submatrix Fin.succ Fin.succ

theorem radial_column (F : Frame x) (G : Frame y) {s : ℝ} (h : s • x.val = y.val)
    (i : Fin 3) : comparison F G s i 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 := by
  calc
    _ = (G.basisᵀ * G.basis) i 0 := by
      simp only [comparison, Matrix.mul_apply, Matrix.smul_apply, F.radial, G.radial]
      rw [← h]
      rfl
    _ = _ := by rw [G.orthogonal]

/-- Each transported tangent column is reconstructed in the target tangent frame. -/
theorem tangent_columns (F : Frame x) (G : Frame y) {s : ℝ}
    (h : s • x.val = y.val) (hs : s = 1 ∨ s = -1) (i : Fin 3) (j : Fin 2) :
    s * F.basis i j.succ =
      ∑ k : Fin 2, G.basis i k.succ * transition F G s k j := by
  have hr : s • y.val = x.val := by
    rw [← h]
    rcases hs with rfl | rfl <;> simp
  have ht : (comparison F G s)ᵀ = comparison G F s := by
    simp [comparison, transpose_mul]
  have hz : comparison F G s 0 j.succ = 0 := by
    change (comparison F G s)ᵀ j.succ 0 = 0
    rw [ht, radial_column G F hr]
    simp
  have he : G.basis * comparison F G s = s • F.basis := by
    rw [comparison, ← Matrix.mul_assoc, mul_eq_one_comm.mp G.orthogonal, Matrix.one_mul]
  have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j.succ) he.symm
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_succ,
    hz, mul_zero, zero_add, transition, submatrix_apply] using hh

/-- The full determinant is the cube of the deck sign, and the radial
column contributes a factor of one. -/
theorem transition_det (F : Frame x) (G : Frame y) {s : ℝ}
    (h : s • x.val = y.val) (hs : s = 1 ∨ s = -1) : (transition F G s).det = s := by
  calc
    _ = (comparison F G s).det := by
      rw [det_fin_two, det_fin_three]
      simp [transition, radial_column F G h]
    _ = s := by
      rw [comparison, det_mul, det_transpose, det_smul, Fintype.card_fin, F.oriented, G.oriented]
      rcases hs with rfl | rfl <;> norm_num

/-- Equal points in the equatorial image give one common transport sign.
It acts on the embedded lifts and on the entire ordered normal pair. -/
theorem normal_transport (F : Frame x) (G : Frame y)
    (h : embRP2 (Quotient.mk'' x) = embRP2 (Quotient.mk'' y)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s • x.val = y.val ∧
      s • euclIncl x.val = euclIncl y.val ∧ (transition F G s).det = s ∧
      ∀ v : ℝ × ℝ, s • normal v = normal ((transition F G s).det • v) := by
  obtain ⟨u, hu⟩ : y ∈ MulAction.orbit ℤˣ x :=
    Quotient.eq''.mp (embRP2_injective h.symm)
  change u • x = y at hu
  let s : ℝ := ((u : ℤ) : ℝ)
  have hs : s = 1 ∨ s = -1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [s]
  have he : s • x.val = y.val := congrArg Subtype.val hu
  have hd := transition_det F G he hs
  refine ⟨s, hs, he, ?_, hd, fun v => ?_⟩
  · rw [← euclIncl_smul, he]
  · rw [hd, map_smul]

/-- The meridian admits an oriented frame along its entire lift. -/
def meridianFrame (t : ℝ) : Frame (SurfaceMeridian.curve t) where
  basis := !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1]
  radial i := by fin_cases i <;> rfl
  orthogonal := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, ← pow_two,
        Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq] <;> ring
  oriented := by simp [det_fin_three, ← pow_two, Real.cos_sq_add_sin_sq]

/-- Closing the lifted meridian preserves its forward tangent and reverses the side axis. -/
theorem meridian_transition :
    transition (meridianFrame 0) (meridianFrame Real.pi) (-1) = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transition, comparison, meridianFrame, Matrix.mul_apply, Fin.sum_univ_three]

end
end SKEFTHawking.SurfaceNormalOrientation
