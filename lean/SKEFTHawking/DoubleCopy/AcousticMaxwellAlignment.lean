import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Oriented acoustic frame and binary-quartic alignment

In the acoustic orthonormal coframe with signature `(−+++)` and orientation
`e₀ ∧ e₁ ∧ e₂ ∧ e₃`, the two-form `e₀ ∧ e₁ + i e₂ ∧ e₃` has Hodge eigenvalue
`i`. Independently, a single quadratic whose scaled square is a nonzero
multiple of `u²v²` has only its middle coefficient nonzero.

The polynomial result takes the quartic as input. Identification of a
geometric Weyl spinor with the acoustic candidate
`-4 (A² + B²) u² v² / (c² r⁴)` requires an independent curvature proof.
The map from a Maxwell spinor to a coframe two-form is also separate.
-/

noncomputable section

namespace SKEFTHawking.DoubleCopy.AcousticMaxwellAlignment

/-- Rows are the acoustic coframe in coordinate order `(t,r,θ,z)`. -/
def coframeMatrix (c A B r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![c, 0, 0, 0], ![-A / r, 1, 0, 0], ![-B / r, 0, r, 0], ![0, 0, 0, 1]]

/-- Frame volume has coordinate coefficient `c r`. -/
theorem coframe_det (c A B r : ℝ) : (coframeMatrix c A B r).det = c * r := by
  have h : (coframeMatrix c A B r).BlockTriangular (OrderDual.toDual : Fin 4 → (Fin 4)ᵒᵈ) := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;>
      (try (exfalso; revert hij; decide)) <;>
      simp [coframeMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  rw [Matrix.det_of_lowerTriangular _ h, Fin.prod_univ_four]
  simp [coframeMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

/-- The frame and chart orientations agree for the acoustic domain `c,r > 0`. -/
theorem coframe_det_pos (c A B r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    0 < (coframeMatrix c A B r).det := by
  rw [coframe_det]
  exact mul_pos hc hr

/-- Increasing pairs indexing the six elementary frame two-forms. -/
inductive FramePair where
  | p01 | p02 | p03 | p12 | p13 | p23
  deriving DecidableEq

open FramePair

private def frameIndices : FramePair → ℕ × ℕ
  | p01 => (0, 1)
  | p02 => (0, 2)
  | p03 => (0, 3)
  | p12 => (1, 2)
  | p13 => (1, 3)
  | p23 => (2, 3)

/-- The increasing pair of frame indices missing from the given pair. -/
def complement : FramePair → FramePair
  | p01 => p23
  | p02 => p13
  | p03 => p12
  | p12 => p03
  | p13 => p02
  | p23 => p01

private def inversion (i j : ℕ) : ℕ :=
  if j < i then 1 else 0

/-- Wedge sign from the inversion count of the ordered pair followed by its
ordered complement, relative to the frame order `(0,1,2,3)`. -/
def volumeSign (p : FramePair) : ℂ :=
  let (i, j) := frameIndices p
  let (k, l) := frameIndices (complement p)
  (-1) ^ (inversion i k + inversion i l + inversion j k + inversion j l)

private def frameNorm (i : ℕ) : ℂ :=
  if i = 0 then -1 else 1

/-- Squared norm of the elementary two-form for signature `(−+++)`. -/
def pairNorm (p : FramePair) : ℂ :=
  frameNorm (frameIndices p).1 * frameNorm (frameIndices p).2

/-- Complex two-form coefficients in the ordered orthonormal frame. -/
abbrev FrameTwoForm := FramePair → ℂ

/-- The elementary two-form for an increasing index pair. -/
def basisForm (p : FramePair) : FrameTwoForm :=
  fun q => if q = p then 1 else 0

/-- Hodge star on frame two-forms for signature `(−+++)` and frame order
`(0,1,2,3)`. This is the complex-linear extension of the real Hodge star. -/
def hodgeStar : FrameTwoForm →ₗ[ℂ] FrameTwoForm where
  toFun ω q :=
    let p := complement q
    volumeSign p * pairNorm p * ω p
  map_add' ω η := by
    funext q
    simp [mul_add]
  map_smul' a ω := by
    funext q
    simp [smul_eq_mul, mul_left_comm a]

/-- For each elementary form, the volume coefficient of its wedge with
`⋆ω` equals its frame inner product with `ω` (extended complex bilinearly). -/
theorem basis_wedge_hodge (ω : FrameTwoForm) (p : FramePair) :
    volumeSign p * hodgeStar ω (complement p) = pairNorm p * ω p := by
  cases p <;>
    simp (config := { decide := true })
      [hodgeStar, complement, volumeSign, inversion, pairNorm, frameNorm]

/-- Squaring the Hodge star on two-forms yields the Lorentzian sign. -/
theorem hodgeStar_sq (ω : FrameTwoForm) : hodgeStar (hodgeStar ω) = -ω := by
  funext p
  cases p <;>
    simp (config := { decide := true })
      [hodgeStar, complement, volumeSign, inversion, pairNorm, frameNorm]

theorem hodgeStar_e01 : hodgeStar (basisForm p01) = -basisForm p23 := by
  funext p
  cases p <;>
    simp (config := { decide := true })
      [hodgeStar, basisForm, volumeSign, inversion, pairNorm, frameNorm]

theorem hodgeStar_e23 : hodgeStar (basisForm p23) = basisForm p01 := by
  funext p
  cases p <;>
    simp (config := { decide := true })
      [hodgeStar, basisForm, volumeSign, inversion, pairNorm, frameNorm]

/-- The oriented frame form in the coordinate Maxwell ansatz. -/
def alignedFrameForm : FrameTwoForm :=
  basisForm p01 + Complex.I • basisForm p23

theorem hodgeStar_aligned : hodgeStar alignedFrameForm = Complex.I • alignedFrameForm := by
  rw [alignedFrameForm, map_add, map_smul, hodgeStar_e01, hodgeStar_e23]
  funext p
  simp [Pi.smul_apply, smul_eq_mul, mul_add, ← mul_assoc, Complex.I_mul_I, add_comm]

/-- The opposite sign of the imaginary component gives the opposite eigenvalue. -/
theorem hodgeStar_opposite :
    hodgeStar (basisForm p01 - Complex.I • basisForm p23) =
      -Complex.I • (basisForm p01 - Complex.I • basisForm p23) := by
  rw [map_sub, map_smul, hodgeStar_e01, hodgeStar_e23]
  funext p
  simp [Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, mul_add, ← mul_assoc,
    Complex.I_mul_I, add_comm]

/-- A binary quadratic in a chosen spinor basis. -/
def binaryQuadratic (a b c u v : ℂ) : ℂ :=
  a * u^2 + b * u * v + c * v^2

/-- A single scaled square can match a nonzero `u²v²` quartic exactly when
the quadratic is a nonzero multiple of `uv` with the matching scale. -/
theorem squared_quadratic_eq_middle_iff (scale a b c K : ℂ) (hK : K ≠ 0) :
    (∀ u v : ℂ, scale * binaryQuadratic a b c u v ^ 2 = K * u^2 * v^2) ↔
      a = 0 ∧ c = 0 ∧ b ≠ 0 ∧ scale * b ^ 2 = K := by
  constructor
  · intro h
    have hScale : scale ≠ 0 := by
      intro hs
      exact hK (by simpa [hs] using (h 1 1).symm)
    have ha : a = 0 := by simpa [binaryQuadratic, mul_eq_zero, hScale] using h 1 0
    have hc : c = 0 := by simpa [binaryQuadratic, mul_eq_zero, hScale] using h 0 1
    have hm : scale * b ^ 2 = K := by simpa [binaryQuadratic, ha, hc] using h 1 1
    have hb : b ≠ 0 := by
      intro hb
      exact hK (by simpa [hb] using hm.symm)
    exact ⟨ha, hc, hb, hm⟩
  · rintro ⟨rfl, rfl, _, hScale⟩ u v
    rw [← hScale]
    unfold binaryQuadratic
    ring

/-- An outer coefficient excludes alignment with a nonzero middle quartic. -/
theorem outer_coefficient_excludes_alignment (scale a b c K : ℂ) (hK : K ≠ 0)
    (hOuter : a ≠ 0 ∨ c ≠ 0) :
    ¬ ∀ u v : ℂ, scale * binaryQuadratic a b c u v ^ 2 = K * u^2 * v^2 := by
  intro h
  obtain ⟨ha, hc, _, _⟩ := (squared_quadratic_eq_middle_iff scale a b c K hK).mp h
  exact hOuter.elim (fun h => h ha) (fun h => h hc)

end SKEFTHawking.DoubleCopy.AcousticMaxwellAlignment
