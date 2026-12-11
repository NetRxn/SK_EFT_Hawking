import SKEFTHawking.FiniteLeadScattering
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Invertibility of the finite lead-coupled retarded argument

The imaginary part of the device quadratic form measures loss into the lead channels and
the scalar absorber. At zero absorption a singularity is exactly a device eigenstate
decoupled from every lead. Positive absorption makes the argument invertible at every
real energy.
-/

namespace SKEFTHawking.NEGF

open Matrix
open scoped ComplexOrder

variable {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]

private theorem leadRetardedArg_im (H : Matrix m m ℂ) (hH : H.IsHermitian)
    (W : Matrix m c ℂ) (E η : ℝ) (v : m → ℂ) :
    (star v ⬝ᵥ (leadRetardedArg H W E η *ᵥ v)).im =
      η * (star v ⬝ᵥ v).re + (star (Wᴴ *ᵥ v) ⬝ᵥ (Wᴴ *ᵥ v)).re / 2 := by
  have hGram : star v ⬝ᵥ ((W * Wᴴ) *ᵥ v) = star (Wᴴ *ᵥ v) ⬝ᵥ (Wᴴ *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
  have hReal : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  have hSelf : (star v ⬝ᵥ v).im = 0 := (dotProduct_star_self_nonneg v).2.symm
  simp only [leadRetardedArg, retardedArg, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hGram, Complex.add_im,
    Complex.sub_im, hReal]
  norm_num [Complex.mul_im, Complex.add_re, Complex.mul_re, hSelf]
  ring

/-- At real energy and zero absorption the determinant vanishes exactly when the device has
a nonzero eigenvector at that energy with zero amplitude in every coupled lead. -/
theorem leadRetardedArg_det_eq_zero_iff_dark (H : Matrix m m ℂ) (hH : H.IsHermitian)
    (W : Matrix m c ℂ) (E : ℝ) :
    (leadRetardedArg H W E 0).det = 0 ↔
      ∃ v ≠ 0, H *ᵥ v = (E : ℂ) • v ∧ Wᴴ *ᵥ v = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, hAv⟩
    have hLoss := leadRetardedArg_im H hH W E 0 v
    simp [hAv] at hLoss
    have hDark : Wᴴ *ᵥ v = 0 := by
      by_contra h
      have hp := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr h)).1
      linarith
    refine ⟨v, hv, ?_, hDark⟩
    simpa [leadRetardedArg, retardedArg, add_mulVec, sub_mulVec, smul_mulVec,
      ← mulVec_mulVec, hDark, sub_eq_zero, eq_comm] using hAv
  · rintro ⟨v, hv, hEig, hDark⟩
    refine ⟨v, hv, ?_⟩
    simp [leadRetardedArg, retardedArg, add_mulVec, sub_mulVec, smul_mulVec,
      ← mulVec_mulVec, hDark, hEig]

/-- Positive scalar absorption makes the finite device argument invertible at any real
energy, including an eigenvalue of the closed device. -/
theorem leadRetardedArg_det_isUnit_of_pos (H : Matrix m m ℂ) (hH : H.IsHermitian)
    (W : Matrix m c ℂ) (E η : ℝ) (hη : 0 < η) :
    IsUnit (leadRetardedArg H W E η).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hLoss := leadRetardedArg_im H hH W E η v
  rw [hAv, dotProduct_zero, Complex.zero_im] at hLoss
  have hp := mul_pos hη (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1
  have hw := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (Wᴴ *ᵥ v))).1
  linarith

end SKEFTHawking.NEGF
