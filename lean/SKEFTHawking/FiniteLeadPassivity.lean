import SKEFTHawking.FiniteLeadScattering
import SKEFTHawking.FiniteLeadChannelBounds

/-!
# Passivity and observed transmission in a finite lead model

Nonnegative scalar absorption makes the channel flux deficit positive semidefinite.
On incoming right channels, the deficit in leftward transmission includes both the
absorbed flux and the reflected flux.
-/

namespace SKEFTHawking.NEGF

open Matrix
open scoped ComplexOrder

variable {D C L R : Type*}

/-- At a nonsingular energy, a nonnegative absorber makes the physical scattering matrix
contractive on the entire incoming channel space. -/
theorem leadScattering_deficit_posSemidef [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
    (H : Matrix D D ℂ) (hH : H.IsHermitian) (W : Matrix D C ℂ) (E η : ℝ)
    (hη : 0 ≤ η) (hinv : IsUnit (leadRetardedArg H W E η).det) :
    (1 - (leadScattering H W E η)ᴴ * leadScattering H W E η).PosSemidef := by
  rw [leadScattering_flux H hH W E η hinv]
  exact (posSemidef_conjTranspose_mul_self _).smul
    (mul_nonneg (by norm_num) (Complex.zero_le_real.mpr hη))

variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
variable (S : Matrix (L ⊕ R) (L ⊕ R) ℂ) (hS : (1 - Sᴴ * S).PosSemidef)

include hS

/-- The deficit of a transmission block is the compression of the full scattering deficit
plus the Gram matrix of the reflected block. -/
theorem rightLead_transmission_deficit_posSemidef_of_contraction :
    (1 - S.toBlocks₁₂ᴴ * S.toBlocks₁₂).PosSemidef := by
  have hblock : 1 - S.toBlocks₁₂ᴴ * S.toBlocks₁₂ =
      (1 - Sᴴ * S).submatrix Sum.inr Sum.inr + S.toBlocks₂₂ᴴ * S.toBlocks₂₂ := by
    ext i j
    simp [mul_apply, Fintype.sum_sum_type, one_apply, toBlocks₁₂, toBlocks₂₂, submatrix]
    abel
  rw [hblock]
  exact (hS.submatrix Sum.inr).add (posSemidef_conjTranspose_mul_self _)

/-- Each normalized incoming state has right-to-left transmission in the closed unit interval
even when the other outgoing and absorbed flux is unobserved. -/
theorem rightLead_normalized_transmission_mem_Icc_of_contraction (v : R → ℂ)
    (hv : (star v ⬝ᵥ v).re = 1) :
    (star v ⬝ᵥ ((S.toBlocks₁₂ᴴ * S.toBlocks₁₂) *ᵥ v)).re ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(posSemidef_conjTranspose_mul_self _).re_dotProduct_nonneg v, ?_⟩
  have h := (rightLead_transmission_deficit_posSemidef_of_contraction S hS).re_dotProduct_nonneg v
  change 0 ≤ (star v ⬝ᵥ ((1 - S.toBlocks₁₂ᴴ * S.toBlocks₁₂) *ᵥ v)).re at h
  rwa [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, hv, sub_nonneg] at h

/-- Every eigenvalue of the transmitted Gram matrix for a contractive scattering matrix
lies between zero and one. -/
theorem rightLead_transmission_eigenvalue_mem_Icc_of_contraction (i : R) :
    (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  let hT := isHermitian_conjTranspose_mul_self S.toBlocks₁₂
  rw [hT.eigenvalues_eq]
  apply rightLead_normalized_transmission_mem_Icc_of_contraction S hS
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  simp [inner_self_eq_norm_sq_to_K, hT.eigenvectorBasis.orthonormal.1 i]

end SKEFTHawking.NEGF
