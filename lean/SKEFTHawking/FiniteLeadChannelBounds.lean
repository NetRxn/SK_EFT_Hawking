import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Block

/-!
# Finite transmission channels

For incidence from the right lead, the upper-right block `t` transmits into the left lead and
the lower-right block reflects back into the right lead. Restricting flux conservation to the
right input gives the complementary Gram matrices. Their quadratic forms bound the transmission
of a normalized input and each transmission eigenvalue. Taking traces on both lead spaces gives
the smaller of the two channel counts as the bound on total transmission.
-/

namespace SKEFTHawking.NEGF

open Matrix
open scoped ComplexOrder

section Blocks

variable {L R : Type*}

/-- The Gram matrices of the two blocks fed by the right lead sum to the right-lead block of
the full Gram matrix. -/
private theorem gram_rightInput [Fintype L] [Fintype R] (S : Matrix (L ⊕ R) (L ⊕ R) ℂ) :
    S.toBlocks₁₂ᴴ * S.toBlocks₁₂ + S.toBlocks₂₂ᴴ * S.toBlocks₂₂ = (Sᴴ * S).toBlocks₂₂ := by
  conv_rhs => rw [← fromBlocks_toBlocks S, fromBlocks_conjTranspose, fromBlocks_multiply,
    toBlocks_fromBlocks₂₂]

/-- The Gram matrices of the two blocks leaving through the left lead sum to the left-lead
block of the full outgoing Gram matrix. -/
private theorem gram_leftOutput [Fintype L] [Fintype R] (S : Matrix (L ⊕ R) (L ⊕ R) ℂ) :
    S.toBlocks₁₁ * S.toBlocks₁₁ᴴ + S.toBlocks₁₂ * S.toBlocks₁₂ᴴ = (S * Sᴴ).toBlocks₁₁ := by
  conv_rhs => rw [← fromBlocks_toBlocks S, fromBlocks_conjTranspose, fromBlocks_multiply,
    toBlocks_fromBlocks₁₁]

private theorem one_toBlocks₂₂ [DecidableEq L] [DecidableEq R] :
    (1 : Matrix (L ⊕ R) (L ⊕ R) ℂ).toBlocks₂₂ = 1 := by
  rw [← fromBlocks_one, toBlocks_fromBlocks₂₂]

private theorem one_toBlocks₁₁ [DecidableEq L] [DecidableEq R] :
    (1 : Matrix (L ⊕ R) (L ⊕ R) ℂ).toBlocks₁₁ = 1 := by
  rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]

end Blocks

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
section Contraction

variable (S : Matrix (L ⊕ R) (L ⊕ R) ℂ) (hS : (1 - Sᴴ * S).PosSemidef)

include hS

/-- If `1 - SᴴS` is positive semidefinite, so is the right-to-left transmission deficit
`1 - S₁₂ᴴS₁₂`. It is the right-lead compression of the full deficit plus the reflection
Gram matrix. -/
theorem rightLead_transmission_deficit_posSemidef_of_contraction :
    (1 - S.toBlocks₁₂ᴴ * S.toBlocks₁₂).PosSemidef := by
  have hblock : 1 - S.toBlocks₁₂ᴴ * S.toBlocks₁₂ =
      (1 - Sᴴ * S).submatrix Sum.inr Sum.inr + S.toBlocks₂₂ᴴ * S.toBlocks₂₂ := by
    have hsub : (1 - Sᴴ * S).submatrix Sum.inr Sum.inr =
        (1 : Matrix (L ⊕ R) (L ⊕ R) ℂ).toBlocks₂₂ - (Sᴴ * S).toBlocks₂₂ := rfl
    rw [hsub, one_toBlocks₂₂, ← gram_rightInput S]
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

end Contraction

variable (S : Matrix (L ⊕ R) (L ⊕ R) ℂ) (hS : Sᴴ * S = 1)

include hS

/-- The transmitted and reflected Gram matrices sum to the identity on the incoming right lead. -/
theorem rightLead_flux_identity :
    S.toBlocks₁₂ᴴ * S.toBlocks₁₂ + S.toBlocks₂₂ᴴ * S.toBlocks₂₂ = 1 := by
  rw [gram_rightInput, hS, one_toBlocks₂₂]

/-- The transmission deficit is positive semidefinite because it is the reflection Gram matrix. -/
theorem rightLead_transmission_deficit_posSemidef :
    (1 - S.toBlocks₁₂ᴴ * S.toBlocks₁₂).PosSemidef := by
  rw [← rightLead_flux_identity S hS, add_sub_cancel_left]
  exact posSemidef_conjTranspose_mul_self _

/-- A unit incoming state has transmission probability in the closed unit interval. -/
theorem rightLead_normalized_transmission_mem_Icc (v : R → ℂ)
    (hv : (star v ⬝ᵥ v).re = 1) :
    (star v ⬝ᵥ ((S.toBlocks₁₂ᴴ * S.toBlocks₁₂) *ᵥ v)).re ∈ Set.Icc (0 : ℝ) 1 := by
  refine rightLead_normalized_transmission_mem_Icc_of_contraction S ?_ v hv
  rw [hS, sub_self]
  exact PosSemidef.zero

/-- Every eigenvalue of the right-to-left transmission Gram matrix lies in the closed unit
interval. -/
theorem rightLead_transmission_eigenvalue_mem_Icc (i : R) :
    (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  refine rightLead_transmission_eigenvalue_mem_Icc_of_contraction S ?_ i
  rw [hS, sub_self]
  exact PosSemidef.zero

/-- The total right-to-left transmission is at most the smaller lead dimension. -/
theorem rightLead_trace_le_min_card :
    (S.toBlocks₁₂ᴴ * S.toBlocks₁₂).trace.re ≤ min (Fintype.card L : ℝ) (Fintype.card R : ℝ) := by
  have hrow : S * Sᴴ = 1 := mul_eq_one_comm.mp hS
  have hleft : S.toBlocks₁₁ * S.toBlocks₁₁ᴴ + S.toBlocks₁₂ * S.toBlocks₁₂ᴴ = 1 := by
    rw [gram_leftOutput, hrow, one_toBlocks₁₁]
  have hdef : (1 - S.toBlocks₁₂ * S.toBlocks₁₂ᴴ).PosSemidef := by
    rw [← hleft, add_sub_cancel_right]
    exact posSemidef_self_mul_conjTranspose _
  have hl := (Complex.nonneg_iff.mp hdef.trace_nonneg).1
  have hr := (Complex.nonneg_iff.mp
    (rightLead_transmission_deficit_posSemidef S hS).trace_nonneg).1
  simp only [trace_sub, trace_one, Complex.sub_re, Complex.natCast_re, sub_nonneg] at hl hr
  exact le_min (by rwa [trace_mul_comm] at hl) hr

end SKEFTHawking.NEGF
