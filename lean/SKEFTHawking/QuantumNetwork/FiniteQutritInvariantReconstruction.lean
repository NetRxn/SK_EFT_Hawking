import SKEFTHawking.FinitePositiveKernel
import SKEFTHawking.QuantumNetwork.FiniteQutritInvariantCarrier

/-!
# The actual separation quotient and reconstructed original dynamics

The matrix carrier has the weighted Hilbert-Schmidt metric through its scaled
Euclidean embedding. Positivity and density are inherited from matrix operators.
-/

noncomputable section
namespace SKEFTHawking.QuantumNetwork.FiniteQutritInvariantReconstruction
open Matrix FiniteInterventionProcess FiniteAdaptiveKrausRealization
open FiniteQutritPhysicalMemory FiniteQutritInvariantCarrier
open scoped BigOperators ComplexOrder Kronecker InnerProductSpace

private theorem vec6_last {α : Type*} (a b c d e f : α) :
    ![a,b,c,d,e,f] (5 : Fin 6) = f := rfl

def kernel : Matrix Index Index ℂ := commonCut.probability.map Complex.ofReal

def operatorCoordinates : Matrix (Q × Q) Index ℂ := fun ab i => effect i ab.1 ab.2

theorem kernel_gram :
    kernel = (1/3 : ℝ) • (operatorCoordinatesᴴ * operatorCoordinates) := by
  ext i j
  change (commonCut.probability i j : ℂ) = _
  rw [commonCut_probability]
  fin_cases i <;> fin_cases j <;>
    norm_num [operatorCoordinates, effect, projector, escape_matrix, Matrix.smul_apply,
      Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.trace,
      Fintype.sum_prod_type, Fin.sum_univ_succ, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, vec6_last, map_ofNat]

theorem kernel_positive : kernel.PosSemidef := by
  rw [kernel_gram]
  exact (Matrix.posSemidef_conjTranspose_mul_self operatorCoordinates).smul
    (by norm_num : (0 : ℝ) ≤ 1/3)

theorem kernel_det : kernel.det = 1/23328 := by
  change (Complex.ofRealHom.mapMatrix commonCut.probability).det = _
  rw [← Complex.ofRealHom.map_det, commonCut_det]
  norm_num

theorem kernel_mulVec_eq_zero {c : Index → ℂ} (hc : kernel *ᵥ c = 0) : c = 0 := by
  have hd : IsUnit kernel.det := isUnit_iff_ne_zero.mpr (by rw [kernel_det]; norm_num)
  have h := congrArg (fun x => kernel⁻¹ *ᵥ x) hc
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact h

theorem kernel_nullSpace : FinitePositiveKernel.nullSpace kernel kernel_positive = ⊥ := by
  ext c
  rw [Submodule.mem_bot]
  constructor
  · intro hc
    exact kernel_mulVec_eq_zero
      ((FinitePositiveKernel.null_iff_mulVec_eq_zero kernel kernel_positive c).mp
        ((FinitePositiveKernel.mem_nullSpace_iff kernel kernel_positive c).mp hc))
  · intro hc
    rw [hc]
    exact Submodule.zero_mem _

abbrev FeatureSpace := FinitePositiveKernel.Space kernel kernel_positive

def coefficientEquiv : (Index → ℂ) ≃ₗ[ℂ] FeatureSpace :=
  LinearEquiv.ofBijective (FinitePositiveKernel.mkLinear kernel kernel_positive)
    ⟨LinearMap.ker_eq_bot.mp kernel_nullSpace,
      FinitePositiveKernel.mk_surjective kernel kernel_positive⟩

def feature (i : Index) : FeatureSpace := FinitePositiveKernel.feature kernel kernel_positive i

def operatorMap : (Index → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Q × Q) :=
  operatorEmbedding.comp combination

theorem operator_feature_inner (i j : Index) :
    ⟪operatorEmbedding (effect i), operatorEmbedding (effect j)⟫_ℂ = kernel i j := by
  rw [operatorEmbedding_inner, (effect_hermitian i).eq]
  exact (commonCut_probability i j).symm

theorem operatorMap_inner (c d : Index → ℂ) :
    ⟪operatorMap c, operatorMap d⟫_ℂ = FinitePositiveKernel.pairing kernel c d := by
  change ⟪operatorEmbedding (∑ i, c i • effect i),
    operatorEmbedding (∑ j, d j • effect j)⟫_ℂ = _
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left,
    inner_smul_right, operator_feature_inner]
  simp only [FinitePositiveKernel.pairing, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.star_apply, Complex.star_def]
  ring

/-- Raw operator reconstruction onto all of the symmetric subspace. -/
def U : FeatureSpace ≃ₗ[ℂ] symmetricCarrier := coefficientEquiv.symm.trans effectEquiv

theorem U_coefficient (c : Index → ℂ) : (U (coefficientEquiv c) : Mat) = combination c := by
  change combination (coefficientEquiv.symm (coefficientEquiv c)) = _
  rw [coefficientEquiv.symm_apply_apply]

theorem U_feature (i : Index) : (U (feature i) : Mat) = effect i := by
  change (U (coefficientEquiv (Pi.single i 1)) : Mat) = _
  rw [U_coefficient]
  simp [combination]

theorem U_inner (q r : FeatureSpace) :
    ((U q : Mat)ᴴ * (U r : Mat)).trace / 3 = ⟪q,r⟫_ℂ := by
  obtain ⟨c,rfl⟩ := coefficientEquiv.surjective q
  obtain ⟨d,rfl⟩ := coefficientEquiv.surjective r
  rw [U_coefficient, U_coefficient,
    ← operatorEmbedding_inner]
  exact (operatorMap_inner c d).trans (FinitePositiveKernel.inner_mk _ _ c d).symm

def trace : FeatureSpace →ₗ[ℂ] ℂ where
  toFun q := (U q : Mat).trace
  map_add' q r := by simp [map_add, Matrix.trace_add]
  map_smul' c q := by simp [map_smul, Matrix.trace_smul]

def cone : Set FeatureSpace := {q | (U q : Mat).PosSemidef}

def density : Set FeatureSpace := {q | q ∈ cone ∧ trace q = 1}

end SKEFTHawking.QuantumNetwork.FiniteQutritInvariantReconstruction
