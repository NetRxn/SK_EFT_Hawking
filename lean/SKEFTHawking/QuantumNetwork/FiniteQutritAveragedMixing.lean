import SKEFTHawking.QuantumNetwork.FiniteQutritAveragedTransfer

/-!
# Exact complex spectrum on the least reachable symmetric carrier

The coordinate metric comes from trace(XᴴY)/3. The eigenvectors and their
spanning coefficients below are derived for every complex symmetric matrix.
-/

noncomputable section
namespace SKEFTHawking.QuantumNetwork.FiniteQutritAveragedMixing
open Matrix FiniteInterventionProcess FiniteAdaptiveKrausRealization
open FiniteQutritPhysicalMemory FiniteQutritInvariantCarrier
open FiniteQutritInvariantReconstruction FiniteQutritAveragedTransfer
open scoped BigOperators ComplexOrder Kronecker InnerProductSpace

private theorem vec6_last {α : Type*} (a b c d e f : α) :
    ![a,b,c,d,e,f] (5 : Fin 6) = f := rfl

def coordinateMetric : Index → ℝ := ![1/3,1/3,1/3,2/3,2/3,2/3]

theorem pairing_coordinates (c d : Index → ℂ) :
    pairing (symmetricMatrix c) (symmetricMatrix d) =
      ∑ i, (coordinateMetric i : ℂ) * star (c i) * d i := by
  simp [pairing_trace, symmetricMatrix, coordinateMetric, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.trace, Fin.sum_univ_succ]
  ring

/-- Columns are the actual action in coordinates (00,11,22,01,02,12). -/
def actionMatrix : Matrix Index Index ℂ :=
  !![4/5,1/10,1/10,0,0,0; 1/10,9/10,0,0,0,0; 1/10,0,9/10,0,0,0;
    0,0,0,1/2,0,-1/10; 0,0,0,0,1/2,-1/10; 0,0,0,-1/10,-1/10,2/5]

theorem actual_coordinate_action (c : Index → ℂ) :
    transfer (symmetricMatrix c) = symmetricMatrix (actionMatrix *ᵥ c) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [transfer_apply, pinching_apply, projector, symmetricMatrix, actionMatrix,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

def eigenCoordinates : Index → (Index → ℂ) := ![
  ![1,1,1,0,0,0], ![0,1,-1,0,0,0], ![-2,1,1,0,0,0],
  ![0,0,0,1,1,-1], ![0,0,0,1,-1,0], ![0,0,0,1,1,2]]

def eigenvector (i : Index) : Mat := symmetricMatrix (eigenCoordinates i)

def eigenvalue : Index → ℝ := ![1,9/10,7/10,3/5,1/2,3/10]

def eigenNormSq : Index → ℝ := ![1,2/3,2,2,4/3,4]

theorem eigenvector_mem (i : Index) : eigenvector i ∈ symmetricCarrier := symmetricMatrix_mem _

theorem symmetricMatrix_smul (z : ℂ) (c : Index → ℂ) :
    symmetricMatrix (z • c) = z • symmetricMatrix c := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

theorem coordinate_eigenvector (i : Index) :
    actionMatrix *ᵥ eigenCoordinates i = (eigenvalue i : ℂ) • eigenCoordinates i := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    norm_num [actionMatrix, eigenCoordinates, eigenvalue,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec6_last]

theorem actual_eigenvector (i : Index) :
    transfer (eigenvector i) = (eigenvalue i : ℂ) • eigenvector i := by
  rw [eigenvector, actual_coordinate_action, coordinate_eigenvector, symmetricMatrix_smul]

theorem eigenvector_pairing (i j : Index) :
    pairing (eigenvector i) (eigenvector j) = if i=j then (eigenNormSq i : ℂ) else 0 := by
  rw [eigenvector, eigenvector, pairing_coordinates]
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenCoordinates, coordinateMetric, eigenNormSq, Fin.sum_univ_succ,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec6_last,
      Fin.ext_iff, map_ofNat]

theorem eigenNormSq_positive (i : Index) : 0 < eigenNormSq i := by
  fin_cases i <;> norm_num [eigenNormSq, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, vec6_last]

/-- All-complex expansion coefficients, not an assumption of spanning. -/
def coefficients (X : Mat) : Index → ℂ := ![
  (X 0 0+X 1 1+X 2 2)/3,
  (X 1 1-X 2 2)/2,
  (-2*X 0 0+X 1 1+X 2 2)/6,
  (X 0 1+X 0 2-X 1 2)/3,
  (X 0 1-X 0 2)/2,
  (X 0 1+X 0 2+2*X 1 2)/6]

def synthesis : (Index → ℂ) →ₗ[ℂ] Mat where
  toFun c := ∑ i, c i • eigenvector i
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_smul]

theorem expansion (X : symmetricCarrier) : synthesis (coefficients X) = X := by
  have hs := X.property
  have h10 := hs.apply 0 1
  have h20 := hs.apply 0 2
  have h21 := hs.apply 1 2
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [synthesis, coefficients, eigenvector, eigenCoordinates, symmetricMatrix,
      Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, vec6_last, smul_eq_mul, h10, h20, h21] <;> ring

theorem coefficients_synthesis (c : Index → ℂ) : coefficients (synthesis c) = c := by
  ext i
  fin_cases i <;>
    simp [coefficients, synthesis, eigenvector, eigenCoordinates, symmetricMatrix,
      Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, vec6_last, smul_eq_mul] <;> ring

theorem synthesis_mem (c : Index → ℂ) : synthesis c ∈ symmetricCarrier :=
  by
  change (∑ i, c i • eigenvector i) ∈ symmetricCarrier
  exact Submodule.sum_mem _ (fun i _ => (eigenvector_mem i).smul _)

def eigenEquiv : (Index → ℂ) ≃ₗ[ℂ] symmetricCarrier where
  toFun c := ⟨synthesis c, synthesis_mem c⟩
  invFun X := coefficients X
  left_inv := coefficients_synthesis
  right_inv X := Subtype.ext (expansion X)
  map_add' c d := Subtype.ext (synthesis.map_add c d)
  map_smul' a c := Subtype.ext (synthesis.map_smul a c)

theorem pairing_synthesis (c d : Index → ℂ) :
    pairing (synthesis c) (synthesis d) =
      ∑ i, star (c i) * d i * (eigenNormSq i : ℂ) := by
  simp only [synthesis, LinearMap.coe_mk, AddHom.coe_mk, pairing,
    map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    Finset.mul_sum]
  change (∑ j, ∑ i, d j * (star (c i) * pairing (eigenvector i) (eigenvector j))) = _
  simp_rw [eigenvector_pairing]
  simp [mul_ite, mul_comm, mul_left_comm]

theorem synthesis_transfer (c : Index → ℂ) :
    transfer (synthesis c) = synthesis (fun i => (eigenvalue i : ℂ) * c i) := by
  simp only [synthesis, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, actual_eigenvector, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem scalar_coefficient (X : Mat) : coefficients X 0 = X.trace/3 := by
  simp [coefficients, Matrix.trace, Fin.sum_univ_succ]
  ring

theorem tracezero_eigenvalue_bound (i : Index) (hi : i ≠ 0) : eigenvalue i ≤ 9/10 := by
  fin_cases i <;> norm_num [eigenvalue, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, vec6_last] at *

theorem eigenvector_norm_sq (i : Index) : hsNorm (eigenvector i)^2 = eigenNormSq i := by
  have h := eigenvector_pairing i i
  rw [pairing_self, ite_eq_left rfl] at h
  exact Complex.ofReal_injective h

theorem eigenvector_nonzero (i : Index) : eigenvector i ≠ 0 := by
  intro h
  have hn := eigenvector_norm_sq i
  rw [h] at hn
  have hz : hsNorm (0 : Mat) = 0 := by simp [hsNorm]
  rw [hz] at hn
  have hp := eigenNormSq_positive i
  nlinarith

end SKEFTHawking.QuantumNetwork.FiniteQutritAveragedMixing
