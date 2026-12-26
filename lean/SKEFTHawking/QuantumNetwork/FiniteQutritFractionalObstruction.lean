import SKEFTHawking.QuantumNetwork.FiniteQutritEuclideanTransfer

/-!
# The fractional feature interpolation fails the inherited physical cone

The half step sends a physical trace-one feature to an operator with a negative
diagonal entry, so no positive linear map on all matrices can extend it.
-/

noncomputable section
namespace SKEFTHawking.QuantumNetwork.FiniteQutritFractionalObstruction
open Matrix FiniteInterventionProcess FiniteAdaptiveKrausRealization
open FiniteQutritPhysicalMemory FiniteQutritInvariantCarrier
open FiniteQutritInvariantReconstruction FiniteQutritAveragedTransfer
open FiniteQutritAveragedMixing FiniteQutritEuclideanTransfer
open scoped BigOperators ComplexOrder Kronecker InnerProductSpace
open scoped Matrix.Norms.L2Operator MatrixOrder

private theorem vec6_last {α : Type*} (a b c d e f : α) :
    ![a,b,c,d,e,f] (5 : Fin 6) = f := rfl

def theta : ℝ := 1/3-Real.sqrt (9/10)/2+Real.sqrt (7/10)/6

theorem sqrt_nine_tenths_lower : (4743/5000 : ℝ) < Real.sqrt (9/10) := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9/10)
  have hp := Real.sqrt_nonneg (9/10 : ℝ)
  nlinarith

theorem sqrt_seven_tenths_upper : Real.sqrt (7/10) < (837/1000 : ℝ) := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7/10)
  have hp := Real.sqrt_nonneg (7/10 : ℝ)
  nlinarith

theorem theta_strict : theta < (-11/7500 : ℝ) := by
  unfold theta
  linarith [sqrt_nine_tenths_lower, sqrt_seven_tenths_upper]

theorem half_weight (i : Index) :
    Real.exp ((1/2 : ℝ)*Real.log (eigenvalue i)) = Real.sqrt (eigenvalue i) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (eigenvalue_pos i)]
  congr 1
  ring

theorem physical_input : feature 1 ∈ density := by
  constructor
  · change (U (feature 1) : Mat).PosSemidef
    rw [U_feature]
    change (projector 1).PosSemidef
    simpa only [(projector_hermitian 1).eq, projector_idempotent] using
      Matrix.posSemidef_conjTranspose_mul_self (projector 1)
  · change (U (feature 1) : Mat).trace = 1
    rw [U_feature]
    exact projector_trace 1

theorem half_entry : (U (E (1/2) (feature 1)) : Mat) 2 2 = (theta : ℂ) := by
  rw [E, U_spectral, U_feature]
  simp_rw [half_weight]
  norm_num [synthesis, coefficients, effect, projector, eigenvector,
    eigenCoordinates, symmetricMatrix, Fin.sum_univ_succ, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, vec6_last, smul_eq_mul, theta, eigenvalue]
  ring

theorem half_not_physical : E (1/2) (feature 1) ∉ cone := by
  intro h
  have hd := h.diag_nonneg (i := 2)
  rw [half_entry] at hd
  have hr := (Complex.le_def.mp hd).1
  have hn := theta_strict
  norm_num at hr
  linarith

theorem half_trace_one : FiniteQutritInvariantReconstruction.trace
    (E (1/2) (feature 1)) = 1 := (E_trace _ _).trans physical_input.2

theorem no_positive_extension :
    ¬ ∃ Φ : Mat →ₗ[ℂ] Mat,
      (∀ X : Mat, X.PosSemidef → (Φ X).PosSemidef) ∧
      (∀ q : FeatureSpace, Φ (U q) = (U (E (1/2) q) : Mat)) := by
  rintro ⟨Φ,hpos,hagree⟩
  apply half_not_physical
  change (U (E (1/2) (feature 1)) : Mat).PosSemidef
  rw [← hagree]
  exact hpos _ physical_input.1

def physicalAmplification (Phi : Mat →ₗ[ℂ] Mat) (n : ℕ)
    (X : Matrix (Q × Fin n) (Q × Fin n) ℂ) : Matrix (Q × Fin n) (Q × Fin n) ℂ :=
  fun u v => Phi (FiniteQutritInvariantExamples.block (Fin n) u.2 v.2 X) u.1 v.1

/-- Positivity of every finite spectator amplification, in the actual physical
matrix order. This is distinct from Hilbert positivity on F. -/
def PhysicalCompletelyPositive (Phi : Mat →ₗ[ℂ] Mat) : Prop :=
  ∀ n : ℕ, ∀ X : Matrix (Q × Fin n) (Q × Fin n) ℂ,
    X.PosSemidef → (physicalAmplification Phi n X).PosSemidef

theorem physical_CP_positive (Phi : Mat →ₗ[ℂ] Mat) (hPhi : PhysicalCompletelyPositive Phi)
    (X : Mat) (hX : X.PosSemidef) : (Phi X).PosSemidef := by
  have hI : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef :=
    by simpa using Matrix.posSemidef_conjTranspose_mul_self (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have h := (hPhi 1 (X ⊗ₖ 1) (hX.kronecker hI)).submatrix (fun a : Q => (a,0))
  have hb : FiniteQutritInvariantExamples.block (Fin 1) 0 0 (X ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) = X := by
    ext a b
    simp [FiniteQutritInvariantExamples.block_apply]
  convert h using 1
  ext a b
  change Phi X a b = Phi (FiniteQutritInvariantExamples.block (Fin 1) 0 0 (X ⊗ₖ 1)) a b
  rw [hb]

end SKEFTHawking.QuantumNetwork.FiniteQutritFractionalObstruction
