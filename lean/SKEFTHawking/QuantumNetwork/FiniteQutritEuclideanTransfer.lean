import SKEFTHawking.QuantumNetwork.FiniteQutritAveragedMixing

/-!
# Spectral evolution of the genuine six-feature quotient

The normalized coordinates below use the actual weighted pairing. The raw
symmetric matrix subtype is used only as a linear carrier, never with its
ambient matrix norm as a Hilbert norm.
-/

noncomputable section
namespace SKEFTHawking.QuantumNetwork.FiniteQutritEuclideanTransfer
open Matrix FiniteInterventionProcess FiniteAdaptiveKrausRealization
open FiniteQutritPhysicalMemory FiniteQutritInvariantCarrier
open FiniteQutritInvariantReconstruction FiniteQutritAveragedTransfer
open FiniteQutritAveragedMixing
open scoped BigOperators ComplexOrder Kronecker InnerProductSpace
open scoped Matrix.Norms.L2Operator

abbrev Coordinates := EuclideanSpace ℂ Index

def scale (i : Index) : ℝ := Real.sqrt (eigenNormSq i)

theorem scale_pos (i : Index) : 0 < scale i := Real.sqrt_pos.mpr (eigenNormSq_positive i)

theorem scale_sq (i : Index) : scale i ^ 2 = eigenNormSq i :=
  Real.sq_sqrt (le_of_lt (eigenNormSq_positive i))

def normalizeEquiv : (Index → ℂ) ≃ₗ[ℂ] (Index → ℂ) where
  toFun c i := c i / (scale i : ℂ)
  invFun c i := c i * (scale i : ℂ)
  left_inv c := by ext i; simp [ne_of_gt (scale_pos i)]
  right_inv c := by ext i; simp [ne_of_gt (scale_pos i)]
  map_add' c d := by ext i; simp [add_div]
  map_smul' z c := by ext i; simp [smul_eq_mul, mul_div_assoc]

def JLinear : Coordinates ≃ₗ[ℂ] FeatureSpace :=
  (EuclideanSpace.equiv Index ℂ).toLinearEquiv.trans
    (normalizeEquiv.trans (eigenEquiv.trans U.symm))

theorem U_JLinear (c : Coordinates) :
    (U (JLinear c) : Mat) = synthesis (fun i => c i / (scale i : ℂ)) := by
  change (U (U.symm (eigenEquiv (normalizeEquiv c))) : Mat) = _
  rw [U.apply_symm_apply]
  rfl

theorem JLinear_inner (c d : Coordinates) : ⟪JLinear c,JLinear d⟫_ℂ = ⟪c,d⟫_ℂ := by
  rw [← U_inner, U_JLinear, U_JLinear, ← pairing_trace, pairing_synthesis,
    PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hs : (scale i : ℂ)^2 = (eigenNormSq i : ℂ) := by exact_mod_cast scale_sq i
  simp only [map_div₀, Complex.conj_ofReal, Complex.star_def]
  rw [← hs]
  have hn : (scale i : ℂ) ≠ 0 := by exact_mod_cast (scale_pos i).ne'
  rw [RCLike.inner_apply]
  field_simp

def J : Coordinates ≃ₗᵢ[ℂ] FeatureSpace where
  toLinearEquiv := JLinear
  norm_map' c := by
    have h := JLinear_inner c c
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
    have hr : ‖JLinear c‖^2 = ‖c‖^2 := by exact_mod_cast h
    nlinarith [norm_nonneg (JLinear c), norm_nonneg c]

def multiplier (a : Index → ℂ) : Coordinates →ₗ[ℂ] Coordinates where
  toFun c := WithLp.toLp 2 (fun i => a i * c i)
  map_add' c d := by ext i; simp [mul_add]
  map_smul' z c := by ext i; simp [smul_eq_mul, mul_left_comm]

def spectral (a : Index → ℂ) : FeatureSpace →ₗ[ℂ] FeatureSpace :=
  J.toLinearEquiv.toLinearMap.comp ((multiplier a).comp J.symm.toLinearEquiv.toLinearMap)

theorem spectral_apply (a : Index → ℂ) (q : FeatureSpace) :
    spectral a q = J (multiplier a (J.symm q)) := rfl

def E (t : ℝ) : FeatureSpace →ₗ[ℂ] FeatureSpace :=
  spectral (fun i => (Real.exp (t * Real.log (eigenvalue i)) : ℂ))

theorem eigenvalue_pos (i : Index) : 0 < eigenvalue i := by
  fin_cases i <;> norm_num [eigenvalue, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]

theorem U_spectral (a : Index → ℂ) (q : FeatureSpace) :
    (U (spectral a q) : Mat) = synthesis (fun i => a i * coefficients (U q) i) := by
  rw [spectral_apply]
  change (U (JLinear _ ) : Mat) = _
  rw [U_JLinear]
  congr 1
  ext i
  change a i * (coefficients (U q) i * (scale i : ℂ)) / (scale i : ℂ) = _
  have hn : (scale i : ℂ) ≠ 0 := by exact_mod_cast (scale_pos i).ne'
  field_simp

theorem E_trace (t : ℝ) (q : FeatureSpace) :
    FiniteQutritInvariantReconstruction.trace (E t q) =
      FiniteQutritInvariantReconstruction.trace q := by
  have hc := congrArg (fun X : Mat => coefficients X 0) (U_spectral
    (fun i => (Real.exp (t * Real.log (eigenvalue i)) : ℂ)) q)
  rw [coefficients_synthesis] at hc
  simp only [eigenvalue, Matrix.cons_val_zero, Real.log_one, mul_zero,
    Real.exp_zero, Complex.ofReal_one, one_mul] at hc
  rw [scalar_coefficient, scalar_coefficient] at hc
  change (U (E t q) : Mat).trace = _
  change (U (E t q) : Mat).trace / 3 = (U q : Mat).trace / 3 at hc
  exact (div_left_inj₀ (by norm_num : (3 : ℂ) ≠ 0)).mp hc

end SKEFTHawking.QuantumNetwork.FiniteQutritEuclideanTransfer
