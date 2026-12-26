import SKEFTHawking.QuantumNetwork.FiniteQutritAveragedMixing
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Continuous-time evolution on the six-dimensional qutrit quotient

The averaged qutrit transfer acts on the six-dimensional feature space with positive
eigenvalues, so it is the time-one map of a self-adjoint semigroup `E t`. This file gives the
generator, its sharp gap, the convergence rate, and a positive two-time kernel of rank six.
Positive here means Hilbert-space positivity, not preservation of density matrices.
`FiniteQutritFractionalObstruction` shows that the half-time map sends a physical state outside the
positive cone. `FiniteQutritAmbientRootObstruction` shows that no complex-linear square root on the
full qutrit algebra preserves the cone. The quotient is by a null space that is zero, so it is the
six-dimensional space of symmetric matrices.

Coordinates are orthonormal for the pairing `tr (Xᴴ Y) / 3`.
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

theorem J_inverse_coordinates (q : FeatureSpace) (i : Index) :
    J.symm q i = coefficients (U q) i * (scale i : ℂ) := rfl

def multiplier (a : Index → ℂ) : Coordinates →ₗ[ℂ] Coordinates where
  toFun c := WithLp.toLp 2 (fun i => a i * c i)
  map_add' c d := by ext i; simp [mul_add]
  map_smul' z c := by ext i; simp [smul_eq_mul, mul_left_comm]

def spectral (a : Index → ℂ) : FeatureSpace →ₗ[ℂ] FeatureSpace :=
  J.toLinearEquiv.toLinearMap.comp ((multiplier a).comp J.symm.toLinearEquiv.toLinearMap)

theorem spectral_apply (a : Index → ℂ) (q : FeatureSpace) :
    spectral a q = J (multiplier a (J.symm q)) := rfl

theorem spectral_one : spectral (fun _ => 1) = LinearMap.id := by
  ext q
  change J (WithLp.toLp 2 (fun i => 1 * J.symm q i)) = q
  simp

theorem spectral_mul (a b : Index → ℂ) :
    spectral (fun i => a i * b i) = (spectral a).comp (spectral b) := by
  ext q
  simp only [LinearMap.comp_apply, spectral_apply, J.symm_apply_apply]
  congr 1
  ext i
  simp [multiplier, mul_assoc]

def energy (i : Index) : ℝ := -Real.log (eigenvalue i)

def H : FeatureSpace →ₗ[ℂ] FeatureSpace := spectral (fun i => (energy i : ℂ))

def E (t : ℝ) : FeatureSpace →ₗ[ℂ] FeatureSpace :=
  spectral (fun i => (Real.exp (t * Real.log (eigenvalue i)) : ℂ))

theorem E_zero : E 0 = LinearMap.id := by simpa [E] using spectral_one

/-- The evolution is a one-parameter group. -/
theorem E_add (s t : ℝ) : E (s+t) = (E s).comp (E t) := by
  unfold E
  rw [← spectral_mul]
  congr 1
  ext i
  simp [add_mul, Real.exp_add]

theorem eigenvalue_pos (i : Index) : 0 < eigenvalue i := by
  fin_cases i <;> norm_num [eigenvalue, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]

/-- At time one the evolution is the averaged transfer on the quotient. -/
theorem E_one : E 1 = quotientTransfer := by
  ext q
  apply U.injective
  apply Subtype.ext
  rw [U_transfer]
  obtain ⟨c,rfl⟩ := J.surjective q
  change (U (J (multiplier _ (J.symm (J c)))) : Mat) = transfer (U (J c))
  rw [J.symm_apply_apply]
  change (U (JLinear (multiplier _ c)) : Mat) = transfer (U (JLinear c))
  rw [U_JLinear, U_JLinear, synthesis_transfer]
  congr 1
  ext i
  change ((Real.exp (1 * Real.log (eigenvalue i)) : ℝ) : ℂ) * c i / (scale i : ℂ) = _
  rw [one_mul, Real.exp_log (eigenvalue_pos i)]
  ring

theorem E_nat (n : ℕ) : E n = quotientIterate n := by
  induction n with
  | zero => simpa only [Nat.cast_zero, quotientIterate] using E_zero
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, E_add, ih, E_one]
    rfl

theorem spectral_inner (a : Index → ℂ) (q r : FeatureSpace) :
    ⟪q,spectral a r⟫_ℂ =
      ∑ i, star (J.symm q i) * a i * J.symm r i := by
  conv_lhs => rw [← J.apply_symm_apply q]
  rw [spectral_apply, J.inner_map_map, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [multiplier, LinearMap.coe_mk, AddHom.coe_mk,
    RCLike.inner_apply, Complex.star_def]
  ring

theorem spectral_selfadjoint (a : Index → ℝ) :
    (spectral (fun i => (a i : ℂ))).IsSymmetric := by
  intro q r
  rw [← inner_conj_symm, spectral_inner, spectral_inner]
  simp only [Complex.star_def, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem E_selfadjoint (t : ℝ) : (E t).IsSymmetric := spectral_selfadjoint _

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

def temporalKernel (sx ty : ℝ × FeatureSpace) : ℂ := ⟪sx.2,E (sx.1+ty.1) ty.2⟫_ℂ

/-- The kernel factors across the two times, including negative ones. -/
theorem temporal_factorization (s t : ℝ) (q r : FeatureSpace) :
    temporalKernel (s,q) (t,r) = ⟪E s q,E t r⟫_ℂ := by
  change ⟪q,E (s+t) r⟫_ℂ = _
  rw [E_add]
  exact ((E_selfadjoint s) q (E t r)).symm

theorem temporal_hermitian (sx ty : ℝ × FeatureSpace) :
    star (temporalKernel ty sx) = temporalKernel sx ty := by
  rw [temporal_factorization, temporal_factorization]
  exact inner_conj_symm (𝕜 := ℂ) (E sx.1 sx.2) (E ty.1 ty.2)

theorem temporal_quadratic {A : Type*} [Fintype A] (v : A → ℝ × FeatureSpace)
    (c : A → ℂ) :
    (∑ i, ∑ j, star (c i) * temporalKernel (v i) (v j) * c j) =
      (‖∑ i, c i • E (v i).1 (v i).2‖^2 : ℝ) := by
  rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal,
    ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, Finset.mul_sum,
    Complex.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [temporal_factorization]
  ring

/-- Every finite two-time kernel matrix is positive semidefinite. -/
theorem temporal_psd {A : Type*} [Fintype A] (v : A → ℝ × FeatureSpace) :
    Matrix.PosSemidef (fun i j => temporalKernel (v i) (v j) : Matrix A A ℂ) := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext i j
    exact temporal_hermitian _ _
  · intro c
    change 0 ≤ ∑ i, star (c i) * ∑ j, temporalKernel (v i) (v j) * c j
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [temporal_quadratic]
    exact_mod_cast sq_nonneg ‖∑ i, c i • E (v i).1 (v i).2‖

/-- At integer times the kernel is the correlation of two effects across that many channel steps. -/
theorem integer_temporal_trace (i j : Index) (m n : ℕ) :
    temporalKernel (m,feature i) (n,feature j) =
      (effect i * iterate (m+n) (effect j)).trace / 3 := by
  change ⟪feature i,E ((m:ℝ)+n) (feature j)⟫_ℂ = _
  rw [← Nat.cast_add, E_nat, ← U_inner, U_feature, U_iterate, U_feature,
    (effect_hermitian i).eq]

def matrixOperator : Matrix Index Index ℂ ≃ₐ[ℂ] (FeatureSpace →L[ℂ] FeatureSpace) :=
  Matrix.toEuclideanCLM.toAlgEquiv |>.trans
    (Module.End.toContinuousLinearMap Coordinates).symm |>.trans
    (J.toLinearEquiv.conjAlgEquiv ℂ) |>.trans
    (Module.End.toContinuousLinearMap FeatureSpace)

theorem matrixOperator_apply (A : Matrix Index Index ℂ) (q : FeatureSpace) :
    matrixOperator A q = J (WithLp.toLp 2 (A *ᵥ (J.symm q))) := rfl

theorem matrixOperator_diagonal (a : Index → ℂ) :
    matrixOperator (Matrix.diagonal a) = LinearMap.toContinuousLinearMap (spectral a) := by
  ext q
  rw [matrixOperator_apply]
  change J (WithLp.toLp 2 ((Matrix.diagonal a) *ᵥ (J.symm q))) =
    J (multiplier a (J.symm q))
  congr 1
  ext i
  simp [multiplier, Matrix.mulVec_diagonal]

def HC : FeatureSpace →L[ℂ] FeatureSpace := LinearMap.toContinuousLinearMap H

def EC (t : ℝ) : FeatureSpace →L[ℂ] FeatureSpace := LinearMap.toContinuousLinearMap (E t)

/-- Equality with the operator exponential on the actual quotient endomorphisms. -/
theorem E_operator_exp (t : ℝ) : EC t = NormedSpace.exp ((-t) • HC) := by
  let _ : NormedAlgebra ℚ (Matrix Index Index ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (FeatureSpace →L[ℂ] FeatureSpace) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let A : Matrix Index Index ℂ := Matrix.diagonal (fun i => (energy i : ℂ))
  have hm : matrixOperator A = HC := matrixOperator_diagonal _
  have hcont : Continuous matrixOperator := matrixOperator.toLinearMap.continuous_of_finiteDimensional
  have he := NormedSpace.map_exp matrixOperator hcont ((-t) • A)
  have hsm := (matrixOperator.toLinearMap.restrictScalars ℝ).map_smul (-t) A
  change matrixOperator ((-t) • A) = (-t) • matrixOperator A at hsm
  rw [hsm, hm] at he
  have hd : NormedSpace.exp ((-t) • A) =
      Matrix.diagonal (fun i => (Real.exp (t * Real.log (eigenvalue i)) : ℂ)) := by
    rw [show A = Matrix.diagonal (fun i => (energy i : ℂ)) from rfl,
      ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    ext i
    simp [← Complex.exp_eq_exp_ℂ, Complex.real_smul, energy,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  rw [hd, matrixOperator_diagonal] at he
  exact he

theorem E_hasDerivAt (t : ℝ) :
    HasDerivAt EC (EC t * (-HC)) t := by
  have h := hasDerivAt_exp_smul_const (-HC) t
  have he (u : ℝ) : NormedSpace.exp (u • -HC) = EC u := by
    rw [smul_neg, ← neg_smul, ← E_operator_exp]
  simpa only [he] using h

def temporalCoordinates {A : Type*} (v : A → ℝ × FeatureSpace) : Matrix Index A ℂ :=
  fun k i => J.symm (E (v i).1 (v i).2) k

theorem temporal_gram {A : Type*} [Fintype A] (v : A → ℝ × FeatureSpace) :
    (fun i j => temporalKernel (v i) (v j) : Matrix A A ℂ) =
      (temporalCoordinates v)ᴴ * temporalCoordinates v := by
  ext i j
  rw [temporal_factorization, ← J.symm.inner_map_map, PiLp.inner_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, temporalCoordinates,
    RCLike.inner_apply, Complex.star_def]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Its rank never exceeds the dimension of the quotient. -/
theorem temporal_rank_le_six {A : Type*} [Fintype A] (v : A → ℝ × FeatureSpace) :
    Matrix.rank (fun i j => temporalKernel (v i) (v j) : Matrix A A ℂ) ≤ 6 := by
  rw [temporal_gram]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- At time zero the six measured effects attain rank six. -/
theorem temporal_rank_attained :
    Matrix.rank (fun i j => temporalKernel (0,feature i) (0,feature j) : Matrix Index Index ℂ) = 6 := by
  have he : (fun i j => temporalKernel (0,feature i) (0,feature j) : Matrix Index Index ℂ) =
      kernel := by
    ext i j
    rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, integer_temporal_trace]
    simpa only [Nat.zero_add, iterate, LinearMap.id_apply, kernel, Matrix.map_apply]
      using (commonCut_probability i j).symm
  rw [he]
  exact commonCut_rank_complex

theorem coordinates_spectral (a : Index → ℂ) (q : FeatureSpace) (i : Index) :
    J.symm (spectral a q) i = a i * J.symm q i := by
  rw [spectral_apply, J.symm_apply_apply]
  rfl

theorem norm_sq_coordinates (q : FeatureSpace) :
    ‖q‖^2 = ∑ i, ‖J.symm q i‖^2 := by
  rw [← J.symm.norm_map q, EuclideanSpace.norm_sq_eq]

theorem spectral_norm_sq (a : Index → ℂ) (q : FeatureSpace) :
    ‖spectral a q‖^2 = ∑ i, ‖a i‖^2 * ‖J.symm q i‖^2 := by
  rw [norm_sq_coordinates]
  simp_rw [coordinates_spectral, norm_mul, mul_pow]

def P : FeatureSpace →ₗ[ℂ] FeatureSpace := spectral (Pi.single 0 1)

theorem P_coordinates (q : FeatureSpace) (i : Index) :
    J.symm (P q) i = if i=0 then J.symm q 0 else 0 := by
  rw [P, coordinates_spectral]
  by_cases hi : i=0
  · subst i; simp
  · simp [hi]

theorem E_P (t : ℝ) (q : FeatureSpace) : E t (P q) = P q := by
  apply J.symm.injective
  ext i
  rw [E, coordinates_spectral, P_coordinates]
  split_ifs with hi
  · subst i; simp [eigenvalue]
  · simp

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

theorem multiplier_contraction (a : Index → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ i : Index, i ≠ 0 → ‖a i‖ ≤ c) (q : FeatureSpace)
    (hq : J.symm q 0 = 0) : ‖spectral a q‖ ≤ c * ‖q‖ := by
  have h : ‖spectral a q‖^2 ≤ (c * ‖q‖)^2 := by
    rw [spectral_norm_sq, mul_pow, norm_sq_coordinates, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i=0
    · subst i; simp [hq]
    · have hb := ha i hi
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (a i)]) (sq_nonneg _)
  nlinarith [norm_nonneg (spectral a q), mul_nonneg hc (norm_nonneg q)]

/-- Convergence to the stationary part at rate `(9/10)^t`. -/
theorem E_relative_contraction (t : ℝ) (ht : 0 ≤ t) (q : FeatureSpace) :
    ‖E t q-P q‖ ≤ (9/10 : ℝ)^t * ‖q-P q‖ := by
  have h := multiplier_contraction
    (fun i => (Real.exp (t * Real.log (eigenvalue i)) : ℂ)) ((9/10 : ℝ)^t)
    (Real.rpow_nonneg (by norm_num) _) ?_ (q-P q) ?_
  · change ‖E t (q-P q)‖ ≤ _ at h
    simpa only [map_sub, E_P] using h
  · intro i hi
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [show t * Real.log (eigenvalue i) = Real.log (eigenvalue i) * t by ring,
      ← Real.rpow_def_of_pos (eigenvalue_pos i)]
    exact Real.rpow_le_rpow (eigenvalue_pos i).le (tracezero_eigenvalue_bound i hi) ht
  · simp [map_sub, P_coordinates]

theorem E_fixed_positive_time (t : ℝ) (ht : 0 < t) (q : FeatureSpace) :
    E t q = q ↔ q = P q := by
  constructor
  · intro hf
    have hc := E_relative_contraction t ht.le q
    rw [hf] at hc
    have hr : (9/10 : ℝ)^t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ht
    have hz : ‖q-P q‖ = 0 := by nlinarith [norm_nonneg (q-P q)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  · intro hf
    conv_lhs => rw [hf]
    rw [E_P, ← hf]

def rawEigenvector (i : Index) : FeatureSpace := U.symm ⟨eigenvector i,eigenvector_mem i⟩

theorem U_rawEigenvector (i : Index) : (U (rawEigenvector i) : Mat) = eigenvector i := by
  change (U (U.symm _) : Mat) = _
  rw [U.apply_symm_apply]

theorem eigenvector_coefficients (i : Index) : coefficients (eigenvector i) = Pi.single i 1 := by
  have hs : synthesis (Pi.single i 1) = eigenvector i := by simp [synthesis]
  rw [← hs, coefficients_synthesis]

theorem spectral_rawEigenvector (a : Index → ℂ) (i : Index) :
    spectral a (rawEigenvector i) = a i • rawEigenvector i := by
  apply U.injective
  apply Subtype.ext
  rw [U_spectral, U_rawEigenvector, eigenvector_coefficients, map_smul]
  simp [synthesis, U_rawEigenvector, Pi.single_apply, mul_ite]

theorem rawEigenvector_nonzero (i : Index) : rawEigenvector i ≠ 0 := by
  intro hz
  have h := congrArg (fun q => (U q : Mat)) hz
  rw [U_rawEigenvector, map_zero] at h
  exact eigenvector_nonzero i h

/-- The rate `(9/10)^t` is attained. -/
theorem E_sharp (t : ℝ) :
    ‖E t (rawEigenvector 1)‖ = (9/10 : ℝ)^t * ‖rawEigenvector 1‖ := by
  rw [E, spectral_rawEigenvector, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  congr 1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9/10)]
  congr 1
  norm_num [eigenvalue]
  ring

def gamma : ℝ := Real.log (10/9)

theorem energy_one : energy 1 = gamma := by
  unfold energy gamma
  rw [← Real.log_inv]
  congr 1
  norm_num [eigenvalue]

theorem energy_gap (i : Index) (hi : i ≠ 0) : gamma ≤ energy i := by
  rw [← energy_one]
  unfold energy
  apply neg_le_neg
  apply Real.log_le_log (eigenvalue_pos i)
  simpa [eigenvalue] using tracezero_eigenvalue_bound i hi

theorem spectral_real_energy (a : Index → ℝ) (q : FeatureSpace) :
    (⟪q,spectral (fun i => (a i : ℂ)) q⟫_ℂ).re =
      ∑ i, a i * ‖J.symm q i‖^2 := by
  rw [spectral_inner, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_apply]
  ring

theorem tracezero_coordinate {q : FeatureSpace}
    (hq : FiniteQutritInvariantReconstruction.trace q = 0) : J.symm q 0 = 0 := by
  rw [J_inverse_coordinates, scalar_coefficient]
  change (U q : Mat).trace = 0 at hq
  simp [hq]

/-- The generator has gap `gamma = log (10/9)` on traceless features. -/
theorem generator_gap (q : FeatureSpace)
    (hq : FiniteQutritInvariantReconstruction.trace q = 0) :
    gamma * ‖q‖^2 ≤ (⟪q,H q⟫_ℂ).re := by
  rw [H, spectral_real_energy, norm_sq_coordinates, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i=0
  · subst i; simp [tracezero_coordinate hq]
  · exact mul_le_mul_of_nonneg_right (energy_gap i hi) (sq_nonneg _)

theorem H_sharp : H (rawEigenvector 1) = (gamma : ℂ) • rawEigenvector 1 := by
  rw [H, spectral_rawEigenvector, energy_one]

theorem H_E_commute (t : ℝ) (q : FeatureSpace) : H (E t q) = E t (H q) := by
  unfold H E
  rw [← LinearMap.comp_apply, ← spectral_mul, ← LinearMap.comp_apply, ← spectral_mul]
  have he : (fun i => (energy i : ℂ) * (Real.exp (t*Real.log (eigenvalue i)) : ℂ)) =
      (fun i => (Real.exp (t*Real.log (eigenvalue i)) : ℂ) * (energy i : ℂ)) := by
    ext i; ring
  rw [he]

/-- The evolution solves the linear equation with generator `-H`. -/
theorem E_generator_derivative (t : ℝ) : HasDerivAt EC ((-HC) * EC t) t := by
  have h := E_hasDerivAt t
  have he : EC t * (-HC) = (-HC) * EC t := by
    ext q
    change E t (-H q) = -H (E t q)
    rw [map_neg, H_E_commute]
  rw [he] at h
  exact h

/-- A nonzero traceless feature attains the gap. -/
theorem gap_attained :
    FiniteQutritInvariantReconstruction.trace (rawEigenvector 1) = 0 ∧
    rawEigenvector 1 ≠ 0 ∧
    (⟪rawEigenvector 1,H (rawEigenvector 1)⟫_ℂ).re = gamma * ‖rawEigenvector 1‖^2 := by
  refine ⟨?_,rawEigenvector_nonzero 1,?_⟩
  · change (U (rawEigenvector 1) : Mat).trace = 0
    rw [U_rawEigenvector]
    norm_num [eigenvector, eigenCoordinates, symmetricMatrix, Matrix.trace,
      Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  · rw [H_sharp, inner_smul_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]

end SKEFTHawking.QuantumNetwork.FiniteQutritEuclideanTransfer
