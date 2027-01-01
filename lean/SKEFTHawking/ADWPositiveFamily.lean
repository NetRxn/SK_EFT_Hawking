import SKEFTHawking.ADWDeterminantSquare
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# A positive family of quadratic tetrad lattice actions with an added term

The coframes `T (x, μ, A)` of the regulated tetrad action of Diakonov, arXiv:1109.0091v1, are
commuting fermion bilinears. This module treats actions that are quadratic in them.

* Gaussian identities. `∫ exp (h·T) = exp (½ T·A T)` for real `T` and a positive semidefinite
  covariance `A` (`integral_exp_dotProduct`), and the same identity for even elements of the
  finite Grassmann algebra of the lattice (`integral_nilExp_covariance`). Both use Mathlib's
  `multivariateGaussian`.
* Quadratic actions at fixed links. The Berezin integral of the exponential of `½ ∑ A T T` is
  the Gaussian integral of `|det B|²` (`berezin_quadraticAction`), where `B` is the chiral
  block of `ADWDeterminantSquare`. The integrand is not negative, its integral is finite
  (`integrable_normSq_det`), and the integral is positive if `A` is positive definite and the
  determinant is not identically zero for these links (`integral_normSq_det_pos`). The last
  condition fails for trivial links on one site.
* The curvature term. The Einstein-Cartan part of the action is `½ g₂ ∑ Q T T` with a real
  symmetric `16 × 16` matrix `Q` at each site (`curvatureMatrix`), with antisymmetric
  `4 × 4` blocks, and the norm of `Q` is at most 12 (`curvatureMatrix_norm_le`): three blocks
  in each row, each of norm at most four. By the same estimate `g₀ + g₂ Q` is positive definite for
  `g₀ > 12 |g₂|` (`siteCovariance_posDef`).
* The family. For `g₀ > 12 |g₂|` the action `∑_x (½ g₀ ∑ T² + curvature term)` has a positive
  partition function on every periodic lattice, with the compact link integral included, for
  both curvature words of the library (`closed_family_partition_pos`,
  `printed_family_partition_pos`).

What is modelled. The term `½ g₀ ∑ T²` is an addition to the original action: it is a four
fermion term in the coframes of each site, and the theorems do not reach the original action,
since `g₀ > 12 |g₂|` excludes `g₀ = 0`. The cosmological term of the original action, which has
degree four in the coframes, is absent. The bound 12 is attained, see
`ADWDeterminantReal.curvatureMatrix_extremal_norm`. There is no statement on a thermodynamic phase,
on a continuum limit or on fermion doubling. The methods are standard linear algebra and Gaussian
integration.
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal
open Matrix MeasureTheory ProbabilityTheory
open SKEFTHawking.ADW SKEFTHawking.ADW.FiniteGrassmannCoframe
open SKEFTHawking.ADW.FiniteGrassmannEvaluation SKEFTHawking.ADW.GaussianGrassmannAuxiliary
open SKEFTHawking.ADW.FiniteGrassmannDiracBerezin
open scoped SKEFTHawking.ADW.FiniteGrassmannEvaluation IsMulCommutative

namespace SKEFTHawking.ADWPositiveFamily
open ADWDeterminantSquare

/-! ## Gaussian identities for a general covariance -/

section Gaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Gaussian identity.** `∫ exp (T·h) dμ_A(h) = exp (½ T·A T)` for a positive
semidefinite covariance `A` and real `T`. -/
theorem integral_exp_dotProduct {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (T : ι → ℝ) :
    ∫ h, Real.exp (T ⬝ᵥ h.ofLp) ∂multivariateGaussian 0 A = Real.exp (T ⬝ᵥ A *ᵥ T / 2) := by
  have hm := measurePreserving_inner_multivariateGaussian (μ := 0) hA (WithLp.toLp 2 T)
  have hi : ∀ h : EuclideanSpace ℝ ι, inner ℝ (WithLp.toLp 2 T) h = T ⬝ᵥ h.ofLp := fun h ↦ by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have h1 := mgf_gaussianReal (p := multivariateGaussian 0 A)
    ⟨hm.measurable.aemeasurable, hm.map_eq⟩ 1
  simp only [mgf, one_mul, hi] at h1
  rw [h1]
  have h0 : 0 ≤ T ⬝ᵥ A *ᵥ T := by simpa using hA.dotProduct_mulVec_nonneg T
  simp [Real.coe_toNNReal _ h0]

/-- The Gaussian with covariance `A` is the image of independent unit Gaussians under the
square root of `A`. -/
theorem multivariateGaussian_eq_map (A : Matrix ι ι ℝ) :
    multivariateGaussian 0 A =
      (gaussianMeasure ι 1).map fun z ↦ WithLp.toLp 2 (CFC.sqrt A *ᵥ z) := by
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp

private theorem sqrt_mul_transpose {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    CFC.sqrt A * (CFC.sqrt A)ᵀ = A := by
  have hs : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    have h := (CFC.sqrt_nonneg A).isSelfAdjoint
    rw [isSelfAdjoint_iff, star_eq_conjTranspose] at h
    simpa using h
  rw [hs, CFC.sqrt_mul_sqrt_self A hA.nonneg]

omit [DecidableEq ι] in
private theorem auxiliaryWeight_one (z : ι → ℝ) :
    auxiliaryWeight 1 (1 : MvPolynomial ι ℂ) z = 1 := by
  have hs : (1 : MvPolynomial ι ℂ).support = {0} := by
    rw [← MvPolynomial.C_1, MvPolynomial.support_C, ite_eq_right one_ne_zero]
  rw [auxiliaryWeight, hs, Finset.sum_singleton]
  simp [auxiliaryHermite, auxiliaryDegree]

omit [DecidableEq ι] in
/-- The unit Gaussian identity for commuting nilpotent elements. It is the library identity
`gaussian_eq7` for the quadratic source whose compensating weight is one. -/
theorem integral_nilExp_unit (L : Torus) (M : ℕ) (t : ι → bilinearAlgebra L)
    (ht : JointZero M t) :
    (∫ z : ι → ℝ, nilExp M (linearField L t z) ∂gaussianMeasure ι 1) =
      nilExp M ((MvPolynomial.aeval t (auxiliaryQuadraticPolynomial 1) :
        bilinearAlgebra L) : Grassmann L) := by
  have h1 := auxiliaryFormalExp_mul_neg
    ((auxiliaryQuadraticPolynomial 1 : MvPolynomial ι ℂ) : MvPowerSeries ι ℂ)
    (auxiliaryQuadraticPolynomial_constantCoeff (ι := ι) 1)
  have hc : compensationPolynomial M 1 (auxiliaryQuadraticPolynomial (ι := ι) 1) = 1 := by
    unfold compensationPolynomial
    rw [h1, MvPowerSeries.truncTotal_one (by omega)]
  rw [gaussian_eq7 L M 1 one_pos 1 (by norm_num) t ht _
    (auxiliaryQuadraticPolynomial_constantCoeff 1), hc]
  simp only [auxiliaryWeight_one, one_smul]

/-- The finite exponential is continuous on the finite-dimensional Grassmann algebra. -/
theorem nilExp_continuous (L : Torus) (M : ℕ) {X : Type*} [TopologicalSpace X]
    {f : X → Grassmann L} (hf : Continuous f) : Continuous fun x ↦ nilExp M (f x) := by
  have hp : ∀ k : ℕ, Continuous fun x ↦ f x ^ k := fun k ↦ by
    induction k with
    | zero => simpa using continuous_const
    | succ k ih =>
      simpa only [pow_succ] using
        FiniteGrassmannLinkSymmetry.grassmann_mul_continuous L ih hf
  unfold nilExp
  exact continuous_finsetSum _ fun k _ ↦
    (continuous_const : Continuous fun _ : X ↦ (k.factorial : ℂ)⁻¹).smul (hp k)

omit [DecidableEq ι] in
private theorem linear_continuous (L : Torus) (t : ι → bilinearAlgebra L) :
    Continuous fun h : EuclideanSpace ℝ ι ↦ ∑ i, (h i : ℂ) • (t i : Grassmann L) :=
  continuous_finsetSum _ fun i _ ↦ (Complex.continuous_ofReal.comp
    (by fun_prop : Continuous fun h : EuclideanSpace ℝ ι ↦ h i)).smul continuous_const

/-- The elements `∑ i, R i k • t i`, the field coupled to unit Gaussians. -/
private noncomputable def rotated (L : Torus) (R : Matrix ι ι ℝ) (t : ι → bilinearAlgebra L)
    (k : ι) : bilinearAlgebra L := ∑ i, (R i k : ℂ) • t i

omit [DecidableEq ι] in
private theorem rotated_coe (L : Torus) (R : Matrix ι ι ℝ) (t : ι → bilinearAlgebra L) (k : ι) :
    (rotated L R t k : Grassmann L) = ∑ i, (R i k : ℂ) • (t i : Grassmann L) := by
  change (bilinearAlgebra L).val _ = _
  rw [rotated, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _

omit [DecidableEq ι] in
private theorem rotated_linear (L : Torus) (R : Matrix ι ι ℝ) (t : ι → bilinearAlgebra L)
    (z : ι → ℝ) : ∑ i, (((R *ᵥ z) i : ℝ) : ℂ) • (t i : Grassmann L) =
      linearField L (rotated L R t) z := by
  simp only [linearField, rotated_coe, Finset.smul_sum, mulVec, dotProduct, Complex.ofReal_sum,
    Finset.sum_smul, smul_smul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

omit [DecidableEq ι] in
private theorem rotated_grade (L : Torus) (R : Matrix ι ι ℝ) (t : ι → bilinearAlgebra L)
    (ht : ∀ i, (t i : Grassmann L) ∈ grade L 2) (k : ι) :
    (rotated L R t k : Grassmann L) ∈ grade L 2 := by
  rw [rotated_coe]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (ht i)

omit [DecidableEq ι] in
private theorem rotated_quadratic (L : Torus) (R : Matrix ι ι ℝ) (t : ι → bilinearAlgebra L) :
    ((MvPolynomial.aeval (rotated L R t) (auxiliaryQuadraticPolynomial 1) :
      bilinearAlgebra L) : Grassmann L) =
      ∑ i, ∑ j, (((R * Rᵀ) i j / 2 : ℝ) : ℂ) • ((t i : Grassmann L) * (t j : Grassmann L)) := by
  change (bilinearAlgebra L).val _ = _
  have h1 : MvPolynomial.aeval (rotated L R t) (auxiliaryQuadraticPolynomial 1) =
      ∑ k, (1 / 2 : ℂ) • (rotated L R t k) ^ 2 := by
    simp [auxiliaryQuadraticPolynomial, map_sum, Algebra.smul_def]
  rw [h1, map_sum]
  have h2 : ∀ k, (bilinearAlgebra L).val ((1 / 2 : ℂ) • rotated L R t k ^ 2) =
      ∑ i, ∑ j, ((R i k * R j k / 2 : ℝ) : ℂ) •
        ((t i : Grassmann L) * (t j : Grassmann L)) := fun k ↦ by
    rw [map_smul, map_pow]
    change (1 / 2 : ℂ) • (rotated L R t k : Grassmann L) ^ 2 = _
    rw [rotated_coe, pow_two, Finset.sum_mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm, smul_smul]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ h2 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.mul_apply]
  congr 1
  push_cast
  rw [Finset.sum_div]
  rfl

/-- The Grassmann-valued integrand of a general Gaussian is integrable. -/
theorem integrable_nilExp_covariance (L : Torus) (t : ι → bilinearAlgebra L)
    (A : Matrix ι ι ℝ) (M : ℕ) :
    Integrable (fun h : EuclideanSpace ℝ ι ↦
      nilExp M (∑ i, (h i : ℂ) • (t i : Grassmann L))) (multivariateGaussian 0 A) := by
  rw [multivariateGaussian_eq_map, integrable_map_measure
    (nilExp_continuous L M (linear_continuous L t)).aestronglyMeasurable (by fun_prop)]
  have h := integrable_weight_nilExp L M 1 one_pos 1 (by norm_num) (1 : MvPolynomial ι ℂ)
    (rotated L (CFC.sqrt A) t)
  simp only [auxiliaryWeight_one, one_smul, ← rotated_linear] at h
  exact h

/-- **The Gaussian identity for Grassmann bilinears.** For degree-two elements `t i` of the
even subalgebra and a positive semidefinite `A`, the Gaussian integral of `exp (∑ h_i t_i)` is
`exp (½ ∑ A_ij t_i t_j)`. Both exponentials are the finite sums up to the degree `4V` above
which every product of the `t i` vanishes, and the integral is a Bochner integral in the
finite-dimensional Grassmann algebra. -/
theorem integral_nilExp_covariance (L : Torus) (t : ι → bilinearAlgebra L)
    (ht : ∀ i, (t i : Grassmann L) ∈ grade L 2) {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (∫ h : EuclideanSpace ℝ ι, nilExp (4 * volume L) (∑ i, (h i : ℂ) • (t i : Grassmann L))
      ∂multivariateGaussian 0 A) =
      nilExp (4 * volume L) (∑ i, ∑ j, ((A i j / 2 : ℝ) : ℂ) •
        ((t i : Grassmann L) * (t j : Grassmann L))) := by
  rw [multivariateGaussian_eq_map, integral_map (by fun_prop)
    (nilExp_continuous L _ (linear_continuous L t)).aestronglyMeasurable]
  have h1 := integral_nilExp_unit L (4 * volume L) (rotated L (CFC.sqrt A) t)
    (grade_two_jointZero L _ (rotated_grade L _ t ht))
  rw [rotated_quadratic, sqrt_mul_transpose hA] at h1
  rw [← h1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
    congrArg (nilExp (4 * volume L)) (rotated_linear L (CFC.sqrt A) t z))

/-- A Gaussian with positive definite covariance charges every nonempty open set. -/
theorem multivariateGaussian_isOpenPosMeasure {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (multivariateGaussian 0 A).IsOpenPosMeasure := by
  have h1 : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [multivariateGaussian_eq_map]
  refine Continuous.isOpenPosMeasure_map (by fun_prop) fun h ↦ ?_
  have hu : IsUnit (CFC.sqrt A).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h2 := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg)
    rw [det_mul, h0, zero_mul] at h2
    exact hA.det_pos.ne h2
  refine ⟨(CFC.sqrt A)⁻¹ *ᵥ h.ofLp, ?_⟩
  simp [mulVec_mulVec, mul_nonsing_inv _ hu]

/-- A symmetric perturbation of a multiple of the identity with bounded quadratic form. -/
private theorem posDef_of_form_bound (Q : Matrix ι ι ℝ) (hQ : Qᵀ = Q)
    (hb : ∀ x : ι → ℝ, |x ⬝ᵥ Q *ᵥ x| ≤ 12 * (x ⬝ᵥ x)) {g0 g2 : ℝ} (hg : 12 * |g2| < g0) :
    (g0 • (1 : Matrix ι ι ℝ) + g2 • Q).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_smul,
      transpose_smul, transpose_one, hQ]
  · rw [star_trivial, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h0 : 0 < x ⬝ᵥ x := by
      refine lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg x) fun h ↦ hx ?_
      exact dotProduct_self_eq_zero.mp h.symm
    have h2 : |g2 * (x ⬝ᵥ Q *ᵥ x)| ≤ |g2| * (12 * (x ⬝ᵥ x)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
    nlinarith [(abs_le.mp h2).1, mul_pos (sub_pos.mpr hg) h0]

omit [DecidableEq ι] in
/-- Independent blocks with positive definite covariance. -/
private theorem posDef_of_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (S : V → Matrix ι ι ℝ) (hS : ∀ x, (S x).PosDef) (M : Matrix (V × ι) (V × ι) ℝ)
    (hM : ∀ a b, M a b = if a.1 = b.1 then S a.1 a.2 b.2 else 0) : M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext ⟨x, a⟩ ⟨y, b⟩
    rw [conjTranspose_apply, star_trivial, hM, hM]
    by_cases h : x = y
    · subst h
      simpa using congrFun (congrFun (hS x).isHermitian a) b
    · simp [h, Ne.symm h]
  · have h1 : star v ⬝ᵥ M *ᵥ v =
        ∑ x, star (fun a ↦ v (x, a)) ⬝ᵥ S x *ᵥ fun a ↦ v (x, a) := by
      simp only [dotProduct, mulVec, hM]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    rw [h1]
    obtain ⟨⟨x, a⟩, ha⟩ := Function.ne_iff.mp hv
    have hne : (fun a ↦ v (x, a)) ≠ 0 := fun h ↦ ha (congrFun h a)
    have hpos := (hS x).dotProduct_mulVec_pos hne
    refine Finset.sum_pos' (fun y _ ↦ ?_) ⟨x, Finset.mem_univ x, hpos⟩
    exact (hS y).posSemidef.dotProduct_mulVec_nonneg fun a ↦ v (y, a)

end Gaussian

/-! ## Quadratic tetrad actions -/

section Quadratic

variable (L : Torus) (U : Links L)

/-- The quadratic action `½ ∑ A_ab T_a T_b` in the coframes of the whole lattice. -/
noncomputable def quadraticAction (A : Matrix (Auxiliary L) (Auxiliary L) ℝ) : Grassmann L :=
  ∑ a, ∑ b, ((A a b / 2 : ℝ) : ℂ) •
    (coframe L U a.1 a.2.1 a.2.2 * coframe L U b.1 b.2.1 b.2.2)

private theorem ofReal_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (h : Integrable (fun x ↦ (f x : ℂ)) μ) : Integrable f μ := by
  simpa using h.re

/-- **Finiteness.** The weight `|det B|²` is integrable for the Gaussian measure. -/
theorem integrable_normSq_det (A : Matrix (Auxiliary L) (Auxiliary L) ℝ) :
    Integrable (fun h : EuclideanSpace ℝ (Auxiliary L) ↦
      Complex.normSq (chiralBlock L U h.ofLp).det) (multivariateGaussian 0 A) := by
  have h1 := (berezinContinuous L).integrable_comp
    (integrable_nilExp_covariance L (coframeEven L U) A (4 * volume L))
  refine ofReal_integrable (h1.congr (Filter.Eventually.of_forall fun h ↦ ?_))
  exact berezin_linear_coframe L U h.ofLp

/-- **The fermion integral of a quadratic tetrad action.** For fixed links it is the Gaussian
integral of `|det B|²`, so it is real and not negative. -/
theorem berezin_quadraticAction {A : Matrix (Auxiliary L) (Auxiliary L) ℝ} (hA : A.PosSemidef) :
    berezin L (nilExp (4 * volume L) (quadraticAction L U A)) =
      ((∫ h, Complex.normSq (chiralBlock L U h.ofLp).det ∂multivariateGaussian 0 A : ℝ) : ℂ) := by
  have h1 := integral_nilExp_covariance L (coframeEven L U)
    (fun i ↦ coframe_grade L U i.1 i.2.1 i.2.2) hA
  change _ = nilExp (4 * volume L) (quadraticAction L U A) at h1
  rw [← h1, ← berezin_integral L (integrable_nilExp_covariance L (coframeEven L U) A _)]
  refine Eq.trans ?_ integral_ofReal
  exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ berezin_linear_coframe L U h.ofLp)

/-- The weight is continuous in the auxiliary field. -/
theorem normSq_det_continuous : Continuous fun h : EuclideanSpace ℝ (Auxiliary L) ↦
    Complex.normSq (chiralBlock L U h.ofLp).det := by
  refine Complex.continuous_normSq.comp (Continuous.matrix_det ?_)
  refine continuous_matrix fun p q ↦ ?_
  exact continuous_finsetSum _ fun a _ ↦ (Complex.continuous_ofReal.comp
    (by fun_prop : Continuous fun h : EuclideanSpace ℝ (Auxiliary L) ↦ h a)).mul continuous_const

/-- **Strict positivity at fixed links.** If the determinant is nonzero for one field, the
Gaussian integral is positive; otherwise it is zero. The condition holds for the links
`phaseLinks L` on every torus (`globalMatrix_det_ne_zero`). -/
theorem integral_normSq_det_pos {A : Matrix (Auxiliary L) (Auxiliary L) ℝ} (hA : A.PosDef)
    (hU : ∃ h : Auxiliary L → ℝ, (globalMatrix L U fun a ↦ (h a : ℂ)).det ≠ 0) :
    0 < ∫ h, Complex.normSq (chiralBlock L U h.ofLp).det ∂multivariateGaussian 0 A := by
  have := multivariateGaussian_isOpenPosMeasure hA
  obtain ⟨h0, hh⟩ := hU
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ Complex.normSq_nonneg _)
    (integrable_normSq_det L U A)]
  refine (normSq_det_continuous L U).isOpen_support.measure_pos _ ⟨WithLp.toLp 2 h0, ?_⟩
  rw [globalMatrix_det] at hh
  exact fun h ↦ hh (by exact_mod_cast h)

end Quadratic

/-! ## The curvature matrix -/

section Curvature

open FiniteGrassmannSourceAuxiliary FiniteGrassmannLinkSymmetry
open QuaternionSU2Sphere FiniteDiracQuaternionSpecialization

/-- Charge conjugation on the Dirac index. -/
private noncomputable def cc : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ diracIndex (fromBlocks σ_y 0 0 σ_y)

private theorem sigma_y_sq : σ_y * σ_y = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ_y]

private theorem cc_sq : cc * cc = 1 := by
  rw [cc, ← map_mul, fromBlocks_multiply]
  simp [sigma_y_sq, fromBlocks_one]

/-- Fixed by the quaternionic reality operation. -/
private def Quat (N : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  cc * N.map (starRingEnd ℂ) * cc = N

private theorem Quat.mul {N M : Matrix (Fin 4) (Fin 4) ℂ} (hN : Quat N) (hM : Quat M) :
    Quat (N * M) := by
  unfold Quat at *
  calc cc * (N * M).map (starRingEnd ℂ) * cc
      = cc * N.map (starRingEnd ℂ) * (cc * cc) * M.map (starRingEnd ℂ) * cc := by
        rw [cc_sq, mul_one, Matrix.map_mul]; simp only [mul_assoc]
    _ = (cc * N.map (starRingEnd ℂ) * cc) * (cc * M.map (starRingEnd ℂ) * cc) := by
        simp only [mul_assoc]
    _ = N * M := by rw [hN, hM]

private theorem Quat.star_trace {N : Matrix (Fin 4) (Fin 4) ℂ} (hN : Quat N) :
    (starRingEnd ℂ) N.trace = N.trace := by
  calc (starRingEnd ℂ) N.trace = (N.map (starRingEnd ℂ)).trace :=
        (AddMonoidHom.map_trace (starRingEnd ℂ : ℂ →+* ℂ).toAddMonoidHom N)
    _ = (cc * N.map (starRingEnd ℂ) * cc).trace := by
        rw [trace_mul_comm, ← mul_assoc, cc_sq, one_mul]
    _ = N.trace := by rw [hN]

private theorem quat_block (v : Fin 4 → ℝ) :
    σ_y * (realBlock v).map (starRingEnd ℂ) * σ_y = realBlock v := by
  have h : (realBlock v).map (starRingEnd ℂ) = realBlock ![v 0, -v 1, v 2, -v 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionBlock, sub_eq_add_neg]
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [σ_y, quaternionBlock]

private theorem quat_of_blocks {A B C D : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : σ_y * A.map (starRingEnd ℂ) * σ_y = A) (hB : σ_y * B.map (starRingEnd ℂ) * σ_y = B)
    (hC : σ_y * C.map (starRingEnd ℂ) * σ_y = C) (hD : σ_y * D.map (starRingEnd ℂ) * σ_y = D) :
    Quat (Matrix.reindexAlgEquiv ℂ ℂ diracIndex (fromBlocks A B C D)) := by
  unfold Quat
  have h : (Matrix.reindexAlgEquiv ℂ ℂ diracIndex (fromBlocks A B C D)).map (starRingEnd ℂ) =
      Matrix.reindexAlgEquiv ℂ ℂ diracIndex (fromBlocks (A.map (starRingEnd ℂ))
        (B.map (starRingEnd ℂ)) (C.map (starRingEnd ℂ)) (D.map (starRingEnd ℂ))) := by
    rw [← fromBlocks_map]; rfl
  rw [h, cc, ← map_mul, ← map_mul, fromBlocks_multiply, fromBlocks_multiply]
  simp only [zero_mul, mul_zero, zero_add, add_zero, hA, hB, hC, hD]

private theorem quat_zero :
    σ_y * (0 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) * σ_y = 0 := by simp

private theorem quat_dirac (W : Spin4) : Quat (dirac W) := by
  have h : ∀ g : SU2, σ_y * g.val.map (starRingEnd ℂ) * σ_y = g.val := fun g ↦ by
    rw [← block_coordinates g]; exact quat_block _
  exact quat_of_blocks (h W.1) quat_zero quat_zero (h W.2)

/-- The block of a real four-vector in the source order. -/
private def vecBlock (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 3, -x 0, -x 1, -x 2]

private theorem vecBlock_star (x : Fin 4 → ℝ) :
    (realBlock (vecBlock x))ᴴ = realBlock ![x 3, x 0, x 1, x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vecBlock, quaternionBlock, conjTranspose_apply, sub_eq_add_neg]

/-- The Dirac matrix of a real four-vector. -/
noncomputable def slash (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ C, (x C : ℂ) • gamma C

private theorem slash_eq (x : Fin 4 → ℝ) : slash x =
    Matrix.reindexAlgEquiv ℂ ℂ diracIndex
      (fromBlocks 0 (realBlock (vecBlock x)) (realBlock (vecBlock x))ᴴ 0) := by
  have h1 : realBlock (vecBlock x) = ∑ C, x C • q C := by
    have h0 : vecBlock x = ∑ C, x C • Spin4VectorCarrier.sourceAxis C := by
      funext i
      fin_cases i <;> simp [vecBlock, Fin.sum_univ_four, Spin4VectorCarrier.sourceAxis]
    change Spin4VectorCarrier.quaternionBlockLinear (vecBlock x) = _
    rw [h0, map_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [map_smul, Spin4VectorCarrier.q_eq_realBlock]
    rfl
  change _ = Spin4VectorCarrier.offDiagonal (realBlock (vecBlock x))
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [map_smul, Spin4VectorCarrier.offDiagonal_q]
  ext i j
  simp [Complex.real_smul]

private theorem slash_sq (x : Fin 4 → ℝ) : slash x * slash x = ((∑ C, x C ^ 2 : ℝ) : ℂ) • 1 := by
  have h1 : realBlock (vecBlock x) * (realBlock (vecBlock x))ᴴ =
      ((∑ C, x C ^ 2 : ℝ) : ℂ) • 1 := by
    rw [vecBlock_star]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [vecBlock, quaternionBlock, Fin.sum_univ_four, pow_two] <;> ring
  have h2 : (realBlock (vecBlock x))ᴴ * realBlock (vecBlock x) =
      ((∑ C, x C ^ 2 : ℝ) : ℂ) • 1 := by
    rw [vecBlock_star]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [vecBlock, quaternionBlock, Fin.sum_univ_four, pow_two] <;> ring
  rw [slash_eq, ← map_mul, fromBlocks_multiply]
  simp only [zero_mul, mul_zero, zero_add, add_zero, h1, h2]
  have h3 : fromBlocks (((∑ C, x C ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
      (((∑ C, x C ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((∑ C, x C ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero]
  rw [h3, map_smul, map_one]

private theorem slash_star (x : Fin 4 → ℝ) : (slash x)ᴴ = slash x := by
  simp [slash, conjTranspose_sum, gamma_hermitian]

private theorem quat_gamma (C : Fin 4) : Quat (gamma C) := by
  refine quat_of_blocks quat_zero ?_ ?_ quat_zero
  · rw [Spin4VectorCarrier.q_eq_realBlock]; exact quat_block _
  · have h : (q C)ᴴ = realBlock ![Spin4VectorCarrier.sourceAxis C 0,
        -Spin4VectorCarrier.sourceAxis C 1, -Spin4VectorCarrier.sourceAxis C 2,
        -Spin4VectorCarrier.sourceAxis C 3] := by
      rw [Spin4VectorCarrier.q_eq_realBlock]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [quaternionBlock, conjTranspose_apply, sub_eq_add_neg]
    rw [h]; exact quat_block _

private theorem quat_gamma5 : Quat gamma5 := by
  refine quat_of_blocks (A := 1) (D := -1) ?_ quat_zero quat_zero ?_
  · simp [sigma_y_sq]
  · have h : (-1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h]; simp [sigma_y_sq]

/-- The trace of a link with two gamma matrices and chirality is real. -/
theorem star_trace_gamma (W : Spin4) (C D : Fin 4) :
    (starRingEnd ℂ) (dirac W * gamma C * gamma D * gamma5).trace =
      (dirac W * gamma C * gamma D * gamma5).trace :=
  ((((quat_dirac W).mul (quat_gamma C)).mul (quat_gamma D)).mul quat_gamma5).star_trace

/-- The inverse link exchanges the two gamma matrices. -/
theorem trace_gamma_inv (W : Spin4) (C D : Fin 4) :
    (dirac W⁻¹ * gamma C * gamma D * gamma5).trace =
      (dirac W * gamma D * gamma C * gamma5).trace := by
  have h5 : gamma5 * (gamma D * gamma C) = gamma D * gamma C * gamma5 := by
    rw [← mul_assoc, gamma5_gamma, neg_mul, mul_assoc, gamma5_gamma, mul_neg, neg_neg, mul_assoc]
  rw [← star_trace_gamma W⁻¹ C D]
  change star _ = _
  rw [← trace_conjTranspose, dirac_inv]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, gamma_hermitian,
    gamma5_conjTranspose]
  rw [show gamma5 * (gamma D * (gamma C * dirac W)) = gamma5 * (gamma D * gamma C) * dirac W by
    simp only [mul_assoc], h5, trace_mul_comm]
  simp only [mul_assoc]

/-- The real `16 × 16` matrix of the curvature term. For `Spin(4)` words the coefficients are real
(`curvatureCoefficient_real`), and the term is `½ g₂ ∑ Q_ab T_a T_b`. -/
noncomputable def curvatureMatrix (F : Curvature) : Matrix D D ℝ :=
  fun a b ↦ (curvatureCoefficient F a.1 b.1 a.2 b.2).re / 2

private theorem epsilon4_real (a b c d : Fin 4) :
    (starRingEnd ℂ) (epsilon4 a b c d) = epsilon4 a b c d := by
  rcases epsilon4_values a b c d with h | h | h <;> rw [h] <;> simp

/-- The curvature coefficients are real for `Spin(4)` curvature words. -/
theorem curvatureCoefficient_real (P : Fin 4 → Fin 4 → Spin4) (m n C D : Fin 4) :
    ((curvatureCoefficient (fun k l ↦ dirac (P k l)) m n C D).re : ℂ) =
      curvatureCoefficient (fun k l ↦ dirac (P k l)) m n C D := by
  apply Complex.conj_eq_iff_re.mp
  simp only [curvatureCoefficient, map_sum, map_mul, epsilon4_real, star_trace_gamma]

/-- **The curvature matrix is symmetric** if the reversed word is the inverse. -/
theorem curvatureMatrix_symm (P : Fin 4 → Fin 4 → Spin4) (hP : ∀ k l, P l k = (P k l)⁻¹) :
    (curvatureMatrix fun k l ↦ dirac (P k l))ᵀ = curvatureMatrix fun k l ↦ dirac (P k l) := by
  ext a b
  rw [transpose_apply, curvatureMatrix, curvatureMatrix]
  refine congrArg (fun z : ℂ ↦ z.re / 2) ?_
  unfold curvatureCoefficient
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  beta_reduce
  rw [hP k l, trace_gamma_inv, epsilon4_swap k l, epsilon4_swap_last k l, neg_neg]

/-- **The blocks are antisymmetric** under the same condition. -/
theorem curvatureMatrix_block_antisymm (P : Fin 4 → Fin 4 → Spin4)
    (hP : ∀ k l, P l k = (P k l)⁻¹) (m n C D : Fin 4) :
    curvatureMatrix (fun k l ↦ dirac (P k l)) (m, D) (n, C) =
      -curvatureMatrix (fun k l ↦ dirac (P k l)) (m, C) (n, D) := by
  have h1 : curvatureCoefficient (fun k l ↦ dirac (P k l)) m n D C =
      -curvatureCoefficient (fun k l ↦ dirac (P k l)) m n C D := by
    unfold curvatureCoefficient
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    beta_reduce
    rw [hP k l, trace_gamma_inv, epsilon4_swap k l, neg_mul]
  rw [curvatureMatrix, curvatureMatrix, h1, Complex.neg_re, neg_div]

private theorem trace_mul_bound (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    ‖(A * B).trace‖ ≤ ((Aᴴ * A).trace.re + (B * Bᴴ).trace.re) / 2 := by
  have hA : (Aᴴ * A).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hB : (B * Bᴴ).trace.re = ∑ i, ∑ j, ‖B j i‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [hA, hB, ← Finset.sum_add_distrib, Finset.sum_div, trace]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← Finset.sum_add_distrib, Finset.sum_div, diag_apply, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul]
  nlinarith [sq_nonneg (‖A i j‖ - ‖B j i‖)]

/-- The trace of a link between two vectors, in the form that gives block norm four. -/
theorem trace_slash_bound (W : Spin4) (x y : Fin 4 → ℝ) :
    ‖(dirac W * slash x * slash y * gamma5).trace‖ ≤ 2 * (∑ C, x C ^ 2 + ∑ C, y C ^ 2) := by
  have h := trace_mul_bound (dirac W * slash x) (slash y * gamma5)
  have h1 : (dirac W * slash x)ᴴ * (dirac W * slash x) = ((∑ C, x C ^ 2 : ℝ) : ℂ) • 1 := by
    rw [conjTranspose_mul, slash_star, mul_assoc, ← mul_assoc (dirac W)ᴴ, dirac_conj_mul,
      one_mul, slash_sq]
  have h2 : (slash y * gamma5) * (slash y * gamma5)ᴴ = ((∑ C, y C ^ 2 : ℝ) : ℂ) • 1 := by
    rw [conjTranspose_mul, slash_star, gamma5_conjTranspose, mul_assoc, ← mul_assoc gamma5,
      gamma5_mul_self, one_mul, slash_sq]
  rw [h1, h2, trace_smul, trace_smul, trace_one, ← mul_assoc] at h
  simp only [Fintype.card_fin, smul_eq_mul, Complex.re_ofReal_mul] at h
  norm_num at h
  linarith

private theorem epsilon4_row (m n : Fin 4) :
    ∑ k, ∑ l, ‖epsilon4 k l m n‖ = if m = n then 0 else 2 := by
  fin_cases m <;> fin_cases n <;> norm_num [epsilon4, Fin.sum_univ_four]

private theorem block_form (F : Curvature) (m n : Fin 4) (x y : Fin 4 → ℝ) :
    ∑ C, ∑ D, ((x C * y D : ℝ) : ℂ) * curvatureCoefficient F m n C D =
      ∑ k, ∑ l, epsilon4 k l m n * (F k l * slash x * slash y * gamma5).trace := by
  have h : ∀ k l, (F k l * slash x * slash y * gamma5).trace =
      ∑ C, ∑ D, ((x C * y D : ℝ) : ℂ) * (F k l * gamma C * gamma D * gamma5).trace := by
    intro k l
    simp only [slash, Finset.mul_sum, Finset.sum_mul, trace_sum, mul_smul_comm, smul_mul_assoc,
      trace_smul, smul_eq_mul, Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun D _ ↦ ?_
    ring
  simp only [h, curvatureCoefficient, Finset.mul_sum]
  calc _ = ∑ C, ∑ k, ∑ D, ∑ l, _ := Finset.sum_congr rfl fun C _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ C, ∑ D, ∑ l, _ := Finset.sum_comm
    _ = ∑ k, ∑ C, ∑ l, ∑ D, _ := Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun C _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ C, ∑ D, _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun D _ ↦ by ring

/-- **Bilinear bound.** `|x·Q y| ≤ 6 (|x|² + |y|²)` for all values of the links. Each row of
blocks has three nonzero blocks and each block has norm at most four. -/
theorem curvatureMatrix_bilinear_bound (P : Fin 4 → Fin 4 → Spin4) (x y : D → ℝ) :
    |x ⬝ᵥ (curvatureMatrix fun k l ↦ dirac (P k l)) *ᵥ y| ≤ 6 * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  set F : Curvature := fun k l ↦ dirac (P k l)
  let X : Fin 4 → Fin 4 → ℝ := fun m C ↦ x (m, C)
  let Y : Fin 4 → Fin 4 → ℝ := fun m C ↦ y (m, C)
  have h1 : x ⬝ᵥ curvatureMatrix F *ᵥ y = ∑ m, ∑ n,
      (∑ k, ∑ l, epsilon4 k l m n * (F k l * slash (X m) * slash (Y n) * gamma5).trace).re / 2 := by
    simp only [← block_form, dotProduct, mulVec, Fintype.sum_prod_type, Complex.re_sum,
      Complex.re_ofReal_mul, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun C _ ↦
      Finset.sum_congr rfl fun D _ ↦ ?_
    simp only [curvatureMatrix, X, Y]
    ring
  have h2 : ∀ m n, |(∑ k, ∑ l, epsilon4 k l m n *
      (F k l * slash (X m) * slash (Y n) * gamma5).trace).re / 2| ≤
        if m = n then 0 else 2 * (∑ C, X m C ^ 2 + ∑ C, Y n C ^ 2) := by
    intro m n
    set b := 2 * (∑ C, X m C ^ 2 + ∑ C, Y n C ^ 2)
    have h3 : ‖∑ k, ∑ l, epsilon4 k l m n *
        (F k l * slash (X m) * slash (Y n) * gamma5).trace‖ ≤
          (∑ k, ∑ l, ‖epsilon4 k l m n‖) * b := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (trace_slash_bound (P k l) _ _) (norm_nonneg _)
    rw [epsilon4_row] at h3
    have h4 := (Complex.abs_re_le_norm _).trans h3
    rw [abs_div, abs_two]
    split_ifs at h4 ⊢ <;> linarith
  rw [h1]
  have h5 : |∑ m, ∑ n, (∑ k, ∑ l, epsilon4 k l m n *
      (F k l * slash (X m) * slash (Y n) * gamma5).trace).re / 2| ≤
      ∑ m, ∑ n, if m = n then 0 else 2 * (∑ C, X m C ^ 2 + ∑ C, Y n C ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ h2 m n))
  refine h5.trans (le_of_eq ?_)
  have hx : x ⬝ᵥ x = ∑ m, ∑ C, X m C ^ 2 := by
    simp only [dotProduct, Fintype.sum_prod_type, X, pow_two]
  have hy : y ⬝ᵥ y = ∑ m, ∑ C, Y m C ^ 2 := by
    simp only [dotProduct, Fintype.sum_prod_type, Y, pow_two]
  rw [hx, hy]
  simp [Fin.sum_univ_four]
  ring

/-- **The norm of the curvature matrix is at most 12**, as an operator on Euclidean space. -/
theorem curvatureMatrix_norm_le (P : Fin 4 → Fin 4 → Spin4) :
    ‖toEuclideanCLM (𝕜 := ℝ) (curvatureMatrix fun k l ↦ dirac (P k l))‖ ≤ 12 := by
  set Q := curvatureMatrix fun k l ↦ dirac (P k l)
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have hn : ∀ v : EuclideanSpace ℝ D, ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, pow_two]
  have h1 := curvatureMatrix_bilinear_bound P ((1 / 12 : ℝ) • (Q *ᵥ x.ofLp)) x.ofLp
  have h2 := (le_abs_self _).trans h1
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at h2
  have h3 : ‖toEuclideanCLM (𝕜 := ℝ) Q x‖ ^ 2 = (Q *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp) := by
    rw [hn]; simp
  have h4 := hn x
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, h3, h4]
  linarith

/-- A nonzero entry: for the closed word with one nontrivial link the entry of `Q` for the
coframe pair `(2, 0), (3, 1)` is `-2`. -/
theorem curvatureMatrix_control :
    curvatureMatrix (plaquetteClosed controlTorus controlLinks 0) (2, 0) (3, 1) = -2 := by
  rw [curvatureMatrix, curvatureCoefficient23, control_plaquetteClosed01,
    control_plaquetteClosed10, phase_trace01, phase_dagger_trace01]
  norm_num

/-- The covariance of one site: `g₀ + g₂ Q`. -/
noncomputable def siteCovariance (F : Curvature) (g0 g2 : ℝ) : Matrix D D ℝ :=
  g0 • (1 : Matrix D D ℝ) + g2 • curvatureMatrix F

/-- **Positive definiteness.** `g₀ + g₂ Q` is positive definite for `g₀ > 12 |g₂|` and all
values of the links. -/
theorem siteCovariance_posDef (P : Fin 4 → Fin 4 → Spin4) (hP : ∀ k l, P l k = (P k l)⁻¹)
    {g0 g2 : ℝ} (hg : 12 * |g2| < g0) :
    (siteCovariance (fun k l ↦ dirac (P k l)) g0 g2).PosDef := by
  refine posDef_of_form_bound _ (curvatureMatrix_symm P hP) (fun x ↦ ?_) hg
  have h1 := curvatureMatrix_bilinear_bound P x x
  linarith

/-- The covariance of the whole lattice: independent sites. -/
noncomputable def latticeCovariance (L : Torus) (F : Site L → Curvature) (g0 g2 : ℝ) :
    Matrix (Auxiliary L) (Auxiliary L) ℝ :=
  fun a b ↦ if a.1 = b.1 then siteCovariance (F a.1) g0 g2 a.2 b.2 else 0

/-- The lattice covariance is positive definite under the same condition. -/
theorem latticeCovariance_posDef (L : Torus) (P : Site L → Fin 4 → Fin 4 → Spin4)
    (hP : ∀ x k l, P x l k = (P x k l)⁻¹) {g0 g2 : ℝ} (hg : 12 * |g2| < g0) :
    (latticeCovariance L (fun x k l ↦ dirac (P x k l)) g0 g2).PosDef := by
  exact posDef_of_blocks _ (fun x ↦ siteCovariance_posDef (P x) (hP x) hg) _ fun _ _ ↦ rfl

/-- The action of one site: `½ g₀ ∑ X_i²` plus the curvature term `einsteinCartan` of the
library. The cosmological term is absent. -/
noncomputable def positiveSource (F : Curvature) (g0 g2 : ℝ) : Polynomial :=
  ∑ i, MvPolynomial.C ((g0 / 2 : ℝ) : ℂ) * MvPolynomial.X i ^ 2 + einsteinCartan F (g2 : ℂ)

private theorem covariance_row (L : Torus) (F : Site L → Curvature) (g0 g2 : ℝ) (x : Site L)
    (a : D) (G : Auxiliary L → Grassmann L) :
    (∑ b : Auxiliary L, ((latticeCovariance L F g0 g2 (x, a) b / 2 : ℝ) : ℂ) • G b) =
      ∑ b : D, ((siteCovariance (F x) g0 g2 a b / 2 : ℝ) : ℂ) • G (x, b) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp [latticeCovariance]
  · intro y _ hy
    simp [latticeCovariance, Ne.symm hy]
  · simp

private theorem siteCovariance_entry (P : Fin 4 → Fin 4 → Spin4) (g0 g2 : ℝ) (a b : D) :
    ((siteCovariance (fun k l ↦ dirac (P k l)) g0 g2 a b / 2 : ℝ) : ℂ) =
      (if a = b then ((g0 / 2 : ℝ) : ℂ) else 0) + ((g2 : ℂ) / 4) *
        curvatureCoefficient (fun k l ↦ dirac (P k l)) a.1 b.1 a.2 b.2 := by
  rw [← curvatureCoefficient_real, siteCovariance]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, curvatureMatrix, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

private theorem square_source_image (L : Torus) (t : D → bilinearAlgebra L) (c : ℂ) :
    (bilinearAlgebra L).val (MvPolynomial.aeval t
      (∑ i : D, MvPolynomial.C c * MvPolynomial.X i ^ 2)) =
        ∑ i : D, c • ((t i : Grassmann L) * (t i : Grassmann L)) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_mul, map_pow,
    AlgHom.commutes, ← Algebra.smul_def, pow_two]
  rfl

private theorem curvature_source_image (L : Torus) (t : D → bilinearAlgebra L) (F : Curvature)
    (g2 : ℂ) :
    (bilinearAlgebra L).val (MvPolynomial.aeval t (einsteinCartan F g2)) =
      ∑ a : D, ∑ b : D, (g2 / 4 * curvatureCoefficient F a.1 b.1 a.2 b.2) •
        ((t a : Grassmann L) * (t b : Grassmann L)) := by
  rw [einsteinCartan_evaluation]
  simp only [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun C _ ↦
    Finset.sum_congr rfl fun D _ ↦ ?_
  rw [← Algebra.smul_def, map_smul]
  rfl

private theorem positiveSource_image (L : Torus) (t : D → bilinearAlgebra L)
    (P : Fin 4 → Fin 4 → Spin4) (g0 g2 : ℝ) :
    (bilinearAlgebra L).val (MvPolynomial.aeval t
      (positiveSource (fun k l ↦ dirac (P k l)) g0 g2)) =
      ∑ a : D, ∑ b : D, ((siteCovariance (fun k l ↦ dirac (P k l)) g0 g2 a b / 2 : ℝ) : ℂ) •
        ((t a : Grassmann L) * (t b : Grassmann L)) := by
  rw [positiveSource, map_add, map_add, square_source_image, curvature_source_image,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [siteCovariance_entry, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The action is the quadratic form of the covariance.** The quadratic action with the
covariance `g₀ + g₂ Q` is the sum over the sites of the one-site sources, evaluated at the
coframes of the site. -/
theorem quadraticAction_eq_source (L : Torus) (U : Links L)
    (P : Site L → Fin 4 → Fin 4 → Spin4) (g0 g2 : ℝ) :
    quadraticAction L U (latticeCovariance L (fun x k l ↦ dirac (P x k l)) g0 g2) =
      ∑ x, ((MvPolynomial.aeval (localCoframe L U x)
        (positiveSource (fun k l ↦ dirac (P x k l)) g0 g2) : bilinearAlgebra L) :
          Grassmann L) := by
  unfold quadraticAction
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine Eq.trans ?_ (positiveSource_image L (localCoframe L U x) (P x) g0 g2).symm
  exact Finset.sum_congr rfl fun a _ ↦ covariance_row L _ g0 g2 x a fun b ↦
    coframe L U x a.1 a.2 * coframe L U b.1 b.2.1 b.2.2

end Curvature

/-! ## The positive family -/

section Family

open FiniteGrassmannSourceAuxiliary FiniteGrassmannLinkSymmetry

/-- The exponential weight of the positive family for curvature words `P`, as a Grassmann
element: the finite exponential of `∑_x (½ g₀ ∑ T² + curvature term)`. -/
noncomputable def familyWeight (L : Torus) (U : Links L) (P : Site L → Fin 4 → Fin 4 → Spin4)
    (g0 g2 : ℝ) : Grassmann L :=
  nilExp (4 * volume L) (∑ x, ((MvPolynomial.aeval (localCoframe L U x)
    (positiveSource (fun k l ↦ dirac (P x k l)) g0 g2) : bilinearAlgebra L) : Grassmann L))

variable (L : Torus)

/-- **The fermion integral of the positive family at fixed links** is the integral of the
weight `|det B|²` for the Gaussian measure with covariance `g₀ + g₂ Q` at each site. No other
weight is left. -/
theorem berezin_familyWeight (U : Links L) (P : Site L → Fin 4 → Fin 4 → Spin4)
    (hP : ∀ x k l, P x l k = (P x k l)⁻¹) {g0 g2 : ℝ} (hg : 12 * |g2| < g0) :
    berezin L (familyWeight L U P g0 g2) =
      ((∫ h, Complex.normSq (chiralBlock L U h.ofLp).det ∂multivariateGaussian 0
        (latticeCovariance L (fun x k l ↦ dirac (P x k l)) g0 g2) : ℝ) : ℂ) := by
  rw [familyWeight, ← quadraticAction_eq_source]
  exact berezin_quadraticAction L U (latticeCovariance_posDef L P hP hg).posSemidef

/-- The closed plaquette word as an element of `Spin(4)`. -/
def closedWord (U : Links L) (x : Site L) (k l : Fin 4) : Spin4 :=
  (U x l)⁻¹ * (U (forward L x l) k)⁻¹ * U (forward L x k) l * U x k

/-- The printed plaquette word as an element of `Spin(4)`. -/
def printedWord (U : Links L) (x : Site L) (k l : Fin 4) : Spin4 :=
  U x k * U (forward L x k) l * (U (forward L x l) k)⁻¹ * (U x l)⁻¹

/-- The Dirac matrix of the closed word is the library plaquette. -/
theorem dirac_closedWord (U : Links L) (x : Site L) (k l : Fin 4) :
    dirac (closedWord L U x k l) = plaquetteClosed L U x k l := by
  simp [closedWord, plaquetteClosed, dirac_mul, dirac_inv]

/-- The Dirac matrix of the printed word is the library plaquette. -/
theorem dirac_printedWord (U : Links L) (x : Site L) (k l : Fin 4) :
    dirac (printedWord L U x k l) = plaquettePrinted L U x k l := by
  simp [printedWord, plaquettePrinted, dirac_mul, dirac_inv]

/-- Exchange of the two axes inverts the closed word. -/
theorem closedWord_inv (U : Links L) (x : Site L) (k l : Fin 4) :
    closedWord L U x l k = (closedWord L U x k l)⁻¹ := by
  simp [closedWord, mul_assoc]

/-- Exchange of the two axes inverts the printed word. -/
theorem printedWord_inv (U : Links L) (x : Site L) (k l : Fin 4) :
    printedWord L U x l k = (printedWord L U x k l)⁻¹ := by
  simp [printedWord, mul_assoc]

private theorem siteCovariance_continuous {X : Type*} [TopologicalSpace X] (F : X → Curvature)
    (hF : ∀ k l, Continuous fun u ↦ F u k l) (g0 g2 : ℝ) (a b : D) :
    Continuous fun u ↦ siteCovariance (F u) g0 g2 a b := by
  have h1 : Continuous fun u ↦ (curvatureCoefficient (F u) a.1 b.1 a.2 b.2).re :=
    Complex.continuous_re.comp (curvature_coeff_continuous F hF a.1 b.1 a.2 b.2)
  have h2 : ∀ u, siteCovariance (F u) g0 g2 a b = g0 * (1 : Matrix D D ℝ) a b +
      g2 * ((curvatureCoefficient (F u) a.1 b.1 a.2 b.2).re / 2) := fun _ ↦ rfl
  simp only [h2]
  exact continuous_const.add (continuous_const.mul (h1.div_const 2))

private theorem latticeCovariance_continuous {X : Type*} [TopologicalSpace X]
    (F : X → Site L → Curvature) (hF : ∀ x k l, Continuous fun u ↦ F u x k l) (g0 g2 : ℝ)
    (a b : Auxiliary L) : Continuous fun u ↦ latticeCovariance L (F u) g0 g2 a b := by
  unfold latticeCovariance
  split_ifs
  · exact siteCovariance_continuous (fun u ↦ F u a.1) (hF a.1) g0 g2 a.2 b.2
  · exact continuous_const

/-- The fermion integral of the family is continuous in the links. -/
theorem berezin_familyWeight_continuous (P : Links L → Site L → Fin 4 → Fin 4 → Spin4)
    (hc : ∀ x k l, Continuous fun U ↦ dirac (P U x k l)) (g0 g2 : ℝ) :
    Continuous fun U ↦ berezin L (familyWeight L U (P U) g0 g2) := by
  refine (berezin_continuous L).comp (nilExp_continuous L _ ?_)
  simp only [← quadraticAction_eq_source]
  unfold quadraticAction
  refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦ ?_
  have h1 := latticeCovariance_continuous L (fun U x k l ↦ dirac (P U x k l)) hc g0 g2 a b
  have h2 : Continuous fun U ↦
      coframe L U a.1 a.2.1 a.2.2 * coframe L U b.1 b.2.1 b.2.2 :=
    grassmann_mul_continuous L (coframe_continuous L a.1 a.2.1 a.2.2)
      (coframe_continuous L b.1 b.2.1 b.2.2)
  exact (Complex.continuous_ofReal.comp (h1.div_const 2)).smul h2

/-- The link Haar measure charges every nonempty open set. -/
theorem linkHaar_isOpenPosMeasure : (linkHaar L).IsOpenPosMeasure := by
  have h1 : su2Haar.IsOpenPosMeasure := by unfold su2Haar; infer_instance
  have h2 : spin4Haar.IsOpenPosMeasure := by unfold spin4Haar; infer_instance
  have h3 : (Measure.pi fun _ : Fin 4 ↦ spin4Haar).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure _
  exact Measure.pi.isOpenPosMeasure fun _ : Site L ↦ Measure.pi fun _ : Fin 4 ↦ spin4Haar

/-- **Positive partition function.** For `g₀ > 12 |g₂|` and curvature words that depend
continuously on the links and are inverted by the exchange of the two axes, the integral over
the fermions and over all links is real and positive, on every periodic lattice. -/
theorem family_partition_pos (P : Links L → Site L → Fin 4 → Fin 4 → Spin4)
    (hc : ∀ x k l, Continuous fun U ↦ dirac (P U x k l))
    (hP : ∀ U x k l, P U x l k = (P U x k l)⁻¹) {g0 g2 : ℝ} (hg : 12 * |g2| < g0) :
    0 < ∫ U, berezin L (familyWeight L U (P U) g0 g2) ∂linkHaar L := by
  have := linkHaar_isOpenPosMeasure L
  let r : Links L → ℝ := fun U ↦ ∫ h, Complex.normSq (chiralBlock L U h.ofLp).det
    ∂multivariateGaussian 0 (latticeCovariance L (fun x k l ↦ dirac (P U x k l)) g0 g2)
  have hr : ∀ U, berezin L (familyWeight L U (P U) g0 g2) = (r U : ℂ) := fun U ↦
    berezin_familyWeight L U (P U) (hP U) hg
  have hrc : Continuous r := by
    have h := Complex.continuous_re.comp (berezin_familyWeight_continuous L P hc g0 g2)
    refine h.congr fun U ↦ ?_
    rw [Function.comp_apply, hr, Complex.ofReal_re]
  have hr0 : 0 ≤ r := fun U ↦ integral_nonneg fun _ ↦ Complex.normSq_nonneg _
  have hpos : 0 < ∫ U, r U ∂linkHaar L := by
    rw [integral_pos_iff_support_of_nonneg hr0
      (hrc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine hrc.isOpen_support.measure_pos _ ⟨phaseLinks L, ne_of_gt ?_⟩
    exact integral_normSq_det_pos L _ (latticeCovariance_posDef L _ (hP _) hg)
      ⟨axisField L, globalMatrix_det_ne_zero L⟩
  simp only [hr]
  have hI : ∫ U, (r U : ℂ) ∂linkHaar L = ((∫ U, r U ∂linkHaar L : ℝ) : ℂ) := integral_ofReal
  rw [hI]
  exact_mod_cast hpos

/-- **The family with the closed curvature word has a positive partition function** on every
periodic lattice for `g₀ > 12 |g₂|`. The exponent is the sum over the sites of
`½ g₀ ∑ T² + S_EC`, evaluated at the coframes. The term in `g₀` is an addition to the original
action, and the cosmological term is absent. -/
theorem closed_family_partition_pos {g0 g2 : ℝ} (hg : 12 * |g2| < g0) :
    0 < ∫ U, berezin L (nilExp (4 * volume L) (∑ x, ((MvPolynomial.aeval (localCoframe L U x)
      (positiveSource (plaquetteClosed L U x) g0 g2) : bilinearAlgebra L) : Grassmann L)))
        ∂linkHaar L := by
  have h := family_partition_pos L (closedWord L)
    (fun x k l ↦ by simpa only [dirac_closedWord] using closed_plaquette_continuous L x k l)
    (closedWord_inv L) hg
  simpa only [familyWeight, dirac_closedWord] using h

/-- **The family with the printed curvature word has a positive partition function** under the
same condition, with the same addition and omission. The printed word is not gauge covariant
(`FiniteGrassmannLinkSymmetry.plaquettePrinted_not_gauge_covariant`). -/
theorem printed_family_partition_pos {g0 g2 : ℝ} (hg : 12 * |g2| < g0) :
    0 < ∫ U, berezin L (nilExp (4 * volume L) (∑ x, ((MvPolynomial.aeval (localCoframe L U x)
      (positiveSource (plaquettePrinted L U x) g0 g2) : bilinearAlgebra L) : Grassmann L)))
        ∂linkHaar L := by
  have h := family_partition_pos L (printedWord L)
    (fun x k l ↦ by simpa only [dirac_printedWord] using printed_plaquette_continuous L x k l)
    (printedWord_inv L) hg
  simpa only [familyWeight, dirac_printedWord] using h

end Family

end SKEFTHawking.ADWPositiveFamily
