import SKEFTHawking.FiniteGramReconstruction

/-! The symmetric (KMS) inner product of a faithful finite state. The state enters through
its quarter root `Q`, with `R = Q * Q` and `ρ = R * R`, so that instances supply an
explicit root. The form `tr (B R Aᴴ R)` is the Hilbert–Schmidt inner product of the
features `Q A Q`; every kernel of that form is positive, its reconstructed space is the
span of its observables, and a state map and Heisenberg map that intertwine through
`Γ A = R A R` are symmetric for it. For commuting observables and for a scalar root the
form reduces to the tracial `tr (B ρ Aᴴ)`. -/

noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteKMSGeometry
open FinitePositiveKernel FiniteGramReconstruction

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Quarter-root data of a faithful state. -/
structure Root (n : Type*) [Fintype n] [DecidableEq n] where
  /-- The positive quarter root of the state. -/
  Q : Matrix n n ℂ
  posDef : Q.PosDef
  normalized : (Q * Q * (Q * Q)).trace = 1

namespace Root
variable (S : Root n)

/-- The square root of the state. -/
def R : Matrix n n ℂ := S.Q * S.Q

/-- The state. -/
def rho : Matrix n n ℂ := S.R * S.R

theorem Q_adjoint : S.Qᴴ = S.Q := S.posDef.isHermitian.eq

theorem R_adjoint : S.Rᴴ = S.R := by
  rw [R, conjTranspose_mul, Q_adjoint]

theorem rho_adjoint : S.rhoᴴ = S.rho := by
  rw [rho, conjTranspose_mul, R_adjoint]

theorem rho_trace : S.rho.trace = 1 := S.normalized

theorem Q_mul_inv : S.Q * S.Q⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp S.posDef.isUnit)

theorem inv_mul_Q : S.Q⁻¹ * S.Q = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp S.posDef.isUnit)

/-- The state is faithful. -/
theorem rho_posDef : S.rho.PosDef := by
  have hR : IsUnit S.R := S.posDef.isUnit.mul S.posDef.isUnit
  have h := Matrix.PosDef.conjTranspose_mul_self S.R (Matrix.mulVec_injective_of_isUnit hR)
  rwa [R_adjoint] at h

/-- Conjugation of an observable into a state-side operator. -/
def Gamma : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := S.R * A * S.R
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

@[simp] theorem Gamma_apply (A : Matrix n n ℂ) : S.Gamma A = S.R * A * S.R := rfl

theorem Gamma_one : S.Gamma 1 = S.rho := by
  rw [Gamma_apply, Matrix.mul_one, rho]

theorem Gamma_adjoint (A : Matrix n n ℂ) : (S.Gamma A)ᴴ = S.Gamma Aᴴ := by
  simp only [Gamma_apply, conjTranspose_mul, R_adjoint, Matrix.mul_assoc]

theorem trace_Gamma (A : Matrix n n ℂ) : (S.Gamma A).trace = (S.rho * A).trace := by
  rw [Gamma_apply, Matrix.trace_mul_comm, rho, Matrix.mul_assoc]

/-- The feature map whose Hilbert–Schmidt inner product is the form. -/
def feature : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := S.Q * A * S.Q
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

@[simp] theorem feature_apply (A : Matrix n n ℂ) : S.feature A = S.Q * A * S.Q := rfl

/-- The inverse of the feature map. -/
def unfeature : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := S.Q⁻¹ * A * S.Q⁻¹
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

theorem unfeature_feature (A : Matrix n n ℂ) : S.unfeature (S.feature A) = A := by
  change S.Q⁻¹ * (S.Q * A * S.Q) * S.Q⁻¹ = A
  rw [Matrix.mul_assoc S.Q A, ← Matrix.mul_assoc S.Q⁻¹, inv_mul_Q, Matrix.one_mul,
    Matrix.mul_assoc, Q_mul_inv, Matrix.mul_one]

theorem feature_unfeature (A : Matrix n n ℂ) : S.feature (S.unfeature A) = A := by
  change S.Q * (S.Q⁻¹ * A * S.Q⁻¹) * S.Q = A
  rw [Matrix.mul_assoc S.Q⁻¹ A, ← Matrix.mul_assoc S.Q, Q_mul_inv, Matrix.one_mul,
    Matrix.mul_assoc, inv_mul_Q, Matrix.mul_one]

/-- The feature map is a linear equivalence, since the root is invertible. -/
def featureEquiv : Matrix n n ℂ ≃ₗ[ℂ] Matrix n n ℂ :=
  LinearEquiv.ofLinearMap S.feature S.unfeature
    (LinearMap.ext fun A => S.feature_unfeature A) (LinearMap.ext fun A => S.unfeature_feature A)

theorem feature_injective : Function.Injective S.feature := S.featureEquiv.injective

/-- The symmetric form of the state. -/
def form (A B : Matrix n n ℂ) : ℂ := (B * S.R * Aᴴ * S.R).trace

theorem form_eq_trace_Gamma (A B : Matrix n n ℂ) : S.form A B = (B * S.Gamma Aᴴ).trace := by
  simp only [form, Gamma_apply, Matrix.mul_assoc]

theorem feature_gram (A B : Matrix n n ℂ) :
    (S.feature B * (S.feature A)ᴴ).trace = S.form A B := by
  simp only [feature_apply, form, R, conjTranspose_mul, S.Q_adjoint, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- For an observable commuting with the root the form is the tracial one. -/
theorem form_of_commute {A : Matrix n n ℂ} (hA : Commute S.R Aᴴ) (B : Matrix n n ℂ) :
    S.form A B = (B * S.rho * Aᴴ).trace := by
  rw [form, Matrix.mul_assoc (B * S.R) Aᴴ S.R, ← hA.eq, rho]
  simp only [Matrix.mul_assoc]

theorem form_one_right (A : Matrix n n ℂ) : S.form A 1 = (S.rho * Aᴴ).trace := by
  rw [form, Matrix.one_mul, Matrix.trace_mul_comm, rho, Matrix.mul_assoc]

theorem form_one_one : S.form 1 1 = 1 := by
  rw [form_one_right, conjTranspose_one, Matrix.mul_one, rho_trace]

section HilbertSchmidt

/-- The identity weight installs the Hilbert–Schmidt structure on matrices. -/
local instance : NormedAddCommGroup (Matrix n n ℂ) :=
  Matrix.toMatrixNormedAddCommGroup n 1 Matrix.PosDef.one
local instance : InnerProductSpace ℂ (Matrix n n ℂ) :=
  Matrix.toMatrixInnerProductSpace n 1 Matrix.PosSemidef.one

theorem inner_feature (A B : Matrix n n ℂ) : ⟪S.feature A, S.feature B⟫_ℂ = S.form A B := by
  change (S.feature B * 1 * (S.feature A)ᴴ).trace = _
  rw [Matrix.mul_one, feature_gram]

theorem form_conj_symm (A B : Matrix n n ℂ) : conj (S.form B A) = S.form A B := by
  rw [← inner_feature, ← inner_feature, inner_conj_symm]

theorem form_self_nonneg (A : Matrix n n ℂ) : 0 ≤ (S.form A A).re := by
  rw [← inner_feature]
  exact inner_self_nonneg (𝕜 := ℂ) (x := S.feature A)

/-- The form is definite: the state is faithful. -/
theorem form_self_eq_zero_iff (A : Matrix n n ℂ) : S.form A A = 0 ↔ A = 0 := by
  rw [← inner_feature, inner_self_eq_zero]
  exact S.feature_injective.eq_iff' (map_zero _)

variable {ι : Type*} [Fintype ι]

/-- The kernel of a finite family of observables in the symmetric form. -/
def formKernel (M : ι → Matrix n n ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun u v => S.form (M u) (M v)

omit [Fintype ι] in
/-- Every form kernel is the Gram matrix of the features of its observables. -/
theorem formKernel_eq_gram (M : ι → Matrix n n ℂ) :
    S.formKernel M = gram ℂ (fun u => S.feature (M u)) := by
  ext u v
  rw [gram_apply, inner_feature]
  rfl

omit [Fintype ι] in
theorem formKernel_posSemidef (M : ι → Matrix n n ℂ) : (S.formKernel M).PosSemidef := by
  rw [formKernel_eq_gram]
  exact posSemidef_gram ℂ _

/-- The reconstructed space of a form kernel, realized among the features. -/
def realizeForm (M : ι → Matrix n n ℂ) :
    Space (S.formKernel M) (S.formKernel_posSemidef M) →ₗᵢ[ℂ] Matrix n n ℂ :=
  realize (S.formKernel_posSemidef M) (S.formKernel_eq_gram M)

theorem realizeForm_mk (M : ι → Matrix n n ℂ) (c : Coefficients (S.formKernel_posSemidef M)) :
    S.realizeForm M (FinitePositiveKernel.mk _ _ c) = S.feature (∑ u, (c : ι → ℂ) u • M u) := by
  rw [realizeForm, realize_mk, synth_apply, map_sum]
  simp only [map_smul]

/-- Null coefficients are exactly those whose combination of observables vanishes. -/
theorem mk_eq_zero_iff_form (M : ι → Matrix n n ℂ)
    (c : Coefficients (S.formKernel_posSemidef M)) :
    FinitePositiveKernel.mk (S.formKernel M) (S.formKernel_posSemidef M) c = 0 ↔ ∑ u, (c : ι → ℂ) u • M u = 0 := by
  rw [← (S.realizeForm M).injective.eq_iff' (map_zero _), realizeForm_mk]
  exact S.feature_injective.eq_iff' (map_zero _)

/-- The reconstructed dimension is the dimension of the span of the observables. -/
theorem finrank_formKernel (M : ι → Matrix n n ℂ) :
    Module.finrank ℂ (Space (S.formKernel M) (S.formKernel_posSemidef M)) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range M)) := by
  rw [finrank_space (S.formKernel_posSemidef M) (S.formKernel_eq_gram M)]
  have h : Submodule.span ℂ (Set.range fun u => S.feature (M u)) =
      (Submodule.span ℂ (Set.range M)).map S.featureEquiv.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [h]
  exact S.featureEquiv.finrank_map_eq _

/-- Full reconstructed dimension is equivalent to a spanning family of observables. -/
theorem finrank_formKernel_eq_iff (M : ι → Matrix n n ℂ) :
    Module.finrank ℂ (Space (S.formKernel M) (S.formKernel_posSemidef M)) =
        Fintype.card n * Fintype.card n ↔ Submodule.span ℂ (Set.range M) = ⊤ := by
  rw [finrank_formKernel]
  have hd : Module.finrank ℂ (Matrix n n ℂ) = Fintype.card n * Fintype.card n := by
    simp [Module.finrank_matrix]
  rw [← hd]
  constructor
  · exact fun h => Submodule.eq_top_of_finrank_eq h
  · intro h
    rw [h, finrank_top]

end HilbertSchmidt

/-- A state map and a Heisenberg map that are trace dual and intertwine through `Γ`. -/
structure ReversiblePair (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop where
  dual : ∀ A X, (A * Φ X).trace = (Ψ A * X).trace
  reverse : ∀ A, Φ (S.Gamma A) = S.Gamma (Ψ A)
  adjoint : ∀ A, (Ψ A)ᴴ = Ψ Aᴴ

variable {S}

theorem ReversiblePair.id : S.ReversiblePair LinearMap.id LinearMap.id :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Commuting reversible pairs compose. Without commutation the composite of two
symmetric maps is not symmetric. -/
theorem ReversiblePair.comp {Φ₁ Ψ₁ Φ₂ Ψ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h₁ : S.ReversiblePair Φ₁ Ψ₁) (h₂ : S.ReversiblePair Φ₂ Ψ₂)
    (hc : ∀ A, Ψ₁ (Ψ₂ A) = Ψ₂ (Ψ₁ A)) :
    S.ReversiblePair (Φ₁.comp Φ₂) (Ψ₁.comp Ψ₂) := by
  refine ⟨fun A X => ?_, fun A => ?_, fun A => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁.dual, h₂.dual, hc]
  · rw [LinearMap.comp_apply, h₂.reverse, h₁.reverse, LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, h₁.adjoint, h₂.adjoint, LinearMap.comp_apply]

/-- A reversible Heisenberg map is symmetric for the form of the state. -/
theorem ReversiblePair.form_symm {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : S.ReversiblePair Φ Ψ) (A B : Matrix n n ℂ) : S.form (Ψ A) B = S.form A (Ψ B) := by
  rw [form_eq_trace_Gamma, form_eq_trace_Gamma, h.adjoint, ← h.reverse, h.dual]

/-- The two-step chronological weight splits at the reflection point. -/
theorem ReversiblePair.central_split {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : S.ReversiblePair Φ Ψ) (A B : Matrix n n ℂ) :
    (B * Φ (Φ (S.Gamma A))).trace = (Ψ B * S.Gamma (Ψ A)).trace := by
  rw [h.reverse, h.dual]

/-- The chronological weight of a reflected pair is the form of the two half effects. -/
theorem ReversiblePair.weight_form {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : S.ReversiblePair Φ Ψ) (A B : Matrix n n ℂ) :
    (B * Φ (Φ (S.Gamma Aᴴ))).trace = S.form (Ψ A) (Ψ B) := by
  rw [h.central_split, form_eq_trace_Gamma, h.adjoint]

section Reset
variable (S)

/-- The Heisenberg reset mixture: keep the observable with weight `q`, replace it by its
expectation otherwise. -/
def Psi (q : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (q : ℂ) • LinearMap.id + (1 - (q : ℂ)) •
    ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ S.rho)).smulRight
      (1 : Matrix n n ℂ)

/-- The state-side reset mixture: keep the operator with weight `q`, replace it by the
state otherwise. -/
def Phi (q : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (q : ℂ) • LinearMap.id + (1 - (q : ℂ)) • (Matrix.traceLinearMap n ℂ ℂ).smulRight S.rho

theorem Psi_apply (q : ℝ) (A : Matrix n n ℂ) :
    S.Psi q A = (q : ℂ) • A + (1 - (q : ℂ)) • (S.rho * A).trace • (1 : Matrix n n ℂ) := rfl

theorem Phi_apply (q : ℝ) (X : Matrix n n ℂ) :
    S.Phi q X = (q : ℂ) • X + (1 - (q : ℂ)) • X.trace • S.rho := rfl

theorem conj_trace_rho_mul (A : Matrix n n ℂ) :
    star (S.rho * A).trace = (S.rho * Aᴴ).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, rho_adjoint, Matrix.trace_mul_comm]

/-- The two reset mixtures form a reversible pair at every weight. -/
theorem resetPair (q : ℝ) : S.ReversiblePair (S.Phi q) (S.Psi q) := by
  refine ⟨fun A X => ?_, fun A => ?_, fun A => ?_⟩
  · simp only [Phi_apply, Psi_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, smul_eq_mul]
    rw [Matrix.trace_mul_comm A S.rho]
    ring
  · rw [Phi_apply, Psi_apply, map_add, map_smul, map_smul, map_smul, Gamma_one, trace_Gamma]
  · rw [Psi_apply, Psi_apply, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_smul, conjTranspose_one, conj_trace_rho_mul]
    simp

theorem Psi_unital (q : ℝ) : S.Psi q 1 = 1 := by
  rw [Psi_apply, Matrix.mul_one, rho_trace, one_smul, ← add_smul]
  simp

theorem Phi_stationary (q : ℝ) : S.Phi q S.rho = S.rho := by
  rw [Phi_apply, rho_trace, one_smul, ← add_smul]
  simp

theorem Phi_trace (q : ℝ) (X : Matrix n n ℂ) : (S.Phi q X).trace = X.trace := by
  rw [Phi_apply, trace_add, trace_smul, trace_smul, trace_smul, rho_trace]
  simp only [smul_eq_mul]
  ring

theorem Psi_one : S.Psi 1 = LinearMap.id := by
  refine LinearMap.ext fun A => ?_
  simp [Psi_apply]

/-- Full reset replaces every observable by its expectation. -/
theorem Psi_zero (A : Matrix n n ℂ) : S.Psi 0 A = (S.rho * A).trace • (1 : Matrix n n ℂ) := by
  simp [Psi_apply]

/-- Reset mixtures compose by multiplying their weights. -/
theorem Psi_comp (p q : ℝ) (A : Matrix n n ℂ) : S.Psi p (S.Psi q A) = S.Psi (p * q) A := by
  simp only [Psi_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul,
    rho_trace, smul_add, smul_smul, smul_eq_mul, Complex.ofReal_mul]
  rw [add_assoc, ← add_smul]
  congr 2
  ring

end Reset

section Weights

/-- The root of a diagonal state with strictly positive weights. -/
def ofWeights (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) : Root n where
  Q := diagonal fun i => ((Real.sqrt (Real.sqrt (w i)) : ℝ) : ℂ)
  posDef := Matrix.PosDef.diagonal fun i => by
    exact_mod_cast Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hw i))
  normalized := by
    simp only [diagonal_mul_diagonal, trace_diagonal]
    rw [← Complex.ofReal_one, ← hsum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _),
      Real.mul_self_sqrt (hw i).le]

theorem ofWeights_R (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) :
    (ofWeights w hw hsum).R = diagonal fun i => ((Real.sqrt (w i) : ℝ) : ℂ) := by
  simp only [R, ofWeights, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]

theorem ofWeights_rho (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) :
    (ofWeights w hw hsum).rho = diagonal fun i => ((w i : ℝ) : ℂ) := by
  rw [rho, ofWeights_R, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw i).le]

end Weights

end Root

section Check

/-- The qubit state with weights `16/25` and `9/25`. -/
def qubitRoot : Root (Fin 2) :=
  Root.ofWeights ![16/25, 9/25] (by intro i; fin_cases i <;> norm_num)
    (by rw [Fin.sum_univ_two]; norm_num)

theorem qubitRoot_R : qubitRoot.R = !![(4/5 : ℂ), 0; 0, 3/5] := by
  rw [qubitRoot, Root.ofWeights_R]
  have h0 : Real.sqrt (16/25) = 4/5 := by
    rw [show (16/25 : ℝ) = (4/5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : Real.sqrt (9/25) = 3/5 := by
    rw [show (9/25 : ℝ) = (3/5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1]

/-- The form separates the symmetric inner product from the tracial one: the off-diagonal
observable has squared length `24/25` in the form and `1` in `tr (B ρ Aᴴ)`. -/
theorem qubitRoot_form_offDiagonal :
    qubitRoot.form !![0, 1; 1, 0] !![0, 1; 1, 0] = 24/25 ∧
      ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * qubitRoot.rho *
        !![0, 1; 1, 0]ᴴ).trace = 1 := by
  have hX : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  constructor
  · rw [Root.form, qubitRoot_R, hX]
    simp [Matrix.trace_fin_two_of]
    norm_num
  · rw [Root.rho, qubitRoot_R, hX]
    simp [Matrix.trace_fin_two_of]
    norm_num

end Check

end SKEFTHawking.FiniteKMSGeometry
