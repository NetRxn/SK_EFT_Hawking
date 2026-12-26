import SKEFTHawking.FiniteGramReconstruction

/-! The symmetric (KMS) inner product of a faithful finite state. The state enters through
its quarter root `Q`, with `R = Q * Q` and `ρ = R * R`, so that instances supply an
explicit root. The form `tr (B R Aᴴ R)` is the Hilbert–Schmidt inner product of the
features `Q A Q`. Every kernel equal to a form kernel is positive, and its reconstructed
space is identified with the span of its observables by a coordinate map whose statement
uses no norm on matrices. A state map and a Heisenberg map that intertwine through
`Γ A = R A R` are symmetric for the form, and a Heisenberg map preserving the observables
acts on the reconstructed space. For an observable commuting with the square root `R` the
form reduces to the tracial `tr (B ρ Aᴴ)`. -/

noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteKMSGeometry
open FinitePositiveKernel FiniteGramReconstruction

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Quarter-root data of a faithful state. -/
structure Root (n : Type*) [Fintype n] where
  /-- The positive quarter root of the state. -/
  Q : Matrix n n ℂ
  /-- The root is positive definite, so the state is faithful. -/
  posDef : Q.PosDef
  /-- The fourth power of the root has unit trace. -/
  normalized : (Q * Q * (Q * Q)).trace = 1

namespace Root
variable (S : Root n)

/-- The square root of the state. -/
def R : Matrix n n ℂ := S.Q * S.Q

/-- The state. -/
def rho : Matrix n n ℂ := S.R * S.R

omit [DecidableEq n] in
theorem Q_adjoint : S.Qᴴ = S.Q := S.posDef.isHermitian.eq

omit [DecidableEq n] in
theorem R_adjoint : S.Rᴴ = S.R := by
  rw [R, conjTranspose_mul, Q_adjoint]

omit [DecidableEq n] in
theorem rho_adjoint : S.rhoᴴ = S.rho := by
  rw [rho, conjTranspose_mul, R_adjoint]

omit [DecidableEq n] in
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
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

omit [DecidableEq n] in
theorem Gamma_apply (A : Matrix n n ℂ) : S.Gamma A = S.R * A * S.R := rfl

theorem Gamma_one : S.Gamma 1 = S.rho := by
  rw [Gamma_apply, Matrix.mul_one, rho]

omit [DecidableEq n] in
theorem Gamma_adjoint (A : Matrix n n ℂ) : (S.Gamma A)ᴴ = S.Gamma Aᴴ := by
  simp only [Gamma_apply, conjTranspose_mul, R_adjoint, Matrix.mul_assoc]

omit [DecidableEq n] in
theorem trace_Gamma (A : Matrix n n ℂ) : (S.Gamma A).trace = (S.rho * A).trace := by
  rw [Gamma_apply, Matrix.trace_mul_comm, rho, Matrix.mul_assoc]

/-- The feature map whose Hilbert–Schmidt inner product is the form. -/
def feature : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := S.Q * A * S.Q
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

omit [DecidableEq n] in
theorem feature_apply (A : Matrix n n ℂ) : S.feature A = S.Q * A * S.Q := rfl

/-- The inverse of the feature map. -/
def unfeature : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := S.Q⁻¹ * A * S.Q⁻¹
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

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

omit [DecidableEq n] in
theorem feature_injective : Function.Injective S.feature := by
  classical exact S.featureEquiv.injective

/-- The symmetric form of the state. -/
def form (A B : Matrix n n ℂ) : ℂ := (B * S.R * Aᴴ * S.R).trace

omit [DecidableEq n] in
theorem form_eq_trace_Gamma (A B : Matrix n n ℂ) : S.form A B = (B * S.Gamma Aᴴ).trace := by
  simp only [form, Gamma_apply, Matrix.mul_assoc]

omit [DecidableEq n] in
theorem feature_gram (A B : Matrix n n ℂ) :
    (S.feature B * (S.feature A)ᴴ).trace = S.form A B := by
  simp only [feature_apply, form, R, conjTranspose_mul, S.Q_adjoint, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
theorem form_add_right (A B C : Matrix n n ℂ) : S.form A (B + C) = S.form A B + S.form A C := by
  simp [form, Matrix.add_mul]

omit [DecidableEq n] in
theorem form_smul_right (c : ℂ) (A B : Matrix n n ℂ) : S.form A (c • B) = c * S.form A B := by
  simp only [form, Matrix.smul_mul, trace_smul, smul_eq_mul]

omit [DecidableEq n] in
theorem form_add_left (A B C : Matrix n n ℂ) : S.form (A + B) C = S.form A C + S.form B C := by
  simp [form, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq n] in
theorem form_smul_left (c : ℂ) (A B : Matrix n n ℂ) :
    S.form (c • A) B = conj c * S.form A B := by
  simp only [form, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    smul_eq_mul, RCLike.star_def]

omit [DecidableEq n] in
/-- For an observable commuting with the square root `R` of the state the form is the
tracial one. -/
theorem form_of_commute {A : Matrix n n ℂ} (hA : Commute S.R A) (B : Matrix n n ℂ) :
    S.form A B = (B * S.rho * Aᴴ).trace := by
  have hA' : S.R * Aᴴ = Aᴴ * S.R := by
    have e := congrArg conjTranspose hA.eq
    rw [conjTranspose_mul, conjTranspose_mul, R_adjoint] at e
    exact e.symm
  rw [form, Matrix.mul_assoc (B * S.R) Aᴴ S.R, ← hA', rho]
  simp only [Matrix.mul_assoc]

theorem form_one_right (A : Matrix n n ℂ) : S.form A 1 = (S.rho * Aᴴ).trace := by
  rw [form, Matrix.one_mul, Matrix.trace_mul_comm, rho, Matrix.mul_assoc]

theorem form_one_one : S.form 1 1 = 1 := by
  rw [form_one_right, conjTranspose_one, Matrix.mul_one, rho_trace]

omit [DecidableEq n] in
/-- The form is real and nonnegative on the diagonal. -/
theorem form_self_nonneg (A : Matrix n n ℂ) : 0 ≤ S.form A A := by
  rw [← S.feature_gram]
  exact (Matrix.posSemidef_self_mul_conjTranspose (S.feature A)).trace_nonneg

omit [DecidableEq n] in
theorem span_feature {ι : Type*} (M : ι → Matrix n n ℂ) :
    Submodule.span ℂ (Set.range fun u => S.feature (M u)) =
      (Submodule.span ℂ (Set.range M)).map S.feature := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

end Root

/-! The Hilbert–Schmidt structure on square matrices, as scoped instances. Opening the
namespace installs the norm `‖A‖² = tr (A Aᴴ)` for algebraic and inner-product use; its
topology is not definitionally the entrywise one, so continuity lemmas for matrices do not
apply under it. The bridge lemmas `inner_feature`, `formKernel_eq_gram`,
`feature_coordinates` and `insertedKernel_eq_twisted` are stated under the scope. The
coordinate map, the transfer map, the form identities, the kernel positivity and the
dimension formulas are stated without it. -/
namespace HilbertSchmidt

/-- The identity weight gives the Hilbert–Schmidt norm. -/
scoped instance normedAddCommGroup {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAddCommGroup (Matrix n n ℂ) :=
  Matrix.toMatrixNormedAddCommGroup n 1 Matrix.PosDef.one

/-- The identity weight gives the Hilbert–Schmidt inner product. -/
scoped instance innerProductSpace {n : Type*} [Fintype n] [DecidableEq n] :
    InnerProductSpace ℂ (Matrix n n ℂ) :=
  Matrix.toMatrixInnerProductSpace n 1 Matrix.PosSemidef.one

end HilbertSchmidt

namespace Root
variable (S : Root n)

section Kernel
open scoped HilbertSchmidt

theorem inner_feature (A B : Matrix n n ℂ) : ⟪S.feature A, S.feature B⟫_ℂ = S.form A B := by
  change (S.feature B * 1 * (S.feature A)ᴴ).trace = _
  rw [Matrix.mul_one, feature_gram]

omit [DecidableEq n] in
theorem form_conj_symm (A B : Matrix n n ℂ) : conj (S.form B A) = S.form A B := by
  classical
  rw [← inner_feature, ← inner_feature, inner_conj_symm]

omit [DecidableEq n] in
/-- The form is definite: the state is faithful. -/
theorem form_self_eq_zero_iff (A : Matrix n n ℂ) : S.form A A = 0 ↔ A = 0 := by
  classical
  rw [← inner_feature, inner_self_eq_zero]
  exact S.feature_injective.eq_iff' (map_zero _)

variable {ι : Type*}

/-- The kernel of a finite family of observables in the symmetric form. -/
def formKernel (M : ι → Matrix n n ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun u v => S.form (M u) (M v)

omit [DecidableEq n] in
theorem formKernel_apply (M : ι → Matrix n n ℂ) (u v : ι) :
    S.formKernel M u v = S.form (M u) (M v) := rfl

/-- Every form kernel is the Gram matrix of the features of its observables. -/
theorem formKernel_eq_gram (M : ι → Matrix n n ℂ) :
    S.formKernel M = gram ℂ (fun u => S.feature (M u)) := by
  ext u v
  rw [gram_apply, inner_feature]
  rfl

omit [DecidableEq n] in
theorem formKernel_posSemidef (M : ι → Matrix n n ℂ) : (S.formKernel M).PosSemidef := by
  classical
  rw [formKernel_eq_gram]
  exact posSemidef_gram ℂ _

variable [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)

/-- The observable named by a class of the reconstructed space: the class of `c` goes to
`∑ u, c u • M u`. -/
def coordinates : Space K hK →ₗ[ℂ] Matrix n n ℂ :=
  S.unfeature.comp (realize hK (hKM.trans (S.formKernel_eq_gram M))).toLinearMap

theorem coordinates_mk (c : Coefficients hK) :
    S.coordinates hK hKM (FinitePositiveKernel.mk K hK c) = ∑ u, (c : ι → ℂ) u • M u := by
  change S.unfeature (realize hK _ (FinitePositiveKernel.mk K hK c)) = _
  rw [realize_mk, synth_apply]
  simp only [← map_smul, ← map_sum]
  exact S.unfeature_feature _

theorem coordinates_feature [DecidableEq ι] (u : ι) :
    S.coordinates hK hKM (FinitePositiveKernel.feature K hK u) = M u := by
  change S.unfeature (realize hK _ (FinitePositiveKernel.feature K hK u)) = _
  rw [realize_feature]
  exact S.unfeature_feature _

theorem feature_coordinates (z : Space K hK) :
    S.feature (S.coordinates hK hKM z) =
      realize hK (hKM.trans (S.formKernel_eq_gram M)) z :=
  S.feature_unfeature _

/-- The inner product of the reconstructed space is the form of the coordinates. -/
theorem form_coordinates (z w : Space K hK) :
    S.form (S.coordinates hK hKM z) (S.coordinates hK hKM w) = ⟪z, w⟫_ℂ := by
  rw [← S.inner_feature, feature_coordinates, feature_coordinates,
    LinearIsometry.inner_map_map]

theorem coordinates_injective : Function.Injective (S.coordinates hK hKM) := by
  intro z w hzw
  apply (realize hK (hKM.trans (S.formKernel_eq_gram M))).injective
  rw [← S.feature_coordinates hK hKM, ← S.feature_coordinates hK hKM, hzw]

/-- The coordinates fill exactly the span of the observables. -/
theorem range_coordinates :
    LinearMap.range (S.coordinates hK hKM) = Submodule.span ℂ (Set.range M) := by
  classical
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := mk_surjective _ _ z
    rw [coordinates_mk]
    exact Submodule.sum_mem _ fun u _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    exact ⟨_, S.coordinates_feature hK hKM u⟩

theorem coordinates_mem_span (z : Space K hK) :
    S.coordinates hK hKM z ∈ Submodule.span ℂ (Set.range M) := by
  rw [← S.range_coordinates hK hKM]
  exact ⟨z, rfl⟩

/-- The reconstructed space is the span of the observables. -/
def coordinatesEquiv : Space K hK ≃ₗ[ℂ] Submodule.span ℂ (Set.range M) :=
  (LinearEquiv.ofInjective _ (S.coordinates_injective hK hKM)).trans
    (LinearEquiv.ofEq _ _ (S.range_coordinates hK hKM))

theorem coe_coordinatesEquiv (z : Space K hK) :
    (S.coordinatesEquiv hK hKM z : Matrix n n ℂ) = S.coordinates hK hKM z := rfl

omit [DecidableEq n] in
include S hKM in
/-- Null coefficients are exactly those whose combination of observables vanishes. -/
theorem mk_eq_zero_iff_form (c : Coefficients hK) :
    FinitePositiveKernel.mk K hK c = 0 ↔ ∑ u, (c : ι → ℂ) u • M u = 0 := by
  classical
  rw [← (S.coordinates_injective hK hKM).eq_iff' (map_zero _), coordinates_mk]

omit [DecidableEq n] in
include S hKM in
/-- The reconstructed dimension is the dimension of the span of the observables. -/
theorem finrank_form :
    Module.finrank ℂ (Space K hK) = Module.finrank ℂ (Submodule.span ℂ (Set.range M)) := by
  classical exact (S.coordinatesEquiv hK hKM).finrank_eq

omit [DecidableEq n] in
include S hKM in
/-- Full reconstructed dimension is equivalent to a spanning family of observables. -/
theorem finrank_form_eq_iff :
    Module.finrank ℂ (Space K hK) = Fintype.card n * Fintype.card n ↔
      Submodule.span ℂ (Set.range M) = ⊤ := by
  classical
  rw [S.finrank_form hK hKM]
  have hd : Module.finrank ℂ (Matrix n n ℂ) = Fintype.card n * Fintype.card n := by
    simp [Module.finrank_matrix]
  rw [← hd]
  constructor
  · exact fun h => Submodule.eq_top_of_finrank_eq h
  · intro h
    rw [h, finrank_top]

end Kernel

/-- A state map and a Heisenberg map that are trace dual and intertwine through `Γ`. -/
structure ReversiblePair (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop where
  dual : ∀ A X, (A * Φ X).trace = (Ψ A * X).trace
  reverse : ∀ A, Φ (S.Gamma A) = S.Gamma (Ψ A)
  adjoint : ∀ A, (Ψ A)ᴴ = Ψ Aᴴ

variable {S}

omit [DecidableEq n] in
theorem ReversiblePair.id : S.ReversiblePair LinearMap.id LinearMap.id :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

omit [DecidableEq n] in
/-- Commuting reversible pairs compose. Without commutation the composite of two
symmetric maps need not be symmetric. -/
theorem ReversiblePair.comp {Φ₁ Ψ₁ Φ₂ Ψ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h₁ : S.ReversiblePair Φ₁ Ψ₁) (h₂ : S.ReversiblePair Φ₂ Ψ₂)
    (hc : ∀ A, Ψ₁ (Ψ₂ A) = Ψ₂ (Ψ₁ A)) :
    S.ReversiblePair (Φ₁.comp Φ₂) (Ψ₁.comp Ψ₂) := by
  refine ⟨fun A X => ?_, fun A => ?_, fun A => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁.dual, h₂.dual, hc]
  · rw [LinearMap.comp_apply, h₂.reverse, h₁.reverse, LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, h₁.adjoint, h₂.adjoint, LinearMap.comp_apply]

omit [DecidableEq n] in
/-- A reversible Heisenberg map is symmetric for the form of the state. -/
theorem ReversiblePair.form_symm {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : S.ReversiblePair Φ Ψ) (A B : Matrix n n ℂ) : S.form (Ψ A) B = S.form A (Ψ B) := by
  rw [form_eq_trace_Gamma, form_eq_trace_Gamma, h.adjoint, ← h.reverse, h.dual]

omit [DecidableEq n] in
/-- The two-step chronological weight splits at the reflection point. -/
theorem ReversiblePair.central_split {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : S.ReversiblePair Φ Ψ) (A B : Matrix n n ℂ) :
    (B * Φ (Φ (S.Gamma A))).trace = (Ψ B * S.Gamma (Ψ A)).trace := by
  rw [h.reverse, h.dual]

omit [DecidableEq n] in
/-- The chronological weight of a reflected pair is the form of the two half effects. -/
theorem ReversiblePair.weight_form {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : S.ReversiblePair Φ Ψ) (A B : Matrix n n ℂ) :
    (B * Φ (Φ (S.Gamma Aᴴ))).trace = S.form (Ψ A) (Ψ B) := by
  rw [h.central_split, form_eq_trace_Gamma, h.adjoint]

omit [DecidableEq n] in
/-- Every power of a reversible pair is a reversible pair. -/
theorem ReversiblePair.pow {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : S.ReversiblePair Φ Ψ) (k : ℕ) : S.ReversiblePair (Φ ^ k) (Ψ ^ k) := by
  induction k with
  | zero => exact ReversiblePair.id
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine ih.comp h fun A => ?_
    change (Ψ ^ k * Ψ) A = (Ψ * Ψ ^ k) A
    rw [← pow_succ, ← pow_succ']

/-- The state is stationary under the state map of a unital reversible pair. -/
theorem ReversiblePair.stationary {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : S.ReversiblePair Φ Ψ) (h1 : Ψ 1 = 1) : Φ S.rho = S.rho := by
  rw [← S.Gamma_one, h.reverse, h1]

/-- The state map of a unital reversible pair preserves the trace. -/
theorem ReversiblePair.trace_map {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : S.ReversiblePair Φ Ψ) (h1 : Ψ 1 = 1) (X : Matrix n n ℂ) : (Φ X).trace = X.trace := by
  have e := h.dual 1 X
  rwa [Matrix.one_mul, h1, Matrix.one_mul] at e

section Transfer
open scoped HilbertSchmidt
variable (S)

/-- A Heisenberg map carried to the feature side. -/
def lift (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  S.feature.comp (Ψ.comp S.unfeature)

theorem lift_feature (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (A : Matrix n n ℂ) :
    S.lift Ψ (S.feature A) = S.feature (Ψ A) := by
  change S.feature (Ψ (S.unfeature (S.feature A))) = _
  rw [S.unfeature_feature]

variable {ι : Type*} {M : ι → Matrix n n ℂ}

theorem preserves_lift (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M)) :
    Preserves (fun u => S.feature (M u)) (S.lift Ψ) := by
  rw [preserves_iff_generators]
  intro u
  rw [lift_feature, span_feature]
  exact ⟨Ψ (M u), hΨ u, rfl⟩

variable [Fintype ι] {K : Matrix ι ι ℂ} (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

/-- The action of a Heisenberg map on the reconstructed space of a form kernel. It is
defined when the map sends each observable into the span of the observables. -/
def transfer (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M)) :
    Space K hK →ₗ[ℂ] Space K hK :=
  restrict hK (hKM.trans (S.formKernel_eq_gram M)) (S.preserves_lift Ψ hΨ)

/-- In coordinates the transfer is the Heisenberg map itself. -/
theorem coordinates_transfer (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M))
    (z : Space K hK) :
    S.coordinates hK hKM (S.transfer hK hKM Ψ hΨ z) = Ψ (S.coordinates hK hKM z) := by
  apply S.feature_injective
  rw [feature_coordinates, transfer, realize_restrict, ← feature_coordinates S hK hKM,
    lift_feature]

theorem transfer_mk (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M))
    (c d : Coefficients hK)
    (hcd : ∑ u, (d : ι → ℂ) u • M u = Ψ (∑ u, (c : ι → ℂ) u • M u)) :
    S.transfer hK hKM Ψ hΨ (FinitePositiveKernel.mk K hK c) = FinitePositiveKernel.mk K hK d := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_transfer, coordinates_mk, coordinates_mk, hcd]

theorem transfer_id :
    S.transfer hK hKM LinearMap.id (fun u => Submodule.subset_span ⟨u, rfl⟩) =
      LinearMap.id := by
  refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
  rw [coordinates_transfer]
  rfl

omit [Fintype n] [DecidableEq n] [Fintype ι] in
/-- Maps sending the observables into their span compose to such a map. -/
theorem comp_mem_span {Ψ' : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M))
    (hΨ' : ∀ u, Ψ' (M u) ∈ Submodule.span ℂ (Set.range M)) (u : ι) :
    (Ψ.comp Ψ') (M u) ∈ Submodule.span ℂ (Set.range M) :=
  (preserves_iff_generators M Ψ).mpr hΨ _ (hΨ' u)

theorem transfer_comp {Ψ' : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M))
    (hΨ' : ∀ u, Ψ' (M u) ∈ Submodule.span ℂ (Set.range M)) :
    S.transfer hK hKM (Ψ.comp Ψ') (comp_mem_span hΨ hΨ') =
      (S.transfer hK hKM Ψ hΨ).comp (S.transfer hK hKM Ψ' hΨ') := by
  refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
  rw [coordinates_transfer, LinearMap.comp_apply, LinearMap.comp_apply, coordinates_transfer,
    coordinates_transfer]

/-- The matrix element of the transfer is the form with the Heisenberg map inserted. -/
theorem inner_transfer (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M))
    (z w : Space K hK) :
    ⟪z, S.transfer hK hKM Ψ hΨ w⟫_ℂ =
      S.form (S.coordinates hK hKM z) (Ψ (S.coordinates hK hKM w)) := by
  rw [← S.form_coordinates hK hKM, coordinates_transfer]

/-- The transfer is symmetric exactly when the map is symmetric for the form on the span. -/
theorem transfer_isSymmetric_iff (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M)) :
    (S.transfer hK hKM Ψ hΨ).IsSymmetric ↔
      ∀ A ∈ Submodule.span ℂ (Set.range M), ∀ B ∈ Submodule.span ℂ (Set.range M),
        S.form (Ψ A) B = S.form A (Ψ B) := by
  constructor
  · intro hs A hA B hB
    rw [← S.range_coordinates hK hKM] at hA hB
    obtain ⟨z, rfl⟩ := hA
    obtain ⟨w, rfl⟩ := hB
    rw [← coordinates_transfer S hK hKM hΨ, form_coordinates, ← inner_transfer S hK hKM hΨ]
    exact hs z w
  · intro hs z w
    rw [inner_transfer, ← S.form_coordinates hK hKM, coordinates_transfer]
    exact hs _ (S.coordinates_mem_span hK hKM z) _ (S.coordinates_mem_span hK hKM w)

variable {S} in
/-- A reversible Heisenberg map preserving the observables acts symmetrically. -/
theorem ReversiblePair.transfer_isSymmetric {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hp : S.ReversiblePair Φ Ψ) (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M)) :
    (S.transfer hK hKM Ψ hΨ).IsSymmetric :=
  (S.transfer_isSymmetric_iff hK hKM hΨ).mpr fun A _ B _ => hp.form_symm A B

/-- A map that does not increase the form on the span acts as a contraction. -/
theorem norm_transfer_le (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M))
    (hc : ∀ A ∈ Submodule.span ℂ (Set.range M), (S.form (Ψ A) (Ψ A)).re ≤ (S.form A A).re)
    (z : Space K hK) : ‖S.transfer hK hKM Ψ hΨ z‖ ≤ ‖z‖ := by
  have h1 := norm_sq_eq_re_inner (𝕜 := ℂ) (S.transfer hK hKM Ψ hΨ z)
  have h2 := norm_sq_eq_re_inner (𝕜 := ℂ) z
  rw [← S.form_coordinates hK hKM, coordinates_transfer] at h1
  rw [← S.form_coordinates hK hKM] at h2
  have h3 := hc _ (S.coordinates_mem_span hK hKM z)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [h1, h2]
  exact h3

/-- The kernel of the observables with a Heisenberg map inserted. -/
def insertedKernel (M : ι → Matrix n n ℂ) (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix ι ι ℂ :=
  Matrix.of fun u v => S.form (M u) (Ψ (M v))

omit [Fintype ι] in
theorem insertedKernel_eq_twisted (M : ι → Matrix n n ℂ)
    (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    S.insertedKernel M Ψ = twisted (fun u => S.feature (M u)) (S.lift Ψ) := by
  ext u v
  change _ = ⟪S.feature (M u), S.lift Ψ (S.feature (M v))⟫_ℂ
  rw [lift_feature, inner_feature]
  rfl

/-- The inserted kernel is Hermitian exactly when the transfer is symmetric. -/
theorem insertedKernel_isHermitian_iff
    (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M)) :
    (S.insertedKernel M Ψ).IsHermitian ↔ (S.transfer hK hKM Ψ hΨ).IsSymmetric := by
  rw [insertedKernel_eq_twisted]
  exact twisted_isHermitian_iff hK _ (S.preserves_lift Ψ hΨ)

/-- The inserted kernel is positive semidefinite exactly when the transfer is positive. -/
theorem insertedKernel_posSemidef_iff (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M)) :
    (S.insertedKernel M Ψ).PosSemidef ↔ (S.transfer hK hKM Ψ hΨ).IsPositive := by
  rw [insertedKernel_eq_twisted]
  exact twisted_posSemidef_iff hK _ (S.preserves_lift Ψ hΨ)

end Transfer

section Reset
variable (S)

/-- The Heisenberg reset mixture: keep the observable with weight `q`, replace it by its
expectation otherwise. -/
def resetHeisenberg (q : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (q : ℂ) • LinearMap.id + (1 - (q : ℂ)) •
    ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ S.rho)).smulRight
      (1 : Matrix n n ℂ)

/-- The state-side reset mixture: keep the operator with weight `q`, replace it by the
state otherwise. -/
def resetState (q : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (q : ℂ) • LinearMap.id + (1 - (q : ℂ)) • (Matrix.traceLinearMap n ℂ ℂ).smulRight S.rho

theorem resetHeisenberg_apply (q : ℝ) (A : Matrix n n ℂ) :
    S.resetHeisenberg q A =
      (q : ℂ) • A + (1 - (q : ℂ)) • (S.rho * A).trace • (1 : Matrix n n ℂ) := rfl

omit [DecidableEq n] in
theorem resetState_apply (q : ℝ) (X : Matrix n n ℂ) :
    S.resetState q X = (q : ℂ) • X + (1 - (q : ℂ)) • X.trace • S.rho := rfl

omit [DecidableEq n] in
theorem conj_trace_rho_mul (A : Matrix n n ℂ) :
    star (S.rho * A).trace = (S.rho * Aᴴ).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, rho_adjoint, Matrix.trace_mul_comm]

/-- The two reset mixtures form a reversible pair at every weight. -/
theorem resetPair (q : ℝ) : S.ReversiblePair (S.resetState q) (S.resetHeisenberg q) := by
  refine ⟨fun A X => ?_, fun A => ?_, fun A => ?_⟩
  · simp only [resetState_apply, resetHeisenberg_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, smul_eq_mul]
    rw [Matrix.trace_mul_comm A S.rho]
    ring
  · rw [resetState_apply, resetHeisenberg_apply, map_add, map_smul, map_smul, map_smul,
      Gamma_one, trace_Gamma]
  · rw [resetHeisenberg_apply, resetHeisenberg_apply, conjTranspose_add, conjTranspose_smul,
      conjTranspose_smul, conjTranspose_smul, conjTranspose_one, conj_trace_rho_mul]
    simp

theorem resetHeisenberg_apply_one (q : ℝ) : S.resetHeisenberg q 1 = 1 := by
  rw [resetHeisenberg_apply, Matrix.mul_one, rho_trace, one_smul, ← add_smul]
  simp

omit [DecidableEq n] in
theorem resetState_apply_rho (q : ℝ) : S.resetState q S.rho = S.rho := by
  rw [resetState_apply, rho_trace, one_smul, ← add_smul]
  simp

omit [DecidableEq n] in
theorem resetState_trace (q : ℝ) (X : Matrix n n ℂ) : (S.resetState q X).trace = X.trace := by
  rw [resetState_apply, trace_add, trace_smul, trace_smul, trace_smul, rho_trace]
  simp only [smul_eq_mul]
  ring

theorem resetHeisenberg_one : S.resetHeisenberg 1 = LinearMap.id := by
  refine LinearMap.ext fun A => ?_
  simp [resetHeisenberg_apply]

/-- Full reset replaces every observable by its expectation. -/
theorem resetHeisenberg_zero (A : Matrix n n ℂ) :
    S.resetHeisenberg 0 A = (S.rho * A).trace • (1 : Matrix n n ℂ) := by
  simp [resetHeisenberg_apply]

/-- Reset mixtures compose by multiplying their weights. -/
theorem resetHeisenberg_comp (p q : ℝ) (A : Matrix n n ℂ) :
    S.resetHeisenberg p (S.resetHeisenberg q A) = S.resetHeisenberg (p * q) A := by
  simp only [resetHeisenberg_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add,
    trace_smul, rho_trace, smul_add, smul_smul, smul_eq_mul, Complex.ofReal_mul]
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

theorem ofWeights_Q (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) :
    (ofWeights w hw hsum).Q = diagonal fun i => ((Real.sqrt (Real.sqrt (w i)) : ℝ) : ℂ) := rfl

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
