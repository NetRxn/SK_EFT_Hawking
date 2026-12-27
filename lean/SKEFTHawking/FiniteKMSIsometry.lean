import SKEFTHawking.FiniteKMSClasses

/-! Form isometries of a faithful state. A Heisenberg map that preserves the symmetric form of
the state is injective, because the form is definite, so it has an inverse, and the inverse
is determined by the map. Such a pair acts on the reconstructed space of any form kernel
whose observables the map keeps in their span, as a linear isometric equivalence whose
inverse is the action of the inverse map. It commutes with the transfer of every Heisenberg
map it commutes with on the span, carries the class of an observable to the class of its
image, and an eigenvalue of the map on a nonzero observable has modulus one. A sector action
with scalars of modulus one is a form isometry, and so is conjugation `A ↦ Uᴴ * A * U` by a
unitary that commutes with the square root of the state; conjugation by the adjoint is its
inverse. -/

noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteKMSGeometry
open FinitePositiveKernel FiniteKMSSectors

namespace Root
variable {n : Type*} [Fintype n] [DecidableEq n] (S : Root n)

/-- A Heisenberg map that preserves the form of the state, with the map that undoes it.
The observables are finite dimensional, so the first map also undoes the second
(`FormIsometry.right_inv`), and the second map is determined by the first
(`FormIsometry.symm_unique`). -/
structure FormIsometry (C C' : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop where
  /-- The map preserves the form. -/
  form : ∀ A B, S.form (C A) (C B) = S.form A B
  /-- The second map undoes the first. -/
  left_inv : ∀ A, C' (C A) = A

variable {S}

namespace FormIsometry
variable {C C' D D' : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

omit [DecidableEq n] in
/-- The first map of a form isometry undoes the second, because an injective map of a
finite-dimensional space is surjective. -/
theorem right_inv (h : S.FormIsometry C C') (A : Matrix n n ℂ) : C (C' A) = A :=
  LinearMap.congr_fun ((LinearMap.comp_eq_id_comm ℂ (Matrix n n ℂ)).mp
    (LinearMap.ext h.left_inv)) A

omit [DecidableEq n] in
/-- The inverse of a form isometry is determined by the map. -/
theorem symm_unique {C'' : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : S.FormIsometry C C')
    (h' : S.FormIsometry C C'') : C' = C'' :=
  LinearMap.ext fun A => by rw [← h'.left_inv (C' A), h.right_inv]

omit [DecidableEq n] in
/-- A map that preserves the form is injective, because the form is definite, so it has an
inverse and is the first map of a form isometry. -/
theorem exists_of_form (hform : ∀ A B, S.form (C A) (C B) = S.form A B) :
    ∃ C', S.FormIsometry C C' := by
  have hinj : Function.Injective C := by
    rw [injective_iff_map_eq_zero]
    intro A hA
    rw [← S.form_self_eq_zero_iff, ← hform, hA, S.form_zero_right]
  exact ⟨(LinearEquiv.ofInjectiveEndo C hinj).symm.toLinearMap, hform,
    (LinearEquiv.ofInjectiveEndo C hinj).symm_apply_apply⟩

omit [DecidableEq n] in
/-- The identity is a form isometry. -/
theorem id : S.FormIsometry LinearMap.id LinearMap.id :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

omit [DecidableEq n] in
/-- The inverse of a form isometry is a form isometry. -/
theorem symm (h : S.FormIsometry C C') : S.FormIsometry C' C :=
  ⟨fun A B => by rw [← h.form (C' A) (C' B), h.right_inv, h.right_inv], h.right_inv⟩

omit [DecidableEq n] in
/-- Form isometries compose. -/
theorem comp (h : S.FormIsometry C C') (g : S.FormIsometry D D') :
    S.FormIsometry (C.comp D) (D'.comp C') :=
  ⟨fun A B => by rw [LinearMap.comp_apply, LinearMap.comp_apply, h.form, g.form],
    fun A => by rw [LinearMap.comp_apply, LinearMap.comp_apply, h.left_inv, g.left_inv]⟩

omit [DecidableEq n] in
/-- A form isometry moves across the form as its inverse. -/
theorem form_left (h : S.FormIsometry C C') (A B : Matrix n n ℂ) :
    S.form (C A) B = S.form A (C' B) := by
  rw [← h.form A (C' B), h.right_inv]

omit [DecidableEq n] in
/-- The inverse of a form isometry commutes with every map the isometry commutes with. -/
theorem symm_comm (h : S.FormIsometry C C') {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hcomm : ∀ A, C (Ψ A) = Ψ (C A)) (A : Matrix n n ℂ) : C' (Ψ A) = Ψ (C' A) := by
  have h1 := hcomm (C' A)
  rw [h.right_inv] at h1
  rw [← h1, h.left_inv]

/-- The inverse of a unital form isometry is unital. -/
theorem symm_one (h : S.FormIsometry C C') (h1 : C 1 = 1) : C' 1 = 1 := by
  rw [← h1, h.left_inv, h1]

/-- A unital form isometry preserves the expectation in the state. -/
theorem trace_rho (h : S.FormIsometry C C') (h1 : C 1 = 1) (A : Matrix n n ℂ) :
    (S.rho * C A).trace = (S.rho * A).trace := by
  rw [← S.form_one_left, ← S.form_one_left, ← h.form 1 A, h1]

omit [DecidableEq n] in
/-- An eigenvalue of a form isometry on a nonzero observable has modulus one. -/
theorem norm_eq_one_of_eigen (h : S.FormIsometry C C') {c : ℂ} {A : Matrix n n ℂ}
    (hA : A ≠ 0) (hc : C A = c • A) : ‖c‖ = 1 := by
  have h1 := h.form A A
  rw [hc, S.form_smul_left, S.form_smul_right, ← mul_assoc, Complex.conj_mul'] at h1
  have h0 : S.form A A ≠ 0 := fun h0 => hA ((S.form_self_eq_zero_iff A).mp h0)
  have h2 : ((‖c‖ : ℂ)) ^ 2 = 1 := mul_right_cancel₀ h0 (h1.trans (one_mul _).symm)
  have h3 : ‖c‖ ^ 2 = 1 := by exact_mod_cast h2
  nlinarith [norm_nonneg c, sq_nonneg (‖c‖ - 1)]

variable {ι : Type*} {M : ι → Matrix n n ℂ}

omit [DecidableEq n] in
/-- A form isometry that keeps a family of observables in its span maps the span onto
itself, so its inverse keeps the family in its span as well. -/
theorem symm_mem_span (h : S.FormIsometry C C')
    (hC : ∀ u, C (M u) ∈ Submodule.span ℂ (Set.range M)) (u : ι) :
    C' (M u) ∈ Submodule.span ℂ (Set.range M) := by
  have hp : ∀ A ∈ Submodule.span ℂ (Set.range M), C A ∈ Submodule.span ℂ (Set.range M) :=
    (FiniteGramReconstruction.preserves_iff_generators M C).mpr hC
  let f : Submodule.span ℂ (Set.range M) →ₗ[ℂ] Submodule.span ℂ (Set.range M) :=
    C.restrict hp
  have hinj : Function.Injective f := fun x y hxy => by
    have h1 : C x = C y := congrArg Subtype.val hxy
    have h2 := congrArg C' h1
    rw [h.left_inv, h.left_inv] at h2
    exact Subtype.ext h2
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hinj)
    ⟨M u, Submodule.subset_span ⟨u, rfl⟩⟩
  have h3 : C y = M u := congrArg Subtype.val hy
  rw [← h3, h.left_inv]
  exact y.2

end FormIsometry

section Space
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable {C C' : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

variable (S) in
/-- The action of a form isometry on the reconstructed space of a form kernel whose
observables it keeps in their span. -/
def isometry (h : S.FormIsometry C C') (hC : ∀ u, C (M u) ∈ Submodule.span ℂ (Set.range M)) :
    Space K hK ≃ₗᵢ[ℂ] Space K hK where
  toLinearEquiv :=
    { S.transfer hK hKM C hC with
      invFun := S.transfer hK hKM C' (h.symm_mem_span hC)
      left_inv := fun z => by
        change S.transfer hK hKM C' (h.symm_mem_span hC) (S.transfer hK hKM C hC z) = z
        apply S.coordinates_injective hK hKM
        rw [S.coordinates_transfer, S.coordinates_transfer, h.left_inv]
      right_inv := fun z => by
        change S.transfer hK hKM C hC (S.transfer hK hKM C' (h.symm_mem_span hC) z) = z
        apply S.coordinates_injective hK hKM
        rw [S.coordinates_transfer, S.coordinates_transfer, h.right_inv] }
  norm_map' := fun z => by
    have h1 := norm_sq_eq_re_inner (𝕜 := ℂ) (S.transfer hK hKM C hC z)
    have h2 := norm_sq_eq_re_inner (𝕜 := ℂ) z
    rw [← S.form_coordinates hK hKM, S.coordinates_transfer, h.form,
      S.form_coordinates hK hKM, ← h2] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

variable (h : S.FormIsometry C C') (hC : ∀ u, C (M u) ∈ Submodule.span ℂ (Set.range M))

/-- The action of a form isometry is the transfer of its map. -/
theorem isometry_apply (z : Space K hK) :
    S.isometry hK hKM h hC z = S.transfer hK hKM C hC z := rfl

/-- In coordinates the action of a form isometry is the map itself. -/
theorem coordinates_isometry (z : Space K hK) :
    S.coordinates hK hKM (S.isometry hK hKM h hC z) = C (S.coordinates hK hKM z) :=
  S.coordinates_transfer hK hKM hC z

/-- The inverse of the action of a form isometry is the action of the inverse map. -/
theorem isometry_symm :
    (S.isometry hK hKM h hC).symm = S.isometry hK hKM h.symm (h.symm_mem_span hC) :=
  LinearIsometryEquiv.ext fun _ => rfl

/-- The adjoint of the action of a form isometry is the action of the inverse map. -/
theorem inner_isometry_left (z w : Space K hK) :
    ⟪S.isometry hK hKM h hC z, w⟫_ℂ =
      ⟪z, S.isometry hK hKM h.symm (h.symm_mem_span hC) w⟫_ℂ := by
  rw [← S.form_coordinates hK hKM, ← S.form_coordinates hK hKM, coordinates_isometry,
    coordinates_isometry, h.form_left]

/-- The action of a form isometry commutes with the transfer of every Heisenberg map that
commutes with it on the span of the observables. -/
theorem isometry_transfer {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M))
    (hcomm : ∀ A ∈ Submodule.span ℂ (Set.range M), C (Ψ A) = Ψ (C A)) (z : Space K hK) :
    S.isometry hK hKM h hC (S.transfer hK hKM Ψ hΨ z) =
      S.transfer hK hKM Ψ hΨ (S.isometry hK hKM h hC z) := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_isometry, S.coordinates_transfer, S.coordinates_transfer,
    coordinates_isometry, hcomm _ (S.coordinates_mem_span hK hKM z)]

/-- The action of a form isometry carries the class of an observable to the class of its
image. -/
theorem isometry_vector (A : Matrix n n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range M)) :
    S.isometry hK hKM h hC (S.vector hK hKM A hA) =
      S.vector hK hKM (C A)
        ((FiniteGramReconstruction.preserves_iff_generators M C).mpr hC A hA) := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_isometry, S.coordinates_vector, S.coordinates_vector]

/-- The class of an eigenvector of a form isometry is an eigenvector of its action. -/
theorem isometry_vector_of_eigen {c : ℂ} {A : Matrix n n ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range M)) (hc : C A = c • A) :
    S.isometry hK hKM h hC (S.vector hK hKM A hA) = c • S.vector hK hKM A hA := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_isometry, map_smul, S.coordinates_vector, hc]

/-- The actions of composed form isometries compose. -/
theorem isometry_comp {D D' : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (g : S.FormIsometry D D')
    (hD : ∀ u, D (M u) ∈ Submodule.span ℂ (Set.range M)) (z : Space K hK) :
    S.isometry hK hKM (h.comp g) (comp_mem_span hC hD) z =
      S.isometry hK hKM h hC (S.isometry hK hKM g hD z) := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_isometry, coordinates_isometry, coordinates_isometry]
  rfl

end Space

end Root

section Unitary
variable {n : Type*} [Fintype n]

/-- Conjugation of observables by a matrix, `A ↦ Uᴴ * A * U`. For a unitary `U` this is
the Heisenberg action of the channel `X ↦ U * X * Uᴴ` on states. -/
def conjugation (U : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := Uᴴ * A * U
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Conjugation by `U` sends `A` to `Uᴴ * A * U`. -/
theorem conjugation_apply (U A : Matrix n n ℂ) : conjugation U A = Uᴴ * A * U := rfl

/-- Conjugation is compatible with the adjoint. -/
theorem conjugation_conjTranspose (U A : Matrix n n ℂ) :
    (conjugation U A)ᴴ = conjugation U Aᴴ := by
  simp only [conjugation_apply, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]

/-- Conjugation by the adjoint is the trace dual of conjugation. -/
theorem trace_mul_conjugation (U A X : Matrix n n ℂ) :
    (A * conjugation Uᴴ X).trace = (conjugation U A * X).trace := by
  simp only [conjugation_apply, conjTranspose_conjTranspose]
  calc (A * (U * X * Uᴴ)).trace = (A * U * X * Uᴴ).trace := by simp only [mul_assoc]
    _ = (Uᴴ * (A * U * X)).trace := Matrix.trace_mul_comm _ _
    _ = (Uᴴ * A * U * X).trace := by simp only [mul_assoc]

variable [DecidableEq n] {U : Matrix n n ℂ}

/-- Conjugation by a unitary is unital. -/
theorem conjugation_one (hU : U ∈ Matrix.unitaryGroup n ℂ) : conjugation U 1 = 1 := by
  rw [conjugation_apply, Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

/-- Conjugation by a unitary is multiplicative. -/
theorem conjugation_mul (hU : U ∈ Matrix.unitaryGroup n ℂ) (A B : Matrix n n ℂ) :
    conjugation U (A * B) = conjugation U A * conjugation U B := by
  have h : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  simp only [conjugation_apply]
  calc Uᴴ * (A * B) * U = Uᴴ * A * 1 * B * U := by simp only [Matrix.mul_one, mul_assoc]
    _ = Uᴴ * A * U * (Uᴴ * B * U) := by rw [← h]; simp only [mul_assoc]

/-- Conjugation by a unitary preserves the trace. -/
theorem trace_conjugation (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    (conjugation U A).trace = A.trace := by
  have h : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [conjugation_apply, Matrix.trace_mul_comm, ← mul_assoc, h, Matrix.one_mul]

omit [DecidableEq n] in
/-- Conjugation by a matrix that commutes with the square root of the state commutes with
the weighting by the state. -/
theorem Root.conjugation_Gamma (S : Root n) (hR : Commute U S.R) (A : Matrix n n ℂ) :
    conjugation U (S.Gamma A) = S.Gamma (conjugation U A) := by
  have h1 : Uᴴ * S.R = S.R * Uᴴ := by
    have h := congrArg conjTranspose hR.eq
    rw [conjTranspose_mul, conjTranspose_mul, S.R_adjoint] at h
    exact h.symm
  simp only [conjugation_apply, S.Gamma_apply]
  calc Uᴴ * (S.R * A * S.R) * U = Uᴴ * S.R * A * (S.R * U) := by simp only [mul_assoc]
    _ = S.R * Uᴴ * A * (U * S.R) := by rw [h1, hR.eq]
    _ = S.R * (Uᴴ * A * U) * S.R := by simp only [mul_assoc]

/-- Conjugation by a unitary that commutes with the square root of the state is a form
isometry, with conjugation by the adjoint as its inverse. -/
theorem Root.formIsometry_conjugation (S : Root n) (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (hR : Commute U S.R) :
    S.FormIsometry (conjugation U) (conjugation Uᴴ) := by
  have h2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  refine ⟨fun A B => ?_, fun A => ?_⟩
  · rw [S.form_eq_trace_Gamma, S.form_eq_trace_Gamma, conjugation_conjTranspose,
      ← S.conjugation_Gamma hR, ← conjugation_mul hU, trace_conjugation hU]
  · simp only [conjugation_apply, conjTranspose_conjTranspose]
    calc U * (Uᴴ * A * U) * Uᴴ = U * Uᴴ * A * (U * Uᴴ) := by simp only [mul_assoc]
      _ = A := by rw [h2, Matrix.one_mul, Matrix.mul_one]

end Unitary

/-- A sector action with scalars of modulus one is a form isometry, with the conjugate
scalars as its inverse. -/
theorem _root_.SKEFTHawking.FiniteKMSSectors.Sectors.formIsometry {n : Type*} [Fintype n]
    {S : Root n} {κ : Type*} [Fintype κ] (T : Sectors S κ) {c : κ → ℂ}
    (hc : ∀ k, ‖c k‖ = 1) :
    S.FormIsometry (T.spectral c) (T.spectral fun k => conj (c k)) := by
  have h1 : ∀ k, conj (c k) * c k = 1 := fun k => by
    rw [Complex.conj_mul', hc k]
    norm_num
  have h2 : (fun k => conj (c k)) * c = 1 := funext h1
  refine ⟨fun A B => ?_, fun A => ?_⟩
  · rw [T.form_spectral_spectral, T.form_eq_sum A B]
    exact Finset.sum_congr rfl fun k _ => by rw [h1, one_mul]
  · rw [T.spectral_comp, h2, T.spectral_one]

end SKEFTHawking.FiniteKMSGeometry
