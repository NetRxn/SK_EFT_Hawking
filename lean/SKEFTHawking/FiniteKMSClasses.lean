import SKEFTHawking.FiniteDephasingSchedule

/-! Classes of observables in the reconstructed space of a family at a faithful state.
Every observable in the span of the family has a class with that observable as its
coordinates. Pairings of classes are the form of the state, pairing with the class of the
identity is the expectation, and a transfer acts on a class through its observable.
Families with the same span reconstruct isometric spaces by matching coordinates, and a
family of multiples of the identity whose span contains the identity reconstructs a space
of dimension one. For a dephasing map the class of an eigenvector of the Heisenberg map is
an eigenvector of the reset and dephasing transfer, and on the fully reset images of any
family the scalar projection is the identity. -/

noncomputable section
open Matrix
open scoped ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteKMSGeometry
open FinitePositiveKernel FiniteKMSSectors

/-- A family summing to the identity has the identity in its span. -/
theorem one_mem_span_of_sum {n ι : Type*} [DecidableEq n] [Fintype ι]
    {M : ι → Matrix n n ℂ} (hsum : ∑ u, M u = 1) :
    (1 : Matrix n n ℂ) ∈ Submodule.span ℂ (Set.range M) := by
  rw [← hsum]
  exact Submodule.sum_mem _ fun u _ => Submodule.subset_span ⟨u, rfl⟩

namespace Root
variable {n : Type*} [Fintype n] [DecidableEq n] (S : Root n)

/-- The form against the identity on the left is the expectation in the state. -/
theorem form_one_left (B : Matrix n n ℂ) : S.form 1 B = (S.rho * B).trace := by
  rw [form, conjTranspose_one, Matrix.mul_one, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rfl

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)

/-- The class in the reconstructed space of an observable in the span of the family. -/
def vector (A : Matrix n n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range M)) : Space K hK :=
  (S.coordinatesEquiv hK hKM).symm ⟨A, hA⟩

theorem coordinates_vector (A : Matrix n n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range M)) :
    S.coordinates hK hKM (S.vector hK hKM A hA) = A := by
  rw [← S.coe_coordinatesEquiv, vector, LinearEquiv.apply_symm_apply]

/-- Every class is the class of its coordinates. -/
theorem vector_coordinates (z : Space K hK) :
    S.vector hK hKM (S.coordinates hK hKM z) (S.coordinates_mem_span hK hKM z) = z :=
  S.coordinates_injective hK hKM (S.coordinates_vector hK hKM _ _)

/-- The class of a coefficient vector is the class of its synthesis. -/
theorem mk_eq_vector (c : Coefficients hK) :
    FinitePositiveKernel.mk K hK c = S.vector hK hKM (∑ u, (c : ι → ℂ) u • M u)
      (Submodule.sum_mem _ fun u _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)) := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_vector, S.coordinates_mk]

/-- When the family sums to the identity, the class of the constant coefficient vector is
the class of the identity. -/
theorem mk_one_eq_vector (hsum : ∑ u, M u = 1) :
    FinitePositiveKernel.mk K hK (show Coefficients hK from fun _ => 1) =
      S.vector hK hKM 1 (one_mem_span_of_sum hsum) := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_vector, S.coordinates_mk]
  simpa using hsum

/-- The pairing of two classes is the form of their observables. -/
theorem inner_vector (A B : Matrix n n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range M))
    (hB : B ∈ Submodule.span ℂ (Set.range M)) :
    ⟪S.vector hK hKM A hA, S.vector hK hKM B hB⟫_ℂ = S.form A B := by
  rw [← S.form_coordinates hK hKM, coordinates_vector, coordinates_vector]

/-- Pairing with the class of the identity is the expectation in the state. -/
theorem inner_vector_one (h1 : (1 : Matrix n n ℂ) ∈ Submodule.span ℂ (Set.range M))
    (z : Space K hK) :
    ⟪S.vector hK hKM 1 h1, z⟫_ℂ = (S.rho * S.coordinates hK hKM z).trace := by
  rw [← S.form_coordinates hK hKM, coordinates_vector, form_one_left]

theorem norm_sq_vector (A : Matrix n n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range M)) :
    ‖S.vector hK hKM A hA‖ ^ 2 = (S.form A A).re := by
  rw [← S.inner_vector hK hKM A A hA hA, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem vector_add (A B : Matrix n n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range M))
    (hB : B ∈ Submodule.span ℂ (Set.range M)) :
    S.vector hK hKM (A + B) (Submodule.add_mem _ hA hB) =
      S.vector hK hKM A hA + S.vector hK hKM B hB := by
  apply S.coordinates_injective hK hKM
  rw [map_add, coordinates_vector, coordinates_vector, coordinates_vector]

theorem vector_smul (c : ℂ) (A : Matrix n n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range M)) :
    S.vector hK hKM (c • A) (Submodule.smul_mem _ c hA) = c • S.vector hK hKM A hA := by
  apply S.coordinates_injective hK hKM
  rw [map_smul, coordinates_vector, coordinates_vector]

/-- A transfer acts on a class through its observable. -/
theorem transfer_vector {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M)) (A : Matrix n n ℂ)
    (hA : A ∈ Submodule.span ℂ (Set.range M)) :
    S.transfer hK hKM Ψ hΨ (S.vector hK hKM A hA) =
      S.vector hK hKM (Ψ A)
        ((FiniteGramReconstruction.preserves_iff_generators M Ψ).mpr hΨ A hA) := by
  apply S.coordinates_injective hK hKM
  rw [S.coordinates_transfer, coordinates_vector, coordinates_vector]

variable {ι' : Type*} [Fintype ι'] {K' : Matrix ι' ι' ℂ} {M' : ι' → Matrix n n ℂ}
variable (hK' : K'.PosSemidef) (hKM' : K' = S.formKernel M')

open scoped FiniteKMSGeometry.HilbertSchmidt in
/-- Families with the same span reconstruct isometric spaces, by matching coordinates. -/
def spaceCongr (h : Submodule.span ℂ (Set.range M) = Submodule.span ℂ (Set.range M')) :
    Space K hK ≃ₗᵢ[ℂ] Space K' hK' :=
  FiniteGramReconstruction.spanCongr hK (hKM.trans (S.formKernel_eq_gram M)) hK'
    (hKM'.trans (S.formKernel_eq_gram M')) (by rw [S.span_feature, S.span_feature, h])

open scoped FiniteKMSGeometry.HilbertSchmidt in
/-- The identification of the spaces of two families with the same span preserves
coordinates. -/
theorem coordinates_spaceCongr
    (h : Submodule.span ℂ (Set.range M) = Submodule.span ℂ (Set.range M'))
    (z : Space K hK) :
    S.coordinates hK' hKM' (S.spaceCongr hK hKM hK' hKM' h z) = S.coordinates hK hKM z := by
  apply S.feature_injective
  rw [S.feature_coordinates, S.feature_coordinates, spaceCongr,
    FiniteGramReconstruction.realize_spanCongr]

/-- The identification sends the class of an observable to the class of the same
observable. -/
theorem spaceCongr_vector
    (h : Submodule.span ℂ (Set.range M) = Submodule.span ℂ (Set.range M'))
    (A : Matrix n n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range M)) :
    S.spaceCongr hK hKM hK' hKM' h (S.vector hK hKM A hA) =
      S.vector hK' hKM' A (h ▸ hA) := by
  apply S.coordinates_injective hK' hKM'
  rw [coordinates_spaceCongr, coordinates_vector, coordinates_vector]

include S hKM in
/-- A family of multiples of the identity containing the identity in its span has a
reconstructed space of dimension one. -/
theorem finrank_space_of_scalar
    (hM : ∀ u, M u ∈ Submodule.span ℂ {(1 : Matrix n n ℂ)})
    (h1 : (1 : Matrix n n ℂ) ∈ Submodule.span ℂ (Set.range M)) :
    Module.finrank ℂ (Space K hK) = 1 := by
  have hspan : Submodule.span ℂ (Set.range M) = Submodule.span ℂ {(1 : Matrix n n ℂ)} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      exact hM u
    · rw [Submodule.span_le]
      rintro _ rfl
      exact h1
  have hne : (1 : Matrix n n ℂ) ≠ 0 := by
    intro h
    have ht := S.rho_trace
    rw [← Matrix.mul_one S.rho, h, Matrix.mul_zero, Matrix.trace_zero] at ht
    exact zero_ne_one ht
  rw [S.finrank_form hK hKM, hspan, finrank_span_singleton hne]

end Root

end SKEFTHawking.FiniteKMSGeometry

namespace SKEFTHawking.FiniteDephasingSchedule
open FinitePositiveKernel FiniteKMSGeometry FiniteKMSSectors

section Reset
variable {n : Type*} [Fintype n] [DecidableEq n] {S : Root n}

/-- The expectation of an observable is a multiple of the identity. -/
theorem expectation_mem_span_one (A : Matrix n n ℂ) :
    expectation S A ∈ Submodule.span ℂ {(1 : Matrix n n ℂ)} := by
  rw [expectation_apply]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The fully reset images of any family are closed under the expectation. -/
theorem expectation_expectation_mem_span {ι : Type*} (N : ι → Matrix n n ℂ) (u : ι) :
    expectation S (expectation S (N u)) ∈
      Submodule.span ℂ (Set.range fun u => expectation S (N u)) := by
  rw [expectation_idem]
  exact Submodule.subset_span ⟨u, rfl⟩

end Reset

namespace Dephasing
variable {n : Type*} [Fintype n] [DecidableEq n] {S : Root n} (T : Dephasing S)

/-- With both scalars nonzero the Heisenberg map is surjective. -/
theorem heisenberg_surjective {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Surjective (T.heisenberg a b) := fun A =>
  ⟨T.heisenberg a⁻¹ b⁻¹ A, by
    rw [T.heisenberg_comp, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, T.heisenberg_id]⟩

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}

omit [Fintype ι] in
/-- The fully reset images of any family are closed under the dephasing map. -/
theorem D_expectation_mem_span (N : ι → Matrix n n ℂ) (u : ι) :
    T.D (expectation S (N u)) ∈
      Submodule.span ℂ (Set.range fun u => expectation S (N u)) := by
  rw [T.D_expectation]
  exact Submodule.subset_span ⟨u, rfl⟩

variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable (hE : ∀ u, expectation S (M u) ∈ Submodule.span ℂ (Set.range M))
variable (hD : ∀ u, T.D (M u) ∈ Submodule.span ℂ (Set.range M))

/-- The class of an eigenvector of the Heisenberg map is an eigenvector of the action. -/
theorem transfer_vector_of_eigen (a b : ℝ) {c : ℂ} {A : Matrix n n ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range M)) (h : T.heisenberg a b A = c • A) :
    T.transfer hK hKM hE hD a b (S.vector hK hKM A hA) = c • S.vector hK hKM A hA := by
  apply S.coordinates_injective hK hKM
  rw [T.coordinates_transfer, map_smul, S.coordinates_vector, h]

/-- The scalar projection sends a class to its expectation times the class of the
identity. -/
theorem scalarProjection_vector {A : Matrix n n ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range M))
    (h1 : (1 : Matrix n n ℂ) ∈ Submodule.span ℂ (Set.range M)) :
    T.scalarProjection hK hKM hE hD (S.vector hK hKM A hA) =
      (S.rho * A).trace • S.vector hK hKM 1 h1 := by
  apply S.coordinates_injective hK hKM
  rw [T.coordinates_scalarProjection, map_smul, S.coordinates_vector, S.coordinates_vector,
    expectation_apply]

/-- On a family of multiples of the identity the scalar projection is the identity. -/
theorem scalarProjection_eq_self (hM : ∀ u, M u ∈ Submodule.span ℂ {(1 : Matrix n n ℂ)})
    (z : Space K hK) : T.scalarProjection hK hKM hE hD z = z := by
  apply S.coordinates_injective hK hKM
  rw [T.coordinates_scalarProjection]
  have hz : S.coordinates hK hKM z ∈ Submodule.span ℂ {(1 : Matrix n n ℂ)} :=
    (Submodule.span_le.mpr (by rintro _ ⟨u, rfl⟩; exact hM u))
      (S.coordinates_mem_span hK hKM z)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
  rw [← hc, map_smul, expectation_one]

/-- On the fully reset images of any family the scalar projection is the identity. -/
theorem scalarProjection_reset (N : ι → Matrix n n ℂ)
    (hKN : K = S.formKernel fun u => expectation S (N u)) (z : Space K hK) :
    T.scalarProjection hK hKN (expectation_expectation_mem_span N)
      (T.D_expectation_mem_span N) z = z :=
  T.scalarProjection_eq_self hK hKN _ _ (fun u => expectation_mem_span_one (N u)) z

end Dephasing

end SKEFTHawking.FiniteDephasingSchedule
