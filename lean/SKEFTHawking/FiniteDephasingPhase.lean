import SKEFTHawking.FiniteKMSIsometry

/-! Form isometries combined with reset and dephasing. A unital form isometry of a faithful
state commutes with the expectation in the state. When it also commutes with a dephasing
map, it commutes with the Heisenberg action of reset and dephasing for every pair of
scalars, and so with every schedule. On the reconstructed space of a form kernel the
schedule followed by the isometry is a contraction with the norm of the schedule alone, its
adjoint is the same schedule followed by the inverse isometry, and compositions add the
schedules and compose the isometries when the isometry applied first commutes with the
schedule applied second. The class of a common eigenvector of the isometry and the schedule
is an eigenvector with the product of the eigenvalues, so a centered retained eigenvector of
the isometry carries the reset scalar of the schedule and a dephased one the dephasing
scalar. -/

noncomputable section
open Matrix
open scoped ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteDephasingSchedule
open FinitePositiveKernel FiniteKMSGeometry FiniteKMSSectors

variable {n : Type*} [Fintype n] [DecidableEq n] {S : Root n}
variable {C C' : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

/-- A unital form isometry commutes with the expectation in the state. A condition on the
image of the identity is needed, and it does not follow from commuting with a dephasing
map; the image being a scalar multiple of the identity would suffice. -/
theorem expectation_formIsometry (h : S.FormIsometry C C') (h1 : C 1 = 1) (A : Matrix n n ℂ) :
    C (expectation S A) = expectation S (C A) := by
  rw [expectation_apply, expectation_apply, map_smul, h1, h.trace_rho h1]

namespace Dephasing
variable (T : Dephasing S)

/-- A unital form isometry that commutes with the dephasing map commutes with the
Heisenberg action of reset and dephasing. -/
theorem heisenberg_formIsometry (h : S.FormIsometry C C') (h1 : C 1 = 1)
    (hD : ∀ A, C (T.D A) = T.D (C A)) (a b : ℝ) (A : Matrix n n ℂ) :
    C (T.heisenberg a b A) = T.heisenberg a b (C A) := by
  simp only [heisenberg_apply, map_add, map_sub, map_smul, hD,
    expectation_formIsometry h h1]

end Dephasing

section Schedule
variable (T : Dephasing S)

/-- A unital form isometry that commutes with the dephasing map commutes with the
Heisenberg action of every schedule. -/
theorem observable_formIsometry (h : S.FormIsometry C C') (h1 : C 1 = 1)
    (hD : ∀ A, C (T.D A) = T.D (C A)) (s : Schedule) (A : Matrix n n ℂ) :
    C (observable T s A) = observable T s (C A) :=
  T.heisenberg_formIsometry h h1 hD _ _ A

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable (hE : ∀ u, expectation S (M u) ∈ Submodule.span ℂ (Set.range M))
variable (hD : ∀ u, T.D (M u) ∈ Submodule.span ℂ (Set.range M))
variable (h : S.FormIsometry C C') (hC : ∀ u, C (M u) ∈ Submodule.span ℂ (Set.range M))

/-- The action of a schedule followed by the action of a form isometry. -/
def phaseTransfer (s : Schedule) : Space K hK →ₗ[ℂ] Space K hK :=
  (S.isometry hK hKM h hC).toLinearEquiv.toLinearMap.comp (scheduleTransfer T hK hKM hE hD s)

/-- The action applies the schedule first and the isometry second. -/
theorem phaseTransfer_apply (s : Schedule) (z : Space K hK) :
    phaseTransfer T hK hKM hE hD h hC s z =
      S.isometry hK hKM h hC (scheduleTransfer T hK hKM hE hD s z) := rfl

/-- In coordinates the action is the Heisenberg action of the schedule followed by the
isometry. -/
theorem coordinates_phaseTransfer (s : Schedule) (z : Space K hK) :
    S.coordinates hK hKM (phaseTransfer T hK hKM hE hD h hC s z) =
      C (observable T s (S.coordinates hK hKM z)) := by
  rw [phaseTransfer_apply, S.coordinates_isometry, coordinates_scheduleTransfer]

/-- With the empty schedule the action is the action of the isometry. -/
theorem phaseTransfer_nil (z : Space K hK) :
    phaseTransfer T hK hKM hE hD h hC [] z = S.isometry hK hKM h hC z := by
  rw [phaseTransfer_apply, scheduleTransfer_nil]

/-- The isometry preserves the norm, so the action has the norm of the schedule alone. -/
theorem norm_phaseTransfer (s : Schedule) (z : Space K hK) :
    ‖phaseTransfer T hK hKM hE hD h hC s z‖ = ‖scheduleTransfer T hK hKM hE hD s z‖ := by
  rw [phaseTransfer_apply, LinearIsometryEquiv.norm_map]

/-- The action is a contraction. -/
theorem norm_phaseTransfer_le (s : Schedule) (z : Space K hK) :
    ‖phaseTransfer T hK hKM hE hD h hC s z‖ ≤ ‖z‖ := by
  rw [norm_phaseTransfer]
  exact norm_scheduleTransfer_le T hK hKM hE hD s z

variable (h1 : C 1 = 1) (hCD : ∀ A, C (T.D A) = T.D (C A))
include h1 hCD

/-- The action of the isometry commutes with the action of reset and dephasing with any
pair of real scalars. -/
theorem isometry_dephasingTransfer (a b : ℝ) (z : Space K hK) :
    S.isometry hK hKM h hC (T.transfer hK hKM hE hD a b z) =
      T.transfer hK hKM hE hD a b (S.isometry hK hKM h hC z) := by
  apply S.coordinates_injective hK hKM
  rw [S.coordinates_isometry, T.coordinates_transfer, T.coordinates_transfer,
    S.coordinates_isometry, T.heisenberg_formIsometry h h1 hCD]

/-- The action of the isometry commutes with the action of every schedule. -/
theorem isometry_scheduleTransfer (s : Schedule) (z : Space K hK) :
    S.isometry hK hKM h hC (scheduleTransfer T hK hKM hE hD s z) =
      scheduleTransfer T hK hKM hE hD s (S.isometry hK hKM h hC z) :=
  isometry_dephasingTransfer T hK hKM hE hD h hC h1 hCD (alpha s) (beta s) z

/-- The adjoint of a schedule followed by a form isometry is the schedule followed by the
inverse isometry. -/
theorem inner_phaseTransfer_left (s : Schedule) (z w : Space K hK) :
    ⟪phaseTransfer T hK hKM hE hD h hC s z, w⟫_ℂ =
      ⟪z, phaseTransfer T hK hKM hE hD h.symm (h.symm_mem_span hC) s w⟫_ℂ := by
  rw [phaseTransfer_apply, phaseTransfer_apply, S.inner_isometry_left,
    scheduleTransfer_isSymmetric T hK hKM hE hD s,
    isometry_scheduleTransfer T hK hKM hE hD h.symm (h.symm_mem_span hC) (h.symm_one h1)
      (h.symm_comm hCD)]

omit h1 hCD in
/-- Compositions add the schedules and compose the isometries, when the isometry applied
first commutes, on the span of the observables, with the Heisenberg action of the schedule
applied second. A unital isometry that commutes with the dephasing map does
(`observable_formIsometry`). -/
theorem phaseTransfer_comp {G G' : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (g : S.FormIsometry G G') (hG : ∀ u, G (M u) ∈ Submodule.span ℂ (Set.range M))
    (s t : Schedule)
    (hGs : ∀ A ∈ Submodule.span ℂ (Set.range M), G (observable T s A) = observable T s (G A))
    (z : Space K hK) :
    phaseTransfer T hK hKM hE hD h hC s (phaseTransfer T hK hKM hE hD g hG t z) =
      phaseTransfer T hK hKM hE hD (h.comp g) (Root.comp_mem_span hC hG) (s ++ t) z := by
  apply S.coordinates_injective hK hKM
  have hmem : observable T t (S.coordinates hK hKM z) ∈ Submodule.span ℂ (Set.range M) := by
    rw [← coordinates_scheduleTransfer T hK hKM hE hD]
    exact S.coordinates_mem_span hK hKM _
  rw [coordinates_phaseTransfer, coordinates_phaseTransfer, coordinates_phaseTransfer,
    observable_append, ← hGs _ hmem]
  rfl

omit h1 hCD in
/-- The class of a common eigenvector of the isometry and the schedule is an eigenvector of
the action, with the product of the eigenvalues. -/
theorem phaseTransfer_vector_of_eigen (s : Schedule) {c r : ℂ} {A : Matrix n n ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range M)) (hc : C A = c • A)
    (hr : observable T s A = r • A) :
    phaseTransfer T hK hKM hE hD h hC s (S.vector hK hKM A hA) =
      (c * r) • S.vector hK hKM A hA := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_phaseTransfer, map_smul, S.coordinates_vector, hr, map_smul, hc, smul_smul,
    mul_comm]

omit h1 hCD in
/-- A centered retained eigenvector of the isometry carries the reset scalar of the
schedule. -/
theorem phaseTransfer_vector_of_centered (s : Schedule) {c : ℂ} {A : Matrix n n ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range M)) (hc : C A = c • A) (hd : T.D A = A)
    (he : expectation S A = 0) :
    phaseTransfer T hK hKM hE hD h hC s (S.vector hK hKM A hA) =
      (c * (alpha s : ℂ)) • S.vector hK hKM A hA :=
  phaseTransfer_vector_of_eigen T hK hKM hE hD h hC s hA hc
    (T.heisenberg_of_centered _ _ hd he)

omit h1 hCD in
/-- A dephased eigenvector of the isometry carries the dephasing scalar of the schedule. -/
theorem phaseTransfer_vector_of_dephased (s : Schedule) {c : ℂ} {A : Matrix n n ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range M)) (hc : C A = c • A) (hd : T.D A = 0) :
    phaseTransfer T hK hKM hE hD h hC s (S.vector hK hKM A hA) =
      (c * (beta s : ℂ)) • S.vector hK hKM A hA :=
  phaseTransfer_vector_of_eigen T hK hKM hE hD h hC s hA hc
    (T.heisenberg_of_dephased _ _ hd)

end Schedule

end SKEFTHawking.FiniteDephasingSchedule
