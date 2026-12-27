import SKEFTHawking.FiniteDephasingPhaseLindblad
import SKEFTHawking.FiniteDephasingGeneratorLindblad

/-! Joint sectors of rotation, reset and block dephasing at a diagonal faithful state. At a
diagonal faithful state the expectation, the centered diagonal part and the off-diagonal
entries form a sector decomposition. The rotation of a diagonal Hamiltonian and the
Heisenberg action of reset and block dephasing both act by a scalar on each of these
sectors, the rotation by a phase. Their composition at time `t` therefore has the scalars
`exp (-(rate k * t))` for the complex rates `0`, `γ` and, on the entry `(i, j)`, `γ`, plus
`η` when the signature separates the two levels, minus `i (E i - E j)`. On the reconstructed
space of a form kernel whose observables the sector maps keep in their span, this is a flow:
it is the identity at time zero, a semigroup, the flow of reset and block dephasing followed
by the rotation, and the timed action of one slice. Its time derivative is minus the action
of the complex rates, which in coordinates is the dissipation plus the Hamiltonian part and,
for nonnegative rates and paired by the trace, minus the Lindblad generator. Its adjoint has
the energies reversed, and when the reset rate and the sum of the rates are nonnegative the
real part of the form of the generator is nonnegative and the flow is a contraction for
nonnegative time. Closure under the sector maps gives closure under the expectation, the
block dephasing map and the rotations, which is all that a schedule followed by a rotation
needs; the converse is not asserted, so the flow and its generator are stated for families
closed under the sector maps. -/

noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteDephasingSchedule
open FinitePositiveKernel FiniteKMSGeometry FiniteKMSSectors
open DiagonalLindblad BlockConditionalExpectation OpenSystems

section Entry
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The part of an observable in one matrix entry. -/
def entryPart (i j : n) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := A i j • Matrix.single i j 1
  map_add' A B := by rw [Matrix.add_apply, add_smul]
  map_smul' c A := by rw [Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]

omit [Fintype n] in
/-- The part of an observable in the entry `(i, j)` is that entry times the matrix unit. -/
theorem entryPart_apply (i j : n) (A : Matrix n n ℂ) :
    entryPart i j A = A i j • Matrix.single i j 1 := rfl

variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)

/-- The form of a diagonal faithful state with a matrix unit on the left. -/
theorem form_single_left (i j : n) (B : Matrix n n ℂ) :
    (Root.ofWeights w hw hsum).form (Matrix.single i j 1) B =
      ((Real.sqrt (w i) * Real.sqrt (w j) : ℝ) : ℂ) * B i j := by
  rw [Root.form, Root.ofWeights_R, Matrix.conjTranspose_single, star_one,
    Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm,
    ← mul_assoc, ← mul_assoc]
  rw [mul_assoc, mul_assoc, Matrix.trace_single_mul]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, one_smul]
  push_cast
  ring

/-- The entry parts are symmetric for the form of a diagonal faithful state. -/
theorem form_entryPart (i j : n) (A B : Matrix n n ℂ) :
    (Root.ofWeights w hw hsum).form (entryPart i j A) B =
      (Root.ofWeights w hw hsum).form A (entryPart i j B) := by
  have h : (Root.ofWeights w hw hsum).form A (Matrix.single i j 1) =
      ((Real.sqrt (w i) * Real.sqrt (w j) : ℝ) : ℂ) * conj (A i j) := by
    rw [← Root.form_conj_symm, form_single_left, map_mul, Complex.conj_ofReal]
  rw [entryPart_apply, entryPart_apply, Root.form_smul_left, Root.form_smul_right,
    form_single_left, h]
  ring

omit [Fintype n] in
/-- Distinct entry parts annihilate each other. -/
theorem entryPart_entryPart_of_ne {i j k l : n} (h : (i, j) ≠ (k, l)) (A : Matrix n n ℂ) :
    entryPart i j (entryPart k l A) = 0 := by
  rw [entryPart_apply, entryPart_apply, Matrix.smul_apply, Matrix.single_apply,
    ite_eq_right (fun hkl => h (Prod.ext hkl.1.symm hkl.2.symm))]
  simp

/-- The off-diagonal entry parts sum to the complement of the diagonal part. -/
theorem sum_entryPart (A : Matrix n n ℂ) :
    ∑ p : {p : n × n // p.1 ≠ p.2}, entryPart p.1.1 p.1.2 A = A - diagonalPart A := by
  ext k l
  rw [Matrix.sum_apply, Matrix.sub_apply, diagonalPart_apply]
  by_cases hkl : k = l
  · subst hkl
    rw [Matrix.diagonal_apply_eq, sub_self]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [entryPart_apply, Matrix.smul_apply, Matrix.single_apply,
      ite_eq_right (fun h => p.2 (h.1.trans h.2.symm))]
    simp
  · rw [Matrix.diagonal_apply_ne _ hkl, sub_zero,
      Finset.sum_eq_single (⟨(k, l), hkl⟩ : {p : n × n // p.1 ≠ p.2})]
    · simp [entryPart_apply]
    · intro p _ hp
      rw [entryPart_apply, Matrix.smul_apply, Matrix.single_apply,
        ite_eq_right (fun h => hp (Subtype.ext (Prod.ext h.1 h.2)))]
      simp
    · exact fun h => absurd (Finset.mem_univ _) h

/-- The sectors of a diagonal faithful state: the expectation, the centered diagonal part
and the off-diagonal entries. -/
def diagonalSectors :
    Sectors (Root.ofWeights w hw hsum) (Fin 2 ⊕ {p : n × n // p.1 ≠ p.2}) :=
  Sectors.ofNestedFamily (expectation _) diagonalPart (fun p => entryPart p.1.1 p.1.2)
    (expectation_symm _) (diagonalDephasing w hw hsum).pair.form_symm (expectation_idem _)
    diagonalPart_idem (diagonalDephasing w hw hsum).expectation_D
    (fun p => form_entryPart w hw hsum p.1.1 p.1.2)
    (fun _ _ hlm => entryPart_entryPart_of_ne
      (fun h => hlm (Subtype.ext h)))
    sum_entryPart

/-- A sector action on the diagonal: the first scalar on the expectation and the second on
the centered diagonal part. -/
theorem diagonalSectors_spectral_diag (c : Fin 2 ⊕ {p : n × n // p.1 ≠ p.2} → ℂ)
    (A : Matrix n n ℂ) (k : n) :
    (diagonalSectors w hw hsum).spectral c A k k =
      c (Sum.inl 0) * ((Root.ofWeights w hw hsum).rho * A).trace +
        c (Sum.inl 1) * (A k k - ((Root.ofWeights w hw hsum).rho * A).trace) := by
  rw [Sectors.spectral_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.add_apply, Matrix.sum_apply, Finset.sum_eq_zero, add_zero]
  · change (c (Sum.inl 0) • expectation _ A) k k +
      (c (Sum.inl 1) • (diagonalPart A - expectation _ A)) k k = _
    simp [expectation_apply, diagonalPart_apply]
  · intro p _
    change (c (Sum.inr p) • entryPart p.1.1 p.1.2 A) k k = 0
    rw [entryPart_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.single_apply,
      ite_eq_right (fun h => p.2 (h.1.trans h.2.symm))]
    simp

/-- A sector action off the diagonal: the scalar of the entry. -/
theorem diagonalSectors_spectral_offDiag (c : Fin 2 ⊕ {p : n × n // p.1 ≠ p.2} → ℂ)
    (A : Matrix n n ℂ) {k l : n} (hkl : k ≠ l) :
    (diagonalSectors w hw hsum).spectral c A k l = c (Sum.inr ⟨(k, l), hkl⟩) * A k l := by
  rw [Sectors.spectral_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.add_apply, Matrix.sum_apply,
    Finset.sum_eq_single (⟨(k, l), hkl⟩ : {p : n × n // p.1 ≠ p.2})]
  · change (c (Sum.inl 0) • expectation _ A) k l +
      (c (Sum.inl 1) • (diagonalPart A - expectation _ A)) k l +
        (c (Sum.inr ⟨(k, l), hkl⟩) • entryPart k l A) k l = _
    simp [expectation_apply, diagonalPart_apply, entryPart_apply, hkl]
  · intro p _ hp
    change (c (Sum.inr p) • entryPart p.1.1 p.1.2 A) k l = 0
    rw [entryPart_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.single_apply,
      ite_eq_right (fun h => hp (Subtype.ext (Prod.ext h.1 h.2)))]
    simp
  · exact fun h => absurd (Finset.mem_univ _) h

end Entry

section Rotation
variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
variable (E : n → ℝ) (ell : κ → n → ℝ)
variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)

/-- The scalars of the rotation for time `θ` composed with reset and block dephasing with
scalars `a` and `b`, on the sectors of a diagonal faithful state. -/
def jointScalars (θ a b : ℝ) : Fin 2 ⊕ {p : n × n // p.1 ≠ p.2} → ℂ :=
  Sum.elim ![1, (a : ℂ)] fun p =>
    Complex.exp (Complex.I * θ * ((E p.1.1 : ℂ) - E p.1.2)) *
      ((if rate ell p.1.1 p.1.2 = 0 then a else b : ℝ) : ℂ)

/-- The rotation composed with the Heisenberg action of reset and block dephasing acts by a
scalar on each sector of a diagonal faithful state. -/
theorem spectral_jointScalars (θ a b : ℝ) (A : Matrix n n ℂ) :
    (diagonalSectors w hw hsum).spectral (jointScalars E ell θ a b) A =
      phase E θ ((diagonalBlockDephasing ell w hw hsum).heisenberg a b A) := by
  ext k l
  rw [phase_entry, Dephasing.heisenberg_apply, diagonalBlockDephasing, blockDephasing_D]
  by_cases hkl : k = l
  · subst hkl
    rw [diagonalSectors_spectral_diag]
    simp [jointScalars, expectation_apply, blockExpectation]
  · rw [diagonalSectors_spectral_offDiag _ _ _ _ _ hkl]
    by_cases hr : rate ell k l = 0 <;>
      simp [jointScalars, expectation_apply, blockExpectation, hr, hkl] <;> ring

/-- The complex rates of rotation, reset and block dephasing on the sectors of a diagonal
faithful state: zero on the expectation, the reset rate on the centered diagonal part, and
on an off-diagonal entry the reset rate, plus the dephasing rate when the signature
separates the two levels, minus `i` times the energy difference. -/
def timeRate (γ η : ℝ) : Fin 2 ⊕ {p : n × n // p.1 ≠ p.2} → ℂ :=
  Sum.elim ![0, (γ : ℂ)] fun p =>
    ((γ + if rate ell p.1.1 p.1.2 = 0 then 0 else η : ℝ) : ℂ) -
      Complex.I * ((E p.1.1 : ℂ) - E p.1.2)

omit [Fintype n] [DecidableEq n] in
/-- The scalars at time `t` of rotation with reset rate `γ` and dephasing rate `η` are the
exponentials of the complex rates. -/
theorem jointScalars_exp (γ η t : ℝ) :
    jointScalars E ell t (Real.exp (-γ * t)) (Real.exp (-(γ + η) * t)) =
      fun k => Complex.exp (-(timeRate E ell γ η k * t)) := by
  funext k
  rcases k with k | p
  · fin_cases k <;> simp [jointScalars, timeRate]
  · by_cases hr : rate ell p.1.1 p.1.2 = 0 <;>
      simp only [jointScalars, timeRate, Sum.elim_inr, hr, ite_true, ite_false,
        Complex.ofReal_exp, ← Complex.exp_add] <;>
      congr 1 <;> push_cast <;> ring

omit [Fintype n] [DecidableEq n] in
/-- The real parts of the complex rates are nonnegative when the reset rate and the sum of
the rates are nonnegative. -/
theorem timeRate_re_nonneg {γ η : ℝ} (hγ : 0 ≤ γ) (hγη : 0 ≤ γ + η)
    (k : Fin 2 ⊕ {p : n × n // p.1 ≠ p.2}) : 0 ≤ (timeRate E ell γ η k).re := by
  rcases k with k | p
  · fin_cases k <;> simp [timeRate, hγ]
  · by_cases hr : rate ell p.1.1 p.1.2 = 0 <;>
      simp [timeRate, hr, ← Complex.ofReal_sub, hγ, hγη]

omit [Fintype n] [DecidableEq n] in
/-- Conjugating the complex rates reverses the energies. -/
theorem conj_timeRate (γ η : ℝ) (k : Fin 2 ⊕ {p : n × n // p.1 ≠ p.2}) :
    conj (timeRate E ell γ η k) = timeRate (fun i => -E i) ell γ η k := by
  rcases k with k | p
  · fin_cases k <;> simp [timeRate]
  · simp only [timeRate, Sum.elim_inr, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring

end Rotation

section Flow
variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
variable (E : n → ℝ) (ell : κ → n → ℝ)
variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = (Root.ofWeights w hw hsum).formKernel M)
variable (hP : ∀ k u, (diagonalSectors w hw hsum).P k (M u) ∈ Submodule.span ℂ (Set.range M))

/-- The flow of rotation, reset and block dephasing on the reconstructed space of a form
kernel at a diagonal faithful state, for a family of observables that the sector maps keep
in its span. -/
def timeFlow (γ η t : ℝ) : Space K hK →ₗ[ℂ] Space K hK :=
  (diagonalSectors w hw hsum).transfer hK hKM hP
    fun k => Complex.exp (-(timeRate E ell γ η k * t))

/-- The generator of the flow: the action of the complex rates. The sign convention is
that of `Dephasing.generator`: the time derivative of an orbit of the flow is minus the
generator (`hasDerivAt_timeFlow`). -/
def timeGenerator (γ η : ℝ) : Space K hK →ₗ[ℂ] Space K hK :=
  (diagonalSectors w hw hsum).transfer hK hKM hP (timeRate E ell γ η)

/-- In coordinates the flow is the Heisenberg action of reset and block dephasing followed
by the rotation. -/
theorem coordinates_timeFlow (γ η t : ℝ) (z : Space K hK) :
    (Root.ofWeights w hw hsum).coordinates hK hKM
        (timeFlow E ell w hw hsum hK hKM hP γ η t z) =
      phase E t ((diagonalBlockDephasing ell w hw hsum).heisenberg (Real.exp (-γ * t))
        (Real.exp (-(γ + η) * t)) ((Root.ofWeights w hw hsum).coordinates hK hKM z)) := by
  rw [timeFlow, Sectors.coordinates_transfer, ← jointScalars_exp, spectral_jointScalars]

/-- The time derivative of an orbit of the flow is minus the generator applied to the
orbit. -/
theorem hasDerivAt_timeFlow (γ η t : ℝ) (z : Space K hK) :
    HasDerivAt (fun s : ℝ => timeFlow E ell w hw hsum hK hKM hP γ η s z)
      (-(timeGenerator E ell w hw hsum hK hKM hP γ η
        (timeFlow E ell w hw hsum hK hKM hP γ η t z))) t :=
  (diagonalSectors w hw hsum).hasDerivAt_transfer_cexp hK hKM hP _ t z

/-- The flow is a semigroup in time. -/
theorem timeFlow_add (γ η s t : ℝ) (z : Space K hK) :
    timeFlow E ell w hw hsum hK hKM hP γ η (s + t) z =
      timeFlow E ell w hw hsum hK hKM hP γ η s
        (timeFlow E ell w hw hsum hK hKM hP γ η t z) := by
  rw [timeFlow, timeFlow, timeFlow, ← LinearMap.comp_apply, Sectors.transfer_comp]
  congr 2
  funext k
  rw [Pi.mul_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The generator commutes with the flow. -/
theorem timeGenerator_timeFlow (γ η t : ℝ) (z : Space K hK) :
    timeGenerator E ell w hw hsum hK hKM hP γ η
        (timeFlow E ell w hw hsum hK hKM hP γ η t z) =
      timeFlow E ell w hw hsum hK hKM hP γ η t
        (timeGenerator E ell w hw hsum hK hKM hP γ η z) := by
  rw [timeFlow, timeGenerator, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    Sectors.transfer_comp, Sectors.transfer_comp, mul_comm]

/-- The real part of the form of the generator is nonnegative when the reset rate and the
sum of the rates are nonnegative. -/
theorem re_inner_timeGenerator_nonneg {γ η : ℝ} (hγ : 0 ≤ γ) (hγη : 0 ≤ γ + η)
    (z : Space K hK) :
    0 ≤ (⟪z, timeGenerator E ell w hw hsum hK hKM hP γ η z⟫_ℂ).re := by
  rw [timeGenerator, ← (Root.ofWeights w hw hsum).form_coordinates hK hKM,
    Sectors.coordinates_transfer]
  exact (diagonalSectors w hw hsum).re_form_spectral_nonneg
    (timeRate_re_nonneg E ell hγ hγη) _

/-- The flow at time zero is the identity. -/
theorem timeFlow_zero (γ η : ℝ) (z : Space K hK) :
    timeFlow E ell w hw hsum hK hKM hP γ η 0 z = z := by
  have h : (fun k => Complex.exp (-(timeRate E ell γ η k * ((0 : ℝ) : ℂ)))) =
      (1 : Fin 2 ⊕ {p : n × n // p.1 ≠ p.2} → ℂ) := by
    funext k
    simp
  rw [timeFlow, h, Sectors.transfer_one]
  rfl

/-- The adjoint of the flow is the flow with the energies reversed. -/
theorem inner_timeFlow_left (γ η t : ℝ) (z w' : Space K hK) :
    ⟪timeFlow E ell w hw hsum hK hKM hP γ η t z, w'⟫_ℂ =
      ⟪z, timeFlow (fun i => -E i) ell w hw hsum hK hKM hP γ η t w'⟫_ℂ := by
  have h : (fun k => conj (Complex.exp (-(timeRate E ell γ η k * (t : ℂ))))) =
      fun k => Complex.exp (-(timeRate (fun i => -E i) ell γ η k * (t : ℂ))) := by
    funext k
    rw [← Complex.exp_conj, map_neg, map_mul, conj_timeRate, Complex.conj_ofReal]
  rw [timeFlow, timeFlow, Sectors.inner_transfer_left, h]

/-- The squared norm along an orbit of the flow has the derivative minus twice the real
part of the form of the generator on the orbit. -/
theorem hasDerivAt_norm_sq_timeFlow (γ η t : ℝ) (z : Space K hK) :
    HasDerivAt (fun s : ℝ => ‖timeFlow E ell w hw hsum hK hKM hP γ η s z‖ ^ 2)
      (-(2 * (⟪timeFlow E ell w hw hsum hK hKM hP γ η t z,
        timeGenerator E ell w hw hsum hK hKM hP γ η
          (timeFlow E ell w hw hsum hK hKM hP γ η t z)⟫_ℂ).re)) t := by
  let _ : InnerProductSpace ℝ (Space K hK) := InnerProductSpace.rclikeToReal ℂ _
  have h := (hasDerivAt_timeFlow E ell w hw hsum hK hKM hP γ η t z).norm_sq
  convert h using 1
  rw [inner_neg_right, real_inner_eq_re_inner ℂ, mul_neg]
  rfl

/-- The flow is a contraction for nonnegative time when the reset rate and the sum of the
rates are nonnegative. -/
theorem norm_timeFlow_le {γ η t : ℝ} (hγ : 0 ≤ γ) (hγη : 0 ≤ γ + η) (ht : 0 ≤ t)
    (z : Space K hK) :
    ‖timeFlow E ell w hw hsum hK hKM hP γ η t z‖ ≤ ‖z‖ := by
  have h := (diagonalSectors w hw hsum).norm_transfer_le hK hKM hP (r := 1)
    (c := fun k => Complex.exp (-(timeRate E ell γ η k * t))) (fun k => by
      rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact neg_nonpos.mpr (mul_nonneg (timeRate_re_nonneg E ell hγ hγη k) ht)) z
  rwa [one_mul] at h

/-- In coordinates the generator removes the expectation at the reset rate and the
dephased part at the dephasing rate, and adds the Hamiltonian part `ham E A`, which is
`-i [H, A]` for the diagonal Hamiltonian `H` with the energies `E`. -/
theorem coordinates_timeGenerator (γ η : ℝ) (z : Space K hK) :
    (Root.ofWeights w hw hsum).coordinates hK hKM
        (timeGenerator E ell w hw hsum hK hKM hP γ η z) =
      (γ : ℂ) • ((Root.ofWeights w hw hsum).coordinates hK hKM z -
          expectation (Root.ofWeights w hw hsum)
            ((Root.ofWeights w hw hsum).coordinates hK hKM z)) +
        (η : ℂ) • ((Root.ofWeights w hw hsum).coordinates hK hKM z -
          (diagonalBlockDephasing ell w hw hsum).D
            ((Root.ofWeights w hw hsum).coordinates hK hKM z)) +
        GibbsHamiltonianRelaxation.ham E ((Root.ofWeights w hw hsum).coordinates hK hKM z) := by
  rw [timeGenerator, Sectors.coordinates_transfer, diagonalBlockDephasing, blockDephasing_D]
  generalize (Root.ofWeights w hw hsum).coordinates hK hKM z = A
  ext k l
  by_cases hkl : k = l
  · subst hkl
    rw [diagonalSectors_spectral_diag]
    simp [timeRate, expectation_apply, blockExpectation,
      GibbsHamiltonianRelaxation.ham_entry]
  · rw [diagonalSectors_spectral_offDiag _ _ _ _ _ hkl]
    by_cases hr : rate ell k l = 0 <;>
      simp [timeRate, expectation_apply, blockExpectation, hr, hkl,
        GibbsHamiltonianRelaxation.ham_entry] <;> ring

/-- For nonnegative rates the generator is, in coordinates and paired by the trace, minus
the Lindblad generator with the diagonal Hamiltonian, reset and block dephasing. -/
theorem trace_timeGenerator_eq_neg_lindbladGenerator {γ η : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (z : Space K hK) (X : Matrix n n ℂ) :
    ((Root.ofWeights w hw hsum).coordinates hK hKM
        (timeGenerator E ell w hw hsum hK hKM hP γ η z) * X).trace =
      -((Root.ofWeights w hw hsum).coordinates hK hKM z *
        lindbladGenerator (density E)
          (GibbsBlockRelaxation.jumps ell w γ η) X).trace := by
  have hsplit : lindbladGenerator (density E)
      (GibbsBlockRelaxation.jumps ell w γ η) X =
        GibbsHamiltonianRelaxation.ham E X +
          lindbladGenerator 0 (GibbsBlockRelaxation.jumps ell w γ η) X := by
    rw [GibbsHamiltonianRelaxation.generator_state E ell w (fun i => (hw i).le) hsum γ η
        hγ hη,
      GibbsBlockRelaxation.generator_state ell w (fun i => (hw i).le) hsum γ η hγ hη]
    abel
  rw [coordinates_timeGenerator, Matrix.add_mul, Matrix.trace_add,
    trace_dissipator_eq_neg_lindbladGenerator ell w hw hsum hγ hη,
    GibbsHamiltonianRelaxation.trace_ham_mul, hsplit, Matrix.mul_add, Matrix.trace_add]
  ring

/-- A class whose observable is a single off-diagonal entry is an eigenvector of the
generator, with the complex rate of that entry. -/
theorem timeGenerator_of_entry (γ η : ℝ) {i j : n} (hij : i ≠ j) {z : Space K hK}
    (hz : entryPart i j ((Root.ofWeights w hw hsum).coordinates hK hKM z) =
      (Root.ofWeights w hw hsum).coordinates hK hKM z) :
    timeGenerator E ell w hw hsum hK hKM hP γ η z =
      (((γ + if rate ell i j = 0 then 0 else η : ℝ) : ℂ) -
        Complex.I * ((E i : ℂ) - E j)) • z :=
  (diagonalSectors w hw hsum).transfer_of_sector hK hKM hP (timeRate E ell γ η)
    (k := Sum.inr ⟨(i, j), hij⟩) hz

/-- A class whose observable is a single off-diagonal entry is an eigenvector of the flow,
with the exponential of minus its complex rate times the time. -/
theorem timeFlow_of_entry (γ η t : ℝ) {i j : n} (hij : i ≠ j) {z : Space K hK}
    (hz : entryPart i j ((Root.ofWeights w hw hsum).coordinates hK hKM z) =
      (Root.ofWeights w hw hsum).coordinates hK hKM z) :
    timeFlow E ell w hw hsum hK hKM hP γ η t z =
      Complex.exp (-((((γ + if rate ell i j = 0 then 0 else η : ℝ) : ℂ) -
        Complex.I * ((E i : ℂ) - E j)) * t)) • z :=
  (diagonalSectors w hw hsum).transfer_of_sector hK hKM hP
    (fun k => Complex.exp (-(timeRate E ell γ η k * t))) (k := Sum.inr ⟨(i, j), hij⟩) hz

include hP in
omit [Fintype ι] in
/-- When the sector maps keep the observables in their span, so does the expectation. -/
theorem expectation_mem_span_of_sectors (u : ι) :
    expectation (Root.ofWeights w hw hsum) (M u) ∈ Submodule.span ℂ (Set.range M) :=
  hP (Sum.inl 0) u

include hP in
omit [Fintype ι] in
/-- When the sector maps keep the observables in their span, so does the rotation. -/
theorem phase_mem_span (θ : ℝ) (u : ι) :
    phase E θ (M u) ∈ Submodule.span ℂ (Set.range M) := by
  have h := (diagonalSectors w hw hsum).spectral_mem_span hP
    (jointScalars E (0 : Fin 0 → n → ℝ) θ 1 1) u
  rwa [spectral_jointScalars, Dephasing.heisenberg_id] at h

include hP in
omit [Fintype ι] in
/-- When the sector maps keep the observables in their span, so does the block dephasing
map. -/
theorem blockDephasing_mem_span (u : ι) :
    (diagonalBlockDephasing ell w hw hsum).D (M u) ∈ Submodule.span ℂ (Set.range M) := by
  have h := (diagonalSectors w hw hsum).spectral_mem_span hP
    (jointScalars (0 : n → ℝ) ell 0 1 0) u
  rwa [spectral_jointScalars, phase_zero, Dephasing.heisenberg_one_zero] at h

/-- A schedule of reset and block dephasing followed by a rotation is the sector action
with the joint scalars. -/
theorem rotatedTransfer_eq_transfer
    (hE : ∀ u, expectation (Root.ofWeights w hw hsum) (M u) ∈ Submodule.span ℂ (Set.range M))
    (hD : ∀ u, (diagonalBlockDephasing ell w hw hsum).D (M u) ∈
      Submodule.span ℂ (Set.range M))
    (hC : ∀ θ u, phase E θ (M u) ∈ Submodule.span ℂ (Set.range M))
    (θ : ℝ) (s : Schedule) (z : Space K hK) :
    rotatedTransfer E ell w hw hsum hK hKM hE hD hC θ s z =
      (diagonalSectors w hw hsum).transfer hK hKM hP
        (jointScalars E ell θ (alpha s) (beta s)) z := by
  apply (Root.ofWeights w hw hsum).coordinates_injective hK hKM
  rw [coordinates_rotatedTransfer, Sectors.coordinates_transfer, spectral_jointScalars]
  rfl

/-- The flow is the flow of reset and block dephasing followed by the rotation. -/
theorem timeFlow_eq_isometry_flow
    (hE : ∀ u, expectation (Root.ofWeights w hw hsum) (M u) ∈ Submodule.span ℂ (Set.range M))
    (hD : ∀ u, (diagonalBlockDephasing ell w hw hsum).D (M u) ∈
      Submodule.span ℂ (Set.range M))
    (hC : ∀ θ u, phase E θ (M u) ∈ Submodule.span ℂ (Set.range M))
    (γ η t : ℝ) (z : Space K hK) :
    timeFlow E ell w hw hsum hK hKM hP γ η t z =
      (Root.ofWeights w hw hsum).isometry hK hKM (formIsometry_phase E w hw hsum t) (hC t)
        ((diagonalBlockDephasing ell w hw hsum).flow hK hKM hE hD γ η t z) := by
  apply (Root.ofWeights w hw hsum).coordinates_injective hK hKM
  rw [coordinates_timeFlow, Root.coordinates_isometry, Dephasing.flow,
    Dephasing.coordinates_transfer]

/-- One slice followed by the rotation for its duration is the flow at the rates of the
slice for that duration. -/
theorem rotatedTransfer_singleton
    (hE : ∀ u, expectation (Root.ofWeights w hw hsum) (M u) ∈ Submodule.span ℂ (Set.range M))
    (hD : ∀ u, (diagonalBlockDephasing ell w hw hsum).D (M u) ∈
      Submodule.span ℂ (Set.range M))
    (hC : ∀ θ u, phase E θ (M u) ∈ Submodule.span ℂ (Set.range M))
    (h : Slice) (z : Space K hK) :
    rotatedTransfer E ell w hw hsum hK hKM hE hD hC h.duration [h] z =
      timeFlow E ell w hw hsum hK hKM hP h.gamma h.eta h.duration z := by
  apply (Root.ofWeights w hw hsum).coordinates_injective hK hKM
  rw [coordinates_rotatedTransfer, coordinates_timeFlow, observable, alpha_singleton,
    beta_singleton]

/-- The timed action of one slice is the flow at the rates of the slice for its
duration. -/
theorem timedTransfer_singleton
    (hE : ∀ u, expectation (Root.ofWeights w hw hsum) (M u) ∈ Submodule.span ℂ (Set.range M))
    (hD : ∀ u, (diagonalBlockDephasing ell w hw hsum).D (M u) ∈
      Submodule.span ℂ (Set.range M))
    (hC : ∀ θ u, phase E θ (M u) ∈ Submodule.span ℂ (Set.range M))
    (h : Slice) (z : Space K hK) :
    timedTransfer E ell w hw hsum hK hKM hE hD hC [h] z =
      timeFlow E ell w hw hsum hK hKM hP h.gamma h.eta h.duration z := by
  rw [timedTransfer, elapsed, elapsed, add_zero, rotatedTransfer_singleton]

end Flow

end SKEFTHawking.FiniteDephasingSchedule
