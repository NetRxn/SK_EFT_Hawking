import SKEFTHawking.FiniteKMSSectors

/-! Comparisons for the form of a faithful state.

The form `form A A` puts half of the state on each side of the observable. The one-sided
means of `A Aᴴ` and `Aᴴ A` in the state average to at least that, and the gap is half the
squared Hilbert–Schmidt norm of the commutator of the root of the state with `A`. The two
agree exactly when `A` commutes with the root, equivalently with the state. For a
Hermitian observable this compares the form with the second moment.

The pairing of two coefficient vectors in a kernel with an inserted map is the form of the
two combined observables with the map applied to the second.

A map that scales each sector by a scalar of modulus at most one keeps the norm of a class
exactly when every sector whose scalar has modulus below one is absent from it. So damping
is strict exactly on the classes with a damped component. -/

noncomputable section
open Matrix
open scoped ComplexOrder ComplexConjugate InnerProductSpace

namespace SKEFTHawking.FiniteKMSGeometry
open FinitePositiveKernel

variable {n : Type*} [Fintype n]

section Root
variable (S : Root n)

/-- The one-sided means exceed twice the form by the squared Hilbert–Schmidt norm of the
commutator with the root of the state. -/
theorem Root.trace_commutator_R (A : Matrix n n ℂ) :
    ((S.R * A - A * S.R)ᴴ * (S.R * A - A * S.R)).trace =
      (S.rho * (A * Aᴴ)).trace + (S.rho * (Aᴴ * A)).trace - 2 * S.form A A := by
  have e1 : (Aᴴ * S.R * (S.R * A)).trace = (S.rho * (A * Aᴴ)).trace := by
    rw [trace_mul_comm, ← trace_mul_comm (A * Aᴴ), Root.rho]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : (Aᴴ * S.R * (A * S.R)).trace = S.form A A := by
    rw [trace_mul_comm, Root.form]
    simp only [Matrix.mul_assoc]
  have e3 : (S.R * Aᴴ * (S.R * A)).trace = S.form A A := by
    rw [Root.form, trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e4 : (S.R * Aᴴ * (A * S.R)).trace = (S.rho * (Aᴴ * A)).trace := by
    rw [show S.R * Aᴴ * (A * S.R) = S.R * (Aᴴ * A) * S.R by simp only [Matrix.mul_assoc],
      trace_mul_comm, ← Matrix.mul_assoc]
    rfl
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, S.R_adjoint, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, e1, e2, e3, e4]
  ring

/-- Twice the form is at most the sum of the one-sided means. -/
theorem Root.two_mul_form_self_le (A : Matrix n n ℂ) :
    2 * S.form A A ≤ (S.rho * (A * Aᴴ)).trace + (S.rho * (Aᴴ * A)).trace := by
  rw [← sub_nonneg, ← S.trace_commutator_R]
  exact (posSemidef_conjTranspose_mul_self _).trace_nonneg

/-- Twice the form is the sum of the one-sided means exactly when the observable commutes
with the root of the state. -/
theorem Root.two_mul_form_self_eq_iff (A : Matrix n n ℂ) :
    2 * S.form A A = (S.rho * (A * Aᴴ)).trace + (S.rho * (Aᴴ * A)).trace ↔
      Commute S.R A := by
  rw [eq_comm, ← sub_eq_zero, ← S.trace_commutator_R,
    trace_conjTranspose_mul_self_eq_zero_iff, sub_eq_zero]
  rfl

/-- The form of a Hermitian observable is at most its second moment. -/
theorem Root.form_self_le_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    S.form A A ≤ (S.rho * (A * A)).trace := by
  have h := S.two_mul_form_self_le A
  rw [hA.eq, ← two_mul] at h
  exact le_of_mul_le_mul_left h zero_lt_two

/-- The form of a Hermitian observable is its second moment exactly when the observable
commutes with the root of the state. -/
theorem Root.form_self_eq_iff_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    S.form A A = (S.rho * (A * A)).trace ↔ Commute S.R A := by
  rw [← S.two_mul_form_self_eq_iff, hA.eq, ← two_mul]
  exact ⟨fun h => by rw [h], fun h => mul_left_cancel₀ two_ne_zero h⟩

/-- An observable commutes with the root of the state exactly when it commutes with the
state. -/
theorem Root.commute_R_iff [DecidableEq n] (A : Matrix n n ℂ) :
    Commute S.R A ↔ Commute S.rho A := by
  refine ⟨fun h => h.mul_left h, fun h => ?_⟩
  have h0 : S.R * (S.R * A - A * S.R) + (S.R * A - A * S.R) * S.R = 0 := by
    have e : S.R * S.R * A = A * (S.R * S.R) := h
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, e]
    simp only [Matrix.mul_assoc]
    abel
  rw [Commute, SemiconjBy, ← sub_eq_zero]
  generalize S.R * A - A * S.R = C at h0 ⊢
  have h1 : ((S.Q * C)ᴴ * (S.Q * C)).trace + ((C * S.Q)ᴴ * (C * S.Q)).trace = 0 := by
    have h2 : (Cᴴ * (S.R * C + C * S.R)).trace = 0 := by rw [h0, Matrix.mul_zero, trace_zero]
    rw [← h2, Matrix.mul_add, trace_add, conjTranspose_mul, conjTranspose_mul, S.Q_adjoint,
      Root.R]
    congr 1
    · simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
  have h2 := (add_eq_zero_iff_of_nonneg
    (posSemidef_conjTranspose_mul_self (S.Q * C)).trace_nonneg
    (posSemidef_conjTranspose_mul_self (C * S.Q)).trace_nonneg).mp h1
  have h3 : S.Q * C = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp h2.1
  rw [← Matrix.one_mul C, ← S.inv_mul_Q, Matrix.mul_assoc, h3, Matrix.mul_zero]

/-- The pairing of coefficient vectors in a kernel with an inserted map is the form of the
combined observables with the map applied to the second. -/
theorem Root.pairing_insertedKernel_eq_form {ι : Type*} [Fintype ι] (M : ι → Matrix n n ℂ)
    (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (x y : ι → ℂ) :
    pairing (S.insertedKernel M Ψ) x y = S.form (∑ u, x u • M u) (Ψ (∑ v, y v • M v)) := by
  have hl (B : Matrix n n ℂ) :
      S.form (∑ u, x u • M u) B = ∑ u, conj (x u) * S.form (M u) B := by
    rw [← S.form_conj_symm, Root.form_sum_right, map_sum]
    exact Finset.sum_congr rfl fun u _ => by
      rw [Root.form_smul_right, map_mul, S.form_conj_symm]
  rw [hl, map_sum]
  refine Finset.sum_congr rfl fun u _ => congrArg (conj (x u) * ·) ?_
  rw [Root.form_sum_right]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, Root.form_smul_right, mul_comm]
  rfl

end Root

end SKEFTHawking.FiniteKMSGeometry

namespace SKEFTHawking.FiniteKMSSectors
open FinitePositiveKernel FiniteKMSGeometry

variable {n : Type*} [Fintype n] [DecidableEq n] {S : Root n} {κ : Type*} [Fintype κ]
variable (T : Sectors S κ)
variable {c : κ → ℂ}

omit [DecidableEq n] in
/-- The form of an observable exceeds that of its image under the sector scalars by the
summed defects `1 - ‖c k‖ ^ 2` of the sectors, weighted with the form of its components. -/
theorem Sectors.form_self_sub_spectral (c : κ → ℂ) (A : Matrix n n ℂ) :
    S.form A A - S.form (T.spectral c A) (T.spectral c A) =
      ∑ k, ((1 - ‖c k‖ ^ 2 : ℝ) : ℂ) * S.form (T.P k A) (T.P k A) := by
  rw [T.form_spectral_spectral, T.form_eq_sum A A, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hn : conj (c k) * c k = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hn]
  push_cast
  ring

omit [DecidableEq n] in
/-- With sector scalars of modulus at most one, the form of an observable is kept exactly
when every damped sector is absent from it. -/
theorem Sectors.form_spectral_self_eq_iff (hc : ∀ k, ‖c k‖ ≤ 1) (A : Matrix n n ℂ) :
    S.form (T.spectral c A) (T.spectral c A) = S.form A A ↔
      ∀ k, ‖c k‖ < 1 → T.P k A = 0 := by
  have hd (k : κ) : 0 ≤ 1 - ‖c k‖ ^ 2 := by nlinarith [norm_nonneg (c k), hc k]
  rw [eq_comm, ← sub_eq_zero, T.form_self_sub_spectral, Finset.sum_eq_zero_iff_of_nonneg
    fun k _ => mul_nonneg (Complex.zero_le_real.mpr (hd k)) (S.form_self_nonneg _)]
  refine ⟨fun h k hk => ?_, fun h k _ => ?_⟩
  · refine (S.form_self_eq_zero_iff _).mp ((mul_eq_zero.mp (h k (Finset.mem_univ k))).resolve_left
      (Complex.ofReal_ne_zero.mpr ?_))
    nlinarith [norm_nonneg (c k)]
  · rcases (hc k).lt_or_eq with hk | hk
    · rw [h k hk, Root.form_zero_right, mul_zero]
    · rw [hk]
      simp

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable (hP : ∀ k u, T.P k (M u) ∈ Submodule.span ℂ (Set.range M))

/-- With sector scalars of modulus at most one, the action keeps the norm of a class exactly
when every damped sector is absent from its observable. -/
theorem Sectors.norm_transfer_eq_iff (hc : ∀ k, ‖c k‖ ≤ 1) (z : Space K hK) :
    ‖T.transfer hK hKM hP c z‖ = ‖z‖ ↔
      ∀ k, ‖c k‖ < 1 → T.P k (S.coordinates hK hKM z) = 0 := by
  rw [← T.form_spectral_self_eq_iff hc, ← T.coordinates_transfer hK hKM hP,
    S.form_coordinates, S.form_coordinates, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact_mod_cast Iff.rfl

/-- With sector scalars of modulus at most one, the action shortens a class exactly when its
observable has a component in a damped sector. -/
theorem Sectors.norm_transfer_lt_iff (hc : ∀ k, ‖c k‖ ≤ 1) (z : Space K hK) :
    ‖T.transfer hK hKM hP c z‖ < ‖z‖ ↔
      ∃ k, ‖c k‖ < 1 ∧ T.P k (S.coordinates hK hKM z) ≠ 0 := by
  have h := T.norm_transfer_le hK hKM hP hc z
  rw [one_mul] at h
  rw [h.lt_iff_ne, Ne, T.norm_transfer_eq_iff hK hKM hP hc]
  push Not
  rfl

end SKEFTHawking.FiniteKMSSectors
