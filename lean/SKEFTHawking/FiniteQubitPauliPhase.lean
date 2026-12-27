import SKEFTHawking.FiniteDiagonalSectors
import SKEFTHawking.FiniteQubitPauliProcess

/-! The rotation of a qubit Hamiltonian on the four modes of the qubit state with weights
`16/25` and `9/25`. The Hamiltonian has energy `0` on level `0` and `Δ` on level `1`. Its
rotation fixes the identity and the centered `Z` mode and turns `X` and `Y` into each other
by the angle `Δ t`. In the reconstructed space of a spanning family a schedule of reset and
dephasing followed by the rotation therefore fixes the class of the identity, scales the
class of the centered `Z` mode by the reset scalar, and rotates the classes of `X` and `Y`
scaled by the dephasing scalar. The combinations `X + i Y` and `X - i Y` are its
eigenvectors, with the dephasing scalar times the phase `exp (-i Δ t)` and its conjugate.
Its matrix element between the classes of `X` and `Y` changes sign under exchange, so the
action is symmetric only when `sin (Δ t)` vanishes. The action is the general action of a
schedule followed by a rotation for the signature that separates the two levels, so rotation
times and schedules add under composition and the adjoint has the opposite rotation. One
slice followed by the rotation for its duration is the flow of rotation, reset and
dephasing, whose generator has the eigenvalues `γ + η + i Δ` and `γ + η - i Δ` on the two
combinations. -/

noncomputable section
open Matrix
open scoped ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteQubitPauliHistory
open FinitePositiveKernel FiniteKMSGeometry FiniteKMSSectors FiniteDephasingSchedule
open QuantumNetwork

/-- The energies of a qubit with gap `Δ`: level `0` has energy `0` and level `1` has
energy `Δ`. -/
def qubitEnergy (Δ : ℝ) : Fin 2 → ℝ := ![0, Δ]

/-- The phase `exp (i t Δ)` in terms of the cosine and sine of `Δ t`. -/
theorem exp_phase_pos (Δ t : ℝ) :
    Complex.exp (Complex.I * t * Δ) =
      (Real.cos (Δ * t) : ℂ) + (Real.sin (Δ * t) : ℂ) * Complex.I := by
  rw [show Complex.I * (t : ℂ) * Δ = ((Δ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- The phase `exp (-i t Δ)` in terms of the cosine and sine of `Δ t`. -/
theorem exp_phase_neg (Δ t : ℝ) :
    Complex.exp (-(Complex.I * t * Δ)) =
      (Real.cos (Δ * t) : ℂ) - (Real.sin (Δ * t) : ℂ) * Complex.I := by
  rw [show -(Complex.I * (t : ℂ) * Δ) = ((-(Δ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- The rotation fixes the identity and the centered `Z` mode and turns `X` and `Y` into
each other by the angle `Δ t`. -/
theorem phase_fourMode (Δ t : ℝ) (k : Fin 4) :
    phase (qubitEnergy Δ) t (fourMode k) =
      ![fourMode 0,
        (Real.cos (Δ * t) : ℂ) • fourMode 1 + (Real.sin (Δ * t) : ℂ) • fourMode 2,
        (Real.cos (Δ * t) : ℂ) • fourMode 2 - (Real.sin (Δ * t) : ℂ) • fourMode 1,
        fourMode 3] k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [phase_entry, qubitEnergy, fourMode_eq, exp_phase_pos, exp_phase_neg] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

/-- The rotation of the qubit Hamiltonian is a form isometry of the qubit state. -/
theorem formIsometry_qubitPhase (Δ t : ℝ) :
    qubitRoot.FormIsometry (phase (qubitEnergy Δ) t) (phase (qubitEnergy Δ) (-t)) :=
  formIsometry_phase _ _ _ _ t

section Vectors
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix (Fin 2) (Fin 2) ℂ}
variable (hK : K.PosSemidef) (hKM : K = qubitRoot.formKernel M)
variable (hM : Submodule.span ℂ (Set.range M) = ⊤)

/-- A schedule of reset and dephasing followed by the rotation of the qubit Hamiltonian, on
the reconstructed space of a spanning family. -/
def rotated (Δ θ : ℝ) (s : Schedule) : Space K hK →ₗ[ℂ] Space K hK :=
  phaseTransfer qubitDephasing hK hKM (fun _ => Submodule.eq_top_iff'.mp hM _)
    (fun _ => Submodule.eq_top_iff'.mp hM _) (formIsometry_qubitPhase Δ θ)
    (fun _ => Submodule.eq_top_iff'.mp hM _) s

/-- The action fixes the class of the identity, scales the class of the centered `Z` mode
by the reset scalar, and rotates the classes of `X` and `Y` scaled by the dephasing
scalar. -/
theorem rotated_fourVector (Δ θ : ℝ) (s : Schedule) (k : Fin 4) :
    rotated hK hKM hM Δ θ s (fourVector hK hKM hM k) =
      ![fourVector hK hKM hM 0,
        (beta s : ℂ) • ((Real.cos (Δ * θ) : ℂ) • fourVector hK hKM hM 1 +
          (Real.sin (Δ * θ) : ℂ) • fourVector hK hKM hM 2),
        (beta s : ℂ) • ((Real.cos (Δ * θ) : ℂ) • fourVector hK hKM hM 2 -
          (Real.sin (Δ * θ) : ℂ) • fourVector hK hKM hM 1),
        (alpha s : ℂ) • fourVector hK hKM hM 3] k := by
  apply qubitRoot.coordinates_injective hK hKM
  rw [rotated, coordinates_phaseTransfer, coordinates_fourVector, observable,
    heisenberg_fourMode, map_smul, phase_fourMode]
  fin_cases k <;>
    simp [map_add, map_sub, map_smul, coordinates_fourVector]

/-- The combination `X + i Y`, which is twice the matrix unit from level `1` to level `0`,
is an eigenvector, with the dephasing scalar times the phase `exp (-i Δ θ)`. -/
theorem rotated_circular (Δ θ : ℝ) (s : Schedule) :
    rotated hK hKM hM Δ θ s
        (fourVector hK hKM hM 1 + Complex.I • fourVector hK hKM hM 2) =
      (Complex.exp (-(Complex.I * θ * Δ)) * (beta s : ℂ)) •
        (fourVector hK hKM hM 1 + Complex.I • fourVector hK hKM hM 2) := by
  have hx : rotated hK hKM hM Δ θ s (fourVector hK hKM hM 1) =
      (beta s : ℂ) • ((Real.cos (Δ * θ) : ℂ) • fourVector hK hKM hM 1 +
        (Real.sin (Δ * θ) : ℂ) • fourVector hK hKM hM 2) :=
    rotated_fourVector hK hKM hM Δ θ s 1
  have hy : rotated hK hKM hM Δ θ s (fourVector hK hKM hM 2) =
      (beta s : ℂ) • ((Real.cos (Δ * θ) : ℂ) • fourVector hK hKM hM 2 -
        (Real.sin (Δ * θ) : ℂ) • fourVector hK hKM hM 1) :=
    rotated_fourVector hK hKM hM Δ θ s 2
  rw [map_add, map_smul, hx, hy, exp_phase_neg]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

/-- The combination `X - i Y`, which is twice the matrix unit from level `0` to level `1`,
is an eigenvector, with the dephasing scalar times the phase `exp (i Δ θ)`. -/
theorem rotated_conjCircular (Δ θ : ℝ) (s : Schedule) :
    rotated hK hKM hM Δ θ s
        (fourVector hK hKM hM 1 - Complex.I • fourVector hK hKM hM 2) =
      (Complex.exp (Complex.I * θ * Δ) * (beta s : ℂ)) •
        (fourVector hK hKM hM 1 - Complex.I • fourVector hK hKM hM 2) := by
  have hx : rotated hK hKM hM Δ θ s (fourVector hK hKM hM 1) =
      (beta s : ℂ) • ((Real.cos (Δ * θ) : ℂ) • fourVector hK hKM hM 1 +
        (Real.sin (Δ * θ) : ℂ) • fourVector hK hKM hM 2) :=
    rotated_fourVector hK hKM hM Δ θ s 1
  have hy : rotated hK hKM hM Δ θ s (fourVector hK hKM hM 2) =
      (beta s : ℂ) • ((Real.cos (Δ * θ) : ℂ) • fourVector hK hKM hM 2 -
        (Real.sin (Δ * θ) : ℂ) • fourVector hK hKM hM 1) :=
    rotated_fourVector hK hKM hM Δ θ s 2
  rw [map_sub, map_smul, hx, hy, exp_phase_pos]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

/-- The matrix element from the class of `Y` to the class of `X`. -/
theorem inner_rotated_xy (Δ θ : ℝ) (s : Schedule) :
    ⟪fourVector hK hKM hM 1, rotated hK hKM hM Δ θ s (fourVector hK hKM hM 2)⟫_ℂ =
      -((beta s : ℂ) * (Real.sin (Δ * θ) : ℂ) * (24 / 25)) := by
  have hy : rotated hK hKM hM Δ θ s (fourVector hK hKM hM 2) =
      (beta s : ℂ) • ((Real.cos (Δ * θ) : ℂ) • fourVector hK hKM hM 2 -
        (Real.sin (Δ * θ) : ℂ) • fourVector hK hKM hM 1) :=
    rotated_fourVector hK hKM hM Δ θ s 2
  rw [hy, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_fourVector, inner_fourVector]
  simp [fourNorm]
  ring

/-- The matrix element from the class of `X` to the class of `Y` is the negative of the
one from `Y` to `X`. -/
theorem inner_rotated_yx (Δ θ : ℝ) (s : Schedule) :
    ⟪fourVector hK hKM hM 2, rotated hK hKM hM Δ θ s (fourVector hK hKM hM 1)⟫_ℂ =
      (beta s : ℂ) * (Real.sin (Δ * θ) : ℂ) * (24 / 25) := by
  have hx : rotated hK hKM hM Δ θ s (fourVector hK hKM hM 1) =
      (beta s : ℂ) • ((Real.cos (Δ * θ) : ℂ) • fourVector hK hKM hM 1 +
        (Real.sin (Δ * θ) : ℂ) • fourVector hK hKM hM 2) :=
    rotated_fourVector hK hKM hM Δ θ s 1
  rw [hx, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_fourVector, inner_fourVector]
  simp [fourNorm]
  ring

/-- The action is not symmetric when `sin (Δ θ)` is nonzero. -/
theorem rotated_not_isSymmetric (Δ θ : ℝ) (s : Schedule) (hs : Real.sin (Δ * θ) ≠ 0) :
    ¬ (rotated hK hKM hM Δ θ s).IsSymmetric := by
  intro h
  have h1 := h (fourVector hK hKM hM 2) (fourVector hK hKM hM 1)
  have h2 := inner_rotated_xy hK hKM hM Δ θ s
  rw [← inner_conj_symm, h1, inner_rotated_yx, ← Complex.ofReal_mul,
    show ((24 / 25 : ℂ)) = ((24 / 25 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
    Complex.conj_ofReal, ← Complex.ofReal_neg] at h2
  have h3 : beta s * Real.sin (Δ * θ) * (24 / 25) = 0 := by
    have := Complex.ofReal_injective h2
    linarith
  have h4 := (beta_pos s).ne'
  rcases mul_eq_zero.mp h3 with h5 | h5
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h4 h6
    · exact hs h6
  · norm_num at h5

/-- The action scales the lengths of the classes of `X` and `Y` by the dephasing scalar. -/
theorem norm_rotated_xy (Δ θ : ℝ) (s : Schedule) (k : Fin 2) :
    ‖rotated hK hKM hM Δ θ s (fourVector hK hKM hM k.succ.castSucc)‖ =
      beta s * ‖fourVector hK hKM hM k.succ.castSucc‖ := by
  rw [rotated, norm_phaseTransfer, scheduleTransfer_fourVector, norm_smul]
  fin_cases k <;> simp [abs_of_pos (beta_pos s)]

end Vectors

section Generator
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix (Fin 2) (Fin 2) ℂ}
variable (hK : K.PosSemidef) (hKM : K = qubitRoot.formKernel M)
variable (hM : Submodule.span ℂ (Set.range M) = ⊤)

/-- The action is the general action of a schedule followed by a rotation, for the
signature that separates the two levels. -/
theorem rotated_eq_rotatedTransfer (Δ θ : ℝ) (s : Schedule) (z : Space K hK) :
    rotated hK hKM hM Δ θ s z =
      rotatedTransfer (qubitEnergy Δ) qubitSignature ![16/25, 9/25] _ _ hK hKM
        (fun _ => Submodule.eq_top_iff'.mp hM _) (fun _ => Submodule.eq_top_iff'.mp hM _)
        (fun _ _ => Submodule.eq_top_iff'.mp hM _) θ s z := by
  apply qubitRoot.coordinates_injective hK hKM
  have h := coordinates_rotatedTransfer (qubitEnergy Δ) qubitSignature ![16/25, 9/25]
    _ _ hK hKM
    (fun _ => Submodule.eq_top_iff'.mp hM _) (fun _ => Submodule.eq_top_iff'.mp hM _)
    (fun _ _ => Submodule.eq_top_iff'.mp hM _) θ s z
  rw [rotated, coordinates_phaseTransfer, ← qubitBlockDephasing_eq]
  exact h.symm

/-- Compositions add the rotation times and the schedules. -/
theorem rotated_add (Δ θ φ : ℝ) (s t : Schedule) (z : Space K hK) :
    rotated hK hKM hM Δ θ s (rotated hK hKM hM Δ φ t z) =
      rotated hK hKM hM Δ (θ + φ) (s ++ t) z := by
  rw [rotated_eq_rotatedTransfer, rotated_eq_rotatedTransfer, rotated_eq_rotatedTransfer]
  exact rotatedTransfer_add (qubitEnergy Δ) qubitSignature ![16/25, 9/25] _ _ hK hKM _ _ _
    θ φ s t z

/-- The adjoint of the action has the opposite rotation. -/
theorem inner_rotated_left (Δ θ : ℝ) (s : Schedule) (z w : Space K hK) :
    ⟪rotated hK hKM hM Δ θ s z, w⟫_ℂ = ⟪z, rotated hK hKM hM Δ (-θ) s w⟫_ℂ := by
  rw [rotated_eq_rotatedTransfer, rotated_eq_rotatedTransfer]
  exact inner_rotatedTransfer_left (qubitEnergy Δ) qubitSignature ![16/25, 9/25] _ _ hK hKM
    _ _ _ θ s z w

/-- One slice followed by the rotation for its duration is the flow of rotation, reset and
dephasing of the qubit at the rates of the slice for that duration. The time derivative of
that flow is `hasDerivAt_timeFlow`. -/
theorem rotated_singleton (Δ : ℝ) (h : Slice) (z : Space K hK) :
    rotated hK hKM hM Δ h.duration [h] z =
      timeFlow (qubitEnergy Δ) qubitSignature ![16/25, 9/25] _ _ hK hKM
        (fun _ _ => Submodule.eq_top_iff'.mp hM _) h.gamma h.eta h.duration z := by
  rw [rotated_eq_rotatedTransfer]
  exact rotatedTransfer_singleton (qubitEnergy Δ) qubitSignature ![16/25, 9/25] _ _ hK hKM
    _ _ _ _ h z

/-- The combination `X + i Y` is an eigenvector of the generator of the flow of rotation,
reset and dephasing of the qubit, with the eigenvalue `γ + η + i Δ`. -/
theorem timeGenerator_circular (Δ γ η : ℝ) :
    timeGenerator (qubitEnergy Δ) qubitSignature ![16/25, 9/25] _ _ hK hKM
        (fun _ _ => Submodule.eq_top_iff'.mp hM _) γ η
        (fourVector hK hKM hM 1 + Complex.I • fourVector hK hKM hM 2) =
      ((γ + η : ℝ) + Complex.I * Δ : ℂ) •
        (fourVector hK hKM hM 1 + Complex.I • fourVector hK hKM hM 2) := by
  have hc : qubitRoot.coordinates hK hKM
      (fourVector hK hKM hM 1 + Complex.I • fourVector hK hKM hM 2) =
        (2 : ℂ) • Matrix.single 0 1 1 := by
    rw [map_add, map_smul, coordinates_fourVector, coordinates_fourVector, fourMode_eq,
      fourMode_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single]
    norm_num
  have h := timeGenerator_of_entry (qubitEnergy Δ) qubitSignature ![16/25, 9/25] _ _ hK hKM
    (fun _ _ => Submodule.eq_top_iff'.mp hM _) γ η (i := 0) (j := 1) (by decide)
    (z := fourVector hK hKM hM 1 + Complex.I • fourVector hK hKM hM 2)
    (by
      change entryPart 0 1 (qubitRoot.coordinates hK hKM _) = qubitRoot.coordinates hK hKM _
      rw [hc, entryPart_apply]
      simp)
  have hr : DiagonalLindblad.rate qubitSignature 0 1 ≠ 0 :=
    fun h0 => absurd (qubitSignature_separates 0 1 h0) (by decide)
  rw [h]
  congr 1
  simp [hr, qubitEnergy]

/-- The combination `X - i Y` is an eigenvector of the generator of the flow of rotation,
reset and dephasing of the qubit, with the eigenvalue `γ + η - i Δ`. -/
theorem timeGenerator_conjCircular (Δ γ η : ℝ) :
    timeGenerator (qubitEnergy Δ) qubitSignature ![16/25, 9/25] _ _ hK hKM
        (fun _ _ => Submodule.eq_top_iff'.mp hM _) γ η
        (fourVector hK hKM hM 1 - Complex.I • fourVector hK hKM hM 2) =
      ((γ + η : ℝ) - Complex.I * Δ : ℂ) •
        (fourVector hK hKM hM 1 - Complex.I • fourVector hK hKM hM 2) := by
  have hc : qubitRoot.coordinates hK hKM
      (fourVector hK hKM hM 1 - Complex.I • fourVector hK hKM hM 2) =
        (2 : ℂ) • Matrix.single 1 0 1 := by
    rw [map_sub, map_smul, coordinates_fourVector, coordinates_fourVector, fourMode_eq,
      fourMode_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single]
    norm_num
  have h := timeGenerator_of_entry (qubitEnergy Δ) qubitSignature ![16/25, 9/25] _ _ hK hKM
    (fun _ _ => Submodule.eq_top_iff'.mp hM _) γ η (i := 1) (j := 0) (by decide)
    (z := fourVector hK hKM hM 1 - Complex.I • fourVector hK hKM hM 2)
    (by
      change entryPart 1 0 (qubitRoot.coordinates hK hKM _) = qubitRoot.coordinates hK hKM _
      rw [hc, entryPart_apply]
      simp)
  have hr : DiagonalLindblad.rate qubitSignature 1 0 ≠ 0 :=
    fun h0 => absurd (qubitSignature_separates 1 0 h0) (by decide)
  rw [h]
  congr 1
  simp [hr, qubitEnergy]

end Generator

end SKEFTHawking.FiniteQubitPauliHistory
