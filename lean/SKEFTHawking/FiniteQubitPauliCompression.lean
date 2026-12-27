import SKEFTHawking.FiniteKMSCompression
import SKEFTHawking.FiniteQubitPauliPhase

/-! Compression of the rotation of a qubit Hamiltonian onto the identity and `X`, at the
state `qubitRoot`. The modes `Y` and centered `Z` are orthogonal to the two visible modes for
the form of the state, so the visible part of the rotated `X` is `X` scaled by the cosine of
the angle `Δ t`, and its hidden part is `Y` scaled by the sine. A hidden step scales `Y` by
the cosine, so the memory kernel with `k` hidden steps sends `X` to `X` scaled by minus the
squared sine times the `k`-th power of the cosine. In the reconstructed space of any family
with the span of the visible modes the compressed rotation fixes the class of the identity
and scales the class of `X` by the cosine, and it keeps the norm of the class of `X` exactly
when the sine vanishes. On the class of `X` two steps compress to the cosine of twice the
angle: the squared cosine from two compressed steps and minus the squared sine from the
shortest memory kernel. So when the sine does not vanish the compression of two steps is not
two compressed steps. -/

noncomputable section
open Matrix
open scoped ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteQubitPauliHistory
open FinitePositiveKernel FiniteKMSGeometry FiniteKMSSectors FiniteDephasingSchedule
open QuantumNetwork

/-- The visible modes of the example: the identity and `X`. -/
def visibleMode : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![fourMode 0, fourMode 1]

/-- The identity and `X` are their own projections onto the span of the visible modes. -/
theorem projection_fourMode_of_lt (k : Fin 4) (hk : k.val < 2) :
    qubitRoot.projection (Submodule.span ℂ (Set.range visibleMode)) (fourMode k) =
      fourMode k := by
  refine qubitRoot.projection_of_mem _ (Submodule.subset_span ?_)
  fin_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)

/-- The modes `Y` and centered `Z` have no projection onto the span of the visible modes. -/
theorem projection_fourMode_of_le (k : Fin 4) (hk : 2 ≤ k.val) :
    qubitRoot.projection (Submodule.span ℂ (Set.range visibleMode)) (fourMode k) = 0 := by
  rw [Root.projection_span_eq_zero_iff]
  intro u
  have hu : visibleMode u = fourMode (Fin.castLE (by decide) u) := by
    fin_cases u <;> rfl
  have hne : Fin.castLE (by decide) u ≠ k := by
    intro h
    rw [← h] at hk
    have := u.isLt
    simp at hk
    omega
  rw [hu, form_fourMode]
  simp [hne]

section Rotation
variable (Δ t : ℝ)

/-- The rotation of `X` in the four modes. -/
theorem phase_x :
    phase (qubitEnergy Δ) t (fourMode 1) =
      (Real.cos (Δ * t) : ℂ) • fourMode 1 + (Real.sin (Δ * t) : ℂ) • fourMode 2 :=
  phase_fourMode Δ t 1

/-- The rotation of `Y` in the four modes. -/
theorem phase_y :
    phase (qubitEnergy Δ) t (fourMode 2) =
      (Real.cos (Δ * t) : ℂ) • fourMode 2 - (Real.sin (Δ * t) : ℂ) • fourMode 1 :=
  phase_fourMode Δ t 2

/-- The visible part of the rotated `X` is `X` scaled by the cosine of the angle. -/
theorem projection_phase_x :
    qubitRoot.projection (Submodule.span ℂ (Set.range visibleMode))
        (phase (qubitEnergy Δ) t (fourMode 1)) = (Real.cos (Δ * t) : ℂ) • fourMode 1 := by
  rw [phase_x, map_add, map_smul, map_smul, projection_fourMode_of_lt 1 (by decide),
    projection_fourMode_of_le 2 (by decide), smul_zero, add_zero]

/-- The hidden part of the rotated `X` is `Y` scaled by the sine of the angle. -/
theorem hidden_phase_x :
    qubitRoot.hidden (Submodule.span ℂ (Set.range visibleMode))
        (phase (qubitEnergy Δ) t (fourMode 1)) = (Real.sin (Δ * t) : ℂ) • fourMode 2 := by
  rw [Root.hidden_apply, projection_phase_x, phase_x, add_sub_cancel_left]

/-- The hidden part of the rotated `Y` is `Y` scaled by the cosine of the angle. -/
theorem hidden_phase_y :
    qubitRoot.hidden (Submodule.span ℂ (Set.range visibleMode))
        (phase (qubitEnergy Δ) t (fourMode 2)) = (Real.cos (Δ * t) : ℂ) • fourMode 2 := by
  rw [Root.hidden_apply, phase_y, map_sub, map_smul, map_smul,
    projection_fourMode_of_lt 1 (by decide), projection_fourMode_of_le 2 (by decide),
    smul_zero, zero_sub, sub_neg_eq_add, sub_add_cancel]

/-- Hidden steps of the rotation scale `Y` by a power of the cosine of the angle. -/
theorem hiddenStep_pow_y (k : ℕ) :
    ((qubitRoot.hidden (Submodule.span ℂ (Set.range visibleMode)) *
        phase (qubitEnergy Δ) t) ^ k) (fourMode 2) =
      (Real.cos (Δ * t) : ℂ) ^ k • fourMode 2 := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_smul, one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, hidden_phase_y, map_smul, ih,
      smul_smul, pow_succ']

/-- The memory kernel of the rotation with `k` hidden steps sends `X` to `X` scaled by minus
the squared sine times the `k`-th power of the cosine of the angle. -/
theorem memoryKernel_phase_x (k : ℕ) :
    memoryKernel (phase (qubitEnergy Δ) t)
        (qubitRoot.projection (Submodule.span ℂ (Set.range visibleMode))) k (fourMode 1) =
      -((Real.sin (Δ * t) : ℂ) ^ 2 * (Real.cos (Δ * t) : ℂ) ^ k) • fourMode 1 := by
  rw [memoryKernel, ← Root.hidden]
  simp only [mul_apply_eq_comp]
  rw [hidden_phase_x, map_smul, hiddenStep_pow_y, map_smul, map_smul, map_smul, map_smul,
    phase_y, map_sub, map_smul, map_smul, projection_fourMode_of_lt 1 (by decide),
    projection_fourMode_of_le 2 (by decide), smul_zero, zero_sub, smul_neg, smul_neg,
    smul_smul, smul_smul, neg_smul]
  congr 2
  ring

end Rotation

section Vectors
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix (Fin 2) (Fin 2) ℂ}
variable (hK : K.PosSemidef) (hKM : K = qubitRoot.formKernel M)
variable (hM : Submodule.span ℂ (Set.range M) = Submodule.span ℂ (Set.range visibleMode))
variable (Δ t : ℝ)

/-- The classes of the identity and `X` in the reconstructed space of a family with the
span of the visible modes. -/
def visibleVector (k : Fin 2) : Space K hK :=
  qubitRoot.vector hK hKM (visibleMode k) (hM ▸ Submodule.subset_span ⟨k, rfl⟩)

/-- The class of `X` has squared norm `24/25`. -/
theorem norm_sq_visibleVector_x : ‖visibleVector hK hKM hM 1‖ ^ 2 = 24 / 25 := by
  rw [visibleVector, qubitRoot.norm_sq_vector]
  change (qubitRoot.form (fourMode 1) (fourMode 1)).re = _
  rw [form_fourMode]
  simp [fourNorm]

/-- The compressed rotation fixes the class of the identity. -/
theorem compression_phase_one :
    qubitRoot.compression hK hKM (phase (qubitEnergy Δ) t) (visibleVector hK hKM hM 0) =
      visibleVector hK hKM hM 0 := by
  apply qubitRoot.coordinates_injective hK hKM
  rw [Root.coordinates_compression, visibleVector, Root.coordinates_vector, hM,
    show visibleMode 0 = fourMode 0 from rfl,
    show phase (qubitEnergy Δ) t (fourMode 0) = fourMode 0 from phase_fourMode Δ t 0,
    projection_fourMode_of_lt 0 (by decide)]

/-- The compressed rotation scales the class of `X` by the cosine of the angle. -/
theorem compression_phase_x :
    qubitRoot.compression hK hKM (phase (qubitEnergy Δ) t) (visibleVector hK hKM hM 1) =
      (Real.cos (Δ * t) : ℂ) • visibleVector hK hKM hM 1 := by
  apply qubitRoot.coordinates_injective hK hKM
  rw [Root.coordinates_compression, map_smul, visibleVector, Root.coordinates_vector, hM]
  exact projection_phase_x Δ t

/-- The compressed memory kernel of the rotation with `k` hidden steps scales the class of
`X` by minus the squared sine times the `k`-th power of the cosine of the angle. -/
theorem compression_memoryKernel_x (k : ℕ) :
    qubitRoot.compression hK hKM
        (memoryKernel (phase (qubitEnergy Δ) t)
          (qubitRoot.projection (Submodule.span ℂ (Set.range M))) k)
        (visibleVector hK hKM hM 1) =
      -((Real.sin (Δ * t) : ℂ) ^ 2 * (Real.cos (Δ * t) : ℂ) ^ k) •
        visibleVector hK hKM hM 1 := by
  apply qubitRoot.coordinates_injective hK hKM
  rw [Root.coordinates_compression, map_smul, visibleVector, Root.coordinates_vector, hM]
  rw [show visibleMode 1 = fourMode 1 from rfl, memoryKernel_phase_x, map_smul,
    projection_fourMode_of_lt 1 (by decide)]

/-- Two steps of the rotation compress to the class of `X` scaled by the cosine of twice
the angle: the squared cosine from two compressed steps and minus the squared sine from the
memory kernel. -/
theorem compression_phase_sq_x :
    qubitRoot.compression hK hKM (phase (qubitEnergy Δ) t ^ 2) (visibleVector hK hKM hM 1) =
      (Real.cos (2 * (Δ * t)) : ℂ) • visibleVector hK hKM hM 1 := by
  rw [Root.compression_sq, LinearMap.add_apply, compression_memoryKernel_x, sq,
    mul_apply_eq_comp, compression_phase_x, map_smul, compression_phase_x, smul_smul,
    ← add_smul, Real.cos_two_mul', pow_zero, mul_one]
  push_cast
  ring_nf

/-- The compressed rotation keeps the norm of the class of `X` exactly when the sine of the
angle vanishes. -/
theorem norm_compression_phase_x_eq_iff :
    ‖qubitRoot.compression hK hKM (phase (qubitEnergy Δ) t) (visibleVector hK hKM hM 1)‖ =
        ‖visibleVector hK hKM hM 1‖ ↔ Real.sin (Δ * t) = 0 := by
  rw [(formIsometry_qubitPhase Δ t).norm_compression_eq_iff hK hKM, visibleVector,
    Root.coordinates_vector, hM, ← Root.hidden_eq_zero_iff]
  change qubitRoot.hidden _ (phase (qubitEnergy Δ) t (fourMode 1)) = 0 ↔ _
  rw [hidden_phase_x, smul_eq_zero, Complex.ofReal_eq_zero]
  refine or_iff_left fun h => ?_
  have h2 := form_fourMode 2 2
  rw [h, Root.form_zero_right] at h2
  simp [fourNorm] at h2
  norm_num at h2

include hM in
/-- When the sine of the angle does not vanish, two steps of the rotation do not compress to
two compressed steps. -/
theorem compression_phase_sq_ne (hs : Real.sin (Δ * t) ≠ 0) :
    qubitRoot.compression hK hKM (phase (qubitEnergy Δ) t ^ 2) ≠
      qubitRoot.compression hK hKM (phase (qubitEnergy Δ) t) ^ 2 := by
  intro h
  rw [Root.compression_sq, add_eq_left] at h
  have h1 := compression_memoryKernel_x hK hKM hM Δ t 0
  rw [h, LinearMap.zero_apply, eq_comm, smul_eq_zero, neg_eq_zero, pow_zero, mul_one,
    sq_eq_zero_iff, Complex.ofReal_eq_zero] at h1
  refine h1.elim hs fun h0 => ?_
  have h2 := norm_sq_visibleVector_x hK hKM hM
  rw [h0, norm_zero] at h2
  norm_num at h2

end Vectors

end SKEFTHawking.FiniteQubitPauliHistory
