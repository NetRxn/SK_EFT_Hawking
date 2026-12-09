import SKEFTHawking.FKLW.SU2LieAlgebra
import SKEFTHawking.OnsagerAlgebra

/-!
# Gioia–Thorngren charge algebra at the positive Weyl node

The Nambu-space symbols in Gioia and Thorngren, arXiv:2503.07708v1, §III,
Eq. (10), are `Z` and `cos(k_z) Z + sin(k_z) X`. In the basis of the
paper, `X` mixes particles at `k` with holes at `-k`. Evaluating these
symbols at `k_z = K` gives Eq. (13) at the positive node of Eq. (11).
The spin factor of the charge symbols is the identity. The axial slope
displayed in Eq. (12) is that of the positive node.

For the ordinary matrix commutator, the Hermitian symbols have cubic
Dolan–Grady coefficient `4`. Doubling the Hermitian symbols gives the
coefficient `16` used by `DolanGradyPresentation`. The real Lie closure
uses the skew-Hermitian generators `i S₀` and `i S₁`.

Source: https://arxiv.org/html/2503.07708v1#S3
-/

noncomputable section

open Matrix Complex
open SKEFTHawking.FKLW.SU2LieAlgebra

namespace SKEFTHawking.OnsagerWeylNode

/-- Matrices on the two-component Nambu factor. -/
abbrev NambuMatrix := Matrix (Fin 2) (Fin 2) ℂ

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The on-site Hermitian symbol in Eq. (10), constant in momentum. -/
def charge0 : NambuMatrix := τ_z

/-- The second Hermitian symbol with independent real cosine and sine coordinates. -/
def charge1 (c s : ℝ) : NambuMatrix := (c : ℂ) • τ_z + (s : ℂ) • τ_x

/-- The second Hermitian symbol in Eq. (10), at arbitrary axial momentum. -/
def symbol1 (kz : ℝ) : NambuMatrix := charge1 (Real.cos kz) (Real.sin kz)

/-- The undoubled Hermitian commutator in the orientation `[S₀, S₁]`. -/
theorem charge_bracket (c s : ℝ) :
    ⁅charge0, charge1 c s⁆ = (2 * (s : ℂ) * I) • τ_y := by
  rw [charge0, charge1, lie_add, lie_smul, lie_self, smul_zero, zero_add, lie_smul]
  change (s : ℂ) • (τ_z * τ_x - τ_x * τ_z) = _
  rw [comm_τ_z_τ_x, smul_smul]
  ring_nf

private theorem charge0_square : charge0 * charge0 = 1 := σ_z_sq

/-- The second symbol is an involution for cosine/sine coordinates on the unit circle. -/
theorem charge1_square (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    charge1 c s * charge1 c s = 1 := by
  have hc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have hdiag : (c : ℂ) * c + (s : ℂ) * s = 1 := by simpa [pow_two] using hc
  have hanti : τ_z * τ_x = -(τ_x * τ_z) :=
    eq_neg_of_add_eq_zero_left (by simpa [add_comm] using anticomm_τ_x_τ_z)
  change (((c : ℂ) • τ_z + (s : ℂ) • τ_x) *
    ((c : ℂ) • τ_z + (s : ℂ) • τ_x)) = 1
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  rw [show τ_z * τ_z = 1 from σ_z_sq, show τ_x * τ_x = 1 from σ_x_sq,
    hanti, smul_neg, mul_comm (s : ℂ) c]
  calc
    _ = ((c : ℂ) * c) • (1 : NambuMatrix) + ((s : ℂ) * s) • (1 : NambuMatrix) := by
      abel
    _ = 1 := by rw [← add_smul, hdiag, one_smul]

private theorem triple_bracket_of_square_one (A B : NambuMatrix) (hA : A * A = 1) :
    ⁅A, ⁅A, ⁅A, B⁆⁆⁆ = (4 : ℂ) • ⁅A, B⁆ := by
  have double (C : NambuMatrix) : ⁅A, ⁅A, C⁆⁆ = (2 : ℂ) • (C - A * C * A) := by
    calc
      ⁅A, ⁅A, C⁆⁆ = (A * A) * C - (A * C * A + A * C * A) + C * (A * A) := by
        simp only [Ring.lie_def]
        noncomm_ring
      _ = _ := by
        rw [hA, one_mul, mul_one, two_smul]
        abel
  have flip : A * ⁅A, B⁆ * A = -⁅A, B⁆ := by
    calc
      A * ⁅A, B⁆ * A = (A * A) * B * A - A * B * (A * A) := by
        simp only [Ring.lie_def]
        noncomm_ring
      _ = _ := by simp [hA, Ring.lie_def, neg_sub]
  rw [double, flip, sub_neg_eq_add, ← two_smul ℂ _, smul_smul]
  norm_num

/-- Both cubic relations in the Hermitian normalization of Eq. (10). -/
theorem charge_dolan_grady (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ⁅charge0, ⁅charge0, ⁅charge0, charge1 c s⁆⁆⁆ = (4 : ℂ) • ⁅charge0, charge1 c s⁆ ∧
    ⁅charge1 c s, ⁅charge1 c s, ⁅charge1 c s, charge0⁆⁆⁆ = (4 : ℂ) • ⁅charge1 c s, charge0⁆ :=
  ⟨triple_bracket_of_square_one _ _ charge0_square,
    triple_bracket_of_square_one _ _ (charge1_square c s h)⟩

private theorem twice_dolan_grady {A B : NambuMatrix}
    (h : ⁅A, ⁅A, ⁅A, B⁆⁆⁆ = (4 : ℂ) • ⁅A, B⁆) :
    ⁅(2 : ℂ) • A, ⁅(2 : ℂ) • A, ⁅(2 : ℂ) • A, (2 : ℂ) • B⁆⁆⁆ =
      (16 : ℂ) • ⁅(2 : ℂ) • A, (2 : ℂ) • B⁆ := by
  simp only [smul_lie, lie_smul, smul_smul, h]
  norm_num

/-- The repository's coefficient-16 Dolan–Grady pair derived from the source symbols. -/
def symbolDolanGrady (kz : ℝ) : DolanGradyPresentation NambuMatrix where
  A₀ := (2 : ℂ) • charge0
  A₁ := (2 : ℂ) • symbol1 kz
  dg_rel_0 := twice_dolan_grady (charge_dolan_grady _ _ (Real.cos_sq_add_sin_sq kz)).1
  dg_rel_1 := twice_dolan_grady (charge_dolan_grady _ _ (Real.cos_sq_add_sin_sq kz)).2

/-- The traceless skew-Hermitian matrices with the real matrix-commutator bracket. -/
def su2 : LieSubalgebra ℝ NambuMatrix where
  toSubmodule := tracelessSkewHermitian (Fin 2)
  lie_mem' := by
    rintro A B ⟨hA, _⟩ ⟨hB, _⟩
    refine ⟨?_, ?_⟩
    · change (A * B - B * A)ᴴ = -(A * B - B * A)
      change Aᴴ = -A at hA
      change Bᴴ = -B at hB
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA, hB]
      simp [neg_sub]
    · change (A * B - B * A).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

/-- The infinitesimal generator of the on-site charge in the skew-Hermitian convention. -/
def generator0 : NambuMatrix := I • charge0

/-- The infinitesimal generator of the second charge in the skew-Hermitian convention. -/
def generator1 (c s : ℝ) : NambuMatrix := I • charge1 c s

private theorem generator1_eq (c s : ℝ) :
    generator1 c s = c • paulI_z + s • paulI_x := by
  change I • ((c : ℂ) • τ_z + (s : ℂ) • τ_x) =
    (c : ℂ) • (I • τ_z) + (s : ℂ) • (I • τ_x)
  simp only [smul_add, smul_smul, mul_comm I]

/-- The exact real bracket of the skew-Hermitian pair. -/
theorem generator_bracket (c s : ℝ) :
    ⁅generator0, generator1 c s⁆ = (-2 * s) • paulI_y := by
  rw [generator0, generator1, smul_lie, lie_smul, charge_bracket]
  change I • (I • ((2 * (s : ℂ) * I) • τ_y)) = ((-2 * s : ℝ) : ℂ) • (I • τ_y)
  simp only [smul_smul, ← mul_assoc, Complex.I_mul_I, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring_nf

/-- The real Lie closure of the two skew-Hermitian charge symbols. -/
def chargeLieClosure (c s : ℝ) : LieSubalgebra ℝ NambuMatrix :=
  LieSubalgebra.lieSpan ℝ NambuMatrix {generator0, generator1 c s}

/-- At nonzero sine the two charges generate all of the real matrix algebra `su(2)`. -/
theorem chargeLieClosure_eq_su2 (c s : ℝ) (hs : s ≠ 0) :
    chargeLieClosure c s = su2 := by
  let L := chargeLieClosure c s
  change L = su2
  have hz : paulI_z ∈ L :=
    LieSubalgebra.subset_lieSpan (Set.mem_insert _ _)
  have hg : generator1 c s ∈ L :=
    LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  apply le_antisymm
  · apply LieSubalgebra.lieSpan_le.mpr
    intro A hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl
    · exact paulI_z_mem_tracelessSkewHermitian
    · rw [generator1_eq]
      exact su2.add_mem (su2.smul_mem c paulI_z_mem_tracelessSkewHermitian)
        (su2.smul_mem s paulI_x_mem_tracelessSkewHermitian)
  · have hx' := L.sub_mem hg (L.smul_mem c hz)
    rw [generator1_eq, add_sub_cancel_left] at hx'
    have hx := L.smul_mem s⁻¹ hx'
    rw [smul_smul, inv_mul_cancel₀ hs, one_smul] at hx
    have hy' := L.lie_mem hz hg
    change ⁅generator0, generator1 c s⁆ ∈ L at hy'
    rw [generator_bracket] at hy'
    have hy := L.smul_mem ((-2 : ℝ) * s)⁻¹ hy'
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hs), one_smul] at hy
    intro A hA
    rw [tracelessSkewHermitian_decomp hA]
    exact L.add_mem (L.add_mem (L.smul_mem _ hx) (L.smul_mem _ hy)) (L.smul_mem _ hz)

/-- Lie brackets vanish throughout the real line generated by the on-site rotation. -/
private theorem axis_bracket {A B : NambuMatrix}
    (hA : A ∈ Submodule.span ℝ {generator0}) (hB : B ∈ Submodule.span ℝ {generator0}) :
    ⁅A, B⁆ = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hA
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hB
  rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

private def axis : LieSubalgebra ℝ NambuMatrix where
  toSubmodule := Submodule.span ℝ {generator0}
  lie_mem' hA hB := by
    rw [axis_bracket hA hB]
    exact Submodule.zero_mem _

/-- At zero sine the generated Lie algebra has the on-site rotation line as its carrier. -/
theorem chargeLieClosure_zero_sine (c : ℝ) :
    (chargeLieClosure c 0).toSubmodule = Submodule.span ℝ {generator0} := by
  have hgen : generator0 ∈ chargeLieClosure c 0 :=
    LieSubalgebra.subset_lieSpan (Set.mem_insert _ _)
  have heq : chargeLieClosure c 0 = axis := by
    apply le_antisymm
    · apply LieSubalgebra.lieSpan_le.mpr
      intro A hA
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
      have h0 : generator0 ∈ axis := Submodule.subset_span (Set.mem_singleton _)
      rcases hA with rfl | rfl
      · exact h0
      · rw [generator1_eq, zero_smul, add_zero]
        exact axis.smul_mem c h0
    · intro A hA
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hA
      exact (chargeLieClosure c 0).smul_mem a hgen
  rw [heq]
  rfl

/-- The zero-sine closure has dimension one and is abelian. -/
theorem chargeLieClosure_degenerate (c : ℝ) :
    Module.finrank ℝ (chargeLieClosure c 0).toSubmodule = 1 ∧
      ∀ A ∈ chargeLieClosure c 0, ∀ B ∈ chargeLieClosure c 0, ⁅A, B⁆ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [chargeLieClosure_zero_sine]
    apply finrank_span_singleton
    intro h
    have h00 := congrArg (fun M : NambuMatrix => M 0 0) h
    simp [generator0, charge0, τ_z, σ_z] at h00
  · intro A hA B hB
    apply axis_bracket
    · rwa [← chargeLieClosure_zero_sine c]
    · rwa [← chargeLieClosure_zero_sine c]

/-- At the positive node, Eq. (13) generates `su(2)` whenever its sine coefficient survives. -/
theorem positiveNode_lieClosure (K : ℝ) (hK : Real.sin K ≠ 0) :
    chargeLieClosure (Real.cos K) (Real.sin K) = su2 :=
  chargeLieClosure_eq_su2 _ _ hK

/-- A nonzero exact unit-circle control with both longitudinal and transverse components. -/
theorem rational_control :
    (charge1 (3/5) (4/5)) * (charge1 (3/5) (4/5)) = 1 ∧
      ⁅generator0, generator1 (3/5) (4/5)⁆ = (-8/5 : ℝ) • paulI_y ∧
      chargeLieClosure (3/5) (4/5) = su2 := by
  refine ⟨charge1_square _ _ (by norm_num), ?_, chargeLieClosure_eq_su2 _ _ (by norm_num)⟩
  rw [generator_bracket]
  norm_num

/-- At `K = 0` and `K = π` the source symbols are aligned and their closure is a line. -/
theorem endpoint_control :
    symbol1 0 = charge0 ∧ symbol1 Real.pi = -charge0 ∧
      Module.finrank ℝ (chargeLieClosure (Real.cos 0) (Real.sin 0)).toSubmodule = 1 ∧
      Module.finrank ℝ (chargeLieClosure (Real.cos Real.pi) (Real.sin Real.pi)).toSubmodule = 1 := by
  refine ⟨by simp [symbol1, charge1, charge0], by simp [symbol1, charge1, charge0], ?_, ?_⟩
  · have hzero : chargeLieClosure (Real.cos 0) (Real.sin 0) = chargeLieClosure 1 0 := by
      rw [Real.cos_zero, Real.sin_zero]
    rw [hzero]
    exact (chargeLieClosure_degenerate 1).1
  · have hpi : chargeLieClosure (Real.cos Real.pi) (Real.sin Real.pi) =
        chargeLieClosure (-1) 0 := by
      rw [Real.cos_pi, Real.sin_pi]
    rw [hpi]
    exact (chargeLieClosure_degenerate (-1)).1

end SKEFTHawking.OnsagerWeylNode
