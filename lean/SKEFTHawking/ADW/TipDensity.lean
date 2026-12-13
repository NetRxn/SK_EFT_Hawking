import SKEFTHawking.ADW.SharedPlane

/-!
# Density generation of a single-site Grassmann probe

A complex subalgebra containing a local scalar bilinear or the product of its
two chiral block sums also contains the complete site probe. The product of
the chiral block sums is invariant under reciprocal weights on the two
blocks, applied to both independent Grassmann fields.
-/
namespace SKEFTHawking.ADW.StrictTip
open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin GaussianGrassmannAuxiliary
open SharedPlane
open scoped IsMulCommutative
noncomputable section
variable {L : Torus}

/-- The fourth power fills the site, with one contribution for each ordering of the pairs. -/
theorem scalar_fourth (x : Site L) :
    bilinear L x x 1 ^ 4 = (24 : ℂ) • probe {x} := by
  classical
  let r := fun i : Fin 4 ↦ rowFactor L (x, i) (Pi.basisFun ℂ (Fermion L) (x, i))
  let xs := (Finset.univ : Finset (Fin 4)).toList.map r
  have hx : ∀ a ∈ xs, a ^ 2 = 0 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact rowFactor_square _ _ _
  have ht : (∑ i, r i) ^ 4 = (24 : bilinearAlgebra L) * ∏ i, r i := by
    simpa [xs, Nat.factorial] using (squareZero_list_sum_top xs hx).1
  have h := congrArg (bilinearAlgebra L).val ht
  have hB : (bilinearAlgebra L).val (∑ i, r i) = bilinear L x x 1 := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (rowFactor L (x, i) (Pi.basisFun ℂ (Fermion L) (x, i)) : Grassmann L) = _
    rw [rowFactor_basis]
    simp [Matrix.one_apply]
  rw [map_pow, hB, map_mul, map_ofNat] at h
  rw [Algebra.smul_def, map_ofNat, probe, Finset.prod_singleton]
  exact h

/-- Complex subalgebra closure recovers the complete site probe from the scalar bilinear. -/
theorem scalar_forces_tip (x : Site L) (A : Subalgebra ℂ (Grassmann L))
    (h : bilinear L x x 1 ∈ A) : probe {x} ∈ A := by
  have p := A.smul_mem (A.pow_mem h 4) (24 : ℂ)⁻¹
  rw [scalar_fourth, inv_smul_smul₀ (by norm_num : (24 : ℂ) ≠ 0)] at p
  exact p

/-- The diagonal barred–unbarred pair of a single spin component at the site. -/
def diag (x : Site L) (i : Fin 4) : bilinearAlgebra L :=
  rowFactor L (x, i) (Pi.basisFun ℂ (Fermion L) (x, i))

/-- The product of the diagonal sums in the two chiral blocks. -/
def paired (x : Site L) : Grassmann L :=
  (bilinearAlgebra L).val ((diag x 0 + diag x 1) * (diag x 2 + diag x 3))

/-- The square of the paired density fills the site, with a factor of two from each block. -/
theorem paired_square (x : Site L) : paired x ^ 2 = (4 : ℂ) • probe {x} := by
  have double (i j : Fin 4) :
      (diag x i + diag x j) ^ 2 = 2 * diag x i * diag x j := by
    rw [add_sq, show diag x i ^ 2 = 0 from rowFactor_square _ _ _,
      show diag x j ^ 2 = 0 from rowFactor_square _ _ _, zero_add, add_zero]
  rw [paired, ← map_pow, mul_pow, double, double, Algebra.smul_def, map_ofNat,
    probe, Finset.prod_singleton, localWord, Fin.prod_univ_four]
  rw [show (4 : Grassmann L) = (bilinearAlgebra L).val 4 by rw [map_ofNat], ← map_mul]
  apply congrArg (bilinearAlgebra L).val
  unfold diag
  ring

/-- Complex subalgebra closure recovers the complete site probe from the paired density. -/
theorem paired_forces_tip (x : Site L) (A : Subalgebra ℂ (Grassmann L))
    (h : paired x ∈ A) : probe {x} ∈ A := by
  have p := A.smul_mem (A.pow_mem h 2) (4 : ℂ)⁻¹
  rw [paired_square, inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0)] at p
  exact p

/-- Reciprocal weights on the upper and lower chiral blocks. -/
def weights (z : ℂ) : Fin 4 → ℂ := ![z, z, z⁻¹, z⁻¹]

/-- Apply the chiral weights to each independent Grassmann field. -/
def axial (L : Torus) (z : ℂ) : Grassmann L →ₐ[ℂ] Grassmann L :=
  ExteriorAlgebra.map ((Pi.basisFun ℂ (Gen L)).constr ℂ fun (x, a) ↦
    Sum.elim (weights z) (weights z) a • Pi.basisFun ℂ (Gen L) (x, a))

/-- A diagonal pair carries the square of its component weight. -/
theorem on_diag (x : Site L) (i : Fin 4) (z : ℂ) :
    axial L z (diag x i : Grassmann L) =
      (weights z i * weights z i) • (diag x i : Grassmann L) := by
  rw [diag, rowFactor_basis]
  simp only [pair, axial, map_mul, theta, ExteriorAlgebra.map_apply_ι,
    Module.Basis.constr_basis, map_smul, Sum.elim_inr, Sum.elim_inl, smul_mul_assoc,
    mul_smul_comm, smul_smul]

/-- The two squared block weights cancel for a nonzero axial parameter. -/
theorem paired_fixed (x : Site L) {z : ℂ} (hz : z ≠ 0) :
    axial L z (paired x) = paired x := by
  simp only [paired, map_mul, map_add, Subalgebra.val_apply, on_diag]
  change ((z * z) • _ + (z * z) • _) * ((z⁻¹ * z⁻¹) • _ + (z⁻¹ * z⁻¹) • _) = _
  rw [← smul_add, ← smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    show z * z * (z⁻¹ * z⁻¹) = 1 by field_simp, one_smul]

/-- The site and spin swaps in the tip reflection send the positive singleton probe
to the negative singleton probe. -/
theorem reflect_tip (p m : Site L) (Θ : Grassmann L → Grassmann L)
    (h1 : Θ 1 = 1) (hm : ∀ a b, Θ (a * b) = Θ b * Θ a)
    (hp : ∀ y i, Θ (psi L y i) = barpsi L (Equiv.swap p m y) (spinSwap i))
    (hb : ∀ y i, Θ (barpsi L y i) = psi L (Equiv.swap p m y) (spinSwap i)) :
    Θ (probe {p}) = probe {m} := by
  classical
  simpa using SharedPlane.reflect_probe Θ h1 hm (Equiv.swap p m) spinSwap hp hb {p}

end
end SKEFTHawking.ADW.StrictTip
