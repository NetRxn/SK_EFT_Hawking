import SKEFTHawking.ADW.TipDensity
import SKEFTHawking.ADW.TipGauge

/-!
# A strictly local neutral observable

The invariant sector below is defined inside the complex algebra generated
by bilinears at a single site. The local Spin(4) rotations and reciprocal
axial weights act on the fields. For a strict positive-time test, choose
this site inside the positive half. No time geometry is assumed here.
-/
namespace SKEFTHawking.ADW.StrictTip
open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin SharedPlane
noncomputable section
variable {L : Torus}

/-- Polynomials in barred-unbarred pairs at just one site. -/
def localPairs (x : Site L) : Subalgebra ℂ (Grassmann L) :=
  Algebra.adjoin ℂ (Set.range fun ij : Fin 4 × Fin 4 ↦ barpsi L x ij.1 * psi L x ij.2)

/-- Gauge and axial invariants in the single-site pair algebra. This is a
choice of test space. Physical admission is a separate question. -/
def neutral (x : Site L) : Subalgebra ℂ (Grassmann L) where
  carrier := {a | a ∈ localPairs x ∧ (∀ U, TipGauge.gauge L U a = a) ∧
    ∀ z : ℂ, z ≠ 0 → axial L z a = a}
  algebraMap_mem' r := ⟨(localPairs x).algebraMap_mem r, fun _ ↦ AlgHom.commutes _ _,
    fun _ _ ↦ AlgHom.commutes _ _⟩
  add_mem' := by
    rintro a b ⟨ha,ga,za⟩ ⟨hb,gb,zb⟩
    exact ⟨(localPairs x).add_mem ha hb, fun U ↦ by rw [map_add, ga U, gb U],
      fun z hz ↦ by rw [map_add, za z hz, zb z hz]⟩
  mul_mem' := by
    rintro a b ⟨ha,ga,za⟩ ⟨hb,gb,zb⟩
    exact ⟨(localPairs x).mul_mem ha hb, fun U ↦ by rw [map_mul, ga U, gb U],
      fun z hz ↦ by rw [map_mul, za z hz, zb z hz]⟩

/-- The product of the two chiral densities is a neutral local polynomial. -/
theorem paired_mem (x : Site L) : paired x ∈ neutral x := by
  have hd (i : Fin 4) : (diag x i : Grassmann L) = barpsi L x i * psi L x i :=
    rowFactor_basis _ _
  refine ⟨?_, ?_, fun _ hz ↦ paired_fixed x hz⟩
  · have hi (i : Fin 4) : barpsi L x i * psi L x i ∈ localPairs x :=
      Algebra.subset_adjoin ⟨(i,i),rfl⟩
    simp only [paired, map_mul, map_add, Subalgebra.val_apply, hd]
    exact (localPairs x).mul_mem ((localPairs x).add_mem (hi 0) (hi 1))
      ((localPairs x).add_mem (hi 2) (hi 3))
  · intro U
    have eq : paired x = (barpsi L x 0 * psi L x 0 + barpsi L x 1 * psi L x 1) *
        (barpsi L x 2 * psi L x 2 + barpsi L x 3 * psi L x 3) := by
      simp only [paired, map_mul, map_add, Subalgebra.val_apply, hd]
    rw [eq, map_mul, TipGauge.fixes_left, TipGauge.fixes_right]

/-- Restricting to these invariant local polynomials retains the complete tip probe. -/
theorem probe_mem (x : Site L) : probe {x} ∈ neutral x :=
  paired_forces_tip x _ (paired_mem x)

end
end SKEFTHawking.ADW.StrictTip
