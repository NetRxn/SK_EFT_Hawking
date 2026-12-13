import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.NormNum

/-!
# Linear independence from simultaneous sign eigenvalues

A finite linear relation can be tested on one coefficient at a time by composing
linear maps that fix its chosen vector and kill the other vectors in the relation.
-/

namespace SKEFTHawking.AmbientPin

/-- Nonzero simultaneous eigenvectors with distinct sign profiles are linearly independent.
The separating operators only need to act by the stated scalars on the given vectors. -/
theorem simultaneous_independent {B I V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : B → V) (ops : I → V →ₗ[ℝ] V) (signs : B → I → Bool)
    (hsigns : Function.Injective signs) (hnz : ∀ b, v b ≠ 0)
    (heigen : ∀ b i, ops i (v b) = (if signs b i then (-1 : ℝ) else 1) • v b) :
    LinearIndependent ℝ v := by
  classical
  apply linearIndependent_iff'.2
  intro s g hzero b hb
  let eigenvalue (d : B) (i : I) : ℝ := if signs d i then -1 else 1
  have selector (t : Finset B) (hbt : b ∉ t) :
      ∃ p : V →ₗ[ℝ] V, p (v b) = v b ∧ ∀ c ∈ t, p (v c) = 0 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨LinearMap.id, rfl, by simp⟩
    | @insert c t _ ih =>
      have hbc : b ≠ c := fun h ↦ hbt (by simp [h])
      obtain ⟨p, hpb, hpt⟩ := ih (fun h ↦ hbt (Finset.mem_insert_of_mem h))
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hbc (hsigns h))
      have hdiff : eigenvalue b i - eigenvalue c i ≠ 0 := by
        cases hbi : signs b i <;> cases hci : signs c i <;>
          simp [hbi, hci] at hi <;> norm_num [eigenvalue, hbi, hci]
      let cut : V →ₗ[ℝ] V :=
        (eigenvalue b i - eigenvalue c i)⁻¹ • (ops i - eigenvalue c i • LinearMap.id)
      have hcut (d : B) : cut (v d) =
          ((eigenvalue b i - eigenvalue c i)⁻¹ * (eigenvalue d i - eigenvalue c i)) • v d := by
        dsimp only [cut]
        rw [LinearMap.smul_apply, LinearMap.sub_apply,
          show ops i (v d) = eigenvalue d i • v d from heigen d i,
          LinearMap.smul_apply, LinearMap.id_apply, ← sub_smul, smul_smul]
      refine ⟨p.comp cut, ?_, ?_⟩
      · rw [LinearMap.comp_apply, hcut, inv_mul_cancel₀ hdiff, one_smul, hpb]
      · intro d hdt
        rw [LinearMap.comp_apply, hcut, map_smul]
        rcases Finset.mem_insert.mp hdt with rfl | hdt
        · simp
        · simp [hpt d hdt]
  obtain ⟨p, hpb, hp⟩ := selector (s.erase b) (Finset.notMem_erase b s)
  have hz := congrArg p hzero
  rw [map_zero, map_sum] at hz
  have hsingle : (∑ d ∈ s, p (g d • v d)) = g b • v b := by
    rw [Finset.sum_eq_single b (fun d hds hdb ↦ by
      rw [map_smul, hp d (Finset.mem_erase.mpr ⟨hdb, hds⟩), smul_zero])
      (fun h ↦ (h hb).elim), map_smul, hpb]
  rw [hsingle] at hz
  by_contra hg
  have he := congrArg (fun w ↦ (g b)⁻¹ • w) hz
  rw [inv_smul_smul₀ hg, smul_zero] at he
  exact hnz b he

end SKEFTHawking.AmbientPin
