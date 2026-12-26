import SKEFTHawking.FiniteLeadScattering
import SKEFTHawking.LandauerConductance

/-!
# Counterexamples for finite lead-coupled transport

Two identical lead columns couple only to the symmetric orbital combination. The antisymmetric
combination is a dark state at zero energy. A separate one-channel calculation exhibits the
failure of the transmission upper bound when the Green matrix is arbitrary.
-/

namespace SKEFTHawking.NEGF

open Matrix
open scoped ComplexOrder

/-- At zero energy and zero absorption, every lead coupling can be nonzero while the
Hermitian device has a dark eigenvector and its retarded argument is singular. -/
theorem allOnesCoupling_darkState :
    let H : Matrix (Fin 2) (Fin 2) ℂ := 0
    let W : Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ 1
    let v : Fin 2 → ℂ := ![1, -1]
    H.IsHermitian ∧ (∀ i j, W i j ≠ 0) ∧ v ≠ 0 ∧ H *ᵥ v = 0 ∧
      Wᴴ *ᵥ v = 0 ∧ (leadRetardedArg H W 0 0).det = 0 := by
  intro H W v
  have hW : ∀ i j, Wᴴ i j = 1 := fun _ _ ↦ star_one ℂ
  have hWW : ∀ i j, (W * Wᴴ) i j = 2 := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, hW, hW]
    norm_num [W]
  refine ⟨Matrix.isHermitian_zero, fun _ _ ↦ one_ne_zero, ?_, Matrix.zero_mulVec _, ?_, ?_⟩
  · intro hv
    have h := congrFun hv 0
    norm_num [v] at h
  · ext i
    change ∑ j, Wᴴ i j * v j = 0
    simp only [Fin.sum_univ_two, hW]
    norm_num [v]
  · have hA : leadRetardedArg H W 0 0 = (Complex.I / 2) • (W * Wᴴ) := by
      simp only [leadRetardedArg, retardedArg, H]
      simp
    rw [hA, Matrix.det_fin_two]
    simp only [Matrix.smul_apply, hWW, sub_self]

/-- Unit widths on both sides of a single channel are positive semidefinite, yet using
the arbitrary Green matrix `2` in the Caroli formula gives transmission four. -/
theorem singleChannel_arbitraryGreen_transmission_four :
    let Γ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let G : Matrix (Fin 1) (Fin 1) ℂ := 2
    Γ.PosSemidef ∧ transmission Γ Γ G = 4 ∧ 1 < transmissionReal Γ Γ G := by
  dsimp only
  have h : transmission (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 2 = 4 := by
    norm_num [transmission, Matrix.trace, Matrix.ofNat_apply]
  exact ⟨Matrix.PosSemidef.one, h, by norm_num [transmissionReal, h]⟩

end SKEFTHawking.NEGF
