import SKEFTHawking.Spin4CurvatureProbes
import SKEFTHawking.Spin4PairedAxes

/-!
# The commuting actions on the four plus six source axes

Use the real vector and the two chiral adjoint blocks of the specific
source action. A map commuting with all four derivatives must be scalar
on each block. Consequently a faithful commuting action on these same
real axes is abelian, and a commuting skew generator vanishes. This
calculation does not identify the source axes as internal matter
degrees of freedom. The doubled vector control has a nonzero
commuting skew map.
-/

namespace SKEFTHawking.ADW.Spin4VectorCarrier
open Spin10.Exterior Matrix
noncomputable section

variable {J : Matrix Axis Axis ℝ} {a b c : Axis}

def ScalarColumn (J : Matrix Axis Axis ℝ) (a : Axis) (z : ℝ) : Prop :=
  ∀ i, J i a = if i = a then z else 0

theorem shared_scalar (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : Commute (planeRotation a b) J) (k : Commute (planeRotation a c) J) :
    ScalarColumn J a (J a a) := by
  intro i
  split
  · subst i; rfl
  · rename_i hi
    by_cases hb : i = b
    · subst i; exact off_plane hac k hi hbc
    · exact off_plane hab h hi hb

theorem ScalarColumn.next {z : ℝ} (h : ScalarColumn J a z)
    (hab : a ≠ b) (hc : Commute (planeRotation a b) J) : ScalarColumn J b z := by
  intro i
  have he := congrFun (congrFun hc.eq i) a
  by_cases ha : i = a
  · subst i
    simpa [planeRotation, sub_mul, mul_sub, hab, hab.symm, h b] using he.symm
  by_cases hb : i = b
  · subst i
    simpa [planeRotation, sub_mul, mul_sub, hab, hab.symm, h a] using he.symm
  simpa [planeRotation, sub_mul, mul_sub, hab, ha, hb] using he.symm

theorem swap_rotation (h : Commute (planeRotation a b) J) :
    Commute (planeRotation b a) J := by
  rw [show planeRotation b a = -planeRotation a b by rw [planeRotation, planeRotation, neg_sub]]
  exact h.neg_left

theorem triple_scalar (e : Fin 3 ↪ Axis)
    (h : Commute (planeRotation (e 1) (e 2)) J)
    (k : Commute (planeRotation (e 2) (e 0)) J) :
    ∃ z, ∀ i, ScalarColumn J (e i) z := by
  have ha := shared_scalar (by simp : e 2 ≠ e 1) (by simp : e 2 ≠ e 0)
    (by simp) (swap_rotation h) k
  refine ⟨J (e 2) (e 2), fun i ↦ ?_⟩
  fin_cases i
  · exact ha.next (by simp) k
  · exact ha.next (by simp) (swap_rotation h)
  · exact ha

/-- Recover the unit-axis planes by differences of left and right rotations. -/
theorem vector_scalar (e : Fin 4 ↪ Axis) (h : ∀ r, Commute (generator e r) J) :
    ∃ z, ∀ i, ScalarColumn J (e i) z := by
  have hp : Commute (planeRotation (e 0) (e 1)) J := by
    have hh := ((h .rightI).sub_left (h .leftI)).smul_left (1/2 : ℝ)
    rw [show (1/2 : ℝ) • (generator e .rightI - generator e .leftI) =
        planeRotation (e 0) (e 1) by rw [generator_rightI, generator_leftI]; module] at hh
    exact hh
  have hq : Commute (planeRotation (e 0) (e 2)) J := by
    have hh := ((h .rightJ).sub_left (h .leftJ)).smul_left (1/2 : ℝ)
    rw [show (1/2 : ℝ) • (generator e .rightJ - generator e .leftJ) =
        planeRotation (e 0) (e 2) by rw [generator_rightJ, generator_leftJ]; module] at hh
    exact hh
  have hr : Commute (planeRotation (e 2) (e 3)) J := by
    have hh := h Turn.rightI
    rw [generator_rightI] at hh
    simpa using hp.sub_left hh
  have h0 := shared_scalar (by simp : e 0 ≠ e 1) (by simp : e 0 ≠ e 2) (by simp) hp hq
  refine ⟨J (e 0) (e 0), fun i ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h0.next (by simp) hp
  · exact h0.next (by simp) hq
  · exact (h0.next (by simp : e 0 ≠ e 2) hq).next (by simp) hr

/-- Commutation on the ten real axes, before applying the exterior representation. -/
def SourceCommutant (π : AxisOrder) (J : Matrix Axis Axis ℝ) : Prop :=
  ∀ r, Commute (combinedGenerator (vectorAxes π) (adjointRotation π) r) J

/-- The complement has a left triple and a right triple, separated by the
vector projection and the opposite chiral products. -/
theorem SourceCommutant.blocks {π : AxisOrder} (hc : SourceCommutant π J) :
    (∃ z, ∀ i, ScalarColumn J (vectorAxes π i) z) ∧
    (∃ z, ∀ i, ScalarColumn J (leftIndex π i) z) ∧
    (∃ z, ∀ i, ScalarColumn J (rightIndex π i) z) := by
  have h := adjoint_supported π
  have hop := opposite_of_readout π _ h (left_rotation π) (right_rotation π)
  have hv := commute_vector_of_combined _ _ h hop J hc
  have ha (r : Turn) : Commute ((-1/2 : ℝ) • adjointRotation π r) J := by
    apply Commute.smul_left
    simpa only [combinedGenerator, add_sub_cancel_left] using (hc r).sub_left (hv r)
  let L : Fin 3 ↪ Axis := ⟨leftIndex π, by intro i j; simp [leftIndex]⟩
  let R : Fin 3 ↪ Axis := ⟨rightIndex π, by intro i j; simp [rightIndex]⟩
  refine ⟨vector_scalar _ hv, triple_scalar L ?_ ?_, triple_scalar R ?_ ?_⟩
  · simpa [adjointRotation, smul_smul, L] using! ha .leftI
  · simpa [adjointRotation, smul_smul, L] using! ha .leftJ
  · simpa [adjointRotation, smul_smul, R] using! ha .rightI
  · simpa [adjointRotation, smul_smul, R] using! ha .rightJ

theorem SourceCommutant.diagonal {π : AxisOrder} (hc : SourceCommutant π J)
    (a : Axis) : ∃ z, ScalarColumn J a z := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := hc.blocks
  obtain ⟨i,rfl⟩ := π.surjective a
  rcases i with i|(i|i)
  · exact ⟨_, hu i⟩
  · exact ⟨_, hv i⟩
  · exact ⟨_, hw i⟩

theorem SourceCommutant.abelian {π : AxisOrder} {K : Matrix Axis Axis ℝ}
    (hj : SourceCommutant π J) (hk : SourceCommutant π K) : Commute J K := by
  show J * K = K * J
  ext i j
  obtain ⟨u,hu⟩ := hj.diagonal j
  obtain ⟨v,hv⟩ := hk.diagonal j
  unfold ScalarColumn at hu hv
  simp [Matrix.mul_apply, hu, hv, mul_ite, mul_comm]

theorem source_skew_zero {π : AxisOrder} (h : SourceCommutant π J)
    (hs : ∀ i j, J i j = -J j i) : J = 0 := by
  ext i j
  obtain ⟨z,hz⟩ := h.diagonal j
  by_cases hi : i = j
  · subst i
    simp only [Matrix.zero_apply]
    linarith [hs j j]
  · rw [hz, if_neg hi, Matrix.zero_apply]

theorem source_commutative_of_injective {G : Type*} [Group G] {π : AxisOrder}
    (ρ : G →* Matrix Axis Axis ℝ) (faithful : Function.Injective ρ)
    (h : ∀ g, SourceCommutant π (ρ g)) (g k : G) : Commute g k := by
  show g * k = k * g
  apply faithful
  rw [map_mul, map_mul]
  exact ((h g).abelian (h k)).eq

/-- Identifying two rotating copies gives a different commutant. -/
theorem paired_control :
    ∃ J : Matrix Axis Axis ℝ, J ≠ 0 ∧ (∀ i j, J i j = -J j i) ∧
      ∀ r, Commute (doubled r 1) J := by
  refine ⟨polarization, ?_, polarization_skew, doubled_commutes⟩
  intro h
  have hsq := polarization_sq
  rw [h, zero_mul] at hsq
  exact one_ne_zero (neg_eq_zero.mp hsq.symm)

end
end SKEFTHawking.ADW.Spin4VectorCarrier
