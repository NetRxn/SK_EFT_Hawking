import SKEFTHawking.QuantumCrooks.Setup
import SKEFTHawking.FiniteGibbsReset

/-! # Finite heat exchange under two energy measurements

We measure both systems in the product energy basis before and after a unitary.
Heat is positive when A gains energy. The reverse experiment starts from the same
product Gibbs state and evolves by the adjoint. The distribution records discrete
masses, summing over all transitions with a given heat, including degeneracies.
-/

noncomputable section

namespace SKEFTHawking.QuantumCrooks.FiniteTPM.Exchange

open SKEFTHawking.FinitePositiveKernel.GibbsReset

variable {a b : Type*} (EA : a → ℝ) (EB : b → ℝ) (βA βB : ℝ)

/-- Change in A's energy for an ordered pair of initial and final outcomes. -/
def heat (p : (a × b) × (a × b)) : ℝ := EA p.2.1 - EA p.1.1

variable [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
variable (U : Matrix.unitaryGroup (a × b) ℂ)

/-- Joint probability of an initial outcome and a final outcome. -/
def joint (p : (a × b) × (a × b)) : ℝ :=
  gibbsWeights EA βA p.1.1 * gibbsWeights EB βB p.1.2 * Complex.normSq (U.val p.2 p.1)

/-- The diagonal of the unitarity equation normalizes each conditional distribution. -/
private theorem column_normalized (i : a × b) :
    ∑ f, Complex.normSq (U.val f i) = 1 := by
  have h := congrArg (fun M : Matrix (a × b) (a × b) ℂ ↦ M i i)
    (Matrix.UnitaryGroup.star_mul_self U)
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.ofReal_one,
    Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply_eq] using h

variable [Nonempty a] [Nonempty b]

/-- The joint law has mass one for every unitary. -/
theorem joint_normalized : ∑ p, joint EA EB βA βB U p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [joint, ← Finset.mul_sum, column_normalized, mul_one]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, gibbsWeights_normalized, mul_one]

/-- Heat law grouped by the measured energy increment of A. -/
def distribution : WorkDistribution where
  P q := ∑ p with heat EA p = q, joint EA EB βA βB U p
  nonneg _ := Finset.sum_nonneg fun p _ ↦
    mul_nonneg (mul_nonneg (gibbsWeights_pos EA βA p.1.1).le
      (gibbsWeights_pos EB βB p.1.2).le) (Complex.normSq_nonneg _)

/-- Summing over distinct possible heat values counts every outcome pair once. -/
theorem distribution_normalized :
    ∑ q ∈ Finset.univ.image (heat (b := b) EA), (distribution EA EB βA βB U).P q = 1 := by
  refine Eq.trans (Finset.sum_fiberwise_of_maps_to (g := heat (b := b) EA)
    (fun p hp ↦ Finset.mem_image_of_mem _ hp) (joint EA EB βA βB U)) ?_
  exact joint_normalized EA EB βA βB U

/-- The discrete mass function sums to one over all real heat values. -/
theorem distribution_hasSum : HasSum (distribution EA EB βA βB U).P 1 := by
  rw [← distribution_normalized EA EB βA βB U]
  apply hasSum_sum_of_ne_finset_zero
  intro q hq
  apply Finset.sum_eq_zero
  intro p hp
  exact (hq (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)).elim

/-- Each supported transition conserves the sum of the subsystem energies. -/
def ConservesEnergy : Prop :=
  ∀ i f : a × b, U.val f i ≠ 0 → EA f.1 + EB f.2 = EA i.1 + EB i.2

omit [Nonempty a] [Nonempty b] in
/-- Pairing a forward transition with its reverse gives the heat factor on each path. -/
theorem joint_exchange (hU : ConservesEnergy EA EB U) (i f : a × b) :
    joint EA EB βA βB U (i, f) =
      Real.exp ((βA - βB) * heat EA (i, f)) * joint EA EB βA βB U⁻¹ (f, i) := by
  have hadj : Complex.normSq ((U⁻¹).val i f) = Complex.normSq (U.val f i) :=
    Complex.normSq_conj _
  simp only [joint, heat, hadj]
  by_cases h : U.val f i = 0
  · simp [h]
  have hB : EB i.2 = EA f.1 + EB f.2 - EA i.1 := by linarith [hU i f h]
  have hexp : Real.exp (-βA * EA i.1) * Real.exp (-βB * EB i.2) =
      Real.exp ((βA - βB) * (EA f.1 - EA i.1)) *
        (Real.exp (-βA * EA f.1) * Real.exp (-βB * EB f.2)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hB]
    congr 1
    ring
  unfold gibbsWeights
  rw [mul_mul_mul_comm _ (Real.exp (-βA * EA i.1)) _ (Real.exp (-βB * EB i.2)), hexp]
  ring

/-- Exchange fluctuation relation for a product Gibbs preparation and adjoint reversal. -/
theorem isCrooksRatio (hU : ConservesEnergy EA EB U) :
    IsCrooksRatio (distribution EA EB βA βB U) (distribution EA EB βA βB U⁻¹) (βA - βB) := by
  intro q
  simp only [distribution, Finset.sum_filter]
  rw [← (Equiv.prodComm (a × b) (a × b)).sum_comp
    (fun p ↦ if heat EA p = -q then joint EA EB βA βB U⁻¹ p else 0), Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i, f⟩ _
  have hrev : heat EA (f, i) = -heat EA (i, f) := (neg_sub _ _).symm
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, hrev, neg_inj]
  by_cases h : heat EA (i, f) = q
  · rw [ite_eq_left h, ite_eq_left h, joint_exchange EA EB βA βB U hU, h]
  · simp [h]

end SKEFTHawking.QuantumCrooks.FiniteTPM.Exchange
