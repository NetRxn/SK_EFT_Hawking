import SKEFTHawking.FaultTolerance.LocalStochastic

/-! # Local stochastic noise from bounded groups

The joint failure bound is an input at the group level. Locations in the same group
may fail together, so we budget a rate of at most `p ^ b` for groups of size at most `b`.
-/

set_option autoImplicit false

namespace SKEFTHawking.FaultTolerance

open MeasureTheory
open scoped ENNReal

/-- If every fine failure implies failure of its group and at most `b` locations map to
each group, a grouped local stochastic bound at rate `q ≤ p ^ b` gives rate `p ≤ 1`
for the fine events. No independence is required. The same argument covers the empty
set of locations and the endpoint rates `p = 0` and `p = 1`. -/
theorem LocalStoch.of_bounded_fibers {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {grouped : κ → Set Ω} {fine : ι → Set Ω} {p q : ℝ≥0∞} {b : ℕ}
    (h : LocalStoch μ grouped q) (f : ι → κ)
    (hf : ∀ j, {i | f i = j}.encard ≤ b) (hfail : ∀ i, fine i ⊆ grouped (f i))
    (hp : p ≤ 1) (hq : q ≤ p ^ b) : LocalStoch μ fine p := by
  classical
  intro R
  have hcard : R.card ≤ b * (R.image f).card := by
    refine Finset.card_le_mul_card_image R b fun j _ ↦ ?_
    have hsub : (↑(R.filter fun i ↦ f i = j) : Set ι) ⊆ {i | f i = j} :=
      fun _ hi ↦ (Finset.mem_filter.mp hi).2
    have hle := (Set.encard_le_encard hsub).trans (hf j)
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    exact_mod_cast hle
  have hsub : (⋂ i ∈ R, fine i) ⊆ ⋂ j ∈ R.image f, grouped j := by
    intro ω hω
    simp only [Set.mem_iInter] at hω ⊢
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact hfail i (hω i hi)
  calc
    μ (⋂ i ∈ R, fine i) ≤ μ (⋂ j ∈ R.image f, grouped j) := measure_mono hsub
    _ ≤ q ^ (R.image f).card := h _
    _ ≤ (p ^ b) ^ (R.image f).card := pow_le_pow_left hq _
    _ = p ^ (b * (R.image f).card) := (pow_mul _ _ _).symm
    _ ≤ p ^ R.card := pow_le_pow_right_of_le_one hp hcard

end SKEFTHawking.FaultTolerance
