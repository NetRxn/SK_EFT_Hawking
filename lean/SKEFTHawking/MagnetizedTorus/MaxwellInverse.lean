module

public import SKEFTHawking.MagnetizedTorus.MaxwellAxis

/-!
# Conditional inverse for the static azimuthal Maxwell form

The completion, its admissible dense core and the bounded extension of the weighted form
are inputs. A uniform lower bound on the metric coefficient yields coercivity in the
reference magnetic energy norm. Lax–Milgram then supplies a solution for every continuous
load. This result does not construct the completion or the extension.
-/

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace SKEFTHawking.MagnetizedTorus.MaxwellInverse

/-- Unweighted polarized energy density in meridional Lebesgue measure for the
azimuthal covector components `r²a` and `r²v`. Used only at positive radii. -/
def referencePair (a v : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  MaxwellAxis.gradientPair (MaxwellAxis.potential a) (MaxwellAxis.potential v) p.1 p.2 / p.1

/-- The integral in the core hypothesis uses exactly the polarized physical density. -/
theorem weighted_referencePair (k a v : MaxwellAxis.Field) (p : ℝ × ℝ) :
    k p.1 p.2 * referencePair a v p = MaxwellAxis.original k a v p.1 p.2 := by
  unfold referencePair MaxwellAxis.original
  ring

private theorem self_nonneg (a : ℝ → ℝ → ℝ) (p : ℝ × ℝ) (hr : 0 < p.1) :
    0 ≤ referencePair a a p := by
  exact div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) hr.le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {B : H →L[ℝ] H →L[ℝ] ℝ} {Ω : Set (ℝ × ℝ)} {k : ℝ → ℝ → ℝ}

/-- The bounded bilinear form agrees with the full polarized Maxwell integral on
pairs of test representatives. The core and completion encode the boundary conditions.
The representatives are C¹ amplitudes on the meridional plane. -/
structure EnergyCore (B : H →L[ℝ] H →L[ℝ] ℝ) (Ω : Set (ℝ × ℝ)) (k : ℝ → ℝ → ℝ) where
  core : Set H
  dense : Dense core
  representative : core → ℝ → ℝ → ℝ
  regular : ∀ u, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ representative u p.1 p.2)
  reference_integrable : ∀ u, IntegrableOn (referencePair (representative u) (representative u)) Ω
  weighted_integrable : ∀ u v,
    IntegrableOn (fun p ↦ k p.1 p.2 * referencePair (representative u) (representative v) p) Ω
  reference_eq : ∀ u : core,
    ‖(u : H)‖ ^ 2 = ∫ p in Ω, referencePair (representative u) (representative u) p
  weighted_eq : ∀ u v : core,
    B (u : H) (v : H) = ∫ p in Ω, k p.1 p.2 * referencePair (representative u) (representative v) p

/-- The lower coefficient bound controls the weighted energy on the entire completion
with the same constant as on its dense core. -/
theorem energy_lower_bound (C : EnergyCore B Ω k) {c : ℝ}
    (hr : ∀ᵐ p ∂volume.restrict Ω, 0 < p.1)
    (hk : ∀ᵐ p ∂volume.restrict Ω, c ≤ k p.1 p.2) (u : H) :
    c * ‖u‖ ^ 2 ≤ B u u := by
  apply C.dense.induction (P := fun x ↦ c * ‖x‖ ^ 2 ≤ B x x) _ _ u
  · intro x hx
    let t : C.core := ⟨x, hx⟩
    change c * ‖(t : H)‖ ^ 2 ≤ B (t : H) (t : H)
    rw [C.reference_eq t, C.weighted_eq t t, ← integral_const_mul]
    apply integral_mono_ae ((C.reference_integrable t).const_mul c) (C.weighted_integrable t t)
    filter_upwards [hr, hk] with p hpos hbound
    apply mul_le_mul_of_nonneg_right hbound
    exact self_nonneg _ p hpos
  · exact isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (B.continuous.clm_apply continuous_id)

/-- Every continuous load has exactly one weak solution if the supplied energy completion
is Hilbert and the coefficient has a positive uniform lower bound almost everywhere. -/
theorem existsUnique_of_uniform_lower_bound [CompleteSpace H] (C : EnergyCore B Ω k) {c : ℝ}
    (hc : 0 < c) (hr : ∀ᵐ p ∂volume.restrict Ω, 0 < p.1)
    (hk : ∀ᵐ p ∂volume.restrict Ω, c ≤ k p.1 p.2) (load : H →L[ℝ] ℝ) :
    ∃! u : H, ∀ v : H, B u v = load v := by
  have hB : IsCoercive B := ⟨c, hc, fun x ↦ by
    simpa [pow_two, mul_assoc] using energy_lower_bound C hr hk x⟩
  let e := hB.continuousLinearEquivOfBilin
  let f := (toDual ℝ H).symm load
  refine ⟨e.symm f, ?_, ?_⟩
  · intro v
    rw [← hB.continuousLinearEquivOfBilin_apply]
    change ⟪e (e.symm f), v⟫_ℝ = load v
    rw [e.apply_symm_apply]
    exact toDual_symm_apply
  · intro u hu
    apply e.injective
    rw [e.apply_symm_apply]
    apply Eq.symm
    apply hB.unique_continuousLinearEquivOfBilin
    intro v
    exact toDual_symm_apply.trans (hu v).symm

end SKEFTHawking.MagnetizedTorus.MaxwellInverse
