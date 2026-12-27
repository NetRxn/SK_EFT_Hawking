import SKEFTHawking.CoulombRelativeBound

/-!
# The nuclear attraction as a one-body potential

The molecular Coulomb potential is the electron repulsion plus `Σ_i v(x_i)`, where
`v(r) = -Σ_p Z_p/|r - R_p|` (`nuclearPotential`). On the domain of the closed kinetic operator its
expectation splits the same way (`re_inner_potential_eq_add`).

## Inputs (proved elsewhere)

* `coulomb_isRelBounded`: the domain of the closed kinetic operator lies in the domain of the
  Coulomb potential, for every choice of nuclei. Applied to one unit charge at `R` and to no nuclei,
  it gives the integrability of `|ψ|²/|x_i - R|` (`integrable_inv_electronPos`).

lean_dft (hyllios, Apache-2.0) has the nuclear pairing for spinless states
(`DFT/Continuum/Coulomb/DensityPairing.lean`). This file is not a port of it.
-/

namespace SKEFTHawking.DFT
open MeasureTheory QuantumMechanics
open QuantumMechanics.SpaceDHilbertSpace

section
variable {N : ℕ} (m : ℝ) (hm : 0 < m)

/-- The potential energy of one electron at `r` in the field of the nuclei. -/
noncomputable def nuclearPotential (nuclei : Finset (Space 3 × ℝ)) (r : Space 3) : ℝ :=
  -∑ p ∈ nuclei, p.2 / ‖r - p.1‖

/-- The Coulomb potential is the one-body nuclear part plus the electron repulsion. -/
lemma molecularCoulombPotential_eq_add (nuclei : Finset (Space 3 × ℝ)) (x : Space (3 * N)) :
    molecularCoulombPotential nuclei x
      = ∑ i, nuclearPotential nuclei (electronPos x i) + molecularCoulombPotential ∅ x := by
  simp [molecularCoulombPotential, nuclearPotential, Finset.sum_neg_distrib]

lemma measurable_nuclearPotential (nuclei : Finset (Space 3 × ℝ)) :
    Measurable (nuclearPotential nuclei) :=
  (Finset.measurable_sum _ fun _ _ =>
    measurable_const.fun_div (continuous_id.sub continuous_const).norm.measurable).neg

section Multiplication
variable {d : ℕ} (V : Space d → ℝ) (ψ : (mulOperator volume (Complex.ofReal ∘ V)).domain)

lemma mulOperator_inner_ae :
    (fun x => (inner ℂ ((ψ : SpaceDHilbertSpace d) x)
        (mulOperator volume (Complex.ofReal ∘ V) ψ x) : ℂ))
      =ᵐ[volume] fun x => ((‖(ψ : SpaceDHilbertSpace d) x‖ ^ 2 * V x : ℝ) : ℂ) := by
  filter_upwards [mulOperator_apply_ae ψ] with x hx
  have key : ∀ (z : ℂ) (r : ℝ), (inner ℂ z ((r : ℂ) * z) : ℂ) = ((‖z‖ ^ 2 * r : ℝ) : ℂ) := by
    intro z r
    rw [← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    exact mul_comm _ _
  rw [hx]
  exact key _ _

/-- For `ψ` in the domain of multiplication by `V`, the function `|ψ|² V` is integrable. -/
lemma integrable_norm_sq_mul :
    Integrable fun x => ‖(ψ : SpaceDHilbertSpace d) x‖ ^ 2 * V x := by
  have h := (L2.integrable_inner (𝕜 := ℂ) (ψ : SpaceDHilbertSpace d)
    (mulOperator volume (Complex.ofReal ∘ V) ψ)).congr (mulOperator_inner_ae V ψ)
  exact h.re

/-- The expectation of multiplication by `V` is `∫ |ψ|² V`. -/
lemma re_inner_mulOperator :
    (inner ℂ (ψ : SpaceDHilbertSpace d) (mulOperator volume (Complex.ofReal ∘ V) ψ)).re
      = ∫ x, ‖(ψ : SpaceDHilbertSpace d) x‖ ^ 2 * V x := by
  have h : (inner ℂ (ψ : SpaceDHilbertSpace d) (mulOperator volume (Complex.ofReal ∘ V) ψ) : ℂ)
      = ∫ x, ((‖(ψ : SpaceDHilbertSpace d) x‖ ^ 2 * V x : ℝ) : ℂ) :=
    (L2.inner_def _ _).trans (integral_congr_ae (mulOperator_inner_ae V ψ))
  exact (congrArg Complex.re (h.trans integral_ofReal)).trans (Complex.ofReal_re _)

end Multiplication

/-- The domain of the closed kinetic operator lies in the domain of the Coulomb potential for
any nuclei. -/
lemma mem_potential_domain (nuclei nuclei' : Finset (Space 3 × ℝ)) {ψ : SpaceDHilbertSpace (3 * N)}
    (hψ : ψ ∈ (molecularSystem N m hm nuclei').kineticOperator.closure.domain) :
    ψ ∈ (molecularSystem N m hm nuclei).potentialOperator.domain := by
  obtain ⟨a, b, -, -, -, hrel⟩ := coulomb_isRelBounded (N := N) m hm nuclei
  exact hrel.domain_le hψ

/-- `|ψ|²/|x_i - R|` is integrable for `ψ` in the domain of the closed kinetic operator. -/
theorem integrable_inv_electronPos {ψ : SpaceDHilbertSpace (3 * N)}
    (hψ : ψ ∈ (molecularSystem N m hm ∅).kineticOperator.closure.domain) (i : Fin N) (R : Space 3) :
    Integrable fun x => ‖ψ x‖ ^ 2 * (1 / ‖electronPos x i - R‖) := by
  have h1 := integrable_norm_sq_mul (molecularCoulombPotential {(R, 1)}) ⟨ψ, mem_potential_domain m hm {(R, 1)} ∅ hψ⟩
  have h0 := integrable_norm_sq_mul (molecularCoulombPotential ∅) ⟨ψ, mem_potential_domain m hm ∅ ∅ hψ⟩
  have h : Integrable fun x => ‖ψ x‖ ^ 2 * ∑ j, 1 / ‖electronPos x j - R‖ := by
    refine (h0.sub h1).congr (.of_forall fun x => ?_)
    change ‖ψ x‖ ^ 2 * molecularCoulombPotential ∅ x
      - ‖ψ x‖ ^ 2 * molecularCoulombPotential {(R, 1)} x = _
    rw [molecularCoulombPotential_eq_add {(R, 1)} x]
    simp [nuclearPotential, Finset.sum_neg_distrib]
    ring
  refine h.mono' ?_ (.of_forall fun x => ?_)
  · exact ((Lp.aestronglyMeasurable ψ).norm.pow 2).mul (measurable_const.fun_div
      (((electronPos_continuous i).sub continuous_const).norm).measurable).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun j => 1 / ‖electronPos x j - R‖) (fun j _ => by positivity) (Finset.mem_univ i))
      (by positivity)

/-- `|ψ|² v(x_i)` is integrable for the nuclear potential `v`. -/
theorem integrable_nuclearPotential (nuclei : Finset (Space 3 × ℝ)) {ψ : SpaceDHilbertSpace (3 * N)}
    (hψ : ψ ∈ (molecularSystem N m hm ∅).kineticOperator.closure.domain) (i : Fin N) :
    Integrable fun x => ‖ψ x‖ ^ 2 * nuclearPotential nuclei (electronPos x i) := by
  have h := integrable_finsetSum nuclei fun p _ =>
    (integrable_inv_electronPos m hm hψ i p.1).const_mul (-p.2)
  refine h.congr (.of_forall fun x => ?_)
  simp only [nuclearPotential, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The nuclei change the potential energy by the expectation of `Σ_i v(x_i)`. -/
theorem re_inner_potential_eq_add (nuclei : Finset (Space 3 × ℝ)) {ψ : SpaceDHilbertSpace (3 * N)}
    (hψ : ψ ∈ (molecularSystem N m hm ∅).kineticOperator.closure.domain) :
    (inner ℂ ψ ((molecularSystem N m hm nuclei).potentialOperator
        ⟨ψ, mem_potential_domain m hm nuclei ∅ hψ⟩)).re
      = (inner ℂ ψ ((molecularSystem N m hm ∅).potentialOperator
          ⟨ψ, mem_potential_domain m hm ∅ ∅ hψ⟩)).re
        + ∑ i, ∫ x, ‖ψ x‖ ^ 2 * nuclearPotential nuclei (electronPos x i) := by
  have h0 := integrable_norm_sq_mul (molecularCoulombPotential ∅) ⟨ψ, mem_potential_domain m hm ∅ ∅ hψ⟩
  have h1 := re_inner_mulOperator (molecularCoulombPotential nuclei) ⟨ψ, mem_potential_domain m hm nuclei ∅ hψ⟩
  have h2 := re_inner_mulOperator (molecularCoulombPotential ∅) ⟨ψ, mem_potential_domain m hm ∅ ∅ hψ⟩
  refine h1.trans (Eq.trans ?_ (congrArg₂ (· + ·) h2.symm rfl))
  rw [← integral_finsetSum _ fun i _ => integrable_nuclearPotential m hm nuclei hψ i,
    ← integral_add h0 (integrable_finsetSum _ fun i _ => integrable_nuclearPotential m hm nuclei hψ i)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change ‖ψ x‖ ^ 2 * molecularCoulombPotential nuclei x
    = ‖ψ x‖ ^ 2 * molecularCoulombPotential ∅ x + _
  rw [molecularCoulombPotential_eq_add nuclei x, ← Finset.mul_sum]
  ring

end
end SKEFTHawking.DFT
