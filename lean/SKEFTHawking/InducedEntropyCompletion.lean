import SKEFTHawking.ProperTimeExpansion

/-!
# Completion dependence of the induced entropy and gravitational couplings

At `d = 4`, a scalar loop with spatial dispersion `F(q) = q + q²/M²` and a sharp proper-time
cutoff `s ≥ 1/Λ²`, `Λ ≪ M`, shifts the flat-space entanglement entropy and the induced
couplings at first order in `x = (Λ/M)²`. Each quantity below is
`(Lorentz-invariant value) · (1 + δ · x)`.

**Relation to published work.** Nesterov and Solodukhin (arXiv:1007.1246, Sec. 6) already
publish, for the operator without curvature couplings and a sharp cutoff, the entropy
(Eq. (6.23)) and the induced couplings (Eqs. (6.25)–(6.27)) for general `F`, and the
statement that the balance between entropy and gravitational action fails without Lorentz
symmetry. The slopes at `v = u = u' = 0` are the first-order expansion of those formulas and
are not new. Added here are their dependence on the completion operators
`(v R⁽³⁾ + u K_ij K^ij + u' K²) Δ_x / M²`, which foliation-preserving diffeomorphisms allow,
and the finite statement `combination_invariant_iff`: no linear combination involving a
gravitational coupling is independent of the completion, because each coupling slope carries
its own free parameter with a nonzero coefficient.

**What the slopes rest on.** `gradientSlope` and `kineticSlope` are the right derivatives at
`x = 0` of the normalised proper-time integrals of `ProperTimeExpansion`
(`gradientSlope_eq_deriv`, `kineticSlope_eq_deriv`), whose heat-kernel densities are inputs.
`entropySlope` and `traceSlope` are inputs: the first rests on the conical heat-kernel trace
conjectured in the cited source, the second on its Eq. (6.25) and the first-order insertion of
`u' K² Δ_x`.

**Not covered.** The Dirac loop; the lapse-gradient coupling `b₄`, which vanishes in the
Lorentz-invariant case and has no relative slope; and operators beyond the three above.
-/

noncomputable section

namespace SKEFTHawking.InducedEntropyCompletion

/-- Entanglement entropy of the flat-space vacuum: no completion operator contributes. -/
def entropySlope : ℝ := -1

/-- Gradient coupling (`R⁽³⁾`). -/
def gradientSlope (v : ℝ) : ℝ := -3 / 8 - 9 / 2 * v

/-- Kinetic coupling (`K_ij K^ij`). -/
def kineticSlope (u : ℝ) : ℝ := -7 / 8 + 9 / 2 * u

/-- Trace coupling (`K²`). -/
def traceSlope (u' : ℝ) : ℝ := -19 / 8 - 9 / 2 * u'

open Set RegulatorShape ProperTimeExpansion InducedTensorSpeed

private theorem invMoment_sharp_one : invMoment 1 sharp = 1 := by
  rw [invMoment_sharp le_rfl]; norm_num

/-- The gradient slope is the right derivative of the gradient coefficient of the proper-time
integral, which is one at `x = 0`. -/
theorem gradientSlope_eq_deriv (v : ℝ) :
    gradCoeff sharp 2 v 0 = 1 ∧
      HasDerivWithinAt (fun x => gradCoeff sharp 2 v x) (gradientSlope v) (Ici 0) 0 := by
  have h := gradCoeff_hasDerivWithinAt (k := 2) (by norm_num) (fun t _ => sharp_nonneg t)
    (by simpa using integrableOn_pow_mul_sharp 0) (integrableOn_pow_mul_sharp _) v
  refine ⟨h.1.trans invMoment_sharp_one, h.2.congr_deriv ?_⟩
  rw [invMoment_sharp (by norm_num), momentA_two]
  unfold gradientSlope
  push_cast
  ring

/-- The kinetic slope is the right derivative of the kinetic coefficient of the proper-time
integral, which is one at `x = 0`. -/
theorem kineticSlope_eq_deriv (u : ℝ) :
    kinCoeff sharp 2 u 0 = 1 ∧
      HasDerivWithinAt (fun x => kinCoeff sharp 2 u x) (kineticSlope u) (Ici 0) 0 := by
  have h := kinCoeff_hasDerivWithinAt (k := 2) (by norm_num) (fun t _ => sharp_nonneg t)
    (by simpa using integrableOn_pow_mul_sharp 0) (integrableOn_pow_mul_sharp _) u
  refine ⟨h.1.trans invMoment_sharp_one, h.2.congr_deriv ?_⟩
  have hc := moment_combination_eq 2 (by norm_num)
  have ht : tensorSpeedCoeff 2 = 1 / 2 := tensorSpeedCoeff_two
  rw [invMoment_sharp (by norm_num)]
  rw [ht, momentA_two] at hc
  rw [momentA_two]
  unfold kineticSlope
  push_cast at hc ⊢
  linarith

/-- The difference of the two slopes is the first-order tensor speed coefficient. -/
theorem gradientSlope_sub_kineticSlope (v u : ℝ) :
    gradientSlope v - kineticSlope u = scalarCompletionCoeff 2 (v + u) := by
  rw [scalarCompletionCoeff_two]
  unfold gradientSlope kineticSlope
  ring

/-- **No completion-independent combination.** A linear combination of the four slopes is
the same for every completion exactly when it contains the entropy slope alone. -/
theorem combination_invariant_iff (aS a1 a2 a3 c : ℝ) :
    (∀ v u u' : ℝ, aS * entropySlope + a1 * gradientSlope v + a2 * kineticSlope u +
        a3 * traceSlope u' = c) ↔ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ c = -aS := by
  unfold entropySlope gradientSlope kineticSlope traceSlope
  constructor
  · intro h
    have h000 := h 0 0 0
    have h100 := h 1 0 0
    have h010 := h 0 1 0
    have h001 := h 0 0 1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩ v u u'
    ring

/-- Entropy in units of `A/4G`, with `G` read from the gradient coupling. -/
def entropyRatioGradientSlope (v : ℝ) : ℝ := entropySlope - gradientSlope v

/-- The same ratio with `G` read from the kinetic coupling. -/
def entropyRatioKineticSlope (u : ℝ) : ℝ := entropySlope - kineticSlope u

theorem entropyRatioGradientSlope_eq (v : ℝ) :
    entropyRatioGradientSlope v = -5 / 8 + 9 / 2 * v := by
  unfold entropyRatioGradientSlope entropySlope gradientSlope; ring

theorem entropyRatioKineticSlope_eq (u : ℝ) :
    entropyRatioKineticSlope u = -1 / 8 - 9 / 2 * u := by
  unfold entropyRatioKineticSlope entropySlope kineticSlope; ring

/-- Neither entropy ratio is completion independent, and each can be tuned to zero. -/
theorem entropyRatio_not_invariant :
    entropyRatioGradientSlope 0 ≠ entropyRatioGradientSlope 1 ∧
      entropyRatioKineticSlope 0 ≠ entropyRatioKineticSlope 1 ∧
      entropyRatioGradientSlope (5 / 36) = 0 ∧ entropyRatioKineticSlope (-1 / 36) = 0 := by
  simp only [entropyRatioGradientSlope_eq, entropyRatioKineticSlope_eq]; norm_num

/-- A common factor `r` in every slope leaves the invariance criterion unchanged. For a
proper-time weight with finite first and second inverse moments `m₁, m₂` the factor is
`2 m₂ / m₁`; regulators that are not functions of the proper time alone are not covered. -/
theorem combination_invariant_iff_regulated (r : ℝ) (hr : r ≠ 0) (aS a1 a2 a3 c : ℝ) :
    (∀ v u u' : ℝ, aS * (r * entropySlope) + a1 * (r * gradientSlope v) +
        a2 * (r * kineticSlope u) + a3 * (r * traceSlope u') = c) ↔
      a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ c = -(r * aS) := by
  have key := combination_invariant_iff aS a1 a2 a3 (c / r)
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := key.mp fun v u u' ↦ by
      rw [eq_div_iff hr, ← h v u u']; ring
    exact ⟨h1, h2, h3, by field_simp at h4; linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩ v u u'
    unfold entropySlope; ring

end SKEFTHawking.InducedEntropyCompletion

end
