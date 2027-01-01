import SKEFTHawking.LayeredTransmission
import SKEFTHawking.L3StationaryNozzle

/-!
# The phonon wave equation in one space dimension

The phonon equation of a steady flow with density `ρ`, sound speed `c`, velocity `v` and channel
width `W` is `∂_μ (F^{μν} ∂_ν π) = 0` with `F = W (ρ/c²) (1, v; v, v² - c²)`, the matrix
`GalileanPressure.fluid`. The covariant wave equation of the 1+1 acoustic metric has instead the
matrix `M = -(1/c) (1, v; v, v² - c²)`, `GalileanPressure.metric`. The two are related by
`F = -Z M` with `Z = W ρ / c`, and the factor `Z` stands inside the derivative.

## Main results

* `stationary_iff_eom`: the fields at which the second variation of the pressure functional is
  stationary are the solutions of `∂_μ (F^{μν} ∂_ν π) = 0`.
* `densitized_inverse_conformal`, `exists_metric_iff`: in 1+1 dimensions `√|g| g⁻¹` does not see a
  conformal factor, and no metric gives `F` up to a constant `K` unless `K = Z`.
* `mover_solves`, `mover_fluid`: the covariant equation has one-way waves of every shape, and the
  fluid operator on such a wave is `σ Z'` times the derivative of the shape.
* `same_solutions_iff`: the two equations have the same solutions exactly when `Z` is constant.
  `transonic_control` is a counterexample with a sonic point and nonzero current.
* `plane_weight`, `plane_wave`: with the plane-symmetric 3+1 acoustic metric the covariant equation
  is the fluid equation at constant width.
* `tendsto_transmission`: the transmitted flux fraction of a smooth profile on a finite interval
  `[a, b]` tends to `4 Z_a Z_b / (Z_a + Z_b)²` as the frequency tends to zero.
  `tendsto_transmission_density` is the case of equal density and width, and
  `transmission_eq_one_of_const` the case of constant `Z`. Neither end is a horizon.

## Scope

The background is static and the fluid ideal: no dispersion, no damping, one longitudinal channel.
The scattering statements use the travel time as coordinate, where a regular horizon lies at
infinity, so the profile is cut at a finite distance from it and the limit in which the cut tends to
the horizon is not taken. The change of coordinates from the moving fluid is
not formalised. `horizon_conformal` records that the place where `g_tt` vanishes does not depend on
the conformal factor.

## Sources

* W. G. Unruh, Phys. Rev. Lett. 46, 1351 (1981).
* C. Barceló, S. Liberati and M. Visser, Living Rev. Relativity 8, 12 (2005), gr-qc/0505065,
  section 2.11.2, on one space dimension.
* P. R. Anderson, A. Fabbri, R. Balbinot and coauthors, arXiv:1404.3224, eq. (36), for the form of
  the transmission at constant density and velocity, with the horizon at infinite travel time.
* P. R. Anderson, A. Fabbri and R. Balbinot, arXiv:1501.01953.

These are cited from the project issue and from memory; the proofs do not rely on them. The
matrices, the second variation at a point and the matching formula are in `GalileanPressure`.
The mover equations and the solution at zero frequency are in `LayeredTransmission`. No novelty is
claimed.
-/

noncomputable section

namespace SKEFTHawking.PhononWaveEquation

open AcousticMetric GalileanPressure Matrix MeasureTheory Filter Topology

/-! ## The equation from the pressure functional -/

section Action

open scoped ContDiff

/-- Time derivative of a field on the plane with coordinates `(t, x)`. -/
def dt (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (1, 0)

/-- Space derivative of a field on the plane with coordinates `(t, x)`. -/
def dx (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (0, 1)

/-- The quadratic Lagrangian at the point `x`: half the second variation of the pressure `W P` in
the direction of a phase with time derivative `a` and space derivative `b`. -/
def quadLagrangian (P W μ v : ℝ → ℝ) (x a b : ℝ) : ℝ :=
  deriv (deriv fun s ↦ W x * P (shifted (μ x) (v x) a b s)) 0 / 2

/-- The change of the action with Lagrangian `L` from `f` to `f + s η`. -/
def actionChange (L : ℝ → ℝ → ℝ → ℝ) (f η : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ z, (L z.2 (dt f z + s * dt η z) (dx f z + s * dx η z) - L z.2 (dt f z) (dx f z))

/-- A function on the plane as a field on `Spacetime1D`. -/
def onSpacetime (f : ℝ × ℝ → ℝ) (p : Spacetime1D) : ℝ := f (p.t, p.x)

private theorem partialT_onSpacetime {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (p : Spacetime1D) : partialT (onSpacetime f) p = dt f (p.t, p.x) := by
  have h : HasDerivAt (fun t : ℝ ↦ (t, p.x)) ((1 : ℝ), (0 : ℝ)) p.t :=
    (hasDerivAt_id' p.t).prodMk (hasDerivAt_const _ _)
  exact ((hf (p.t, p.x)).hasFDerivAt.comp_hasDerivAt p.t h).deriv

private theorem partialX_onSpacetime {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (p : Spacetime1D) : partialX (onSpacetime f) p = dx f (p.t, p.x) := by
  have h : HasDerivAt (fun x : ℝ ↦ (p.t, x)) ((0 : ℝ), (1 : ℝ)) p.x :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' p.x)
  exact ((hf (p.t, p.x)).hasFDerivAt.comp_hasDerivAt p.x h).deriv

private theorem contDiff_dir {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (w : ℝ × ℝ) : ContDiff ℝ 1 fun z ↦ fderiv ℝ f z w :=
  (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

/-- Integration by parts against a smooth function with compact support. -/
private theorem parts {J η : ℝ × ℝ → ℝ} (hJ : ContDiff ℝ 1 J) (hη : ContDiff ℝ ∞ η)
    (hs : HasCompactSupport η) (w : ℝ × ℝ) :
    ∫ z, J z * fderiv ℝ η z w = -∫ z, fderiv ℝ J z w * η z := by
  have hη₁ : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  have h₁ : Continuous fun z ↦ fderiv ℝ J z w :=
    (hJ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₂ : Continuous fun z ↦ fderiv ℝ η z w :=
    (hη₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs' : HasCompactSupport fun z ↦ fderiv ℝ η z w := hs.fderiv_apply ℝ w
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((h₁.mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((hJ.continuous.mul h₂).integrable_of_hasCompactSupport hs'.mul_left)
    ((hJ.continuous.mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left)
    (fun z _ ↦ hJ.differentiable one_ne_zero z) fun z _ ↦ hη₁.differentiable one_ne_zero z

private theorem quadratic_deriv (a b : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * a + s ^ 2 * b) a 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const a).fun_add
    (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const b)
  simpa using h

variable {P W μ ρ c v : ℝ → ℝ}

/-- The quadratic Lagrangian is the quadratic form of `GalileanPressure.fluid`, by
`GalileanPressure.second_variation`. -/
theorem quadLagrangian_eq {x : ℝ} (hd : ∀ᶠ u in 𝓝 (μ x), DifferentiableAt ℝ P u)
    (hρ : HasDerivAt P (ρ x) (μ x)) (hc : HasDerivAt (deriv P) (ρ x / c x ^ 2) (μ x))
    (a b : ℝ) :
    quadLagrangian P W μ v x a b =
      W x * (ρ x / c x ^ 2 * (a + v x * b) ^ 2 - ρ x * b ^ 2) / 2 := by
  rw [quadLagrangian, (second_variation hd hρ hc (W x) (v x) a b).deriv]
  simp [fluid]
  ring

/-- **The phonon equation from the pressure.** Let the pressure satisfy `P' = ρ` and
`P'' = ρ / c²` at the background chemical potential. A twice continuously differentiable phase `f`
is a stationary point of the second variation of `∫ W P`, for all smooth variations of compact
support, exactly when `∂_μ (F^{μν} ∂_ν f) = 0` everywhere, with `F = W (ρ/c²) (1, v; v, v² - c²)`.
The term of first order in the phase is not treated here. In a steady flow with constant current it
is a total derivative and vanishes for variations of compact support.

`GalileanPressure.control_jet` provides a pressure and a background with nonconstant `ρ / c` that
satisfy the hypotheses. -/
theorem stationary_iff_eom (hd : ∀ x, ∀ᶠ u in 𝓝 (μ x), DifferentiableAt ℝ P u)
    (hρ : ∀ x, HasDerivAt P (ρ x) (μ x))
    (hc : ∀ x, HasDerivAt (deriv P) (ρ x / c x ^ 2) (μ x)) (hc₀ : ∀ x, 0 < c x)
    (dW : ContDiff ℝ 1 W) (dρ : ContDiff ℝ 1 ρ) (dc : ContDiff ℝ 1 c) (dv : ContDiff ℝ 1 v)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (∀ η : ℝ × ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      deriv (actionChange (quadLagrangian P W μ v) f η) 0 = 0) ↔
    ∀ p, eomOperator (fun x ↦ fluid (W x) (ρ x) (c x) (v x)) (onSpacetime f) p = 0 := by
  -- the two fluxes
  let A : ℝ → ℝ := fun x ↦ W x * (ρ x / c x ^ 2)
  let J₀ : ℝ × ℝ → ℝ := fun z ↦ A z.2 * (dt f z + v z.2 * dx f z)
  let J₁ : ℝ × ℝ → ℝ := fun z ↦ v z.2 * J₀ z - W z.2 * ρ z.2 * dx f z
  have dA : ContDiff ℝ 1 A := dW.mul (dρ.div (dc.pow 2) fun x ↦ (pow_pos (hc₀ x) 2).ne')
  have h₁ : ContDiff ℝ 1 (dt f) := contDiff_dir hf _
  have h₂ : ContDiff ℝ 1 (dx f) := contDiff_dir hf _
  have dJ₀ : ContDiff ℝ 1 J₀ := by
    exact (dA.comp contDiff_snd).mul (h₁.add ((dv.comp contDiff_snd).mul h₂))
  have dJ₁ : ContDiff ℝ 1 J₁ := by
    exact ((dv.comp contDiff_snd).mul dJ₀).sub
      (((dW.comp contDiff_snd).mul (dρ.comp contDiff_snd)).mul h₂)
  let D : ℝ × ℝ → ℝ := fun z ↦ dt J₀ z + dx J₁ z
  have hD : Continuous D := by
    exact ((dJ₀.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((dJ₁.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hop (p : Spacetime1D) :
      eomOperator (fun x ↦ fluid (W x) (ρ x) (c x) (v x)) (onSpacetime f) p = D (p.t, p.x) := by
    have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
    have e₀ : (fun q : Spacetime1D ↦ fluid (W q.x) (ρ q.x) (c q.x) (v q.x) 0 0 *
        partialT (onSpacetime f) q + fluid (W q.x) (ρ q.x) (c q.x) (v q.x) 0 1 *
        partialX (onSpacetime f) q) = onSpacetime J₀ := by
      funext q
      rw [partialT_onSpacetime hdf, partialX_onSpacetime hdf]
      simp [fluid, onSpacetime, J₀, A]
      ring
    have e₁ : (fun q : Spacetime1D ↦ fluid (W q.x) (ρ q.x) (c q.x) (v q.x) 1 0 *
        partialT (onSpacetime f) q + fluid (W q.x) (ρ q.x) (c q.x) (v q.x) 1 1 *
        partialX (onSpacetime f) q) = onSpacetime J₁ := by
      funext q
      rw [partialT_onSpacetime hdf, partialX_onSpacetime hdf]
      simp [fluid, onSpacetime, J₁, J₀, A]
      ring
    simp only [eomOperator, e₀, e₁]
    rw [partialT_onSpacetime (dJ₀.differentiable one_ne_zero),
      partialX_onSpacetime (dJ₁.differentiable one_ne_zero)]
  -- the first variation
  have hvar (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
      deriv (actionChange (quadLagrangian P W μ v) f η) 0 = -∫ z, η z * D z := by
    have hη₁ : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
    have c₁ : Continuous (dt η) :=
      (hη₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have c₂ : Continuous (dx η) :=
      (hη₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have s₁ : HasCompactSupport (dt η) := hs.fderiv_apply ℝ _
    have s₂ : HasCompactSupport (dx η) := hs.fderiv_apply ℝ _
    have i₁ : Integrable fun z ↦ J₀ z * dt η z :=
      (dJ₀.continuous.mul c₁).integrable_of_hasCompactSupport s₁.mul_left
    have i₂ : Integrable fun z ↦ J₁ z * dx η z :=
      (dJ₁.continuous.mul c₂).integrable_of_hasCompactSupport s₂.mul_left
    let Q : ℝ × ℝ → ℝ := fun z ↦
      (A z.2 * (dt η z + v z.2 * dx η z)) / 2 * dt η z +
        (A z.2 * v z.2 * (dt η z + v z.2 * dx η z) - W z.2 * ρ z.2 * dx η z) / 2 * dx η z
    have cA : Continuous fun z : ℝ × ℝ ↦ A z.2 := dA.continuous.comp continuous_snd
    have cv : Continuous fun z : ℝ × ℝ ↦ v z.2 := dv.continuous.comp continuous_snd
    have cW : Continuous fun z : ℝ × ℝ ↦ W z.2 := dW.continuous.comp continuous_snd
    have cρ : Continuous fun z : ℝ × ℝ ↦ ρ z.2 := dρ.continuous.comp continuous_snd
    have iQ : Integrable Q := by
      refine Integrable.add ?_ ?_
      · exact (((cA.mul (c₁.add (cv.mul c₂))).div_const 2).mul
          c₁).integrable_of_hasCompactSupport s₁.mul_left
      · exact (((((cA.mul cv).mul (c₁.add (cv.mul c₂))).sub ((cW.mul cρ).mul c₂)).div_const 2).mul
          c₂).integrable_of_hasCompactSupport s₂.mul_left
    have i₃ : Integrable fun z ↦ J₀ z * dt η z + J₁ z * dx η z := i₁.add i₂
    have hS : actionChange (quadLagrangian P W μ v) f η = fun s ↦
        s * (∫ z, (J₀ z * dt η z + J₁ z * dx η z)) + s ^ 2 * ∫ z, Q z := by
      funext s
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (i₃.const_mul s) (iQ.const_mul (s ^ 2))]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [quadLagrangian_eq (hd z.2) (hρ z.2) (hc z.2), Q, J₁, J₀, A]
      ring
    have hder : HasDerivAt (actionChange (quadLagrangian P W μ v) f η)
        (∫ z, (J₀ z * dt η z + J₁ z * dx η z)) 0 := by
      rw [hS]
      exact quadratic_deriv _ _
    have p₁ := parts dJ₀ hη hs (1, 0)
    have p₂ := parts dJ₁ hη hs (0, 1)
    have j₁ : Integrable fun z ↦ dt J₀ z * η z :=
      (((dJ₀.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hη.continuous).integrable_of_hasCompactSupport hs.mul_left
    have j₂ : Integrable fun z ↦ dx J₁ z * η z :=
      (((dJ₁.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hη.continuous).integrable_of_hasCompactSupport hs.mul_left
    rw [hder.deriv, integral_add i₁ i₂]
    have e : ∫ z, η z * D z = (∫ z, dt J₀ z * η z) + ∫ z, dx J₁ z * η z := by
      rw [← integral_add j₁ j₂]
      exact integral_congr_ae (.of_forall fun z ↦ by simp only [D]; ring)
    rw [e, neg_add]
    exact congrArg₂ (· + ·) p₁ p₂
  constructor
  · intro h p
    have h₀ : ∀ᵐ z, D z = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hD.locallyIntegrable fun η hη hs ↦ ?_
      have := (hvar η hη hs).symm.trans (h η hη hs)
      simpa only [smul_eq_mul, neg_eq_zero] using this
    have h₁ : D = fun _ ↦ 0 := (hD.ae_eq_iff_eq volume continuous_const).mp h₀
    rw [hop, h₁]
  · intro h η hη hs
    have h₀ : D = fun _ ↦ 0 := funext fun z ↦ (hop ⟨z.1, z.2⟩).symm.trans (h ⟨z.1, z.2⟩)
    rw [hvar η hη hs, h₀]
    simp

end Action

/-! ## The conformal factor in 1+1 dimensions -/

/-- In two spacetime dimensions `√|det g| g⁻¹` does not change when `g` is multiplied by a positive
factor. -/
theorem densitized_inverse_conformal (g : Coeff) {k : ℝ} (hk : 0 < k) :
    √|(k • g).det| • (k • g)⁻¹ = √|g.det| • g⁻¹ := by
  have h : √|(k • g).det| = k * √|g.det| := by
    rw [det_smul, Fintype.card_fin, abs_mul, abs_of_pos (pow_pos hk 2),
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  have hk' := hk.ne'
  rw [h, inv_def, inv_def, det_smul, adjugate_smul, Fintype.card_fin, Ring.inverse_eq_inv']
  simp only [smul_smul, mul_inv, show 2 - 1 = 1 from rfl, pow_one]
  congr 1
  field_simp

/-- The covariant wave operator `√|g| □_g π = ∂_μ (√|g| g^{μν} ∂_ν π)` of a static 1+1 metric. -/
def covariantOperator (g : ℝ → Coeff) (π : Spacetime1D → ℝ) : Spacetime1D → ℝ :=
  eomOperator (fun x ↦ √|(g x).det| • (g x)⁻¹) π

/-- The covariant wave operator of a 1+1 metric does not change under a conformal factor that
depends on position. -/
theorem covariantOperator_conformal (g : ℝ → Coeff) {Ω : ℝ → ℝ} (hΩ : ∀ x, 0 < Ω x) :
    covariantOperator (fun x ↦ Ω x • g x) = covariantOperator g := by
  funext π
  simp only [covariantOperator, densitized_inverse_conformal _ (hΩ _)]

/-- For the acoustic metric, `√|g| g⁻¹` is the matrix `GalileanPressure.metric`, without `ρ`. -/
theorem densitized_acousticMetric {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (v : ℝ) :
    √|(acousticMetric v c ρ).det| • (acousticMetric v c ρ)⁻¹ = metric c v := by
  rw [inv_eq_right_inv (acousticMetric_inv_correct v c ρ hc.ne' hρ.ne'),
    acousticMetric_det v c ρ hc.ne', abs_neg, abs_of_pos (pow_pos hρ 2), Real.sqrt_sq hρ.le,
    metric_eq_inverse hρ hc]

/-- The covariant operator of the acoustic metric is `ρ` times `AcousticMetric.dAlembertian`. -/
theorem covariantOperator_acoustic (bg : FluidBackground) (π : Spacetime1D → ℝ)
    (p : Spacetime1D) :
    covariantOperator (fun x ↦ acousticMetric (bg.velocity x) (bg.soundSpeed x) (bg.density x)) π p
      = bg.density p.x * dAlembertian bg.velocity bg.soundSpeed bg.density π p := by
  have h := (bg.density_pos p.x).ne'
  simp only [covariantOperator, densitized_acousticMetric (bg.density_pos _) (bg.soundSpeed_pos _)]
  simp [dAlembertian, eomOperator, metric, h]

/-- **The factor in front of a 1+1 metric is the impedance.** At one point, some Lorentzian `2 × 2`
metric has `K √|g| g⁻¹ = -F`, with a positive number `K`, exactly when `K = Z = W ρ / c`. So one
constant `K` serves all points of a flow only if `Z` is constant. -/
theorem exists_metric_iff {W ρ c K : ℝ} (hW : 0 < W) (hρ : 0 < ρ) (hc : 0 < c) (hK : 0 < K)
    (v : ℝ) :
    (∃ g : Coeff, g.det < 0 ∧ (K * √|g.det|) • g⁻¹ = -fluid W ρ c v) ↔ K = impedance W ρ c := by
  have hZ : 0 < impedance W ρ c := div_pos (mul_pos hW hρ) hc
  constructor
  · rintro ⟨g, hg, h⟩
    have h₁ := congrArg Matrix.det h
    rw [det_smul, det_neg, det_nonsing_inv, Ring.inverse_eq_inv', fluid_det hc,
      Fintype.card_fin, mul_pow, Real.sq_sqrt (abs_nonneg _), abs_of_neg hg] at h₁
    have h₂ : K ^ 2 = impedance W ρ c ^ 2 := by
      have := hg.ne
      field_simp at h₁
      linarith
    exact (pow_left_inj₀ hK.le hZ.le two_ne_zero).mp h₂
  · rintro rfl
    refine ⟨acousticMetric v c ρ, ?_, ?_⟩
    · rw [acousticMetric_det v c ρ hc.ne']
      exact neg_lt_zero.mpr (pow_pos hρ 2)
    · rw [mul_smul, densitized_acousticMetric hρ hc, fluid_eq_weighted hc, neg_smul, neg_neg]

/-- The time component of a metric with nonzero factor `Ω` in front of the Painlevé-Gullstrand form
vanishes exactly where `v² = c²`, whatever `Ω` is. -/
theorem horizon_conformal {Ω v c ρ : ℝ} (hΩ : Ω ≠ 0) (hρ : 0 < ρ) (hc : 0 < c) :
    (Ω • acousticMetric v c ρ) 0 0 = 0 ↔ v ^ 2 = c ^ 2 := by
  have h : (Ω • acousticMetric v c ρ) 0 0 = Ω * (ρ / c * (-(c ^ 2 - v ^ 2))) := rfl
  rw [h, mul_eq_zero, or_iff_right hΩ, mul_eq_zero, or_iff_right (div_pos hρ hc).ne']
  constructor <;> intro h <;> linarith

/-! ## One-way waves and the comparison of solutions -/

section Movers

variable {W ρ c v : ℝ → ℝ} {σ : ℝ}

/-- The wave of shape `f` that moves with velocity `v + σ c`:
`π(t, x) = f (t - ∫₀ˣ dy / (v + σ c))`. It runs with the sound in the direction of increasing `x`
relative to the fluid for `σ = 1` and in the other direction for `σ = -1`. -/
def mover (v c : ℝ → ℝ) (σ : ℝ) (f : ℝ → ℝ) (p : Spacetime1D) : ℝ :=
  f (p.t - ∫ y in (0 : ℝ)..p.x, 1 / (v y + σ * c y))

private theorem mover_deriv (hv : Continuous v) (hc : Continuous c)
    (hn : ∀ x, v x + σ * c x ≠ 0) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (p : Spacetime1D) :
    HasDerivAt (fun t ↦ mover v c σ f ⟨t, p.x⟩) (mover v c σ (deriv f) p) p.t ∧
      HasDerivAt (fun x ↦ mover v c σ f ⟨p.t, x⟩)
        (mover v c σ (deriv f) p * -(1 / (v p.x + σ * c p.x))) p.x := by
  have hi : Continuous fun y ↦ 1 / (v y + σ * c y) :=
    continuous_const.div (hv.add (continuous_const.mul hc)) hn
  constructor
  · have h := (hf _).hasDerivAt.comp p.t ((hasDerivAt_id' p.t).sub_const
      (∫ y in (0 : ℝ)..p.x, 1 / (v y + σ * c y)))
    rw [mul_one] at h
    exact h
  · exact (hf _).hasDerivAt.comp p.x
      ((hi.integral_hasStrictDerivAt 0 p.x).hasDerivAt.const_sub p.t)

private theorem mover_flux (hv : Continuous v) (hc : Continuous c) (hc₀ : ∀ x, 0 < c x)
    (hσ : σ = 1 ∨ σ = -1) (hn : ∀ x, v x + σ * c x ≠ 0) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    flux (fun x ↦ metric (c x) (v x)) (mover v c σ f) 0 =
        (fun p ↦ -σ / (v p.x + σ * c p.x) * mover v c σ (deriv f) p) ∧
      flux (fun x ↦ metric (c x) (v x)) (mover v c σ f) 1 =
        fun p ↦ -σ * mover v c σ (deriv f) p := by
  have h₁ (p : Spacetime1D) : partialT (mover v c σ f) p = mover v c σ (deriv f) p :=
    (mover_deriv hv hc hn hf p).1.deriv
  have h₂ (p : Spacetime1D) :
      partialX (mover v c σ f) p = mover v c σ (deriv f) p * -(1 / (v p.x + σ * c p.x)) :=
    (mover_deriv hv hc hn hf p).2.deriv
  rcases hσ with rfl | rfl
  · have hp (x : ℝ) : v x + c x ≠ 0 := by simpa using hn x
    constructor <;> funext p <;> have hq := hp p.x <;> have hcp := (hc₀ p.x).ne' <;>
      simp only [flux, h₁, h₂, metric, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one, one_mul] <;> field_simp <;> ring
  · have hp (x : ℝ) : v x - c x ≠ 0 := by simpa [sub_eq_add_neg] using hn x
    constructor <;> funext p <;> have hq := hp p.x <;> have hcp := (hc₀ p.x).ne' <;>
      simp only [flux, h₁, h₂, metric, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one, neg_one_mul, ← sub_eq_add_neg] <;> field_simp <;> ring

private theorem mover_regular (hv : Continuous v) (hc : Continuous c) (hc₀ : ∀ x, 0 < c x)
    (hσ : σ = 1 ∨ σ = -1) (hn : ∀ x, v x + σ * c x ≠ 0) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (p : Spacetime1D) :
    Regular (fun x ↦ metric (c x) (v x)) (mover v c σ f) p := by
  obtain ⟨e₀, e₁⟩ := mover_flux hv hc hc₀ hσ hn hf
  obtain ⟨d₀, d₁⟩ := mover_deriv hv hc hn hf' p
  unfold Regular
  rw [e₀, e₁]
  exact ⟨(d₀.const_mul (-σ / (v p.x + σ * c p.x))).differentiableAt,
    (d₁.const_mul (-σ)).differentiableAt⟩

/-- **The covariant equation does not reflect.** On every background with `v + σ c ≠ 0` and for
every shape `f`, the one-way wave `mover` solves `∂_μ (M^{μν} ∂_ν π) = 0`, the wave equation of the
1+1 acoustic metric. For `σ = 1` this covers all flows with `v > -c`, also across a sonic point. -/
theorem mover_solves (hv : Continuous v) (hc : Continuous c) (hc₀ : ∀ x, 0 < c x)
    (hσ : σ = 1 ∨ σ = -1) (hn : ∀ x, v x + σ * c x ≠ 0) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (p : Spacetime1D) :
    eomOperator (fun x ↦ metric (c x) (v x)) (mover v c σ f) p = 0 := by
  obtain ⟨e₀, e₁⟩ := mover_flux hv hc hc₀ hσ hn hf
  obtain ⟨d₀, d₁⟩ := mover_deriv hv hc hn hf' p
  have e : eomOperator (fun x ↦ metric (c x) (v x)) (mover v c σ f) p =
      partialT (flux (fun x ↦ metric (c x) (v x)) (mover v c σ f) 0) p +
        partialX (flux (fun x ↦ metric (c x) (v x)) (mover v c σ f) 1) p := rfl
  have h₀ := (d₀.const_mul (-σ / (v p.x + σ * c p.x))).deriv
  have h₁ := (d₁.const_mul (-σ)).deriv
  rw [e, e₀, e₁]
  unfold partialT partialX
  rw [h₀, h₁]
  ring

/-- **The fluid equation does reflect.** The fluid operator on the same one-way wave is `σ Z'` times
the derivative of its shape, so the wave is a solution only where the impedance `Z = W ρ / c` has
zero derivative or the shape is flat. -/
theorem mover_fluid (hv : Continuous v) (hc : Continuous c) (hc₀ : ∀ x, 0 < c x)
    (hσ : σ = 1 ∨ σ = -1) (hn : ∀ x, v x + σ * c x ≠ 0) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) {p : Spacetime1D} {z : ℝ}
    (hZ : HasDerivAt (fun x ↦ impedance (W x) (ρ x) (c x)) z p.x) :
    eomOperator (fun x ↦ fluid (W x) (ρ x) (c x) (v x)) (mover v c σ f) p =
      σ * z * mover v c σ (deriv f) p := by
  rw [fluid_operator hc₀ hZ (mover_regular hv hc hc₀ hσ hn hf hf' p),
    mover_solves hv hc hc₀ hσ hn hf hf' p, (mover_flux hv hc hc₀ hσ hn hf).2]
  ring

/-- A constant factor comes out of the operator, on every function. -/
private theorem eomOperator_smul (A : ℝ → Coeff) (k : ℝ) (π : Spacetime1D → ℝ) (p : Spacetime1D) :
    eomOperator (fun x ↦ k • A x) π p = k * eomOperator A π p := by
  have h (i : Fin 2) : (fun q : Spacetime1D ↦ (k • A q.x) i 0 * partialT π q +
      (k • A q.x) i 1 * partialX π q) =
      fun q ↦ k * (A q.x i 0 * partialT π q + A q.x i 1 * partialX π q) := by
    funext q
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [eomOperator, h]
  unfold partialT partialX
  rw [deriv_const_mul_field, deriv_const_mul_field, mul_add]

/-- **When the two equations agree.** In a steady flow through a channel of width `W`, with constant
current `J = W ρ v`, continuous `v` and `c`, and differentiable impedance `Z = W ρ / c`, the
covariant wave equation of the 1+1 acoustic metric and the fluid equation have the same solutions
exactly when `Z` is constant. Here "solution" means that the operator vanishes at every point, and
no regularity of `π` is assumed. The constant current gives `v` one sign on the whole line, so one of
`v + c` and `v - c` has no zero, and the one-way wave with that velocity decides the question. A
`FluidBackground` is the case `W = 1`, and `transonic_control` is one with nonconstant `Z`. -/
theorem same_solutions_iff {J : ℝ} (hW : ∀ x, 0 < W x) (hρ : ∀ x, 0 < ρ x) (hc₀ : ∀ x, 0 < c x)
    (hJ : ∀ x, W x * ρ x * v x = J) (hv : Continuous v) (hc : Continuous c)
    (hZ : Differentiable ℝ fun x ↦ impedance (W x) (ρ x) (c x)) :
    (∀ π : Spacetime1D → ℝ, (∀ p, dAlembertian v c ρ π p = 0) ↔
      ∀ p, eomOperator (fun x ↦ fluid (W x) (ρ x) (c x) (v x)) π p = 0) ↔
    ∃ K, ∀ x, impedance (W x) (ρ x) (c x) = K := by
  have hbox (π : Spacetime1D → ℝ) (p : Spacetime1D) :
      dAlembertian v c ρ π p = 0 ↔ eomOperator (fun x ↦ metric (c x) (v x)) π p = 0 := by
    simp [dAlembertian, eomOperator, metric, (hρ p.x).ne']
  -- a direction in which the sound is never stopped
  obtain ⟨σ, hσ, hn⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x, v x + σ * c x ≠ 0 := by
    rcases le_total 0 J with h | h
    · refine ⟨1, Or.inl rfl, fun x ↦ ?_⟩
      have h₁ : 0 ≤ v x := nonneg_of_mul_nonneg_right ((hJ x).symm ▸ h) (mul_pos (hW x) (hρ x))
      have := hc₀ x
      linarith
    · refine ⟨-1, Or.inr rfl, fun x ↦ ?_⟩
      have h₁ : v x ≤ 0 := nonpos_of_mul_nonpos_right ((hJ x).symm ▸ h) (mul_pos (hW x) (hρ x))
      have := hc₀ x
      linarith
  constructor
  · intro h
    have hd : Differentiable ℝ (deriv fun y : ℝ ↦ y) := by
      simp only [deriv_id'']
      fun_prop
    have h₁ := (h (mover v c σ fun y ↦ y)).mp fun p ↦
      (hbox _ p).mpr (mover_solves hv hc hc₀ hσ hn differentiable_fun_id hd p)
    have h₂ (x : ℝ) : deriv (fun x ↦ impedance (W x) (ρ x) (c x)) x = 0 := by
      have h₃ := h₁ ⟨0, x⟩
      rw [mover_fluid hv hc hc₀ hσ hn differentiable_fun_id hd (hZ x).hasDerivAt] at h₃
      have hσ₀ : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      simpa [mover, hσ₀] using h₃
    exact ⟨_, fun x ↦ is_const_of_deriv_eq_zero hZ h₂ x 0⟩
  · rintro ⟨K, hK⟩ π
    have hK₀ : K ≠ 0 := by
      rw [← hK 0]
      exact (div_pos (mul_pos (hW 0) (hρ 0)) (hc₀ 0)).ne'
    refine forall_congr' fun p ↦ ?_
    simp only [fluid_eq_weighted (hc₀ _), hK]
    rw [hbox, eomOperator_smul, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hK₀)]

/-- A flow with a sonic point: `c = 1`, `v = exp x`, `ρ = exp (-x)`, mass current `1`. -/
def transonic : FluidBackground where
  velocity := Real.exp
  soundSpeed _ := 1
  density x := Real.exp (-x)
  massCurrent := 1
  continuity x := by rw [← Real.exp_add]; simp
  soundSpeed_pos _ := one_pos
  density_pos x := Real.exp_pos _

/-- A wave that runs downstream through the sonic point of `transonic`. -/
def downstream (p : Spacetime1D) : ℝ := p.t - p.x + Real.log (1 + Real.exp p.x)

/-- **Counterexample.** The flow `transonic` has `v = c` at `x = 0` and nonzero mass current. The
field `downstream` solves the covariant equation of its 1+1 acoustic metric at every point, and the
fluid operator on it is `-exp (-x)`, which vanishes nowhere. -/
theorem transonic_control :
    transonic.velocity 0 = transonic.soundSpeed 0 ∧
    (∀ x, transonic.velocity x + 1 * transonic.soundSpeed x ≠ 0) ∧
    ∀ p, dAlembertian transonic.velocity transonic.soundSpeed transonic.density downstream p = 0 ∧
      eomOperator (fun x ↦ fluid 1 (transonic.density x) (transonic.soundSpeed x)
        (transonic.velocity x)) downstream p = -Real.exp (-p.x) := by
  have hT (q : Spacetime1D) : partialT downstream q = 1 :=
    (((hasDerivAt_id' q.t).sub_const q.x).add_const (Real.log (1 + Real.exp q.x))).deriv
  have hX (q : Spacetime1D) : partialX downstream q = -(1 / (1 + Real.exp q.x)) := by
    have hp : 0 < 1 + Real.exp q.x := by positivity
    have h := ((hasDerivAt_id' q.x).const_sub q.t).add
      (((Real.hasDerivAt_exp q.x).const_add 1).log hp.ne')
    refine h.deriv.trans ?_
    field_simp
    ring
  refine ⟨by simp [transonic], fun x ↦ ?_, fun p ↦ ⟨?_, ?_⟩⟩
  · have := Real.exp_pos x
    simp only [transonic]
    positivity
  · have e (q : Spacetime1D) : -Real.exp q.x / 1 * 1 + (1 ^ 2 - Real.exp q.x ^ 2) / 1 *
        -(1 / (1 + Real.exp q.x)) = -1 := by
      have hp : 0 < 1 + Real.exp q.x := by positivity
      field_simp
      ring
    simp only [dAlembertian, transonic, hT, hX, e]
    simp [partialT, partialX]
  · have e (q : Spacetime1D) : 1 * (Real.exp (-q.x) / 1 ^ 2) * Real.exp q.x * 1 +
        1 * (Real.exp (-q.x) / 1 ^ 2 * Real.exp q.x ^ 2 - Real.exp (-q.x)) *
          -(1 / (1 + Real.exp q.x)) = Real.exp (-q.x) := by
      have hp : 0 < 1 + Real.exp q.x := by positivity
      field_simp
      ring
    simp only [eomOperator, fluid, transonic, hT, hX, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, e]
    have h : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-p.x)) p.x := by
      simpa using (hasDerivAt_neg p.x).exp
    simp [partialT, partialX, h.deriv]

end Movers

/-! ## The plane-symmetric 3+1 metric -/

section Plane

open L3StationaryNozzle

/-- **The 3+1 metric carries the weight.** For the 3+1 acoustic metric
`(ρ/c) [-(c² - v²) dt² - 2 v dt dx + dx² + dy² + dz²]` one has `√|g| = ρ²/c`, and `√|g| g⁻¹` has the
longitudinal block `-F` with `F` the fluid matrix at unit width, and `ρ` in the transverse
directions. -/
theorem plane_weight {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (v : ℝ) :
    √|(liftMetric v c (ρ / c)).det| = ρ ^ 2 / c ∧
    √|(liftMetric v c (ρ / c)).det| • (liftMetric v c (ρ / c))⁻¹ =
      fromBlocks (-fluid 1 ρ c v) 0 0 (ρ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have h : √|(liftMetric v c (ρ / c)).det| = ρ ^ 2 / c := by
    rw [lift_det v c _ hc.ne', show -c ^ 2 * (ρ / c) ^ 4 = -(ρ ^ 2 / c) ^ 2 by field_simp,
      abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]
  refine ⟨h, ?_⟩
  rw [h, inv_eq_right_inv (lift_inverse v c (ρ / c) hc.ne' (div_pos hρ hc).ne'), liftInverse,
    div_mul_cancel₀ _ hc.ne', fromBlocks_smul, smul_zero, smul_smul]
  congr 1
  · rw [fluid_eq_weighted hc, metric_eq_inverse hρ hc, neg_smul, neg_neg, smul_smul, impedance]
    congr 1
    ring
  · congr 1
    field_simp

/-- The covariant wave operator `√|g| □_g φ` of the 3+1 acoustic metric of a flow that depends only
on the longitudinal coordinate. -/
def planeOperator (v c ρ : ℝ → ℝ) (φ : (Axis → ℝ) → ℝ) (q : Axis → ℝ) : ℝ :=
  ∑ i, coordPartial (fun r ↦ ∑ j,
    (√|(liftMetric (v (r axialAxis)) (c (r axialAxis)) (ρ (r axialAxis) / c (r axialAxis))).det| •
      (liftMetric (v (r axialAxis)) (c (r axialAxis)) (ρ (r axialAxis) / c (r axialAxis)))⁻¹) i j *
        coordPartial φ r j) q i

/-- **The positive statement.** On a field that depends only on `(t, x)`, the covariant wave
operator of the plane-symmetric 3+1 acoustic metric is minus the fluid operator at constant width,
for every density and sound speed profile. So the phonon equation of a plane-symmetric fluid is the
3+1 covariant wave equation. A channel of varying width is not covered. -/
theorem plane_wave {ρ c : ℝ → ℝ} (hρ : ∀ x, 0 < ρ x) (hc : ∀ x, 0 < c x) (v : ℝ → ℝ)
    (π : Spacetime1D → ℝ) (q : Axis → ℝ) :
    planeOperator v c ρ (fun r ↦ π ⟨r timeAxis, r axialAxis⟩) q =
      -eomOperator (fun x ↦ fluid 1 (ρ x) (c x) (v x)) π ⟨q timeAxis, q axialAxis⟩ := by
  simp only [planeOperator, (plane_weight (hρ _) (hc _) _).2]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, add_zero, zero_add]
  have h₀ (r : Axis → ℝ) : coordPartial (fun r ↦ π ⟨r timeAxis, r axialAxis⟩) r (.inl 0) =
      partialT π ⟨r timeAxis, r axialAxis⟩ := by
    simp [coordPartial, partialT, timeAxis, axialAxis, Function.update]
  have h₁ (r : Axis → ℝ) : coordPartial (fun r ↦ π ⟨r timeAxis, r axialAxis⟩) r (.inl 1) =
      partialX π ⟨r timeAxis, r axialAxis⟩ := by
    simp [coordPartial, partialX, timeAxis, axialAxis, Function.update]
  have h₂ (r : Axis → ℝ) (i : Fin 2) :
      coordPartial (fun r ↦ π ⟨r timeAxis, r axialAxis⟩) r (.inr i) = 0 := by
    simp [coordPartial, timeAxis, axialAxis, Function.update]
  simp only [h₀, h₁, h₂, mul_zero, add_zero]
  have h₃ (i : Fin 2) : coordPartial (fun _ : Axis → ℝ ↦ (0 : ℝ)) q (.inr i) = 0 := by
    simp [coordPartial]
  have h₄ (G : Spacetime1D → ℝ) : deriv (fun s ↦ -G ⟨s, q axialAxis⟩) (q timeAxis) =
      -deriv (fun s ↦ G ⟨s, q axialAxis⟩) (q timeAxis) := deriv.fun_neg
  have h₅ (G : Spacetime1D → ℝ) : deriv (fun s ↦ -G ⟨q timeAxis, s⟩) (q axialAxis) =
      -deriv (fun s ↦ G ⟨q timeAxis, s⟩) (q axialAxis) := deriv.fun_neg
  have h₆ (i : Fin 2) : (fun r : Axis → ℝ ↦
      (-fluid 1 (ρ (r axialAxis)) (c (r axialAxis)) (v (r axialAxis))) i 0 *
          partialT π ⟨r timeAxis, r axialAxis⟩ +
        (-fluid 1 (ρ (r axialAxis)) (c (r axialAxis)) (v (r axialAxis))) i 1 *
          partialX π ⟨r timeAxis, r axialAxis⟩) =
      fun r ↦ -flux (fun x ↦ fluid 1 (ρ x) (c x) (v x)) π i ⟨r timeAxis, r axialAxis⟩ := by
    funext r
    simp only [flux, Matrix.neg_apply]
    ring
  rw [h₃, h₃, h₆, h₆]
  have h₇ : coordPartial (fun r ↦ -flux (fun x ↦ fluid 1 (ρ x) (c x) (v x)) π 0
      ⟨r timeAxis, r axialAxis⟩) q (.inl 0) =
      -partialT (flux (fun x ↦ fluid 1 (ρ x) (c x) (v x)) π 0) ⟨q timeAxis, q axialAxis⟩ := by
    rw [partialT, ← h₄]
    simp [coordPartial, timeAxis, axialAxis, Function.update]
  have h₈ : coordPartial (fun r ↦ -flux (fun x ↦ fluid 1 (ρ x) (c x) (v x)) π 1
      ⟨r timeAxis, r axialAxis⟩) q (.inl 1) =
      -partialX (flux (fun x ↦ fluid 1 (ρ x) (c x) (v x)) π 1) ⟨q timeAxis, q axialAxis⟩ := by
    rw [partialX, ← h₅]
    simp [coordPartial, timeAxis, axialAxis, Function.update]
  rw [h₇, h₈, add_zero, add_zero, ← neg_add]
  rfl

end Plane

/-! ## Transmission at low frequency -/

section Transmission

open LayeredTransmission Set

variable {Z Z' : ℝ → ℝ} {a b : ℝ}

/-- With constant impedance, in particular for the covariant 1+1 equation, where the weight is `1`,
everything is transmitted at every frequency. -/
theorem transmission_eq_one_of_const {K ω : ℝ} (hab : a ≤ b) (hK : 0 < K) {A B : ℝ → ℂ}
    (h : IsMovers (fun _ ↦ K) (fun _ ↦ 0) ω a b A B) (hB : B b = 0) (hA : A a ≠ 0) :
    ‖A b‖ ^ 2 / ‖A a‖ ^ 2 = 1 := by
  refine le_antisymm ?_ ?_
  · have hf := movers_flux h (right_mem_Icc.mpr hab)
    rw [hB, norm_zero] at hf
    rw [div_le_one (pow_pos (norm_pos_iff.mpr hA) 2)]
    nlinarith [sq_nonneg ‖B a‖]
  · simpa using sech_sq_le_movers hab (fun _ _ ↦ hK)
      (fun x _ ↦ hasDerivWithinAt_const x _ K) continuousOn_const h hB hA

/-- The amplitude entering at `a` differs from its zero-frequency value by `O(ω)`. -/
private theorem amplitude_bound (hab : a ≤ b) (hZ : ∀ x ∈ Icc a b, 0 < Z x)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Z (Z' x) (Icc a b) x)
    (hc : ContinuousOn Z' (Icc a b)) :
    ∃ C : ℝ, ∀ (ω : ℝ) (A B : ℝ → ℂ), IsMovers Z Z' ω a b A B → B b = 0 → ω ≠ 0 →
      ‖2 * A a - ((√(Z a) / √(Z b) + √(Z b) / √(Z a) : ℝ) : ℂ) * A b‖ ≤ |ω| * C * ‖A b‖ := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hZc : ContinuousOn Z (Icc a b) := fun x hx ↦ (hd x hx).continuousWithinAt
  have hm : ContinuousOn (fun x ↦ |Z' x / Z x|) (Icc a b) :=
    (hc.div hZc fun x hx ↦ (hZ x hx).ne').abs
  have hsqrt : ContinuousOn (fun x ↦ √(Z x)) (Icc a b) := hZc.sqrt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsqrt
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsqrt.inv₀ fun x hx ↦ (Real.sqrt_pos.mpr (hZ x hx)).ne')
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM a ha)
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans (hN a ha)
  set E := Real.cosh ((∫ x in a..b, |Z' x / Z x|) / 2) with hE
  have hE₀ : 0 < E := Real.cosh_pos _
  refine ⟨(M * N + N * M) * (2 * E) * (b - a), fun ω A B h hB hω ↦ ?_⟩
  -- a bound on the movers that does not depend on the frequency
  have hbd : ∀ x ∈ Icc a b, ‖A x‖ ≤ E * ‖A b‖ ∧ ‖B x‖ ≤ E * ‖A b‖ := by
    intro x hx
    have hAx : ‖A x‖ ≤ E * ‖A b‖ := by
      by_cases h₀ : A x = 0
      · rw [h₀, norm_zero]
        positivity
      have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1
      have h₁ := sech_sq_le_movers (ω := ω) hx.2 (fun y hy ↦ hZ y (hsub hy))
        (fun y hy ↦ (hd y (hsub hy)).mono hsub) (hc.mono hsub)
        (fun y hy ↦ ⟨(h y (hsub hy)).1.mono hsub, (h y (hsub hy)).2.mono hsub⟩) hB h₀
      have h₂ : ∫ y in x..b, |Z' y / Z y| ≤ ∫ y in a..b, |Z' y / Z y| := by
        refine intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
          (.of_forall fun _ ↦ abs_nonneg _) ?_
        exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
      have h₃ : 0 ≤ ∫ y in x..b, |Z' y / Z y| :=
        intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ abs_nonneg _
      have h₄ : Real.cosh ((∫ y in x..b, |Z' y / Z y|) / 2) ≤ E := by
        rw [hE, Real.cosh_le_cosh, abs_of_nonneg (by positivity),
          abs_of_nonneg (by linarith)]
        linarith
      have h₅ := Real.cosh_pos ((∫ y in x..b, |Z' y / Z y|) / 2)
      have hp : 0 < ‖A x‖ := norm_pos_iff.mpr h₀
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow] at h₁
      have h₆ := (pow_le_pow_iff_left₀ hp.le (by positivity) two_ne_zero).mp h₁
      nlinarith [norm_nonneg (A b)]
    refine ⟨hAx, le_trans ?_ hAx⟩
    have hf := movers_flux h hx
    have hf' := movers_flux h hb
    rw [hB, norm_zero] at hf'
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (by nlinarith [sq_nonneg ‖A b‖])
  have hsum : ∀ x ∈ Icc a b, ‖A x - B x‖ ≤ 2 * E * ‖A b‖ ∧ ‖A x + B x‖ ≤ 2 * E * ‖A b‖ := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := hbd x hx
    exact ⟨(norm_sub_le _ _).trans (by linarith), (norm_add_le _ _).trans (by linarith)⟩
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have hI := Complex.I_ne_zero
  have hq : ∀ x ∈ Icc a b, (√(Z x) : ℂ) ≠ 0 := fun x hx ↦ by
    exact_mod_cast (Real.sqrt_pos.mpr (hZ x hx)).ne'
  have e : ∀ x ∈ Icc a b, (Z x : ℂ) = (√(Z x) : ℂ) ^ 2 := fun x hx ↦ by
    exact_mod_cast (Real.sq_sqrt (hZ x hx).le).symm
  have hMc : ∀ x ∈ Icc a b, ‖(√(Z x) : ℂ)‖ ≤ M := fun x hx ↦ by
    rw [Complex.norm_real]
    exact hM x hx
  have hNc : ∀ x ∈ Icc a b, ‖(√(Z x) : ℂ)⁻¹‖ ≤ N := fun x hx ↦ by
    rw [← Complex.ofReal_inv, Complex.norm_real]
    exact hN x hx
  have hAb := norm_nonneg (A b)
  -- the field and the current change by `O(ω)`
  have hf : ‖(A b + B b) / (√(Z b) : ℂ) - (A a + B a) / (√(Z a) : ℂ)‖ ≤
      |ω| * (N * (2 * E * ‖A b‖)) * ‖b - a‖ := by
    refine (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x ↦ (A x + B x) / (√(Z x) : ℂ))
      (f' := fun x ↦ Complex.I * ω * ((√(Z x) : ℂ)⁻¹ * (A x - B x))) (fun x hx ↦ ?_)
      (fun x hx ↦ ?_) ha hb
    · convert (wave_of_isMovers hZ hd h hx).1 using 1
      have := hq x hx
      rw [e x hx]
      field_simp
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have h₁ := (hsum x hx).1
      have h₂ := hNc x hx
      gcongr
  have hg : ‖(√(Z b) : ℂ) * (A b - B b) - (√(Z a) : ℂ) * (A a - B a)‖ ≤
      |ω| * (M * (2 * E * ‖A b‖)) * ‖b - a‖ := by
    refine (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x ↦ (√(Z x) : ℂ) * (A x - B x))
      (f' := fun x ↦ Complex.I * ω * ((√(Z x) : ℂ) * (A x + B x))) (fun x hx ↦ ?_)
      (fun x hx ↦ ?_) ha hb
    · have h₁ := (wave_of_isMovers hZ hd h hx).2.const_mul (Complex.I * (ω : ℂ))⁻¹
      have hne : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero hI hωc
      convert h₁ using 1
      · funext y
        rw [inv_mul_cancel_left₀ hne]
      · have := hq x hx
        rw [e x hx]
        field_simp
        linear_combination (A x + B x) * Complex.I_sq
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have h₁ := (hsum x hx).2
      have h₂ := hMc x hx
      gcongr
  rw [hB, add_zero] at hf
  rw [hB, sub_zero] at hg
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at hf hg
  have hqa := hq a ha
  have hqb := hq b hb
  have key : 2 * A a - ((√(Z a) / √(Z b) + √(Z b) / √(Z a) : ℝ) : ℂ) * A b =
      -((√(Z a) : ℂ) * (A b / (√(Z b) : ℂ) - (A a + B a) / (√(Z a) : ℂ))) -
        (√(Z a) : ℂ)⁻¹ * ((√(Z b) : ℂ) * A b - (√(Z a) : ℂ) * (A a - B a)) := by
    push_cast
    field_simp
    ring
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_mul]
  have h₁ := mul_le_mul (hMc a ha) hf (norm_nonneg _) hM₀
  have h₂ := mul_le_mul (hNc a ha) hg (norm_nonneg _) hN₀
  calc _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

/-- **Zero-frequency limit of the transmission.** Let the impedance `Z` be positive and continuously
differentiable on `[a, b]`. For each frequency `ω ≠ 0` take any solution with an incoming wave at
`a` and none at `b`. The transmitted flux fraction tends to `4 Z_a Z_b / (Z_a + Z_b)²` as `ω → 0`.
In the limit the field and the current are both conserved, and this is the value obtained by
matching them (`GalileanPressure.matching_flux`). Solutions exist at every frequency by
`LayeredTransmission.exists_movers`. The interval is finite: no limit of infinite travel time is
taken. -/
theorem tendsto_transmission (hab : a ≤ b) (hZ : ∀ x ∈ Icc a b, 0 < Z x)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Z (Z' x) (Icc a b) x)
    (hc : ContinuousOn Z' (Icc a b)) {A B : ℝ → ℝ → ℂ}
    (h : ∀ ω ≠ 0, IsMovers Z Z' ω a b (A ω) (B ω) ∧ B ω b = 0 ∧ A ω a ≠ 0) :
    Tendsto (fun ω ↦ ‖A ω b‖ ^ 2 / ‖A ω a‖ ^ 2) (𝓝[≠] 0) (𝓝 (transmission (Z a) (Z b))) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  obtain ⟨C, hC⟩ := amplitude_bound hab hZ hd hc
  have hqa := Real.sqrt_pos.mpr (hZ a ha)
  have hqb := Real.sqrt_pos.mpr (hZ b hb)
  set m := √(Z a) / √(Z b) + √(Z b) / √(Z a) with hm
  have hm₀ : 0 < m := by positivity
  have hAb : ∀ ω ≠ 0, 0 < ‖A ω b‖ := by
    intro ω hω
    obtain ⟨h₁, h₂, h₃⟩ := h ω hω
    have h₄ := sech_sq_le_movers hab hZ hd hc h₁ h₂ h₃
    rw [norm_pos_iff]
    intro h₀
    rw [h₀, norm_zero, zero_pow two_ne_zero, zero_div] at h₄
    have := Real.cosh_pos ((∫ x in a..b, |Z' x / Z x|) / 2)
    exact absurd h₄ (not_le.mpr (by positivity))
  have hr : Tendsto (fun ω ↦ 2 * (‖A ω a‖ / ‖A ω b‖)) (𝓝[≠] 0) (𝓝 m) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h₀ : Tendsto (fun ω : ℝ ↦ |ω| * C) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun ω : ℝ ↦ |ω| * C := by fun_prop
      have h₁ := this.tendsto 0
      rw [abs_zero, zero_mul] at h₁
      exact h₁.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ h₀
    filter_upwards [self_mem_nhdsWithin] with ω hω
    obtain ⟨h₁, h₂, -⟩ := h ω hω
    have hp := hAb ω hω
    have h₄ := (abs_norm_sub_norm_le _ _).trans (hC ω _ _ h₁ h₂ hω)
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hm₀.le]
      at h₄
    rw [Real.dist_eq, show 2 * (‖A ω a‖ / ‖A ω b‖) - m =
      (2 * ‖A ω a‖ - m * ‖A ω b‖) / ‖A ω b‖ by field_simp, abs_div, abs_of_pos hp,
      div_le_iff₀ hp]
    exact h₄
  have hlim := ((hr.div_const 2).pow 2).inv₀ (by positivity)
  have e : ((m / 2) ^ 2)⁻¹ = transmission (Z a) (Z b) := by
    have e₁ := Real.sq_sqrt (hZ a ha).le
    have e₂ := Real.sq_sqrt (hZ b hb).le
    unfold transmission
    rw [hm, ← e₁, ← e₂, Real.sqrt_sq hqa.le, Real.sqrt_sq hqb.le]
    field_simp
    norm_num
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hp := hAb ω hω
  have hp' : 0 < ‖A ω a‖ := norm_pos_iff.mpr (h ω hω).2.2
  field_simp

/-- **Constant density.** For a channel of fixed width `W` and uniform density `d` in which only the
sound speed changes, from the value `u` at `a` to `c_R` at `b`, the zero-frequency limit of the
transmission is `4 c_R u / (c_R + u)²`. The limit has the form of eq. (36) of Anderson et al.,
arXiv:1404.3224, where `u` is the constant flow speed and the horizon is at infinite travel time.
Here the interval is finite, so `a` is not a horizon, and the limit in which `a` tends to the
horizon is not taken. A nozzle has neither fixed width nor uniform density. -/
theorem tendsto_transmission_density {W d u cR : ℝ} {c c' : ℝ → ℝ} (hab : a ≤ b) (hW : 0 < W)
    (hd₀ : 0 < d) (hc₀ : ∀ x ∈ Icc a b, 0 < c x)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt c (c' x) (Icc a b) x)
    (hc : ContinuousOn c' (Icc a b)) (hu : c a = u) (hR : c b = cR) {A B : ℝ → ℝ → ℂ}
    (h : ∀ ω ≠ 0, IsMovers (fun x ↦ impedance W d (c x)) (fun x ↦ -(W * d * c' x) / c x ^ 2) ω a b
      (A ω) (B ω) ∧ B ω b = 0 ∧ A ω a ≠ 0) :
    Tendsto (fun ω ↦ ‖A ω b‖ ^ 2 / ‖A ω a‖ ^ 2) (𝓝[≠] 0) (𝓝 (4 * cR * u / (cR + u) ^ 2)) := by
  have hcc : ContinuousOn c (Icc a b) := fun x hx ↦ (hd x hx).continuousWithinAt
  have h₁ := tendsto_transmission (Z := fun x ↦ impedance W d (c x))
    (Z' := fun x ↦ -(W * d * c' x) / c x ^ 2) hab
    (fun x hx ↦ div_pos (mul_pos hW hd₀) (hc₀ x hx)) (fun x hx ↦ ?_)
    (((continuousOn_const.mul hc).neg).div (hcc.pow 2) fun x hx ↦ (pow_pos (hc₀ x hx) 2).ne') h
  · convert h₁ using 2
    have hu₀ : 0 < u := hu ▸ hc₀ a (left_mem_Icc.mpr hab)
    have hR₀ : 0 < cR := hR ▸ hc₀ b (right_mem_Icc.mpr hab)
    simp only [hu, hR, transmission, impedance]
    field_simp
  · convert (hasDerivWithinAt_const x (Icc a b) (W * d)).div (hd x hx) (hc₀ x hx).ne' using 1
    · rfl
    · rw [zero_mul, zero_sub]

/-- **Steady flow.** If the current `J = W ρ v` is the same at both ends and the flow is sonic at
the first one, the step value depends only on `r = v_R c_R / c_H²`: it is `4 r / (1 + r)²`. Widths
and densities enter only through the current. -/
theorem steady_transmission {W₁ ρ₁ c₁ W₂ ρ₂ v₂ c₂ : ℝ} (hW₁ : 0 < W₁) (hρ₁ : 0 < ρ₁)
    (hc₁ : 0 < c₁) (hW₂ : 0 < W₂) (hρ₂ : 0 < ρ₂) (hc₂ : 0 < c₂)
    (hJ : W₁ * ρ₁ * c₁ = W₂ * ρ₂ * v₂) :
    transmission (impedance W₁ ρ₁ c₁) (impedance W₂ ρ₂ c₂) =
      4 * (v₂ * c₂ / c₁ ^ 2) / (1 + v₂ * c₂ / c₁ ^ 2) ^ 2 := by
  have hv₂ : 0 < v₂ := by
    have h : 0 < W₂ * ρ₂ * v₂ := hJ ▸ by positivity
    exact pos_of_mul_pos_right h (by positivity)
  have h : impedance W₁ ρ₁ c₁ = v₂ * c₂ / c₁ ^ 2 * impedance W₂ ρ₂ c₂ := by
    unfold impedance
    field_simp
    linear_combination hJ
  have hZ : 0 < impedance W₂ ρ₂ c₂ := div_pos (mul_pos hW₂ hρ₂) hc₂
  rw [h, transmission]
  have hr : 0 < v₂ * c₂ / c₁ ^ 2 := by positivity
  generalize v₂ * c₂ / c₁ ^ 2 = r at hr
  field_simp
  ring

end Transmission

end SKEFTHawking.PhononWaveEquation
