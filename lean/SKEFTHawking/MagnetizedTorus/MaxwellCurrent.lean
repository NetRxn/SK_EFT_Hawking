module

public import SKEFTHawking.MagnetizedTorus.MaxwellExterior

/-!
# Weighted amplitude recovery and the physical azimuthal load

The half-plane Hardy estimate controls √r a by the magnetic gradient in L²(dr dz).
It recovers an almost-everywhere amplitude from the completed energy class and gives a
dual load from a meridional current density, with no compact-support assumption on the
solution. In static orthonormal variables the density per unit azimuth is 4π N exp(2m) jφ,
where m is the meridional conformal exponent and jφ includes the particle charges.
-/

@[expose] public noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace SKEFTHawking.MagnetizedTorus.MaxwellCurrent
open MaxwellExterior

private theorem half_pos : ∀ᵐ p ∂μ, 0 < p.1 :=
  ae_restrict_mem (μ := volume) (isOpen_lt continuous_const continuous_fst).measurableSet

private def flux (a : tests) (p : Plane) := p.1 ^ 2 * a.val p ^ 2

private theorem flux_c1 (a : tests) : ContDiff ℝ 1 (flux a) :=
  (contDiff_fst.pow 2).mul (a.property.1.pow 2)

private theorem flux_compact (a : tests) : HasCompactSupport (flux a) := by
  have h : HasCompactSupport (fun p => a.val p ^ 2) := by
    simp only [pow_two]
    exact HasCompactSupport.mul_left a.property.2
  exact HasCompactSupport.mul_left h

private def radialFlux (a : tests) (p : Plane) := fderiv ℝ (flux a) p (1, 0)

private theorem flux_integrable (a : tests) : Integrable (radialFlux a) μ :=
  (((flux_c1 a).continuous_fderiv (by decide)).clm_apply continuous_const).integrable_of_hasCompactSupport
    ((flux_compact a).fderiv_apply ℝ (1, 0))

private theorem flux_zero (a : tests) : ∫ p, radialFlux a p ∂μ = 0 := by
  have hm : μ = (volume.restrict (Ioi (0 : ℝ))).prod volume := by
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
    have hs : halfPlane = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
      ext p
      exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
    exact congrArg volume.restrict hs
  have hf := flux_integrable a
  rw [hm] at hf ⊢
  rw [integral_prod_symm _ hf]
  suffices h : ∀ z, (∫ r in Ioi (0 : ℝ), radialFlux a (r, z)) = 0 by simp [h]
  intro z
  let s := fun r : ℝ ↦ (r, z)
  have hs : Topology.IsClosedEmbedding s :=
    ⟨isEmbedding_prodMkLeft z, (isClosedMap_prodMk_right z).isClosed_range⟩
  have hd (r : ℝ) : deriv (flux a ∘ s) r = radialFlux a (r,z) :=
    (((flux_c1 a).differentiable (by decide) (r,z)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r z))).deriv
  simp_rw [← hd]
  have hc : ContDiff ℝ 1 (flux a ∘ s) := (flux_c1 a).comp (contDiff_id.prodMk contDiff_const)
  rw [HasCompactSupport.integral_Ioi_deriv_eq hc ((flux_compact a).comp_isClosedEmbedding hs) 0]
  simp [flux, s]

private def amp (a : tests) (p : Plane) := Real.sqrt p.1 * a.val p

private theorem amp_mem (a : tests) : MemLp (amp a) 2 μ :=
  (continuous_fst.sqrt.mul a.property.1.continuous).memLp_of_hasCompactSupport
    (HasCompactSupport.mul_left a.property.2)

private def ampMap : tests →ₗ[ℝ] Lp ℝ 2 μ where
  toFun a := (amp_mem a).toLp _
  map_add' a b := by
    apply Lp.ext
    filter_upwards [(amp_mem (a+b)).coeFn_toLp, Lp.coeFn_add ((amp_mem a).toLp _) ((amp_mem b).toLp _),
      (amp_mem a).coeFn_toLp, (amp_mem b).coeFn_toLp] with p h hab ha hb
    rw [h, hab, Pi.add_apply, ha, hb]
    exact mul_add ..
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [(amp_mem (c • a)).coeFn_toLp, Lp.coeFn_smul c ((amp_mem a).toLp _),
      (amp_mem a).coeFn_toLp] with p h hc ha
    simp only [RingHom.id_apply]
    rw [h, hc, Pi.smul_apply, ha]
    exact mul_left_comm ..

private def embedding : tests →ₗ[ℝ] energySpace :=
  testMap.codRestrict _ fun a ↦ (ofTest a).property

private theorem flux_formula (a : tests) (p : Plane) : radialFlux a p =
    2*p.1*a.val p^2 + 2*p.1^2*a.val p*fderiv ℝ a.val p (1,0) := by
  let s := fun r : ℝ ↦ (r, p.2)
  have hi := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hd := (a.property.1.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt p.1 hi
  have h1 := (((hasDerivAt_id p.1).pow 2).mul (hd.pow 2))
  have h2 := ((flux_c1 a).differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt p.1 hi
  have h := h2.unique (show HasDerivAt (flux a ∘ s) _ p.1 from h1)
  unfold radialFlux
  rw [h]
  simp [Function.comp_def]
  ring

private theorem hardy (a : tests) : ‖ampMap a‖ ≤ ‖embedding a‖ := by
  have hg := testMap_ae a
  have ha : (ampMap a : Plane → ℝ) =ᵐ[μ] amp a := (amp_mem a).coeFn_toLp
  have hi := integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) (ampMap a) (ampMap a)).add
    (flux_integrable a)) (L2.integrable_inner (𝕜 := ℝ) (testMap a) (testMap a))
    (show (fun p ↦ ⟪(ampMap a) p, (ampMap a) p⟫_ℝ + radialFlux a p) ≤ᵐ[μ]
      fun p ↦ ⟪(testMap a) p, (testMap a) p⟫_ℝ from by
        filter_upwards [hg, ha, half_pos] with p hp hv hr
        rw [hp, hv, flux_formula]
        simp only [amp, MaxwellExterior.gradient, PiLp.inner_apply, Fin.sum_univ_two,
          Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring_nf
        rw [Real.sq_sqrt hr.le]
        nlinarith [mul_nonneg hr.le (sq_nonneg (a.val p + p.1 * fderiv ℝ a.val p (1,0))),
          mul_nonneg (pow_nonneg hr.le 3) (sq_nonneg (fderiv ℝ a.val p (0,1)))])
  simp only [Pi.add_apply] at hi
  rw [integral_add (L2.integrable_inner (𝕜 := ℝ) (ampMap a) (ampMap a)) (flux_integrable a), flux_zero, add_zero,
    ← L2.inner_def, ← L2.inner_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
  exact le_of_sq_le_sq hi (norm_nonneg _)

private theorem hardy_one (a : tests) : ‖ampMap a‖ ≤ 1 * ‖embedding a‖ := by
  simpa only [one_mul] using hardy a

/-- Recovery of √r a in L² for every completed energy vector. -/
@[no_expose] def recover : energySpace →L[ℝ] Lp ℝ 2 μ := ampMap.extendOfNorm embedding

theorem recover_bound (u : energySpace) : ‖recover u‖ ≤ ‖u‖ := by
  simpa only [recover, one_mul] using (LinearMap.norm_extendOfNorm_apply_le (f := ampMap)
    (e := embedding) dense_tests 1 hardy_one u)

theorem recover_test (a : tests) : (recover (ofTest a) : Plane → ℝ) =ᵐ[μ]
    fun p ↦ Real.sqrt p.1 * a.val p := by
  have h := LinearMap.extendOfNorm_eq (f := ampMap) (e := embedding) dense_tests ⟨1, hardy_one⟩ a
  change recover (ofTest a) = ampMap a at h
  rw [h]
  exact (amp_mem a).coeFn_toLp

/-- The L² dual weight for the physical pairing ∫ J Aφ dr dz. -/
def weighted (J : Plane → ℝ) (p : Plane) := p.1 * Real.sqrt p.1 * J p

def load (J : Plane → ℝ) (hJ : MemLp (weighted J) 2 μ) : energySpace →L[ℝ] ℝ :=
  (innerSL ℝ (hJ.toLp _)).comp recover

theorem load_test (J : Plane → ℝ) (hJ : MemLp (weighted J) 2 μ) (a : tests) :
    load J hJ (ofTest a) = ∫ p, J p * (p.1^2 * a.val p) ∂μ := by
  apply integral_congr_ae
  filter_upwards [hJ.coeFn_toLp, recover_test a, half_pos] with p hj ha hr
  change ⟪(hJ.toLp _) p, (recover (ofTest a)) p⟫_ℝ = _
  rw [hj, ha]
  simp [weighted]
  ring_nf
  rw [Real.sq_sqrt hr.le]
  ring

theorem load_bound (J : Plane → ℝ) (hJ : MemLp (weighted J) 2 μ) (u : energySpace) :
    |load J hJ u| ≤ ‖hJ.toLp _‖ * ‖u‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (recover_bound u) (norm_nonneg _))

end SKEFTHawking.MagnetizedTorus.MaxwellCurrent
