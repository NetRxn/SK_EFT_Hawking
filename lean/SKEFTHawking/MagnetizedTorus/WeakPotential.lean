module

public import SKEFTHawking.MagnetizedTorus.MaxwellCurrent

/-!
# Distributional reconstruction of the azimuthal potential away from the axis

For each completed energy vector, the reconstructed coordinate potential is r√r
times the recovered scalar L² class. Its weak gradient is √r times the vector L²
class. The equalities are insensitive to the chosen representatives.
-/

@[expose] public noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace

namespace SKEFTHawking.MagnetizedTorus.WeakPotential
open MaxwellExterior MaxwellCurrent

/-- A representative of the coordinate potential on the positive meridional half-plane. -/
def potential (u : energySpace) (p : Plane) := p.1 * Real.sqrt p.1 * recover u p

private def testPotential (a : tests) (p : Plane) := p.1^2 * a.val p

private theorem pos_ae : ∀ᵐ p ∂μ, 0 < p.1 :=
  ae_restrict_mem (μ := volume) (isOpen_lt continuous_const continuous_fst).measurableSet

theorem potential_test (a : tests) : potential (ofTest a) =ᵐ[μ] fun p ↦ p.1^2 * a.val p := by
  filter_upwards [recover_test a, pos_ae] with p ha hr
  simp only [potential, ha]
  ring_nf
  rw [Real.sq_sqrt hr.le]
  ring

/-- Euclidean representation of a meridional coordinate direction. -/
def vec (d : Plane) : Fiber := !₂[d.1,d.2]

private theorem grad_test (a : tests) (p d : Plane) (hr : 0 < p.1) :
    Real.sqrt p.1 * ⟪MaxwellExterior.gradient a p, vec d⟫_ℝ = fderiv ℝ (testPotential a) p d := by
  have hsplit : fderiv ℝ a.val p d = d.1 * fderiv ℝ a.val p (1,0) +
      d.2 * fderiv ℝ a.val p (0,1) := by
    have hd : d.1 • ((1,0) : Plane) + d.2 • ((0,1) : Plane) = d := by ext <;> simp
    calc
      _ = fderiv ℝ a.val p (d.1 • ((1,0) : Plane) + d.2 • ((0,1) : Plane)) := congrArg _ hd.symm
      _ = _ := by rw [map_add, map_smul, map_smul]; rfl
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).mul
    (a.property.1.differentiable (by decide) p).hasFDerivAt).fderiv
  change _ = fderiv ℝ ((fun x : Plane ↦ x.1 ^ 2) * a.val) p d
  rw [h]
  simp [MaxwellExterior.gradient, vec, PiLp.inner_apply, Fin.sum_univ_two, hsplit]
  ring_nf
  rw [Real.sq_sqrt hr.le]
  ring

private def dtest (ψ : tests) (d : Plane) (p : Plane) := fderiv ℝ ψ.val p d

private theorem dcont (ψ : tests) (d : Plane) : Continuous (dtest ψ d) :=
  (ψ.property.1.continuous_fderiv (by decide)).clm_apply continuous_const

private def leftWeight (ψ : tests) (d : Plane) (p : Plane) := p.1 * Real.sqrt p.1 * dtest ψ d p
private def rightWeight (ψ : tests) (d : Plane) (p : Plane) : Fiber := (Real.sqrt p.1 * ψ.val p) • vec d

private theorem leftMem (ψ : tests) (d : Plane) : MemLp (leftWeight ψ d) 2 μ :=
  ((continuous_fst.mul continuous_fst.sqrt).mul (dcont ψ d)).memLp_of_hasCompactSupport
    (HasCompactSupport.mul_left (ψ.property.2.fderiv_apply ℝ d))

private theorem rightMem (ψ : tests) (d : Plane) : MemLp (rightWeight ψ d) 2 μ :=
  ((continuous_fst.sqrt.mul ψ.property.1.continuous).smul continuous_const).memLp_of_hasCompactSupport
    (HasCompactSupport.smul_right (HasCompactSupport.mul_left ψ.property.2))

/-- Both distributional test pairings are integrable on the open half-plane. -/
theorem pairings_integrable (u : energySpace) (ψ : tests) (d : Plane) :
    Integrable (fun p ↦ potential u p * fderiv ℝ ψ.val p d) μ ∧
      Integrable (fun p ↦ Real.sqrt p.1 * ⟪u.val p, vec d⟫_ℝ * ψ.val p) μ := by
  constructor
  · apply (L2.integrable_inner (𝕜 := ℝ) ((leftMem ψ d).toLp _) (recover u)).congr
    filter_upwards [(leftMem ψ d).coeFn_toLp] with p hp
    rw [hp]
    simp only [Real.inner_apply, potential, leftWeight, dtest]
    ring
  · apply (L2.integrable_inner (𝕜 := ℝ) ((rightMem ψ d).toLp _) u.val).congr
    filter_upwards [(rightMem ψ d).coeFn_toLp] with p hp
    rw [hp, rightWeight, real_inner_smul_left, real_inner_comm (vec d)]
    ring

private theorem ibp (a ψ : tests) (d : Plane) (hs : tsupport ψ.val ⊆ halfPlane) :
    ∫ p, testPotential a p * dtest ψ d p ∂μ = -∫ p, fderiv ℝ (testPotential a) p d * ψ.val p ∂μ := by
  have hc : ContDiff ℝ 1 (testPotential a) := (contDiff_fst.pow 2).mul a.property.1
  have hdc : Continuous (fun p ↦ fderiv ℝ (testPotential a) p d) :=
    (hc.continuous_fderiv (by decide)).clm_apply continuous_const
  have h1 := (hdc.mul ψ.property.1.continuous).integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.mul_left ψ.property.2)
  have h2 := (hc.continuous.mul (dcont ψ d)).integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.mul_left (ψ.property.2.fderiv_apply ℝ d))
  have h3 := (hc.continuous.mul ψ.property.1.continuous).integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.mul_left ψ.property.2)
  unfold μ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by
    simp [dtest, fderiv_of_notMem_tsupport ℝ (fun h ↦ hp (hs h))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hs h))])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun p _ ↦ hc.differentiable (by decide) p) (fun p _ ↦ ψ.property.1.differentiable (by decide) p)

/-- Against every compact interior C¹ test, the reconstructed potential has the
stored magnetic gradient, with the physical √r weight restored, in every direction. -/
theorem weak_derivative (u : energySpace) (ψ : tests) (d : Plane) (hs : tsupport ψ.val ⊆ halfPlane) :
    ∫ p, potential u p * fderiv ℝ ψ.val p d ∂μ =
      -∫ p, Real.sqrt p.1 * ⟪u.val p, vec d⟫_ℝ * ψ.val p ∂μ := by
  let L : energySpace →L[ℝ] ℝ := (innerSL ℝ ((leftMem ψ d).toLp _)).comp recover
  let R : energySpace →L[ℝ] ℝ := (innerSL ℝ ((rightMem ψ d).toLp _)).comp energySpace.subtypeL
  have hl (v : energySpace) : L v = ∫ p, potential v p * fderiv ℝ ψ.val p d ∂μ := by
    apply integral_congr_ae
    filter_upwards [(leftMem ψ d).coeFn_toLp] with p hp
    change ⟪((leftMem ψ d).toLp _) p, (recover v) p⟫_ℝ = _
    rw [hp]
    simp only [Real.inner_apply, potential, leftWeight, dtest]
    ring
  have hr (v : energySpace) : R v = ∫ p, Real.sqrt p.1 * ⟪v.val p, vec d⟫_ℝ * ψ.val p ∂μ := by
    apply integral_congr_ae
    filter_upwards [(rightMem ψ d).coeFn_toLp] with p hp
    change ⟪((rightMem ψ d).toLp _) p, v.val p⟫_ℝ = _
    rw [hp, rightWeight, real_inner_smul_left, real_inner_comm (vec d)]
    ring
  rw [← hl, ← hr]
  apply dense_tests.induction_on (p := fun v ↦ L v = -R v) u (isClosed_eq L.continuous R.continuous.neg)
  intro a
  rw [hl, hr]
  calc
    _ = ∫ p, testPotential a p * dtest ψ d p ∂μ := integral_congr_ae
      ((potential_test a).mono (fun p hp ↦ congrArg (· * dtest ψ d p) hp))
    _ = _ := ibp a ψ d hs
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [testMap_ae a, pos_ae] with p hg hp
      change _ = Real.sqrt p.1 * ⟪testMap a p, vec d⟫_ℝ * ψ.val p
      rw [hg, grad_test a p d hp]

end SKEFTHawking.MagnetizedTorus.WeakPotential
