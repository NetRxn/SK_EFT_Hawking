module

public import SKEFTHawking.MagnetizedTorus.MaxwellInverse

/-!
# Finite magnetic energy on the unbounded meridional half-plane

The test amplitudes are compactly supported C¹ functions on the whole meridional plane,
restricted to positive radii. In particular, they extend across the regular axis.
We realize the completion modulo zero energy as a closed subspace of vector-valued L²
using the normalized gradient of the covariant potential. Compact support imposes the
homogeneous condition at infinity in the energy-closure sense.
-/

@[expose] public noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace SKEFTHawking.MagnetizedTorus.MaxwellExterior

abbrev Plane := ℝ × ℝ
abbrev Fiber := EuclideanSpace ℝ (Fin 2)

def halfPlane : Set Plane := {p | 0 < p.1}

abbrev μ : Measure Plane := volume.restrict halfPlane

private theorem radius_pos : ∀ᵐ p ∂μ, 0 < p.1 :=
  ae_restrict_mem (μ := volume) (isOpen_lt continuous_const continuous_fst).measurableSet

/-- Compact C¹ amplitudes may have a nonzero value on the symmetry axis. -/
def tests : Submodule ℝ (Plane → ℝ) where
  carrier := {a | ContDiff ℝ 1 a ∧ HasCompactSupport a}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun ha hb ↦ ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  smul_mem' := fun _ _ ha ↦ ⟨contDiff_const.smul ha.1, HasCompactSupport.smul_left ha.2⟩

/-- The continuous representative of r⁻¹ᐟ² ∇(r²a), extended by zero through the axis. -/
def gradient (a : Plane → ℝ) (p : Plane) : Fiber :=
  !₂[Real.sqrt p.1 * (2 * a p + p.1 * fderiv ℝ a p (1, 0)),
     Real.sqrt p.1 * p.1 * fderiv ℝ a p (0, 1)]

private theorem gradient_continuous (a : tests) : Continuous (gradient a) := by
  have hd := a.property.1.continuous_fderiv (by decide)
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst.sqrt.mul ((continuous_const.mul a.property.1.continuous).add
      (continuous_fst.mul (hd.clm_apply continuous_const)))
  · exact (continuous_fst.sqrt.mul continuous_fst).mul (hd.clm_apply continuous_const)

private theorem gradient_memLp (a : tests) : MemLp (gradient a) 2 μ := by
  apply (gradient_continuous a).memLp_of_hasCompactSupport
  apply a.property.2.mono'
  intro p
  contrapose!
  intro hp
  rw [Function.notMem_support]
  ext i
  fin_cases i <;> simp [gradient, image_eq_zero_of_notMem_tsupport hp,
    fderiv_of_notMem_tsupport ℝ hp]

/-- Linear map from test amplitudes to their gradient classes in ambient L². -/
@[no_expose] def testMap : tests →ₗ[ℝ] Lp Fiber 2 μ where
  toFun a := (gradient_memLp a).toLp _
  map_add' a b := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (gradient_memLp (a + b)),
      Lp.coeFn_add ((gradient_memLp a).toLp _) ((gradient_memLp b).toLp _),
      MemLp.coeFn_toLp (gradient_memLp a), MemLp.coeFn_toLp (gradient_memLp b)] with p h hab ha hb
    rw [h, hab, Pi.add_apply, ha, hb]
    have hd := fderiv_add (a.property.1.differentiable (by decide) p)
      (b.property.1.differentiable (by decide) p)
    ext i
    fin_cases i <;> simp [gradient, hd, Submodule.coe_add] <;> ring
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (gradient_memLp (c • a)),
      Lp.coeFn_smul c ((gradient_memLp a).toLp _),
      MemLp.coeFn_toLp (gradient_memLp a)] with p h hc ha
    simp only [RingHom.id_apply]
    rw [h, hc, Pi.smul_apply, ha]
    have hd := fderiv_const_smul (c := c) (a.property.1.differentiable (by decide) p)
    ext i
    fin_cases i <;> simp [gradient, hd] <;> ring

/-- The ambient L² class agrees almost everywhere with the explicit test gradient. -/
theorem testMap_ae (a : tests) : (testMap a : Plane → Fiber) =ᵐ[μ] gradient a :=
  (gradient_memLp a).coeFn_toLp

/-- The energy Hilbert space, with the inherited reference L² norm. -/
abbrev energySpace := testMap.range.topologicalClosure

def ofTest (a : tests) : energySpace :=
  ⟨testMap a, testMap.range.le_topologicalClosure ⟨a, rfl⟩⟩

/-- Every energy vector is a limit of gradients of admissible test amplitudes. -/
theorem dense_tests : DenseRange ofTest := by
  change Dense (Set.range ofTest)
  rw [Subtype.dense_iff, ← Set.range_comp]
  intro x hx
  exact hx

private theorem gradient_components (a : tests) (p : Plane) :
    MaxwellAxis.radial (MaxwellAxis.potential (Function.curry (a : Plane → ℝ))) p.1 p.2 =
        2 * p.1 * a.val p + p.1 ^ 2 * fderiv ℝ a.val p (1, 0) ∧
    MaxwellAxis.axial (MaxwellAxis.potential (Function.curry a.val)) p.1 p.2 =
        p.1 ^ 2 * fderiv ℝ a.val p (0, 1) := by
  have hd := (a.property.1.differentiable (by decide) p).hasFDerivAt
  have hr := hd.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hz := hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  constructor
  · simpa [MaxwellAxis.radial, MaxwellAxis.potential, Function.curry, Function.comp_def,
      Pi.pow_def, Pi.mul_def] using (((hasDerivAt_id p.1).pow 2).mul hr).deriv
  · exact (hz.const_mul (p.1 ^ 2)).deriv

/-- Polarization agrees pointwise with the original Maxwell density on positive radii. -/
theorem gradient_inner (a b : tests) (p : Plane) (hr : 0 < p.1) :
    ⟪gradient a p, gradient b p⟫_ℝ =
      MaxwellInverse.referencePair (Function.curry a.val) (Function.curry b.val) p := by
  obtain ⟨ha, ha'⟩ := gradient_components a p
  obtain ⟨hb, hb'⟩ := gradient_components b p
  simp only [MaxwellInverse.referencePair, MaxwellAxis.gradientPair, ha, ha', hb, hb']
  simp [gradient, PiLp.inner_apply, Fin.sum_univ_two]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hr.le]
  ring

/-- Multiplication by an essentially bounded measurable coefficient on vector L². -/
def multiplier (k : Plane → ℝ) (hk : MemLp k ⊤ μ) : Lp Fiber 2 μ →L[ℝ] Lp Fiber 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := Fiber)).holderL μ ⊤ 2 2 (hk.toLp k)

private theorem multiplier_ae (k : Plane → ℝ) (hk : MemLp k ⊤ μ) (u : Lp Fiber 2 μ) :
    multiplier k hk u =ᵐ[μ] fun p ↦ k p • u p := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ (E := Fiber)).coeFn_holder
      (r := 2) (hk.toLp k) u, hk.coeFn_toLp] with p h hk'
  exact h.trans (by rw [hk']; rfl)

/-- The form on the closed gradient space. Multiplication acts in ambient L², so the
coefficient need not preserve the gradient subspace. -/
def form (k : Plane → ℝ) (hk : MemLp k ⊤ μ) : energySpace →L[ℝ] energySpace →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((multiplier k hk).comp energySpace.subtypeL) energySpace.subtypeL

private theorem polarized_ae (k : Plane → ℝ) (hk : MemLp k ⊤ μ) (a b : tests) :
    (fun p ↦ ⟪(multiplier k hk (testMap a)) p, (testMap b) p⟫_ℝ) =ᵐ[μ]
      fun p ↦ k p * MaxwellInverse.referencePair (Function.curry a.val) (Function.curry b.val) p := by
  filter_upwards [multiplier_ae k hk (testMap a), (gradient_memLp a).coeFn_toLp,
    (gradient_memLp b).coeFn_toLp, radius_pos] with p hm ha hb hr
  change (testMap a) p = _ at ha
  change (testMap b) p = _ at hb
  rw [hm, ha, hb, real_inner_smul_left, gradient_inner a b p hr]

/-- The Hilbert-space form realizes the full weighted polarized Maxwell integral. -/
theorem form_ofTest (k : Plane → ℝ) (hk : MemLp k ⊤ μ) (a b : tests) :
    form k hk (ofTest a) (ofTest b) =
      ∫ p in halfPlane, k p * MaxwellInverse.referencePair (Function.curry a.val)
        (Function.curry b.val) p :=
  integral_congr_ae (polarized_ae k hk a b)

private theorem reference_ae (a : tests) :
    (fun p ↦ ⟪(testMap a) p, (testMap a) p⟫_ℝ) =ᵐ[μ]
      MaxwellInverse.referencePair (Function.curry a.val) (Function.curry a.val) := by
  filter_upwards [(gradient_memLp a).coeFn_toLp, radius_pos] with p ha hr
  change (testMap a) p = _ at ha
  rw [ha, gradient_inner a a p hr]

/-- The inherited norm is precisely the unweighted magnetic energy norm on the core. -/
theorem norm_sq_ofTest (a : tests) : ‖ofTest a‖ ^ 2 =
    ∫ p in halfPlane, MaxwellInverse.referencePair (Function.curry a.val) (Function.curry a.val) p := by
  change ‖testMap a‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (reference_ae a)

private def amplitude (u : Set.range ofTest) : tests := u.property.choose

private theorem ofTest_amplitude (u : Set.range ofTest) : ofTest (amplitude u) = u.val :=
  u.property.choose_spec

/-- Concrete realization of all the dense-core and bounded-form inputs to the inverse theorem. -/
@[no_expose] def core (k : Plane → ℝ) (hk : MemLp k ⊤ μ) :
    MaxwellInverse.EnergyCore (form k hk) halfPlane (Function.curry k) where
  core := Set.range ofTest
  dense := dense_tests
  representative u := Function.curry (amplitude u).val
  regular u := (amplitude u).property.1
  reference_integrable u := (L2.integrable_inner (𝕜 := ℝ) _ _).congr (reference_ae (amplitude u))
  weighted_integrable u v := (L2.integrable_inner (𝕜 := ℝ) _ _).congr
    (polarized_ae k hk (amplitude u) (amplitude v))
  reference_eq u := (congrArg (fun x ↦ ‖x‖ ^ 2) (ofTest_amplitude u).symm).trans
    (norm_sq_ofTest (amplitude u))
  weighted_eq u v := by
    rw [← ofTest_amplitude u, ← ofTest_amplitude v]
    exact form_ofTest k hk _ _

/-- Uniform ellipticity yields a unique finite-energy weak solution on the unbounded
half-plane for every energy-continuous load. -/
theorem existsUnique (k : Plane → ℝ) (hk : MemLp k ⊤ μ) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ᵐ p ∂μ, c ≤ k p) (load : energySpace →L[ℝ] ℝ) :
    ∃! u : energySpace, ∀ v : energySpace, form k hk u v = load v :=
  MaxwellInverse.existsUnique_of_uniform_lower_bound (core k hk) hc radius_pos hlower load

/-- An essential bound on the coefficient gives the same bilinear continuity constant. -/
theorem form_bound (k : Plane → ℝ) (hk : MemLp k ⊤ μ) {K : ℝ}
    (hK : ∀ᵐ p ∂μ, |k p| ≤ K) (u v : energySpace) :
    |form k hk u v| ≤ K * ‖u‖ * ‖v‖ := by
  have hm : ‖multiplier k hk u.val‖ ≤ K * ‖u.val‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [multiplier_ae k hk u.val, hK] with p hp hbound
    rw [hp, norm_smul]
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  exact (abs_real_inner_le_norm (multiplier k hk u.val) v.val).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

/-- The energy response is controlled by the dual norm of the load and the lower
ellipticity bound. -/
theorem solution_estimate (k : Plane → ℝ) (hk : MemLp k ⊤ μ) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ᵐ p ∂μ, c ≤ k p) (load : energySpace →L[ℝ] ℝ) (u : energySpace)
    (hu : ∀ v, form k hk u v = load v) : ‖u‖ ≤ ‖load‖ / c := by
  by_cases hz : u = 0
  · subst u
    rw [norm_zero]
    exact div_nonneg (norm_nonneg load) hc.le
  have he := MaxwellInverse.energy_lower_bound (core k hk) radius_pos hlower u
  rw [hu, pow_two, ← mul_assoc] at he
  have hb := (le_abs_self (load u)).trans (load.le_opNorm u)
  exact (le_div_iff₀ hc).2 (by
    rw [mul_comm]
    exact le_of_mul_le_mul_right (he.trans hb) (norm_pos_iff.mpr hz))

/-- A smooth bump constant near a positive radius has positive reference energy. -/
theorem exists_nonzero_test : ∃ a : tests, ofTest a ≠ 0 := by
  let q : Plane := (1, 0)
  let b : ContDiffBump q := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let a : tests := ⟨(b : Plane → ℝ), b.contDiff, b.hasCompactSupport⟩
  refine ⟨a, ?_⟩
  intro he
  have hLp : testMap a = 0 := congrArg (fun u : energySpace ↦ u.val) he
  have hrep : (⇑(testMap a)) =ᵐ[μ] gradient a := (gradient_memLp a).coeFn_toLp
  rw [hLp] at hrep
  have hae : gradient a =ᵐ[μ] (0 : Plane → Fiber) := hrep.symm.trans (Lp.coeFn_zero Fiber 2 μ)
  have hOpen : IsOpen halfPlane := isOpen_lt continuous_const continuous_fst
  have hq : q ∈ halfPlane := by
    change (0 : ℝ) < 1
    norm_num
  have hz := (Measure.eqOn_open_of_ae_eq (μ := volume) hae hOpen
    (gradient_continuous a).continuousOn continuous_const.continuousOn) hq
  have hval : a.val q = 1 := b.eventuallyEq_one.eq_of_nhds
  have hder : fderiv ℝ a.val q = 0 := by
    simpa using (b.eventuallyEq_one.fderiv_eq (𝕜 := ℝ))
  have hcoord := congrArg (fun x : Fiber ↦ x 0) hz
  change Real.sqrt q.1 * (2 * a.val q + q.1 * fderiv ℝ a.val q (1, 0)) = 0 at hcoord
  rw [hval, hder] at hcoord
  norm_num [q] at hcoord

end SKEFTHawking.MagnetizedTorus.MaxwellExterior
