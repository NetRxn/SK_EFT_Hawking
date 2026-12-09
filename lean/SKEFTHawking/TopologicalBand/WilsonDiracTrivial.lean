import SKEFTHawking.TopologicalBand.OccupiedPauliArea
import SKEFTHawking.TopologicalBand.SphereHemisphereAreaHomotopy

/-!
# The trivial Wilson–Dirac occupied-band control

For mass above two the Wilson–Dirac field has strictly positive third
coordinate. Its occupied field contracts to the south pole. The two pairs
of periodic edge traces agree during the contraction, so the oriented
sphere-area change has zero boundary flux.
-/

namespace SKEFTHawking.TopologicalBand

open Filter Matrix MeasureTheory Set SKEFTHawking.Topological
open scoped Topology

noncomputable section

private abbrev Plane := ℝ × ℝ
private abbrev Chart := ℝ × Plane
private abbrev Vector3 := Fin 3 → ℝ

/-- The Wilson–Dirac field in increasing momentum coordinates. -/
def wilsonDiracD (m : ℝ) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![Real.sin p.1, Real.sin p.2, m + Real.cos p.1 + Real.cos p.2]

/-- The Wilson–Dirac field is smooth for every mass. -/
theorem contDiff_wilsonDiracD (m : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (wilsonDiracD m) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ n (fun p : Plane => Real.sin p.1)
    fun_prop
  · change ContDiff ℝ n (fun p : Plane => Real.sin p.2)
    fun_prop
  · change ContDiff ℝ n (fun p : Plane => m + Real.cos p.1 + Real.cos p.2)
    fun_prop

/-- The analytic Wilson–Dirac invariant uses the occupied Pauli convention
and the momentum rectangle `(0, 2π]²`. -/
def wilsonDiracAnalyticChern (m : ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * (∫ p in Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi),
    occupiedAreaDensity (wilsonDiracD m) p)

private theorem wilsonDiracD_third_pos {m : ℝ} (hm : 2 < m) (p : Plane) :
    0 < wilsonDiracD m p 2 := by
  change 0 < m + Real.cos p.1 + Real.cos p.2
  linarith [Real.neg_one_le_cos p.1, Real.neg_one_le_cos p.2]

private theorem wilsonDiracD_first_seam (m y : ℝ) :
    wilsonDiracD m (2 * Real.pi,y) = wilsonDiracD m (0,y) := by
  simp [wilsonDiracD]

private theorem wilsonDiracD_second_seam (m x : ℝ) :
    wilsonDiracD m (x,2 * Real.pi) = wilsonDiracD m (x,0) := by
  simp [wilsonDiracD]

private def southPole : Vector3 := ![0,0,-1]

private def contractionVector (m : ℝ) (q : Chart) : Vector3 :=
  (1 - q.1) • (-wilsonDiracD m q.2) + q.1 • southPole

private def contraction (m : ℝ) (q : Chart) : Vector3 :=
  sphereNormalize (contractionVector m q)

private theorem contDiff_contractionVector (m : ℝ) :
    ContDiff ℝ 2 (contractionVector m) := by
  have h : ContDiff ℝ 2 (fun q : Chart => wilsonDiracD m q.2) :=
    (contDiff_wilsonDiracD m).comp contDiff_snd
  unfold contractionVector
  exact (contDiff_const.sub contDiff_fst).smul h.neg |>.add
    (contDiff_fst.smul contDiff_const)

private theorem contractionVector_ne_zero {m : ℝ} (hm : 2 < m) {q : Chart}
    (ht : q.1 ∈ Icc (0 : ℝ) 1) : contractionVector m q ≠ 0 := by
  have hthird : contractionVector m q 2 =
      -(1 - q.1) * wilsonDiracD m q.2 2 - q.1 := by
    simp [contractionVector, southPole, smul_eq_mul]
    ring
  have hg := wilsonDiracD_third_pos hm q.2
  have hneg : contractionVector m q 2 < 0 := by
    rw [hthird]
    rcases eq_or_lt_of_le ht.1 with hz | htpos
    · rw [← hz]
      linarith
    · have hnon := mul_nonneg (sub_nonneg.mpr ht.2) hg.le
      nlinarith
  intro hzero
  rw [hzero] at hneg
  exact (lt_irrefl (0 : ℝ)) hneg

private theorem contDiffAt_contraction {m : ℝ} (hm : 2 < m)
    {q : Chart} (ht : q.1 ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (contraction m) q :=
  contDiffAt_sphereNormalize (contDiff_contractionVector m).contDiffAt
    (contractionVector_ne_zero hm ht)

private theorem contraction_near_unit {m : ℝ} (hm : 2 < m)
    {q : Chart} (ht : q.1 ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 q, dNormSq (contraction m z) = 1 :=
  ((contDiff_contractionVector m).continuous.continuousAt.eventually_ne
    (contractionVector_ne_zero hm ht)).mono fun _ hz => dNormSq_sphereNormalize hz

private theorem contraction_start (m : ℝ) :
    (fun p : Plane => contraction m (0,p)) = fun p => occupiedBlochVector (wilsonDiracD m p) := by
  funext p i
  simp [contraction, contractionVector, sphereNormalize, occupiedBlochVector,
    dNormSq, smul_eq_mul, neg_mul, mul_neg]

private theorem contraction_finish (m : ℝ) :
    (fun p : Plane => contraction m (1,p)) = fun _ => sphereNormalize southPole := by
  funext p
  simp [contraction, contractionVector]

private def spatialDensity (f : Chart → Vector3) (q : Chart) : ℝ :=
  sphereAreaDensity (f q) (fderiv ℝ f q (0,1,0)) (fderiv ℝ f q (0,0,1))

private theorem spatialDensity_slice {f : Chart → Vector3} {t : ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f (t,p)) :
    spatialDensity f (t,p) = cartesianSphereDensity (fun q : Plane => f (t,q)) p := by
  have hi := (hasFDerivAt_const (𝕜 := ℝ) t p).prodMk (hasFDerivAt_id p)
  have h := hf.hasFDerivAt.comp p hi
  change HasFDerivAt (fun q : Plane => f (t,q)) _ p at h
  simp only [spatialDensity, cartesianSphereDensity, h.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, _root_.zero_apply, ContinuousLinearMap.id_apply]

private def fluxAcrossX (f : Chart → Vector3) (q : Chart) : ℝ :=
  sphereAreaDensity (f q) (fderiv ℝ f q (1,0,0)) (fderiv ℝ f q (0,0,1))

private def fluxAcrossY (f : Chart → Vector3) (q : Chart) : ℝ :=
  sphereAreaDensity (f q) (fderiv ℝ f q (1,0,0)) (fderiv ℝ f q (0,1,0))

private theorem contraction_flux_x {m : ℝ} (hm : 2 < m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    fluxAcrossX (contraction m) (t,2 * Real.pi,y) =
      fluxAcrossX (contraction m) (t,0,y) := by
  have he : (fun s r => contraction m (s,2 * Real.pi,r)) =
      fun s r => contraction m (s,0,r) := by
    funext s r
    simp only [contraction, contractionVector, wilsonDiracD_first_seam]
  have hr := sphereDensityInDirections_second_edge
    (f := contraction m) (x := 2 * Real.pi) (y := y)
    ((contDiffAt_contraction hm ht).differentiableAt (by norm_num))
  have hl := sphereDensityInDirections_second_edge
    (f := contraction m) (x := 0) (y := y)
    ((contDiffAt_contraction hm ht).differentiableAt (by norm_num))
  change fluxAcrossX _ _ = _ at hr hl
  rw [hr, hl, he]

private theorem contraction_flux_y {m : ℝ} (hm : 2 < m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    fluxAcrossY (contraction m) (t,x,2 * Real.pi) =
      fluxAcrossY (contraction m) (t,x,0) := by
  have he : (fun s r => contraction m (s,r,2 * Real.pi)) =
      fun s r => contraction m (s,r,0) := by
    funext s r
    simp only [contraction, contractionVector, wilsonDiracD_second_seam]
  have hr := sphereDensityInDirections_first_edge
    (f := contraction m) (x := x) (y := 2 * Real.pi)
    ((contDiffAt_contraction hm ht).differentiableAt (by norm_num))
  have hl := sphereDensityInDirections_first_edge
    (f := contraction m) (x := x) (y := 0)
    ((contDiffAt_contraction hm ht).differentiableAt (by norm_num))
  change fluxAcrossY _ _ = _ at hr hl
  rw [hr, hl, he]

private theorem contDiffAt_wilsonDiracOccupied {m : ℝ} (hm : 2 < m) (p : Plane) :
    ContDiffAt ℝ 2 (fun q => occupiedBlochVector (wilsonDiracD m q)) p := by
  rw [← contraction_start]
  exact (contDiffAt_contraction hm ⟨le_rfl, zero_le_one⟩).comp p
    (contDiffAt_const.prodMk contDiffAt_id)

private theorem contraction_spatial_start {m : ℝ} (hm : 2 < m) (p : Plane) :
    spatialDensity (contraction m) (0,p) = occupiedAreaDensity (wilsonDiracD m) p := by
  have h := (contDiffAt_contraction (q := (0,p)) hm ⟨le_rfl, zero_le_one⟩).differentiableAt
    (by norm_num)
  rw [spatialDensity_slice h, contraction_start]
  exact cartesianSphereDensity_occupied_eq
    ((contDiffAt_wilsonDiracOccupied hm p).differentiableAt (by norm_num))

private theorem contraction_spatial_finish {m : ℝ} (hm : 2 < m) (p : Plane) :
    spatialDensity (contraction m) (1,p) = 0 := by
  have h := (contDiffAt_contraction (q := (1,p)) hm ⟨zero_le_one, le_rfl⟩).differentiableAt
    (by norm_num)
  rw [spatialDensity_slice h, contraction_finish, cartesianSphereDensity]
  simp [sphereAreaDensity, dotProduct]

private theorem occupied_integral_zero {m : ℝ} (hm : 2 < m) :
    (∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi),
      occupiedAreaDensity (wilsonDiracD m) (x,y)) = 0 := by
  let L := 2 * Real.pi
  let f := contraction m
  have hL : 0 ≤ L := Real.two_pi_pos.le
  have h :
      (∫ y in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L, spatialDensity f (1,x,y) - spatialDensity f (0,x,y)) =
      ∫ t in (0 : ℝ)..1, ((∫ y in (0 : ℝ)..L, fluxAcrossX f (t,L,y) - fluxAcrossX f (t,0,y)) -
        ∫ x in (0 : ℝ)..L, fluxAcrossY f (t,x,L) - fluxAcrossY f (t,x,0)) :=
    integral_smooth_spherePatch_change zero_le_one hL hL f
      (fun q hq => contDiffAt_contraction hm hq.1)
      (fun q hq => contraction_near_unit hm hq.1)
  have hflux :
      (∫ t in (0 : ℝ)..1, ((∫ y in (0 : ℝ)..L, fluxAcrossX f (t,L,y) - fluxAcrossX f (t,0,y)) -
        ∫ x in (0 : ℝ)..L, fluxAcrossY f (t,x,L) - fluxAcrossY f (t,x,0))) = 0 := by
    trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro t ht
      simp only [f, L, contraction_flux_x hm ht, contraction_flux_y hm ht, sub_self,
        intervalIntegral.integral_zero]
    · exact intervalIntegral.integral_zero
  simp_rw [f, contraction_spatial_finish hm, contraction_spatial_start hm, zero_sub,
    intervalIntegral.integral_neg] at h
  rw [hflux] at h
  exact neg_eq_zero.mp h

/-- A Wilson–Dirac field with mass above two has zero occupied Chern number. -/
theorem wilsonDiracAnalyticChern_eq_zero_of_two_lt {m : ℝ} (hm : 2 < m) :
    wilsonDiracAnalyticChern m = 0 := by
  let n : Plane → Vector3 := fun p => occupiedBlochVector (wilsonDiracD m p)
  let S := Ioc (0 : ℝ) (2 * Real.pi)
  have hn : ContDiff ℝ 2 n := contDiff_iff_contDiffAt.mpr (contDiffAt_wilsonDiracOccupied hm)
  have hswap : Continuous (fun p : Plane => cartesianSphereDensity n p.swap) :=
    (continuous_cartesianSphereDensity hn).comp continuous_swap
  have hdom : IntegrableOn (fun p : Plane => cartesianSphereDensity n p.swap)
      (S ×ˢ S) (volume.prod volume) :=
    (hswap.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hDensity (p : Plane) :
      cartesianSphereDensity n p = occupiedAreaDensity (wilsonDiracD m) p :=
    cartesianSphereDensity_occupied_eq (hn.differentiable (by norm_num)).differentiableAt
  have hchart :
      (∫ p in S ×ˢ S, occupiedAreaDensity (wilsonDiracD m) p) = 0 := by
    simp_rw [← hDensity]
    rw [Measure.volume_eq_prod ℝ ℝ, ← setIntegral_prod_swap S S (cartesianSphereDensity n)]
    rw [setIntegral_prod _ hdom]
    simp_rw [Prod.swap_prod_mk, hDensity, S, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact occupied_integral_zero hm
  unfold wilsonDiracAnalyticChern
  rw [hchart, mul_zero]

/-- Exact trivial control in the occupied-band convention. -/
theorem wilsonDiracAnalyticChern_three : wilsonDiracAnalyticChern 3 = 0 :=
  wilsonDiracAnalyticChern_eq_zero_of_two_lt (by norm_num)

end

end SKEFTHawking.TopologicalBand
