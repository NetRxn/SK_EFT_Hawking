module

public import Mathlib

/-!
# Radial boundary identity for the static axisymmetric Maxwell energy

The potential is the azimuthal **covector** component `Aφ = r² a`. The coefficient in
the static model is `k = N²/B`; the change of variables below is an identity for any
differentiable coefficient. Positivity matters for the original energy, not the product rule.
All integrals here are meridional radial slices at a fixed height `z`, with measure `dr`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SKEFTHawking.MagnetizedTorus.MaxwellAxis

abbrev Field := ℝ → ℝ → ℝ

/-- Coefficient of the static magnetic block for lapse N and metric factor B. -/
def metricWeight (N B : Field) (r z : ℝ) : ℝ := (N r z) ^ 2 / B r z

/-- The azimuthal covector component associated with an axis-regular amplitude. -/
def potential (a : Field) (r z : ℝ) : ℝ := r ^ 2 * a r z

def radial (f : Field) (r z : ℝ) : ℝ := deriv (fun s ↦ f s z) r

def axial (f : Field) (r z : ℝ) : ℝ := deriv (f r) z

def gradientPair (a v : Field) (r z : ℝ) : ℝ :=
  radial a r z * radial v r z + axial a r z * axial v r z

/-- Polarized original energy density on the open half-plane. -/
def original (k a v : Field) (r z : ℝ) : ℝ :=
  k r z / r * gradientPair (potential a) (potential v) r z

/-- Bulk expression after moving the radial total derivative to the boundary. -/
def bulk (k a v : Field) (r z : ℝ) : ℝ :=
  k r z * r ^ 3 * gradientPair a v r z - 2 * r ^ 2 * radial k r z * a r z * v r z

def flux (k a v : Field) (r z : ℝ) : ℝ := 2 * k r z * r ^ 2 * a r z * v r z

private theorem radial_potential {a : Field} {r z : ℝ}
    (ha : DifferentiableAt ℝ (fun s ↦ a s z) r) :
    radial (potential a) r z = 2 * r * a r z + r ^ 2 * radial a r z := by
  have hid := (hasDerivAt_id r).pow 2
  simpa [potential, radial, Pi.pow_def, Pi.mul_def] using (hid.mul ha.hasDerivAt).deriv

private theorem axial_potential {a : Field} {r z : ℝ} (ha : DifferentiableAt ℝ (a r) z) :
    axial (potential a) r z = r ^ 2 * axial a r z := by
  exact (ha.hasDerivAt.const_mul (r ^ 2)).deriv

/-- The pointwise weak integrand identity away from the axis, with both partial derivatives. -/
theorem energy_identity {k a v : Field} {r z : ℝ} (hr : 0 < r)
    (hk : DifferentiableAt ℝ (fun s ↦ k s z) r)
    (ha : DifferentiableAt ℝ (fun s ↦ a s z) r) (haz : DifferentiableAt ℝ (a r) z)
    (hv : DifferentiableAt ℝ (fun s ↦ v s z) r) (hvz : DifferentiableAt ℝ (v r) z) :
    original k a v r z = bulk k a v r z + radial (flux k a v) r z := by
  have hflux := ((((hk.hasDerivAt.const_mul 2).mul ((hasDerivAt_id r).pow 2)).mul
    ha.hasDerivAt).mul hv.hasDerivAt).deriv
  unfold original bulk gradientPair
  rw [radial_potential ha, radial_potential hv, axial_potential haz, axial_potential hvz]
  unfold radial flux
  rw [show deriv (fun s ↦ 2 * k s z * s ^ 2 * a s z * v s z) r = _ from hflux]
  dsimp
  field_simp [hr.ne']
  ring

/-- Classical radial traces extend across the axis. The axial slope is continuous along
the slice; no axial integration by parts is involved. -/
structure SliceRegular (f : Field) (z : ℝ) : Prop where
  radial_c1 : ContDiff ℝ 1 (fun r ↦ f r z)
  axial_diff : ∀ r, DifferentiableAt ℝ (f r) z
  axial_cont : Continuous (fun r ↦ axial f r z)

/-- The boundary contribution on a finite radial slice has its actual outer trace.
The lower endpoint contributes zero under the stated regularity at the axis. -/
theorem slice_balance {k a v : Field} {R z : ℝ} (hR : 0 ≤ R)
    (hk : ContDiff ℝ 1 (fun r ↦ k r z)) (ha : SliceRegular a z) (hv : SliceRegular v z) :
    (∫ r in 0..R, original k a v r z) =
      (∫ r in 0..R, bulk k a v r z) + flux k a v R z := by
  have hflux : ContDiff ℝ 1 (fun r ↦ flux k a v r z) := by
    unfold flux
    exact ((((contDiff_const.mul hk).mul (contDiff_id.pow 2)).mul ha.radial_c1).mul hv.radial_c1)
  have hbulk : Continuous (fun r ↦ bulk k a v r z) := by
    have hpair := ((ha.radial_c1.continuous_deriv le_rfl).mul
      (hv.radial_c1.continuous_deriv le_rfl)).add (ha.axial_cont.mul hv.axial_cont)
    exact ((hk.continuous.mul (continuous_id.pow 3)).mul hpair).sub
      ((((continuous_const.mul (continuous_id.pow 2)).mul (hk.continuous_deriv le_rfl)).mul
        ha.radial_c1.continuous).mul hv.radial_c1.continuous)
  have hrad := hflux.continuous_deriv (by norm_num)
  calc
    _ = ∫ r in 0..R, bulk k a v r z + radial (flux k a v) r z := by
      apply intervalIntegral.integral_congr_uIoo
      intro r hr
      rw [Set.uIoo_of_le hR] at hr
      exact energy_identity hr.1 (hk.differentiable one_ne_zero r)
        (ha.radial_c1.differentiable one_ne_zero r) (ha.axial_diff r)
        (hv.radial_c1.differentiable one_ne_zero r) (hv.axial_diff r)
    _ = _ := by
      unfold radial
      rw [intervalIntegral.integral_add (hbulk.intervalIntegrable ..) (hrad.intervalIntegrable ..)]
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun r _ ↦ hflux.differentiable one_ne_zero r) (hrad.intervalIntegrable ..)]
      simp [flux]

/-- A homogeneous outer test kills the boundary contribution. -/
theorem slice_balance_of_test_zero {k a v : Field} {R z : ℝ} (hR : 0 ≤ R)
    (hk : ContDiff ℝ 1 (fun r ↦ k r z)) (ha : SliceRegular a z) (hv : SliceRegular v z)
    (houter : v R z = 0) :
    (∫ r in 0..R, original k a v r z) = ∫ r in 0..R, bulk k a v r z := by
  rw [slice_balance hR hk ha hv]
  simp [flux, houter]

/-- On an unbounded radial ray, convergence of the truncated bulk integrals and decay of
the weighted flux are sufficient. This formulation uses an improper limit and does not
presuppose absolute integrability of either density on the infinite ray. -/
theorem slice_limit_of_flux_decay {k a v : Field} {z L : ℝ}
    (hk : ContDiff ℝ 1 (fun r ↦ k r z)) (ha : SliceRegular a z) (hv : SliceRegular v z)
    (hbulk : Tendsto (fun R ↦ ∫ r in 0..R, bulk k a v r z) atTop (𝓝 L))
    (hdecay : Tendsto (fun R ↦ flux k a v R z) atTop (𝓝 0)) :
    Tendsto (fun R ↦ ∫ r in 0..R, original k a v r z) atTop (𝓝 L) := by
  have h := hbulk.add hdecay
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (slice_balance hR hk ha hv).symm

/-- On the constant regular amplitudes the bulk vanishes but the original energy is
exactly the surviving outer flux. Thus regularity at the axis alone does not cancel it. -/
theorem constant_slice_control {R : ℝ} (hR : 0 < R) (z : ℝ) :
    let one : Field := fun _ _ ↦ 1
    (∫ r in 0..R, original one one one r z) = 2 * R ^ 2 ∧
      (∫ r in 0..R, bulk one one one r z) = 0 ∧ 0 < 2 * R ^ 2 := by
  dsimp only
  have hregular : SliceRegular (fun _ _ ↦ 1) z := by
    refine ⟨contDiff_const, fun _ ↦ differentiableAt_const _, ?_⟩
    simp [axial, continuous_const]
  rw [slice_balance hR.le contDiff_const hregular hregular]
  simp [bulk, flux, gradientPair, radial, axial]
  positivity

end SKEFTHawking.MagnetizedTorus.MaxwellAxis
