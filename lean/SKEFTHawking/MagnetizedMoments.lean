import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Continuum cutoff and radial source identities for issue 258

Local orthonormal momentum components are radial `s`, angular `p`, and axial `z`.
The canonical momenta are per unit rest mass. The energy, pressure and momentum
sources are `8π` times the physical densities. The charge and current sources are `4π` times
theirs, so the charge source is `κ/2` times the count source.
-/

noncomputable section

open Set MeasureTheory

namespace SKEFTHawking.MagnetizedCore

def lorentzFactor (p z s : ℝ) := Real.sqrt (1 + p ^ 2 + z ^ 2 + s ^ 2)

/-- Energy at fixed canonical angular and axial momenta. -/
def killingEnergy (N ℓ D β At Ay κ L Z s : ℝ) : ℝ :=
  N * lorentzFactor ((L - κ * Ay) / ℓ) (Z / D) s - β * (L - κ * Ay) - κ * At

theorem reflected_energy (N ℓ D β At Ay κ L Z s : ℝ) :
    killingEnergy N ℓ D β At Ay κ L (-Z) s = killingEnergy N ℓ D β At Ay κ L Z s ∧
    killingEnergy N ℓ D β At Ay κ L Z (-s) = killingEnergy N ℓ D β At Ay κ L Z s := by
  simp [killingEnergy, lorentzFactor, neg_div]

/-- A constant potential shift is accompanied by the same canonical momentum shift and
the opposite energy shift. The physical support test is gauge invariant. -/
theorem cutoff_gauge (N ℓ D β At Ay κ L Z s top ct cy : ℝ) :
    (top - κ * ct) - killingEnergy N ℓ D β (At + ct) (Ay + cy) κ (L + κ * cy) Z s =
      top - killingEnergy N ℓ D β At Ay κ L Z s := by
  simp only [killingEnergy, show L + κ * cy - κ * (Ay + cy) = L - κ * Ay by ring]
  ring

/-- Here `gap` is the local energy ceiling minus the zero-radial-momentum Lorentz factor. -/
def radialLimit (p z gap : ℝ) : ℝ :=
  Real.sqrt (max gap 0 * (2 * lorentzFactor p z 0 + max gap 0))

theorem radial_support_iff {p z s gap : ℝ} (hg : 0 < gap) :
    lorentzFactor p z s < lorentzFactor p z 0 + gap ↔ |s| < radialLimit p z gap := by
  have h₀ : 0 < lorentzFactor p z 0 := by unfold lorentzFactor; positivity
  have hs : 0 ≤ lorentzFactor p z s := Real.sqrt_nonneg _
  have hl : 0 ≤ radialLimit p z gap := Real.sqrt_nonneg _
  have ha := Real.sq_sqrt (show 0 ≤ 1 + p ^ 2 + z ^ 2 + s ^ 2 by positivity)
  have hb := Real.sq_sqrt (show 0 ≤ 1 + p ^ 2 + z ^ 2 + (0 : ℝ) ^ 2 by positivity)
  have hc := Real.sq_sqrt (show 0 ≤ gap * (2 * lorentzFactor p z 0 + gap) by positivity)
  change lorentzFactor p z s ^ 2 = _ at ha
  change lorentzFactor p z 0 ^ 2 = _ at hb
  have hd : radialLimit p z gap ^ 2 = gap * (2 * lorentzFactor p z 0 + gap) := by
    simpa [radialLimit, max_eq_left hg.le] using hc
  rw [← sq_lt_sq₀ hs (by linarith : 0 ≤ lorentzFactor p z 0 + gap),
      ← sq_lt_sq₀ (abs_nonneg s) hl, sq_abs]
  constructor <;> intro h <;> nlinarith

/-- Radial Jacobian times the linear positive-part cutoff at `s = u * radialLimit`.
The remaining positive normalization and tangent profile are supplied by the measure weight. -/
def cutoffWeight (N p z gap u : ℝ) : ℝ :=
  let lim := radialLimit p z gap
  lim * max 0 (N * (lorentzFactor p z 0 + gap - lorentzFactor p z (u * lim)))

theorem cutoffWeight_nonneg (N p z gap u : ℝ) : 0 ≤ cutoffWeight N p z gap u :=
  mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _)

theorem grazing_weight_zero {gap : ℝ} (hg : gap ≤ 0) (N p z u : ℝ) :
    cutoffWeight N p z gap u = 0 := by
  simp [cutoffWeight, radialLimit, max_eq_right hg]

/-- Continuum radial pressure has the mass-shell weight `s² / γ`. -/
def pressureKernel (N p z gap u : ℝ) : ℝ :=
  let s := u * radialLimit p z gap
  cutoffWeight N p z gap u * s ^ 2 / lorentzFactor p z s

theorem pressureKernel_nonneg (N p z gap u : ℝ) : 0 ≤ pressureKernel N p z gap u :=
  div_nonneg (mul_nonneg (cutoffWeight_nonneg ..) (sq_nonneg _)) (Real.sqrt_nonneg _)

/-- Both the radial cutoff and its zero extension are included in this integral. The arguments
`N,p,z,gap,w` may depend jointly on the field parameters and all three integration variables.
The compact integration domain may be the physical tangent rectangle times the radial unit
interval. A continuous profile/normalization can be included in `w`. -/
theorem continuum_pressure_continuous {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} [IsLocallyFiniteMeasure μ] {K : Set Y}
    (hK : IsCompact K) {N p z gap u w : X × Y → ℝ}
    (hN : Continuous N) (hp : Continuous p) (hz : Continuous z) (hg : Continuous gap)
    (hu : Continuous u) (hw : Continuous w) :
    Continuous (fun x ↦ ∫ y in K, w (x, y) *
      pressureKernel (N (x, y)) (p (x, y)) (z (x, y)) (gap (x, y)) (u (x, y)) ∂μ) := by
  apply continuous_parametric_integral_of_continuous _ hK
  change Continuous (fun a ↦ w a * pressureKernel (N a) (p a) (z a) (gap a) (u a))
  unfold pressureKernel cutoffWeight radialLimit lorentzFactor
  fun_prop (disch := intros; positivity)

/-- Radial derivative of the canonical Killing energy divided by the lapse, at fixed canonical
tangent momenta and fixed orthonormal radial momentum. -/
def energyRate (a b c k e B κ p z G : ℝ) : ℝ :=
  a * G - (c * p ^ 2 + b * z ^ 2 + κ * B * p) / G - 2 * k * p - κ * e

/-- The angular-shift terms in the Lorentz force cancel when `A_t' = N e + β ℓ B` and
`A_y' = ℓ B`. The mechanical momentum derivatives are `-c p - κ B` and `-b z`. -/
theorem canonical_energy_rate (N ℓ β a b c k e B κ p z G : ℝ) (hℓ : 0 < ℓ) :
    N * a * G + N * ((p * (-c * p - κ * B) + z * (-b * z)) / G) -
      (2 * N * k / ℓ) * (ℓ * p) + β * κ * (ℓ * B) - κ * (N * e + β * ℓ * B) =
      N * energyRate a b c k e B κ p z G := by
  unfold energyRate
  field_simp [hℓ.ne']
  ring

/-- At a differentiable point of the energy law, subtract the radial-momentum derivative
of `s * energyRate * f` from the spatial pressure-density derivative at fixed canonical
tangent momenta. The remaining terms are the matter stress balance including the Lorentz
force. A continuum transport proof must still justify differentiation and integration by parts
across the moving support. Here `df` is the derivative of the law with respect to energy. -/
theorem pressure_transport_integrand (N a b c k e B κ s p z G f df : ℝ) (hG : 0 < G) :
    let W := c * p ^ 2 + b * z ^ 2 + κ * B * p
    let F := energyRate a b c k e B κ p z G
    let dPressure := -(b + c) * f * s ^ 2 / G + df * N * F * s ^ 2 / G + f * s ^ 2 * W / G ^ 3
    let dFlux := (F + s * (a * s / G + W * s / G ^ 3)) * f + s * F * df * N * s / G
    dPressure - dFlux =
      -a * (f * G + f * s ^ 2 / G) + b * (f * z ^ 2 / G - f * s ^ 2 / G) +
      c * (f * p ^ 2 / G - f * s ^ 2 / G) + 2 * k * f * p + κ * f * (e + B * p / G) := by
  dsimp [energyRate]
  field_simp [hG.ne']
  ring

/-- Exact Maxwell force contribution to the derivative of the field's radial pressure.
Here `e` and `B` are signed, and the angular field momentum is `-2 e B`. -/
theorem maxwell_pressure_balance (a b c k e B charge cur : ℝ) :
    2 * B * (-cur - (a + b) * B - 2 * k * e) - 2 * e * (charge - (b + c) * e) =
      -a * ((e ^ 2 + B ^ 2) + (B ^ 2 - e ^ 2)) +
      b * ((e ^ 2 - B ^ 2) - (B ^ 2 - e ^ 2)) + c * ((e ^ 2 + B ^ 2) - (B ^ 2 - e ^ 2)) +
      2 * k * (-2 * e * B) - 2 * (e * charge + B * cur) := by ring

/-- Product rule for the normal Einstein constraint under the four curvature evolution equations.
Its only additional source is the total radial-pressure transport residual. -/
theorem constraint_transport (a b c k ε ps pφ pz j dps : ℝ) :
    let T := a + b + c
    let tr := ps + pφ + pz
    let da := 2 * k ^ 2 + (ε + tr) / 2 - T * a
    let db := -(ε - tr + 2 * pz) / 2 - T * b
    let dc := -2 * k ^ 2 - (ε - tr + 2 * pφ) / 2 - T * c
    let dk := j - (2 * c + b) * k
    let C := a * b + a * c + b * c + k ^ 2 - ps
    da * (b + c) + db * (a + c) + dc * (a + b) + 2 * k * dk - dps + 2 * T * C =
      -a * (ε + ps) + b * (pz - ps) + c * (pφ - ps) + 2 * k * j - dps := by
  dsimp
  ring

/-- The Melvin initial derivatives satisfy the normal constraint with the magnetic pressure. -/
theorem seed_constraint (x H : ℝ) :
    let b := 2 * x ^ 2 / H
    let c := (1 - x ^ 2) / H
    b * b + b * c + b * c = (-2 * x / H) ^ 2 := by dsimp; ring

end SKEFTHawking.MagnetizedCore
