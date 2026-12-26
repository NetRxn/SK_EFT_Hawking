import SKEFTHawking.MagnetizedFixture
import SKEFTHawking.MagnetizedRadialIntegral

/-!
# Continuum shooting problem for the local circular layer of issue 258

The proper radial coordinate starts at the cap seed and runs for `36 δ`. The circumference
variable in the evolution is normalized to one at the seed. `cut` restores the physical
scale. All tangent momenta in the two compact populations enter the sources via Lebesgue
integration. The two axial reflections and both radial signs have equal weights.

The equations here specify the reduced model. The final theorem assumes, for every input in
the box, a solution with positive lapse, circumference and axial scale, the normal constraint
along the layer and a strict vacuum exit. It also assumes a centre bound, differentiability of
the shooting update and a uniform bound on its derivative. None of these assumptions is
proved here.
-/

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace SKEFTHawking.MagnetizedCore.Layer

/-- Order is N, ℓ, D, β, a, b, c, k, e, B, A_t, A_y. -/
abbrev State := Fin 12 → ℝ

def δ : ℝ := 1 / 10000
def seedRadius (p : Triple) : ℝ := Real.sqrt 15 / 2 * (1 + p 0)
def seedX (p : Triple) : ℝ := Fixture.x₀ * (1 + p 1)
def chargeRatio (p : Triple) : ℝ := Fixture.κ₀ * (1 + p 2)

def seed (p : Triple) : State :=
  let x := seedX p
  let H := seedRadius p * (1 + x ^ 2) ^ 3
  let b := 2 * x ^ 2 / H
  ![1, 1, 1, 0, b, b, (1 - x ^ 2) / H, 0, 0, -2 * x / H, 0, 0]

inductive Moment where
  | energy | radial | angular | axial | momentum | charge | current

/-- Coefficients of `1, G, 1/G` for a single particle, where `G` is its Lorentz factor.
The source factors of one half correspond to the Maxwell normalization in the radial equations. -/
def coefficients (m : Moment) (κ py pz g : ℝ) : Triple :=
  match m with
  | .energy => ![0, 1, 0]
  | .radial => ![0, 1, -g ^ 2]
  | .angular => ![0, 0, py ^ 2]
  | .axial => ![0, 0, pz ^ 2]
  | .momentum => ![py, 0, 0]
  | .charge => ![κ / 2, 0, 0]
  | .current => ![0, 0, κ * py / 2]

def angularMomentum (plus : Bool) (η : ℝ) := Fixture.beamL plus + η / 1000
def axialMomentum (ζ : ℝ) := Fixture.z₀ + ζ / 1000

def ceiling (plus : Bool) (L Z : ℝ) :=
  let Y := lorentzFactor L Z 0
  Y - Fixture.deficit plus / Y

/-- Density with respect to the two rescaled tangent coordinates after exact radial integration.
The factor four counts the two independent reflections. The beam coefficient is ρ/(4γ²). -/
def tangentDensity (m : Moment) (plus : Bool) (p : Triple) (y : State) (ηζ : ℝ × ℝ) : ℝ :=
  let L := angularMomentum plus ηζ.1
  let Z := axialMomentum ηζ.2
  let Y := lorentzFactor L Z 0
  let κ := chargeRatio p
  let py := (L - κ * y 11) / y 1
  let pz := Z / y 2
  let g := lorentzFactor py pz 0
  let gap := (ceiling plus L Z + y 3 * (L - κ * y 11) + κ * y 10) / y 0 - g
  let C := coefficients m κ py pz g
  let n := Fixture.density / (4 * Fixture.γ ^ 2)
  let unit := 3 * n * Y ^ 2 / (4 * Real.sqrt 2 * δ ^ 2 * Real.sqrt δ * (y 1 * y 2))
  tangentProfile ηζ.1 * tangentProfile ηζ.2 * 4 * y 0 * unit *
    radialPrimitive (C 0) (C 1) (C 2) g (g + gap) (radialLimit py pz gap)

def tangentSquare : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

/-- The tangent density is continuous, hence integrable on the tangent square, for every state.
When a metric scale is zero this is only Lean's convention `x / 0 = 0`. In a layer solution
the scales are positive. -/
theorem tangent_integrable (m : Moment) (plus : Bool) (p : Triple) (y : State) :
    IntegrableOn (tangentDensity m plus p y) tangentSquare := by
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  apply Continuous.continuousOn
  unfold tangentDensity
  apply Continuous.fun_mul
  · unfold angularMomentum axialMomentum tangentProfile lorentzFactor
    fun_prop
  · apply radialPrimitive_continuous
    all_goals
      first
      | cases m <;> dsimp [coefficients, angularMomentum, axialMomentum, lorentzFactor] <;> fun_prop
      | dsimp [ceiling, angularMomentum, axialMomentum, lorentzFactor]
        fun_prop (disch := intros; positivity)

def source (m : Moment) (p : Triple) (y : State) : ℝ :=
  (∫ ηζ in tangentSquare, tangentDensity m false p y ηζ) +
  (∫ ηζ in tangentSquare, tangentDensity m true p y ηζ)

/-- Right side of the twelve reduced field equations. Energy density, pressures and angular
momentum density are in units of `8π` times the physical quantity and include the Maxwell
terms. The electric and magnetic variables are signed. -/
def rhs (p : Triple) (y : State) : State :=
  let N := y 0
  let ℓ := y 1
  let D := y 2
  let β := y 3
  let a := y 4
  let b := y 5
  let c := y 6
  let k := y 7
  let e := y 8
  let B := y 9
  let T := a + b + c
  let ε := e ^ 2 + B ^ 2 + source .energy p y
  let ps := B ^ 2 - e ^ 2 + source .radial p y
  let pφ := e ^ 2 + B ^ 2 + source .angular p y
  let pz := e ^ 2 - B ^ 2 + source .axial p y
  let j := -2 * e * B + source .momentum p y
  let tr := ps + pφ + pz
  ![N*a, ℓ*c, D*b, 2*N*k/ℓ, 2*k^2 + (ε+tr)/2 - T*a, -(ε-tr+2*pz)/2 - T*b,
    -2*k^2 - (ε-tr+2*pφ)/2 - T*c, j - (2*c+b)*k, source .charge p y - (b+c)*e,
    -source .current p y - (a+b)*B - 2*k*e, N*e + β*ℓ*B, ℓ*B]

def normalConstraint (p : Triple) (y : State) : ℝ :=
  y 4 * y 5 + y 4 * y 6 + y 5 * y 6 + y 7 ^ 2 - (y 9 ^ 2 - y 8 ^ 2 + source .radial p y)

def vacuumExit (p : Triple) (y : State) : Prop :=
  ∀ plus ηζ, ηζ ∈ tangentSquare →
    let L := angularMomentum plus ηζ.1
    let Z := axialMomentum ηζ.2
    ceiling plus L Z < killingEnergy (y 0) (y 1) (y 2) (y 3) (y 10) (y 11) (chargeRatio p) L Z 0

/-- A strict exit gap on the whole tangent square makes every continuum matter source zero. -/
theorem source_zero_of_vacuum (m : Moment) {p : Triple} {y : State} (hN : 0 < y 0)
    (hv : vacuumExit p y) : source m p y = 0 := by
  have hempty (plus : Bool) (v : ℝ × ℝ) (hv' : v ∈ tangentSquare) :
      tangentDensity m plus p y v = 0 := by
    let L := angularMomentum plus v.1
    let Z := axialMomentum v.2
    let κ := chargeRatio p
    let g := lorentzFactor ((L - κ * y 11) / y 1) (Z / y 2) 0
    have h := hv plus v hv'
    change ceiling plus L Z < y 0 * g - y 3 * (L - κ * y 11) - κ * y 10 at h
    have hg : (ceiling plus L Z + y 3 * (L - κ * y 11) + κ * y 10) / y 0 - g ≤ 0 := by
      apply sub_nonpos.mpr
      rw [div_le_iff₀ hN]
      linarith [mul_comm (y 0) g]
    unfold tangentDensity
    dsimp only
    rw [radialPrimitive_of_nonpositive_gap _ _ _ _ _ hg, mul_zero]
  unfold source
  rw [setIntegral_eq_zero_of_forall_eq_zero (hempty false),
    setIntegral_eq_zero_of_forall_eq_zero (hempty true), add_zero]

/-- Every matter source vanishes at each cap radius `0 < t ≤ 1`, for every input in the box.
The state carries the cap lapse, circumference, axial scale and potential, with no shift or
electric potential. Its derivative and field entries do not affect the sources. -/
theorem cap_sources_zero (m : Moment) {p : Triple} (hp : p ∈ inputBox) {t : ℝ} (ht : 0 < t)
    (ht₁ : t ≤ 1) {y : State} (hN : y 0 = capLapse (seedX p) t) (hℓ : y 1 = t / y 0)
    (hD : y 2 = y 0) (hβ : y 3 = 0) (hAt : y 10 = 0) (hAy : y 11 = capPotential (seedX p) t) :
    source m p y = 0 := by
  have hpos : 0 < y 0 := by rw [hN, capLapse]; positivity
  refine source_zero_of_vacuum m hpos fun plus ηζ hηζ ↦ ?_
  have h := Fixture.empty_cap hp plus (abs_le.mpr hηζ.1) (axialMomentum ηζ.2) 0 ht ht₁
  dsimp only
  rw [hℓ, hD, hβ, hAt, hAy, hN]
  simpa [ceiling, lorentzFactor, angularMomentum, seedX, chargeRatio] using h

theorem seed_vacuum (p : Triple) : vacuumExit p (seed p) := by
  intro plus ηζ _
  let L := angularMomentum plus ηζ.1
  let Z := axialMomentum ηζ.2
  change ceiling plus L Z < killingEnergy 1 1 1 0 0 0 (chargeRatio p) L Z 0
  simp only [killingEnergy, mul_zero, sub_zero, div_one, one_mul, zero_mul, ceiling]
  have hdef : 0 < Fixture.deficit plus := by cases plus <;> norm_num [Fixture.deficit]
  exact sub_lt_self _ (div_pos hdef (by unfold lorentzFactor; positivity))

theorem seed_normal_constraint (p : Triple) : normalConstraint p (seed p) = 0 := by
  have hz := source_zero_of_vacuum .radial (by change (0 : ℝ) < 1; norm_num) (seed_vacuum p)
  unfold normalConstraint
  rw [hz]
  let x := seedX p
  let H := seedRadius p * (1 + x ^ 2) ^ 3
  let b := 2 * x ^ 2 / H
  let c := (1 - x ^ 2) / H
  change b * b + b * c + b * c + 0 ^ 2 - ((-2 * x / H) ^ 2 - 0 ^ 2 + 0) = 0
  linarith only [seed_constraint x H]

/-- Physical hypotheses for a layer trajectory. Constraint closure and the strict exit gap
are explicit obligations even when a solution to the evolution equations is available. -/
structure IsLayer (p : Triple) (y : ℝ → State) : Prop where
  initial : y 0 = seed p
  scales : ∀ r ∈ Icc 0 (36 * δ), 0 < y r 0 ∧ 0 < y r 1 ∧ 0 < y r 2
  flow : ∀ r ∈ Icc 0 (36 * δ), HasDerivWithinAt y (rhs p (y r)) (Icc 0 (36 * δ)) r
  constraint : ∀ r ∈ Icc 0 (36 * δ), normalConstraint p (y r) = 0
  exitGap : vacuumExit p (y (36 * δ))

def cut (y : Triple → ℝ → State) (p : Triple) : Triple :=
  let exit := y p (36 * δ)
  ![seedRadius p * exit 1, exit 8, exit 9]

/-- Conditional match at the cut. If every input in the box has a layer solution (`IsLayer`),
and the shooting update satisfies the centre bound, is differentiable on the box and has
derivative norm at most `q < 1`, then some input in the box attains `cutTarget` exactly.
Existence of the family and all the bounds are hypotheses. -/
theorem nearby_match_of_enclosures (y : Triple → ℝ → State) (q : ℝ≥0) (hq : q < 1)
    (hlayer : ∀ p ∈ inputBox, IsLayer p (y p))
    (hcentre : dist (shootingStep (cut y) boxCentre) boxCentre ≤ (1 - (q : ℝ)) * boxRadius)
    (hderiv : ∀ p ∈ inputBox, DifferentiableAt ℝ (shootingStep (cut y)) p)
    (hbound : ∀ p ∈ inputBox, ‖fderiv ℝ (shootingStep (cut y)) p‖₊ ≤ q) :
    ∃ p ∈ inputBox, IsLayer p (y p) ∧ cut y p = cutTarget := by
  obtain ⟨p, hp, hcut⟩ := exists_cut_of_derivative_bounds (cut y) q hq hcentre hderiv hbound
  exact ⟨p, hp, hlayer p hp, hcut⟩

end SKEFTHawking.MagnetizedCore.Layer
