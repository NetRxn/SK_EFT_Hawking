import SKEFTHawking.NoHairTheorem
import Mathlib

/-!
# Black-hole mechanics on the Kerr family

Units `G = c = 1` as in `NoHairTheorem.KerrFamilyParams`, which holds `(M, J)` with `M > 0` and
`J² ≤ M⁴`. With `s = √(M⁴ - J²)` (`root`) the horizon area, the surface gravity and the angular
velocity of the horizon are

* `A = 8π (M² + s)`, `κ = s / (2M (M² + s))`, `Ω = J / (2M (M² + s))`.

These are definitions here. `area_eq_horizon`, `surfaceGravity_eq_horizon` and
`angularVelocity_eq_horizon` give their usual form in terms of `r₊ = M + s/M` and `a = J/M`. They
are not derived from the metric, and the constancy of `κ` over the horizon is not proved.

**Results.**

* `first_law`: `dM = (κ/8π) dA + Ω dJ` along every differentiable path below extremality.
* `smarr`: `M = 2 (κ A/8π + Ω J)`.
* `mass_sq_eq`: `M² = m² + J²/(4 m²)` for the irreducible mass `m = √(A/16π)`; the part of the mass
  above `m` is at most the fraction `1 - 1/√2` (`extractable_fraction_le`), with equality exactly
  at extremality (`extractable_fraction_eq_iff`).
* `merger_mass_ge`: if the final area is at least the sum of the initial areas, then
  `√(m₁² + m₂²) ≤ M_f`. At most half of the mass is radiated for any masses and spins
  (`merger_half`), attained for equal extremal holes (`merger_half_attained`), and at most the
  fraction `1 - 1/√2` without spin (`merger_no_spin`, `merger_no_spin_attained`). The
  area inequality is a hypothesis.
* `surfaceGravity_eq_zero_iff` and `area_extremal`: `κ = 0` exactly at `J² = M⁴`, where
  `A = 8πM² > 0`.
* `hasDerivAt_surfaceGravity` and its sign: at fixed `J` the surface gravity falls with `M` for
  `J² < (2√3 - 3) M⁴` and rises above it. `heatCapacity_neg_iff` and `heatCapacity_pos_iff` are the
  same for the heat capacity at fixed `J`. The turning point is `J/M² = 0.681...`
  (`turning_point_bounds`).

**Credit.** All of this is textbook material: Bardeen, Carter and Hawking for the laws, Smarr for
the mass formula, Christodoulou for the irreducible mass, Hawking for the area bound on mergers and
Davies for the turning point (attributions from memory).
-/

namespace SKEFTHawking.KerrThermodynamics

open SKEFTHawking.NoHairTheorem SKEFTHawking.ExactSolutions
open Real

noncomputable section

/-- `s = √(M⁴ - J²)`, zero at extremality and `M²` without rotation. -/
def root (M J : ℝ) : ℝ := √(M ^ 4 - J ^ 2)

/-- The horizon area `A = 8π (M² + s)`. -/
def area (M J : ℝ) : ℝ := 8 * π * (M ^ 2 + root M J)

/-- The surface gravity `κ = s / (2M (M² + s))`. -/
def surfaceGravity (M J : ℝ) : ℝ := root M J / (2 * M * (M ^ 2 + root M J))

/-- The angular velocity of the horizon `Ω = J / (2M (M² + s))`. -/
def angularVelocity (M J : ℝ) : ℝ := J / (2 * M * (M ^ 2 + root M J))

/-- The irreducible mass `m = √(A / 16π)`. -/
def irreducibleMass (M J : ℝ) : ℝ := √(area M J / (16 * π))

/-! ## The square root -/

/-- `s ≥ 0`. -/
theorem root_nonneg (M J : ℝ) : 0 ≤ root M J := Real.sqrt_nonneg _

/-- `s² = M⁴ - J²` on the family. -/
theorem root_sq {M J : ℝ} (h : J ^ 2 ≤ M ^ 4) : root M J ^ 2 = M ^ 4 - J ^ 2 :=
  Real.sq_sqrt (sub_nonneg.2 h)

/-- `s > 0` below extremality. -/
theorem root_pos {M J : ℝ} (h : J ^ 2 < M ^ 4) : 0 < root M J := Real.sqrt_pos.2 (sub_pos.2 h)

/-- `s = M²` without rotation. -/
theorem root_zero (M : ℝ) : root M 0 = M ^ 2 := by
  rw [root, show M ^ 4 - 0 ^ 2 = (M ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg M)]

/-- `s ≤ M²` on the family. -/
theorem root_le (M J : ℝ) : root M J ≤ M ^ 2 :=
  Real.sqrt_le_iff.2 ⟨sq_nonneg M, by nlinarith [sq_nonneg J]⟩

/-! ## The usual form of the definitions, and the case without rotation -/

/-- `A = 4π (r₊² + a²)` with `r₊ = M + s/M` and `a = J/M`. -/
theorem area_eq_horizon (k : KerrFamilyParams) :
    area k.M k.J = 4 * π * ((k.M + root k.M k.J / k.M) ^ 2 + (k.J / k.M) ^ 2) := by
  have hM := k.hM_pos.ne'
  have h := root_sq k.h_subext
  unfold area
  field_simp
  linear_combination (-4 : ℝ) * h

/-- `κ = (r₊ - M) / (r₊² + a²)`. -/
theorem surfaceGravity_eq_horizon (k : KerrFamilyParams) :
    surfaceGravity k.M k.J = (k.M + root k.M k.J / k.M - k.M) /
      ((k.M + root k.M k.J / k.M) ^ 2 + (k.J / k.M) ^ 2) := by
  have hM := k.hM_pos.ne'
  have h := root_sq k.h_subext
  have e : (k.M + root k.M k.J / k.M) ^ 2 + (k.J / k.M) ^ 2 = 2 * (k.M ^ 2 + root k.M k.J) := by
    field_simp
    linear_combination h
  rw [e, surfaceGravity, add_sub_cancel_left, div_div]
  congr 1
  ring

/-- `Ω = a / (r₊² + a²)`. -/
theorem angularVelocity_eq_horizon (k : KerrFamilyParams) :
    angularVelocity k.M k.J = k.J / k.M /
      ((k.M + root k.M k.J / k.M) ^ 2 + (k.J / k.M) ^ 2) := by
  have hM := k.hM_pos.ne'
  have h := root_sq k.h_subext
  have e : (k.M + root k.M k.J / k.M) ^ 2 + (k.J / k.M) ^ 2 = 2 * (k.M ^ 2 + root k.M k.J) := by
    field_simp
    linear_combination h
  rw [e, angularVelocity, div_div]
  congr 1
  ring

/-- Without rotation the area is `schwarzschildArea`. -/
theorem area_zero (M : ℝ) : area M 0 = schwarzschildArea M := by
  rw [area, root_zero, schwarzschild_area_eq_16pi_M_sq]
  ring

/-- Without rotation `κ = 1/(4M)`. -/
theorem surfaceGravity_zero {M : ℝ} (hM : 0 < M) : surfaceGravity M 0 = 1 / (4 * M) := by
  rw [surfaceGravity, root_zero]
  field_simp
  ring

/-! ## First law and Smarr relation -/

/-- The derivative of the area along a path `(M(t), J(t))`, written with `κ` and `Ω`. -/
theorem hasDerivAt_area {M J : ℝ → ℝ} {M' J' t : ℝ} (hM : HasDerivAt M M' t)
    (hJ : HasDerivAt J J' t) (hpos : 0 < M t) (hsub : J t ^ 2 < M t ^ 4) :
    HasDerivAt (fun u => area (M u) (J u))
      (8 * π / surfaceGravity (M t) (J t) * (M' - angularVelocity (M t) (J t) * J')) t := by
  have hs := root_pos hsub
  have h1 : HasDerivAt (fun u => root (M u) (J u))
      ((4 * M t ^ 3 * M' - 2 * J t * J') / (2 * root (M t) (J t))) t := by
    refine (((hM.fun_pow 4).fun_sub (hJ.fun_pow 2)).sqrt (sub_pos.2 hsub).ne').congr_deriv ?_
    rw [root]
    push_cast
    ring
  refine (((hM.fun_pow 2).fun_add h1).const_mul (8 * π)).congr_deriv ?_
  unfold surfaceGravity angularVelocity
  have h2 : M t ^ 2 + root (M t) (J t) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

/-- **First law**: `dM = (κ/8π) dA + Ω dJ` along every differentiable path below extremality. -/
theorem first_law {M J : ℝ → ℝ} {M' J' A' t : ℝ} (hM : HasDerivAt M M' t)
    (hJ : HasDerivAt J J' t) (hA : HasDerivAt (fun u => area (M u) (J u)) A' t)
    (hpos : 0 < M t) (hsub : J t ^ 2 < M t ^ 4) :
    M' = surfaceGravity (M t) (J t) / (8 * π) * A' + angularVelocity (M t) (J t) * J' := by
  have hs := root_pos hsub
  have hκ : 0 < surfaceGravity (M t) (J t) := by unfold surfaceGravity; positivity
  rw [hA.unique (hasDerivAt_area hM hJ hpos hsub)]
  field_simp
  ring

/-- **Smarr relation**: `M = 2 (κ A/8π + Ω J)`, extremality included. -/
theorem smarr (k : KerrFamilyParams) :
    k.M = 2 * (surfaceGravity k.M k.J * area k.M k.J / (8 * π) +
      angularVelocity k.M k.J * k.J) := by
  have hM := k.hM_pos
  have hs := root_nonneg k.M k.J
  have h := root_sq k.h_subext
  have h2 : k.M ^ 2 + root k.M k.J ≠ 0 := by positivity
  unfold surfaceGravity area angularVelocity
  field_simp
  linear_combination (-1 : ℝ) * h

/-! ## The irreducible mass -/

/-- `m² = (M² + s)/2`. -/
theorem irreducibleMass_sq (M J : ℝ) : irreducibleMass M J ^ 2 = (M ^ 2 + root M J) / 2 := by
  have hs := root_nonneg M J
  rw [irreducibleMass, Real.sq_sqrt (by unfold area; positivity), area]
  field_simp
  ring

/-- `m > 0` for every member of the family. -/
theorem irreducibleMass_pos (k : KerrFamilyParams) : 0 < irreducibleMass k.M k.J := by
  have hM := k.hM_pos
  have hs := root_nonneg k.M k.J
  exact Real.sqrt_pos.2 (by unfold area; positivity)

/-- Without rotation the irreducible mass is the mass. -/
theorem irreducibleMass_zero {M : ℝ} (hM : 0 ≤ M) : irreducibleMass M 0 = M := by
  have h0 : 0 ≤ irreducibleMass M 0 := Real.sqrt_nonneg _
  refine (sq_eq_sq₀ h0 hM).1 ?_
  rw [irreducibleMass_sq, root_zero]
  ring

/-- **Mass formula with the irreducible mass**: `M² = m² + J²/(4 m²)`. -/
theorem mass_sq_eq (k : KerrFamilyParams) :
    k.M ^ 2 = irreducibleMass k.M k.J ^ 2 + k.J ^ 2 / (4 * irreducibleMass k.M k.J ^ 2) := by
  have hM := k.hM_pos
  have hs := root_nonneg k.M k.J
  have h := root_sq k.h_subext
  have h2 : k.M ^ 2 + root k.M k.J ≠ 0 := by positivity
  rw [irreducibleMass_sq]
  field_simp
  linear_combination (-4 : ℝ) * h

/-- `m ≤ M`. -/
theorem irreducibleMass_le (k : KerrFamilyParams) : irreducibleMass k.M k.J ≤ k.M := by
  refine (sq_le_sq₀ (irreducibleMass_pos k).le k.M_nonneg).1 ?_
  rw [irreducibleMass_sq]
  linarith [root_le k.M k.J]

/-- **Bound on the extractable mass**: the fraction of the mass above the irreducible mass is at
most `1 - 1/√2`. -/
theorem extractable_fraction_le (k : KerrFamilyParams) :
    1 - irreducibleMass k.M k.J / k.M ≤ 1 - 1 / √2 := by
  have hM := k.hM_pos
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [sub_le_sub_iff_left, div_le_div_iff₀ h2 hM, one_mul]
  refine (sq_le_sq₀ hM.le (by have := irreducibleMass_pos k; positivity)).1 ?_
  rw [mul_pow, irreducibleMass_sq, Real.sq_sqrt zero_le_two]
  linarith [root_nonneg k.M k.J]

/-- **The bound is attained exactly at extremality.** -/
theorem extractable_fraction_eq_iff (k : KerrFamilyParams) :
    1 - irreducibleMass k.M k.J / k.M = 1 - 1 / √2 ↔ k.J ^ 2 = k.M ^ 4 := by
  have hM := k.hM_pos
  have h2 : (0 : ℝ) < √2 := by positivity
  have h := root_sq k.h_subext
  rw [sub_right_inj, div_eq_div_iff hM.ne' h2.ne', one_mul,
    ← sq_eq_sq₀ (by have := irreducibleMass_pos k; positivity) hM.le, mul_pow, irreducibleMass_sq,
    Real.sq_sqrt zero_le_two]
  constructor
  · intro h3
    have h4 : root k.M k.J = 0 := by linarith
    rw [h4] at h
    linarith
  · intro h3
    have h4 : root k.M k.J = 0 := by rw [root, h3, sub_self, Real.sqrt_zero]
    rw [h4]
    ring

/-! ## Mergers -/

/-- **Lower bound on the final mass of a merger.** If the area of the final black hole is at least
the sum of the initial areas, then `√(m₁² + m₂²) ≤ M_f`. The area inequality is a hypothesis. -/
theorem merger_mass_ge (k₁ k₂ kf : KerrFamilyParams)
    (hA : area k₁.M k₁.J + area k₂.M k₂.J ≤ area kf.M kf.J) :
    √(irreducibleMass k₁.M k₁.J ^ 2 + irreducibleMass k₂.M k₂.J ^ 2) ≤ kf.M := by
  have h1 : (k₁.M ^ 2 + root k₁.M k₁.J) + (k₂.M ^ 2 + root k₂.M k₂.J) ≤
      kf.M ^ 2 + root kf.M kf.J := by
    unfold area at hA
    rw [← mul_add] at hA
    exact le_of_mul_le_mul_left hA (by positivity)
  refine Real.sqrt_le_iff.2 ⟨kf.M_nonneg, ?_⟩
  rw [irreducibleMass_sq, irreducibleMass_sq]
  linarith [root_le kf.M kf.J]

/-- **At most half of the mass is radiated**, for any masses and spins. -/
theorem merger_half (k₁ k₂ kf : KerrFamilyParams)
    (hA : area k₁.M k₁.J + area k₂.M k₂.J ≤ area kf.M kf.J) : (k₁.M + k₂.M) / 2 ≤ kf.M := by
  have h := (Real.sqrt_le_iff.1 (merger_mass_ge k₁ k₂ kf hA)).2
  rw [irreducibleMass_sq, irreducibleMass_sq] at h
  refine abs_le_of_sq_le_sq' ?_ kf.M_nonneg |>.2
  nlinarith [root_nonneg k₁.M k₁.J, root_nonneg k₂.M k₂.J, sq_nonneg (k₁.M - k₂.M)]

/-- **One half is attained in `merger_half`**: two extremal holes of mass `M` have the total area of
one hole of mass `M` without rotation. -/
theorem merger_half_attained {M : ℝ} (hM : 0 < M) :
    ∃ k kf : KerrFamilyParams, k.M = M ∧ area k.M k.J + area k.M k.J = area kf.M kf.J ∧
      kf.M = (k.M + k.M) / 2 := by
  refine ⟨⟨M, M ^ 2, hM, (by ring : (M ^ 2) ^ 2 = M ^ 4).le⟩,
    KerrFamilyParams.schwarzschildAsKerr hM, rfl, ?_, ?_⟩
  · have h : root M (M ^ 2) = 0 := by
      rw [root, show M ^ 4 - (M ^ 2) ^ 2 = 0 by ring, Real.sqrt_zero]
    change area M (M ^ 2) + area M (M ^ 2) = area M 0
    rw [area, h, area, root_zero]
    ring
  · change M = (M + M) / 2
    ring

/-- **Without spin at most the fraction `1 - 1/√2` is radiated**, for any two masses. -/
theorem merger_no_spin (k₁ k₂ kf : KerrFamilyParams) (h₁ : k₁.J = 0) (h₂ : k₂.J = 0)
    (hA : area k₁.M k₁.J + area k₂.M k₂.J ≤ area kf.M kf.J) :
    1 - kf.M / (k₁.M + k₂.M) ≤ 1 - 1 / √2 := by
  have h := (Real.sqrt_le_iff.1 (merger_mass_ge k₁ k₂ kf hA)).2
  rw [h₁, h₂, irreducibleMass_zero k₁.M_nonneg, irreducibleMass_zero k₂.M_nonneg] at h
  have hs : 0 < k₁.M + k₂.M := add_pos k₁.hM_pos k₂.hM_pos
  have hf := kf.hM_pos
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [sub_le_sub_iff_left, div_le_div_iff₀ h2 hs, one_mul]
  refine (sq_le_sq₀ hs.le (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (k₁.M - k₂.M)]

/-- **The bound of `merger_no_spin` is attained**: two holes without rotation of the same mass `M`
have the total area of one hole without rotation of mass `√2 M`. -/
theorem merger_no_spin_attained {M : ℝ} (hM : 0 < M) :
    ∃ k kf : KerrFamilyParams, k.M = M ∧ k.J = 0 ∧ kf.J = 0 ∧
      area k.M k.J + area k.M k.J = area kf.M kf.J ∧ 1 - kf.M / (k.M + k.M) = 1 - 1 / √2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0 : (0 : ℝ) < √2 := by positivity
  refine ⟨KerrFamilyParams.schwarzschildAsKerr hM,
    KerrFamilyParams.schwarzschildAsKerr (mul_pos h0 hM), rfl, rfl, rfl, ?_, ?_⟩
  · change area M 0 + area M 0 = area (√2 * M) 0
    rw [area, area, root_zero, root_zero, mul_pow, h2]
    ring
  · change 1 - √2 * M / (M + M) = 1 - 1 / √2
    congr 1
    field_simp
    linarith

/-! ## Zero surface gravity -/

/-- **The surface gravity vanishes exactly at extremality.** -/
theorem surfaceGravity_eq_zero_iff (k : KerrFamilyParams) :
    surfaceGravity k.M k.J = 0 ↔ k.J ^ 2 = k.M ^ 4 := by
  have hM := k.hM_pos
  have hs := root_nonneg k.M k.J
  have h2 : 2 * k.M * (k.M ^ 2 + root k.M k.J) ≠ 0 := by positivity
  rw [surfaceGravity, div_eq_zero_iff, or_iff_left h2, root,
    Real.sqrt_eq_zero (sub_nonneg.2 k.h_subext), sub_eq_zero, eq_comm]

/-- **The area does not vanish at zero surface gravity**: there `|J| = M²` and the area is
`8π|J| = 8πM²`, which depends on `J`. -/
theorem area_extremal (k : KerrFamilyParams) (h : surfaceGravity k.M k.J = 0) :
    area k.M k.J = 8 * π * |k.J| ∧ 0 < area k.M k.J := by
  have hJ := (surfaceGravity_eq_zero_iff k).1 h
  have hM := k.hM_pos
  have h1 : area k.M k.J = 8 * π * k.M ^ 2 := by
    rw [area, root, hJ, sub_self, Real.sqrt_zero, add_zero]
  have h2 : |k.J| = k.M ^ 2 := by
    rw [← abs_of_nonneg (sq_nonneg k.M), ← sq_eq_sq_iff_abs_eq_abs, hJ]
    ring
  exact ⟨by rw [h1, h2], by rw [h1]; positivity⟩

/-! ## The turning point of the surface gravity at fixed `J` -/

/-- **Derivative of `κ` in `M` at fixed `J`**:
`∂κ/∂M = (2M⁴ - 2M² s - s²) / (2M² s (M² + s))`. -/
theorem hasDerivAt_surfaceGravity {M J : ℝ} (hM : 0 < M) (hsub : J ^ 2 < M ^ 4) :
    HasDerivAt (fun M => surfaceGravity M J)
      ((2 * M ^ 4 - 2 * M ^ 2 * root M J - root M J ^ 2) /
        (2 * M ^ 2 * root M J * (M ^ 2 + root M J))) M := by
  have hs := root_pos hsub
  have h1 : HasDerivAt (fun M => root M J) (2 * M ^ 3 / root M J) M := by
    refine (((hasDerivAt_pow 4 M).sub_const (J ^ 2)).sqrt (sub_pos.2 hsub).ne').congr_deriv ?_
    rw [root]
    push_cast
    ring
  have h2 : M ^ 2 + root M J ≠ 0 := by positivity
  refine (h1.fun_div (((hasDerivAt_id' M).const_mul 2).fun_mul
    ((hasDerivAt_pow 2 M).fun_add h1)) (by positivity)).congr_deriv ?_
  field_simp
  push_cast
  ring

/-- `∂κ/∂M` is a negative multiple of `(2√3 - 3) M⁴ - J²`. -/
private lemma turning_factor {M J : ℝ} (hM : 0 < M) (hsub : J ^ 2 < M ^ 4) :
    ∃ P > 0, deriv (fun M => surfaceGravity M J) M = -P * ((2 * √3 - 3) * M ^ 4 - J ^ 2) := by
  have hs := root_pos hsub
  have h := root_sq hsub.le
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw : 1 < √3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hw' : 0 < √3 - 1 := by linarith
  refine ⟨(root M J + (√3 + 1) * M ^ 2) / (2 * M ^ 2 * root M J * (M ^ 2 + root M J) *
    (root M J + (√3 - 1) * M ^ 2)), by positivity, ?_⟩
  rw [(hasDerivAt_surfaceGravity hM hsub).deriv]
  have e1 : (2 * √3 - 3) * M ^ 4 - J ^ 2 =
      (root M J - (√3 - 1) * M ^ 2) * (root M J + (√3 - 1) * M ^ 2) := by
    linear_combination (-1 : ℝ) * h + M ^ 4 * h3
  have e2 : 2 * M ^ 4 - 2 * M ^ 2 * root M J - root M J ^ 2 =
      -((root M J - (√3 - 1) * M ^ 2) * (root M J + (√3 + 1) * M ^ 2)) := by
    linear_combination (-M ^ 4) * h3
  have h4 : root M J + (√3 - 1) * M ^ 2 ≠ 0 := by positivity
  have h5 : M ^ 2 + root M J ≠ 0 := by positivity
  rw [e1, e2]
  field_simp

/-- **Slow rotation: the hole heats as it loses mass** at fixed `J`. -/
theorem deriv_surfaceGravity_neg_iff {M J : ℝ} (hM : 0 < M) (hsub : J ^ 2 < M ^ 4) :
    deriv (fun M => surfaceGravity M J) M < 0 ↔ J ^ 2 < (2 * √3 - 3) * M ^ 4 := by
  obtain ⟨P, hP, h⟩ := turning_factor hM hsub
  rw [h, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hP, sub_pos]

/-- **Fast rotation: the hole cools as it loses mass** at fixed `J`. -/
theorem deriv_surfaceGravity_pos_iff {M J : ℝ} (hM : 0 < M) (hsub : J ^ 2 < M ^ 4) :
    0 < deriv (fun M => surfaceGravity M J) M ↔ (2 * √3 - 3) * M ^ 4 < J ^ 2 := by
  obtain ⟨P, hP, h⟩ := turning_factor hM hsub
  rw [h, neg_mul, ← mul_neg, mul_pos_iff_of_pos_left hP, neg_sub, sub_pos]

/-- **The turning point** is at `J² = (2√3 - 3) M⁴`. -/
theorem deriv_surfaceGravity_eq_zero_iff {M J : ℝ} (hM : 0 < M) (hsub : J ^ 2 < M ^ 4) :
    deriv (fun M => surfaceGravity M J) M = 0 ↔ J ^ 2 = (2 * √3 - 3) * M ^ 4 := by
  obtain ⟨P, hP, h⟩ := turning_factor hM hsub
  rw [h, mul_eq_zero, or_iff_right (neg_ne_zero.2 hP.ne'), sub_eq_zero, eq_comm]

/-- The heat capacity at fixed `J`, `C_J = (∂T/∂M)⁻¹` with `T = κ/2π`. By the first law
`dM = T dS` at fixed `J`, with `S = A/4`. At the turning point `∂T/∂M = 0` and the physical heat
capacity diverges, with opposite signs on the two sides; the inverse of zero is zero in Lean, so
`heatCapacity` has the value `0` there, which has no physical meaning. -/
def heatCapacity (M J : ℝ) : ℝ := (deriv (fun M => surfaceGravity M J / (2 * π)) M)⁻¹

/-- Without rotation `C = -8πM²`. -/
theorem heatCapacity_zero {M : ℝ} (hM : 0 < M) : heatCapacity M 0 = -(8 * π * M ^ 2) := by
  have hsub : (0 : ℝ) ^ 2 < M ^ 4 := by
    rw [zero_pow two_ne_zero]
    positivity
  rw [heatCapacity, ((hasDerivAt_surfaceGravity hM hsub).div_const (2 * π)).deriv, root_zero]
  field_simp
  ring

/-- **The heat capacity is negative below the turning point**, as for the hole without rotation. -/
theorem heatCapacity_neg_iff {M J : ℝ} (hM : 0 < M) (hsub : J ^ 2 < M ^ 4) :
    heatCapacity M J < 0 ↔ J ^ 2 < (2 * √3 - 3) * M ^ 4 := by
  rw [← deriv_surfaceGravity_neg_iff hM hsub, heatCapacity, inv_lt_zero, deriv_div_const,
    div_lt_iff₀ Real.two_pi_pos, zero_mul]

/-- **The heat capacity is positive between the turning point and extremality.** -/
theorem heatCapacity_pos_iff {M J : ℝ} (hM : 0 < M) (hsub : J ^ 2 < M ^ 4) :
    0 < heatCapacity M J ↔ (2 * √3 - 3) * M ^ 4 < J ^ 2 := by
  rw [← deriv_surfaceGravity_pos_iff hM hsub, heatCapacity, inv_pos, deriv_div_const,
    div_pos_iff_of_pos_right (by positivity)]

/-- The turning point lies strictly inside the family: `0.6812 < √(2√3 - 3) < 0.6813`. -/
theorem turning_point_bounds : 0.6812 < √(2 * √3 - 3) ∧ √(2 * √3 - 3) < 0.6813 := by
  have h1 : 1.73204 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √3 < 1.73206 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  exact ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num at h1 ⊢; linarith),
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num at h2 ⊢; linarith)⟩

end

end SKEFTHawking.KerrThermodynamics
