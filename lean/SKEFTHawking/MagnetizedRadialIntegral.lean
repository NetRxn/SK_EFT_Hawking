import SKEFTHawking.MagnetizedMoments
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact radial momentum integration for the linear energy cutoff

At fixed canonical tangent momenta, put `g = √(1 + p² + z²)` and `G = √(g² + s²)`.
The count, energy and inverse-energy moments span all the even sources used in the
circular field equations. Radial pressure uses `s²/G = G - g²/G`. Normalization,
lapse, tangent profile and the factor from reflecting the radial half-line multiply
these integrals. No tangent quadrature or spatial ODE is evaluated here.
-/

noncomputable section

namespace SKEFTHawking.MagnetizedCore

private def shell (g s : ℝ) : ℝ := Real.sqrt (g ^ 2 + s ^ 2)

private theorem shell_pos {g : ℝ} (hg : 0 < g) (s : ℝ) : 0 < shell g s := by
  unfold shell
  positivity

private theorem shell_sq (g s : ℝ) : shell g s ^ 2 = g ^ 2 + s ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem shell_deriv {g : ℝ} (hg : 0 < g) (s : ℝ) :
    HasDerivAt (shell g) (s / shell g s) s := by
  have h := (((hasDerivAt_id s).pow 2).const_add (g ^ 2)).sqrt (by dsimp; positivity)
  apply h.congr_deriv
  simp [shell]
  ring

private theorem inverse_shell_primitive {g : ℝ} (hg : 0 < g) (s : ℝ) :
    HasDerivAt (fun t ↦ Real.arsinh (t / g)) (1 / shell g s) s := by
  have h := ((hasDerivAt_id s).div_const g).arsinh
  have hrad : 1 + (s / g) ^ 2 = (g ^ 2 + s ^ 2) / g ^ 2 := by field_simp
  apply h.congr_deriv
  simp only [id_eq, smul_eq_mul, hrad, Real.sqrt_div (by positivity : 0 ≤ g ^ 2 + s ^ 2),
    Real.sqrt_sq hg.le]
  unfold shell
  field_simp

private def shellPrimitive (g s : ℝ) : ℝ := (s * shell g s + g ^ 2 * Real.arsinh (s / g)) / 2

private theorem shell_primitive_deriv {g : ℝ} (hg : 0 < g) (s : ℝ) :
    HasDerivAt (shellPrimitive g) (shell g s) s := by
  have h := (((hasDerivAt_id s).mul (shell_deriv hg s)).add
    ((inverse_shell_primitive hg s).const_mul (g ^ 2))).div_const 2
  apply h.congr_deriv
  simp only [id_eq, one_mul]
  field_simp [(shell_pos hg s).ne']
  nlinarith only [shell_sq g s]

/-- Primitive from zero for the count, energy and inverse-energy basis with coefficients
`a,b,c`. The local cutoff ceiling is `h`. -/
def radialPrimitive (a b c g h s : ℝ) : ℝ :=
  a * (h * s - shellPrimitive g s) +
  b * (h * shellPrimitive g s - g ^ 2 * s - s ^ 3 / 3) +
  c * (h * Real.arsinh (s / g) - s)

private theorem radial_primitive_deriv (a b c g h s : ℝ) (hg : 0 < g) :
    HasDerivAt (radialPrimitive a b c g h)
      ((h - shell g s) * (a + b * shell g s + c / shell g s)) s := by
  have id' := hasDerivAt_id s
  have G := shell_primitive_deriv hg s
  have I := inverse_shell_primitive hg s
  have ha := ((id'.const_mul h).sub G).const_mul a
  have hb := (((G.const_mul h).sub (id'.const_mul (g ^ 2))).sub
    ((id'.pow 3).div_const 3)).const_mul b
  have hc := ((I.const_mul h).sub id').const_mul c
  apply ((ha.add hb).add hc).congr_deriv
  simp only [id_eq, mul_one, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [(shell_pos hg s).ne']
  have he := shell_sq g s
  linear_combination b * shell g s * he

/-- Exact positive-part integral from zero to the support edge, valid across grazing.
For count use `(1,0,0)`, energy `(0,1,0)`, inverse energy `(0,0,1)`, and pressure
`(0,1,-g²)`. At a nonpositive gap the integral and its closed form both vanish. -/
theorem radial_moment_exact (a b c p z gap : ℝ) :
    let g := lorentzFactor p z 0
    let h := g + gap
    let S := radialLimit p z gap
    (∫ s in (0 : ℝ)..S, max 0 (h - lorentzFactor p z s) *
      (a + b * lorentzFactor p z s + c / lorentzFactor p z s)) = radialPrimitive a b c g h S := by
  let g := lorentzFactor p z 0
  let S := radialLimit p z gap
  have hg : 0 < g := by dsimp [g, lorentzFactor]; positivity
  have hγ (s : ℝ) : lorentzFactor p z s = shell g s := by
    unfold shell g lorentzFactor
    rw [Real.sq_sqrt (by positivity)]
    simp
  change (∫ s in (0 : ℝ)..S, max 0 (g + gap - lorentzFactor p z s) *
    (a + b * lorentzFactor p z s + c / lorentzFactor p z s)) = _
  by_cases hgap : gap ≤ 0
  · simp [S, radialLimit, max_eq_right hgap, radialPrimitive, shellPrimitive]
  have hs : 0 ≤ S := Real.sqrt_nonneg _
  have hs₂ : S ^ 2 = gap * (2 * g + gap) := by
    simp [S, radialLimit, g, max_eq_left (le_of_not_ge hgap), Real.sq_sqrt
      (show 0 ≤ gap * (2 * lorentzFactor p z 0 + gap) by
        have := lt_of_not_ge hgap
        positivity)]
  have hpos := lt_of_not_ge hgap
  calc
    _ = ∫ s in (0 : ℝ)..S, (g + gap - shell g s) * (a + b * shell g s + c / shell g s) := by
      apply intervalIntegral.integral_congr
      intro s hs'
      rw [Set.uIcc_of_le hs] at hs'
      have hle : shell g s ≤ g + gap := by
        apply (sq_le_sq₀ (shell_pos hg s).le (by linarith)).mp
        nlinarith only [shell_sq g s, hs₂, sq_le_sq₀ hs'.1 hs |>.mpr hs'.2]
      simp only [hγ, max_eq_right (sub_nonneg.mpr hle)]
    _ = _ := by
      have hc : Continuous (fun s ↦
          (g + gap - shell g s) * (a + b * shell g s + c / shell g s)) := by
        unfold shell
        fun_prop (disch := intros; positivity)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ radial_primitive_deriv a b c g (g + gap) s hg) (hc.intervalIntegrable 0 S)]
      simp [radialPrimitive, shellPrimitive, g, S]

/-- Continuity of the closed-form moments through a varying support edge. -/
theorem radialPrimitive_continuous {X : Type*} [TopologicalSpace X] {a b c p z gap : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hp : Continuous p)
    (hz : Continuous z) (hgap : Continuous gap) :
    Continuous (fun t ↦ radialPrimitive (a t) (b t) (c t) (lorentzFactor (p t) (z t) 0)
      (lorentzFactor (p t) (z t) 0 + gap t) (radialLimit (p t) (z t) (gap t))) := by
  let g := fun t ↦ lorentzFactor (p t) (z t) 0
  let S := fun t ↦ radialLimit (p t) (z t) (gap t)
  have hG : Continuous g := by unfold g lorentzFactor; fun_prop
  have hS : Continuous S := by unfold S radialLimit lorentzFactor; fun_prop
  have hI : Continuous (fun t ↦ Real.arsinh (S t / g t)) :=
    Real.continuous_arsinh.comp (hS.div hG (fun t ↦ by unfold g lorentzFactor; positivity))
  have hP : Continuous (fun t ↦ shellPrimitive (g t) (S t)) := by
    unfold shellPrimitive shell
    fun_prop
  change Continuous (fun t ↦ radialPrimitive (a t) (b t) (c t) (g t) (g t + gap t) (S t))
  unfold radialPrimitive
  fun_prop

theorem radialPrimitive_of_nonpositive_gap (a b c p z : ℝ) {gap : ℝ} (hg : gap ≤ 0) :
    radialPrimitive a b c (lorentzFactor p z 0) (lorentzFactor p z 0 + gap)
      (radialLimit p z gap) = 0 := by
  simp [radialLimit, max_eq_right hg, radialPrimitive, shellPrimitive]

/-- The physical pressure integrand is the energy basis minus `g²` times the inverse-energy
basis. This evaluates the continuum pressure itself before multiplying by the tangent density. -/
theorem radial_pressure_exact (p z gap : ℝ) :
    let g := lorentzFactor p z 0
    let h := g + gap
    let S := radialLimit p z gap
    (∫ s in (0 : ℝ)..S, max 0 (h - lorentzFactor p z s) * (s ^ 2 / lorentzFactor p z s)) =
      radialPrimitive 0 1 (-(g ^ 2)) g h S := by
  dsimp only
  rw [← radial_moment_exact]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  congr 1
  have hpos : 0 < lorentzFactor p z s := by unfold lorentzFactor; positivity
  have h₁ : lorentzFactor p z s ^ 2 = _ := Real.sq_sqrt (by positivity)
  have h₂ : lorentzFactor p z 0 ^ 2 = _ := Real.sq_sqrt (by positivity)
  field_simp [hpos.ne']
  nlinarith only [h₁,h₂]

/-- Normalized compact tangent law in each of the two rescaled canonical momenta. -/
def tangentProfile (η : ℝ) := 315 / 256 * max 0 (1 - η ^ 2) ^ 4

theorem tangent_profile_positive_iff (η : ℝ) : 0 < tangentProfile η ↔ |η| < 1 := by
  rw [tangentProfile, mul_pos_iff_of_pos_left (by norm_num)]
  rw [← sq_lt_sq₀ (abs_nonneg η) (by norm_num : (0 : ℝ) ≤ 1), sq_abs, one_pow]
  by_cases h : η ^ 2 < 1
  · exact iff_of_true (pow_pos (lt_max_of_lt_right (sub_pos.mpr h)) _) h
  · simp [max_eq_left (sub_nonpos.mpr (le_of_not_gt h)), h]

theorem tangent_profile_mass : (∫ η in (-1 : ℝ)..1, tangentProfile η) = 1 := by
  let F (t : ℝ) := 315 / 256 * (t - 4 / 3 * t ^ 3 + 6 / 5 * t ^ 5 - 4 / 7 * t ^ 7 + t ^ 9 / 9)
  have deriv (t : ℝ) (ht : t ∈ Set.uIcc (-1 : ℝ) 1) : HasDerivAt F (tangentProfile t) t := by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h := hasDerivAt_id t
    have h₅ := (h.sub ((h.pow 3).const_mul (4 / 3))).add ((h.pow 5).const_mul (6 / 5))
    have hd := (h₅.sub ((h.pow 7).const_mul (4 / 7))).add ((h.pow 9).div_const 9)
    apply (hd.const_mul (315 / 256)).congr_deriv
    have hsq : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ t + 1 by
      linarith only [ht.1])]
    simp [tangentProfile, max_eq_right (sub_nonneg.mpr hsq)]
    ring
  have hc : Continuous tangentProfile := by unfold tangentProfile; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (hc.intervalIntegrable _ _)]
  norm_num [F]

end SKEFTHawking.MagnetizedCore
