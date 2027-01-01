import SKEFTHawking.LossyDensityMode
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# A driven condensate coupled to a dark reservoir

The mean-field equations of Falque et al. (arXiv:2311.01392), appendix B, for a condensate `ψ` under
a coherent pump `F` and the density `R` of a dark reservoir, in one space dimension and in the frame
where the phase of the pump is removed:

`i ℏ ∂ₜψ = [-(ℏ²/2m) ∂ₓ² - i ℏ v ∂ₓ - Δ + U |ψ|² + U_R R - i ℏ (γ₀ + γ_in)/2] ψ + F + V ψ`,
`∂ₜR = -γ_R R + γ_in |ψ|²`.

`Δ` is the detuning of the pump as an energy, with the kinetic energy of the flow `v` included and
the reservoir shift not included. `V` is a real potential. The reservoir does not move with the
flow. Assumed signs: `ℏ, m, U, γ_R, n₀ > 0` and `U_R, γ₀, γ_in ≥ 0`.

* `stationary_iff`, `norm_pump_sq`: the uniform stationary state of density `n₀`, the pump that it
  needs and the intensity relation.
* `hasDerivAt_fieldForce`, `hasDerivAt_reservoirRate`: the linearisation of the local terms. The
  derivative terms of the equations are linear already, and together they give `IsPerturbation`.
* `isPerturbation_wave_iff`: the plane waves of the linear equations, exactly.
* `exists_isMode_iff`: a mode with growth rate `ζ` exists if and only if `charPoly = 0`.
* `isMode_iff_of_ne_zero`, `densityResponse`: the response to a potential.
* `cubic_roots_neg_iff`: the criterion of Routh and Hurwitz for a real cubic polynomial.
* `waves_decay_iff`: the criterion at one momentum for every stationary state at rest.
* `stable_iff`: **on the compensated branch `Δ = (U + U_R γ_in/γ_R) n₀` at rest, all waves decay if
  and only if `U_R γ_in n₀ < Γ (U n₀ + ℏ (Γ/2 + γ_R))`**, `Γ = γ₀ + γ_in`.
* `exists_growing_wave_of_slope_neg`, `not_stable_of_slope_neg`: for a condensate at rest
  (`v = 0`), at a negative slope of the intensity relation some plane wave grows at every
  sufficiently small nonzero momentum.
* `exists_wave_gap`: the waves at small momentum keep a distance from zero frequency, from
  `LossyDensityMode.exists_pole_free_disk`.

The derivation follows `E1_DYNAMIC_DARK_RESERVOIR.md` in
`docs/audits/2026-10-17-publication-substance-construction/`. Not covered: the decay of solutions
that are not plane waves, stability with flow, the nonlinear dynamics, the noise of the reservoir
and inhomogeneous states; the explicit solution of the reservoir equation with its memory and the
initial transient; the static, fast and frozen limits of the reservoir; the uniform error bounds for
the frozen and the adiabatic response; the endpoints of the interval of unstable momenta and the
oscillatory character of the instability above the threshold of `stable_iff`. The density is a
mean-field density, and no rate is taken from a device.
-/

noncomputable section

namespace SKEFTHawking.DarkReservoir

open Filter Topology
open scoped ComplexConjugate
open Complex (I)
open LossyDensityMode

/-! ## The equations and the stationary state -/

/-- The parameters of the condensate and the reservoir, and the density `n₀` of the stationary
state. -/
structure Params where
  /-- The reduced Planck constant. -/
  ℏ : ℝ
  /-- The mass of the condensate particles. -/
  m : ℝ
  /-- The interaction energy of the condensate per density. -/
  U : ℝ
  /-- The energy shift per density of the reservoir. -/
  UR : ℝ
  /-- The loss rate of the condensate to the outside. -/
  γ₀ : ℝ
  /-- The rate of conversion into the reservoir. -/
  γin : ℝ
  /-- The relaxation rate of the reservoir. -/
  γR : ℝ
  /-- The density of the stationary condensate. -/
  n₀ : ℝ
  /-- The detuning of the pump, as an energy. -/
  Δ : ℝ
  /-- The flow velocity. -/
  v : ℝ
  ℏ_pos : 0 < ℏ
  m_pos : 0 < m
  U_pos : 0 < U
  UR_nonneg : 0 ≤ UR
  γ₀_nonneg : 0 ≤ γ₀
  γin_nonneg : 0 ≤ γin
  γR_pos : 0 < γR
  n₀_pos : 0 < n₀

namespace Params

variable (P : Params)

/-- Half the total loss rate, `(γ₀ + γ_in)/2`: the damping of the amplitude. -/
def damping : ℝ := (P.γ₀ + P.γin) / 2

/-- The density `γ_in n₀/γ_R` of the stationary reservoir. -/
def R₀ : ℝ := P.γin * P.n₀ / P.γR

/-- The static interaction `U + U_R γ_in/γ_R` with the reservoir included. -/
def Ueff : ℝ := P.U + P.UR * P.γin / P.γR

/-- The local terms `[-Δ + U |ψ|² + U_R R - i ℏ (γ₀ + γ_in)/2] ψ + F` of the field equation. -/
def fieldForce (F ψ : ℂ) (R : ℝ) : ℂ :=
  (((-P.Δ + P.U * Complex.normSq ψ + P.UR * R : ℝ) : ℂ) - I * (P.ℏ * P.damping : ℝ)) * ψ + F

/-- The rate `-γ_R R + γ_in |ψ|²` of the reservoir. -/
def reservoirRate (ψ : ℂ) (R : ℝ) : ℝ := -(P.γR * R) + P.γin * Complex.normSq ψ

/-- The pump amplitude `(Δ - U n₀ - U_R R₀ + i ℏ (γ₀ + γ_in)/2) √n₀`. -/
def pump : ℂ :=
  (((P.Δ - P.U * P.n₀ - P.UR * P.R₀ : ℝ) : ℂ) + I * (P.ℏ * P.damping : ℝ)) * (√P.n₀ : ℝ)

/-- The pump intensity `n [(Δ - U_eff n)² + (ℏ (γ₀ + γ_in)/2)²]` that holds the density `n`. -/
def intensity (n : ℝ) : ℝ := n * ((P.Δ - P.Ueff * n) ^ 2 + (P.ℏ * P.damping) ^ 2)

lemma sqrt_sq : √P.n₀ * √P.n₀ = P.n₀ := Real.mul_self_sqrt P.n₀_pos.le

lemma sqrt_sq' : ((√P.n₀ : ℝ) : ℂ) * ((√P.n₀ : ℝ) : ℂ) = P.n₀ := by
  rw [← Complex.ofReal_mul, P.sqrt_sq]

lemma damping_nonneg : 0 ≤ P.damping := by
  have h1 := P.γ₀_nonneg
  have h2 := P.γin_nonneg
  unfold damping
  positivity

/-- **The stationary state.** The uniform field `√n₀` and the reservoir density `R` are stationary
under the pump `F` if and only if `R = γ_in n₀/γ_R` and `F` is `pump`. -/
theorem stationary_iff (F : ℂ) (R : ℝ) :
    P.fieldForce F (√P.n₀ : ℝ) R = 0 ∧ P.reservoirRate (√P.n₀ : ℝ) R = 0 ↔
      F = P.pump ∧ R = P.R₀ := by
  have hg := P.γR_pos.ne'
  have hR : P.reservoirRate (√P.n₀ : ℝ) R = 0 ↔ R = P.R₀ := by
    rw [reservoirRate, Complex.normSq_ofReal, P.sqrt_sq, R₀, eq_div_iff hg]
    constructor <;> intro h <;> linarith
  rw [hR]
  refine and_congr_left fun h => ?_
  subst h
  rw [fieldForce, Complex.normSq_ofReal, P.sqrt_sq, pump]
  push_cast
  constructor <;> intro h
  · linear_combination h
  · rw [h]
    ring

/-- **The intensity relation** `|F|² = n₀ [(Δ - U_eff n₀)² + (ℏ (γ₀ + γ_in)/2)²]`. -/
theorem norm_pump_sq : ‖P.pump‖ ^ 2 = P.intensity P.n₀ := by
  have e : P.Δ - P.U * P.n₀ - P.UR * P.R₀ = P.Δ - P.Ueff * P.n₀ := by
    rw [R₀, Ueff]
    ring
  rw [pump, e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq √P.n₀,
    P.sqrt_sq, ← Complex.normSq_eq_norm_sq, mul_comm I, Complex.normSq_add_mul_I, intensity]
  ring

/-! ## Linearisation -/

/-- The linear local terms of the field equation,
`(-Δ + 2 U n₀ + U_R R₀ - i ℏ (γ₀ + γ_in)/2) φ + U n₀ φ* + U_R √n₀ ρ`. -/
def linField (φ : ℂ) (ρ : ℝ) : ℂ :=
  (((-P.Δ + 2 * P.U * P.n₀ + P.UR * P.R₀ : ℝ) : ℂ) - I * (P.ℏ * P.damping : ℝ)) * φ +
    (P.U * P.n₀ : ℝ) * conj φ + (P.UR * √P.n₀ : ℝ) * ρ

/-- The linear rate `-γ_R ρ + 2 γ_in √n₀ Re φ` of the reservoir. -/
def linReservoir (φ : ℂ) (ρ : ℝ) : ℝ := -(P.γR * ρ) + 2 * P.γin * √P.n₀ * φ.re

private lemma hasDerivAt_normSq (φ : ℂ) :
    HasDerivAt (fun s : ℝ => Complex.normSq (((√P.n₀ : ℝ) : ℂ) + s * φ)) (2 * √P.n₀ * φ.re) 0 := by
  have e : (fun s : ℝ => Complex.normSq (((√P.n₀ : ℝ) : ℂ) + s * φ)) =
      fun s : ℝ => P.n₀ + 2 * √P.n₀ * φ.re * s + Complex.normSq φ * s ^ 2 := by
    funext s
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination P.sqrt_sq
  rw [e]
  refine ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * √P.n₀ * φ.re)).const_add P.n₀).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (Complex.normSq φ))).congr_deriv ?_
  simp

/-- **Linearisation of the field equation** about the stationary state: the directional derivative
in every direction, for a perturbation `φ` of the field and `ρ` of the reservoir. -/
theorem hasDerivAt_fieldForce (F φ : ℂ) (ρ : ℝ) :
    HasDerivAt (fun s : ℝ => P.fieldForce F (((√P.n₀ : ℝ) : ℂ) + s * φ) (P.R₀ + s * ρ))
      (P.linField φ ρ) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => -P.Δ + P.U * Complex.normSq (((√P.n₀ : ℝ) : ℂ) + s * φ) +
      P.UR * (P.R₀ + s * ρ)) (P.U * (2 * √P.n₀ * φ.re) + P.UR * ρ) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => P.R₀ + s * ρ) ρ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ρ).const_add P.R₀
    exact (((P.hasDerivAt_normSq φ).const_mul P.U).const_add (-P.Δ)).add (h2.const_mul P.UR)
  have h3 : HasDerivAt (fun s : ℝ => ((√P.n₀ : ℝ) : ℂ) + s * φ) φ 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const φ).const_add
      ((√P.n₀ : ℝ) : ℂ)
  refine (((h1.ofReal_comp.sub_const (I * (P.ℏ * P.damping : ℝ))).mul h3).add_const
    F).congr_deriv ?_
  have h4 : (φ.re : ℂ) = (φ + conj φ) / 2 := by
    rw [Complex.add_conj]
    push_cast
    ring
  have h5 : Complex.normSq (((√P.n₀ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * φ) = P.n₀ := by
    rw [Complex.ofReal_zero, zero_mul, add_zero, Complex.normSq_ofReal, P.sqrt_sq]
  simp only [h5]
  rw [linField]
  push_cast
  rw [h4]
  linear_combination (P.U * (φ + conj φ)) * P.sqrt_sq'

/-- **Linearisation of the reservoir equation** about the stationary state: the directional
derivative in every direction. -/
theorem hasDerivAt_reservoirRate (φ : ℂ) (ρ : ℝ) :
    HasDerivAt (fun s : ℝ => P.reservoirRate (((√P.n₀ : ℝ) : ℂ) + s * φ) (P.R₀ + s * ρ))
      (P.linReservoir φ ρ) 0 := by
  have h2 : HasDerivAt (fun s : ℝ => P.R₀ + s * ρ) ρ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ρ).const_add P.R₀
  refine ((h2.const_mul P.γR).neg.add ((P.hasDerivAt_normSq φ).const_mul P.γin)).congr_deriv ?_
  rw [linReservoir]
  ring

/-- **The linearised equations** for a perturbation `φ` of the field and `ρ` of the reservoir, under
a small real potential `V`:
`i ℏ ∂ₜφ = -(ℏ²/2m) ∂ₓ²φ - i ℏ v ∂ₓφ + linField φ ρ + √n₀ V` and `∂ₜρ = linReservoir φ ρ`.
The derivatives are values of `deriv`, which is zero where a function is not differentiable. The
structure is used for plane waves, which are differentiable. -/
structure IsPerturbation (V : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℂ) (ρ : ℝ → ℝ → ℝ) : Prop where
  field : ∀ t x, I * P.ℏ * deriv (fun s => φ s x) t =
    -((P.ℏ ^ 2 / (2 * P.m) : ℝ) * deriv (fun y => deriv (fun z => φ t z) y) x) -
      I * P.ℏ * P.v * deriv (fun y => φ t y) x + P.linField (φ t x) (ρ t x) +
        (√P.n₀ : ℝ) * (V t x : ℝ)
  reservoir : ∀ t x, deriv (fun s => ρ s x) t = P.linReservoir (φ t x) (ρ t x)

/-! ## Plane waves -/

end Params

/-- The field `u e^{i q x + ζ t} + (w e^{i q x + ζ t})*` with a particle amplitude `u` and a hole
amplitude `w`. -/
def wave (u w : ℂ) (q : ℝ) (ζ : ℂ) (t x : ℝ) : ℂ := planeWave u q ζ t x + conj (planeWave w q ζ t x)

/-- The real field `2 Re (r e^{i q x + ζ t})`. -/
def realWave (r : ℂ) (q : ℝ) (ζ : ℂ) (t x : ℝ) : ℝ := 2 * (planeWave r q ζ t x).re

lemma realWave_cast (r : ℂ) (q : ℝ) (ζ : ℂ) (t x : ℝ) :
    (realWave r q ζ t x : ℂ) = wave r r q ζ t x := by
  rw [realWave, wave, Complex.add_conj]

lemma deriv_wave_time (u w : ℂ) (q : ℝ) (ζ : ℂ) (t x : ℝ) :
    deriv (fun s => wave u w q ζ s x) t = wave (ζ * u) (ζ * w) q ζ t x := by
  have h := (hasDerivAt_planeWave_time u q ζ t x).add (hasDerivAt_planeWave_time w q ζ t x).star
  refine h.deriv.trans ?_
  simp only [wave, planeWave, Complex.star_def, map_mul]
  ring

lemma deriv_wave_space (u w : ℂ) (q : ℝ) (ζ : ℂ) (t x : ℝ) :
    deriv (fun y => wave u w q ζ t y) x = wave (I * q * u) (I * q * w) q ζ t x := by
  have h := (hasDerivAt_planeWave_space u q ζ t x).add (hasDerivAt_planeWave_space w q ζ t x).star
  refine h.deriv.trans ?_
  simp only [wave, planeWave, Complex.star_def, map_mul]
  ring

lemma deriv_realWave (r : ℂ) (q : ℝ) (ζ : ℂ) (t x : ℝ) :
    deriv (fun s => realWave r q ζ s x) t = realWave (ζ * r) q ζ t x := by
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_planeWave_time r q ζ t x)).const_mul (2 : ℝ)
  refine h.deriv.trans ?_
  simp only [realWave, planeWave, Complex.reCLM_apply, mul_assoc]

/-- At nonzero momentum the two parts of a wave are independent. -/
lemma wave_eq_zero_iff {X Y : ℂ} {q : ℝ} (hq : q ≠ 0) (ζ : ℂ) :
    (∀ t x, wave X Y q ζ t x = 0) ↔ X = 0 ∧ Y = 0 := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ t x => by simp [wave, planeWave, h1, h2]⟩
  have h1 := h 0 0
  have h2 := h 0 (Real.pi / (2 * q))
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have e : Complex.exp (I * q * ((Real.pi / (2 * q) : ℝ) : ℂ) + ζ * ((0 : ℝ) : ℂ)) = I := by
    rw [show I * q * ((Real.pi / (2 * q) : ℝ) : ℂ) + ζ * ((0 : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; field_simp; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  simp only [wave, planeWave, Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero,
    mul_one] at h1
  rw [wave, planeWave, planeWave, e, map_mul, Complex.conj_I] at h2
  have h3 : X = 0 := by linear_combination h1 / 2 - I / 2 * h2 + (X - conj Y) / 2 * Complex.I_sq
  rw [h3, zero_add] at h1
  exact ⟨h3, (map_eq_zero _).1 h1⟩

namespace Params

variable (P : Params)

/-- The equations for the amplitudes of a plane wave with momentum `q` and growth rate `ζ` under the
potential `2 Re (V e^{i q x + ζ t})`. -/
structure IsMode (V : ℂ) (q : ℝ) (ζ u w r : ℂ) : Prop where
  particle : I * P.ℏ * ζ * u =
    ((kinetic P.ℏ P.m q + P.ℏ * P.v * q + (-P.Δ + 2 * P.U * P.n₀ + P.UR * P.R₀) : ℝ) -
      I * (P.ℏ * P.damping : ℝ)) * u + (P.U * P.n₀ : ℝ) * w + (P.UR * √P.n₀ : ℝ) * r +
        (√P.n₀ : ℝ) * V
  hole : -(I * P.ℏ * ζ * w) =
    ((kinetic P.ℏ P.m q - P.ℏ * P.v * q + (-P.Δ + 2 * P.U * P.n₀ + P.UR * P.R₀) : ℝ) +
      I * (P.ℏ * P.damping : ℝ)) * w + (P.U * P.n₀ : ℝ) * u + (P.UR * √P.n₀ : ℝ) * r +
        (√P.n₀ : ℝ) * V
  reservoir : ζ * r = -(P.γR * r) + (P.γin * √P.n₀ : ℝ) * (u + w)

/-- **The plane waves of the linearised equations** at nonzero momentum: the wave with the
amplitudes `u`, `w`, `r` solves the equations if and only if the amplitudes solve `IsMode`. -/
theorem isPerturbation_wave_iff {V : ℂ} {q : ℝ} (hq : q ≠ 0) {ζ u w r : ℂ} :
    P.IsPerturbation (realWave V q ζ) (wave u w q ζ) (realWave r q ζ) ↔ P.IsMode V q ζ u w r := by
  set X := I * P.ℏ * ζ * u -
    (((kinetic P.ℏ P.m q + P.ℏ * P.v * q + (-P.Δ + 2 * P.U * P.n₀ + P.UR * P.R₀) : ℝ) -
      I * (P.ℏ * P.damping : ℝ)) * u + (P.U * P.n₀ : ℝ) * w + (P.UR * √P.n₀ : ℝ) * r +
        (√P.n₀ : ℝ) * V) with hX
  set Y := -(I * P.ℏ * ζ * w) -
    (((kinetic P.ℏ P.m q - P.ℏ * P.v * q + (-P.Δ + 2 * P.U * P.n₀ + P.UR * P.R₀) : ℝ) +
      I * (P.ℏ * P.damping : ℝ)) * w + (P.U * P.n₀ : ℝ) * u + (P.UR * √P.n₀ : ℝ) * r +
        (√P.n₀ : ℝ) * V) with hY
  set Z := ζ * r - (-(P.γR * r) + (P.γin * √P.n₀ : ℝ) * (u + w)) with hZ
  have h1 (t x : ℝ) : I * P.ℏ * deriv (fun s => wave u w q ζ s x) t -
      (-((P.ℏ ^ 2 / (2 * P.m) : ℝ) * deriv (fun y => deriv (fun z => wave u w q ζ t z) y) x) -
        I * P.ℏ * P.v * deriv (fun y => wave u w q ζ t y) x +
          P.linField (wave u w q ζ t x) (realWave r q ζ t x) +
            (√P.n₀ : ℝ) * (realWave V q ζ t x : ℝ)) = wave X Y q ζ t x := by
    simp only [deriv_wave_time, deriv_wave_space, linField, realWave_cast]
    rw [hX, hY]
    simp only [wave, planeWave, kinetic, map_mul, map_add, map_sub, map_neg, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_conj]
    generalize Complex.exp (I * q * x + ζ * t) = e
    push_cast
    linear_combination ((P.ℏ : ℂ) ^ 2 * q ^ 2 / (2 * P.m) * (u * e + conj w * conj e) +
      P.ℏ * P.v * q * (u * e - conj w * conj e)) * Complex.I_sq
  have h2 (t x : ℝ) : ((deriv (fun s => realWave r q ζ s x) t -
      P.linReservoir (wave u w q ζ t x) (realWave r q ζ t x) : ℝ) : ℂ) = wave Z Z q ζ t x := by
    have h3 : ((wave u w q ζ t x).re : ℂ) =
        (wave u w q ζ t x + conj (wave u w q ζ t x)) / 2 := by
      rw [Complex.add_conj]
      push_cast
      ring
    rw [deriv_realWave, linReservoir]
    push_cast
    rw [h3, realWave_cast, realWave_cast, hZ]
    simp only [wave, planeWave, map_mul, map_add, map_sub, map_neg, Complex.conj_ofReal,
      Complex.conj_conj, Complex.ofReal_mul]
    ring
  constructor
  · rintro ⟨h3, h4⟩
    obtain ⟨hX0, hY0⟩ := (wave_eq_zero_iff hq ζ).1 fun t x => by
      rw [← h1, sub_eq_zero]
      exact h3 t x
    obtain ⟨hZ0, -⟩ := (wave_eq_zero_iff (X := Z) (Y := Z) hq ζ).1 fun t x => by
      rw [← h2, h4 t x, sub_self, Complex.ofReal_zero]
    exact ⟨sub_eq_zero.1 hX0, sub_eq_zero.1 hY0, sub_eq_zero.1 hZ0⟩
  · rintro ⟨h3, h4, h5⟩
    have hX0 : X = 0 := sub_eq_zero.2 h3
    have hY0 : Y = 0 := sub_eq_zero.2 h4
    have hZ0 : Z = 0 := sub_eq_zero.2 h5
    refine ⟨fun t x => ?_, fun t x => ?_⟩
    · rw [← sub_eq_zero, h1]
      exact (wave_eq_zero_iff hq ζ).2 ⟨hX0, hY0⟩ t x
    · rw [← sub_eq_zero, ← Complex.ofReal_eq_zero, h2]
      exact (wave_eq_zero_iff hq ζ).2 ⟨hZ0, hZ0⟩ t x

/-! ## Characteristic polynomial and response -/

/-- The energy `E = ε - Δ + U n₀ + U_R R₀`. It is `ε` on the compensated branch. -/
def energyE (q : ℝ) : ℝ := kinetic P.ℏ P.m q - P.Δ + P.U * P.n₀ + P.UR * P.R₀

/-- The energy `S = E + 2 U n₀`. -/
def energyS (q : ℝ) : ℝ := P.energyE q + 2 * (P.U * P.n₀)

/-- The feedback `C = U_R γ_in n₀` of the reservoir, an energy per time. -/
def feedback : ℝ := P.UR * P.γin * P.n₀

/-- The characteristic polynomial
`(ζ + γ_R) [(ζ + Γ/2 + i v q)² + E S/ℏ²] + 2 C E/ℏ²`. Only the condensate is Doppler shifted. -/
def charPoly (q : ℝ) (ζ : ℂ) : ℂ :=
  drivenCubic P.damping (P.v * q) (P.energyE q * P.energyS q / P.ℏ ^ 2) P.γR
    (2 * P.feedback * P.energyE q / P.ℏ ^ 2) ζ

/-- The matrix of the linear equations in the variables `u + w`, `u - w` and `r`. -/
private def modeMatrix (q : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![I * P.ℏ * (ζ + P.damping + I * (P.v * q : ℝ)), -(P.energyE q : ℂ), 0;
    -(P.energyS q : ℂ), I * P.ℏ * (ζ + P.damping + I * (P.v * q : ℝ)),
      -(2 * (P.UR * √P.n₀ : ℝ) : ℂ);
    -((P.γin * √P.n₀ : ℝ) : ℂ), 0, ζ + P.γR]

private lemma vec_eq_iff {a b c a' b' c' : ℂ} :
    ![a, b, c] = ![a', b', c'] ↔ a = a' ∧ b = b' ∧ c = c' := by
  simp

private lemma mulVec_modeMatrix (q : ℝ) (ζ x y r : ℂ) : (P.modeMatrix q ζ).mulVec ![x, y, r] =
    ![I * P.ℏ * (ζ + P.damping + I * (P.v * q : ℝ)) * x + -(P.energyE q : ℂ) * y,
      -(P.energyS q : ℂ) * x + I * P.ℏ * (ζ + P.damping + I * (P.v * q : ℝ)) * y +
        -(2 * (P.UR * √P.n₀ : ℝ) : ℂ) * r,
      -((P.γin * √P.n₀ : ℝ) : ℂ) * x + (ζ + P.γR) * r] := by
  funext i
  fin_cases i <;> simp [modeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma isMode_iff_mulVec {V : ℂ} {q : ℝ} {ζ u w r : ℂ} : P.IsMode V q ζ u w r ↔
    (P.modeMatrix q ζ).mulVec ![u + w, u - w, r] = ![0, 2 * (√P.n₀ : ℝ) * V, 0] := by
  have hE : (P.energyE q : ℂ) = kinetic P.ℏ P.m q - P.Δ + P.U * P.n₀ + P.UR * P.R₀ := by
    rw [energyE]
    push_cast
    ring
  have hS : (P.energyS q : ℂ) = P.energyE q + 2 * (P.U * P.n₀) := by
    rw [energyS]
    push_cast
    ring
  rw [mulVec_modeMatrix, vec_eq_iff, hS, hE]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3⟩
    push_cast at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h1 - h2 + P.ℏ * P.v * q * (u + w) * Complex.I_sq
    · linear_combination h1 + h2 + P.ℏ * P.v * q * (u - w) * Complex.I_sq
    · linear_combination h3
  · rintro ⟨h1, h2, h3⟩
    constructor <;> push_cast
    · linear_combination (h1 + h2) / 2 - P.ℏ * P.v * q * u * Complex.I_sq
    · linear_combination (h2 - h1) / 2 + P.ℏ * P.v * q * w * Complex.I_sq
    · linear_combination h3

private lemma det_modeMatrix (q : ℝ) (ζ : ℂ) :
    (P.modeMatrix q ζ).det = -((P.ℏ : ℂ) ^ 2 * P.charPoly q ζ) := by
  have hℏ : (P.ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 P.ℏ_pos.ne'
  rw [Matrix.det_fin_three]
  simp only [modeMatrix, charPoly, drivenCubic, feedback, Matrix.of_apply, Matrix.cons_val]
  push_cast
  field_simp
  linear_combination P.ℏ ^ 2 * (ζ + P.damping + I * (P.v * q)) ^ 2 * (ζ + P.γR) * Complex.I_sq -
    2 * P.energyE q * P.UR * P.γin * P.sqrt_sq'

/-- **The characteristic equation.** Without a potential a mode with a nonzero amplitude exists at
momentum `q` and growth rate `ζ` if and only if `charPoly q ζ = 0`. -/
theorem exists_isMode_iff {q : ℝ} {ζ : ℂ} :
    (∃ u w r : ℂ, (u, w, r) ≠ 0 ∧ P.IsMode 0 q ζ u w r) ↔ P.charPoly q ζ = 0 := by
  have hℏ : (P.ℏ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 P.ℏ_pos.ne')
  have h0 : (P.modeMatrix q ζ).det = 0 ↔ P.charPoly q ζ = 0 := by
    rw [det_modeMatrix, neg_eq_zero, mul_eq_zero, or_iff_right hℏ]
  have hz : (![0, 2 * (√P.n₀ : ℝ) * 0, 0] : Fin 3 → ℂ) = 0 := by
    funext i
    fin_cases i <;> simp
  rw [← h0, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨u, w, r, hne, h⟩
    refine ⟨![u + w, u - w, r], fun h1 => hne ?_, ?_⟩
    · have e1 : u + w = 0 := congrFun h1 0
      have e2 : u - w = 0 := congrFun h1 1
      have e3 : r = 0 := congrFun h1 2
      have hu : u = 0 := by linear_combination (e1 + e2) / 2
      have hw : w = 0 := by linear_combination (e1 - e2) / 2
      rw [hu, hw, e3]
      rfl
    · rw [P.isMode_iff_mulVec.1 h, hz]
  · rintro ⟨y, hy, h⟩
    refine ⟨(y 0 + y 1) / 2, (y 0 - y 1) / 2, y 2, fun h1 => hy ?_, ?_⟩
    · simp only [Prod.mk_eq_zero] at h1
      obtain ⟨e1, e2, e3⟩ := h1
      funext i
      fin_cases i
      · change y 0 = 0
        linear_combination e1 + e2
      · change y 1 = 0
        linear_combination e1 - e2
      · exact e3
    · rw [isMode_iff_mulVec, hz, ← h]
      congr 1
      funext i
      fin_cases i
      · change (y 0 + y 1) / 2 + (y 0 - y 1) / 2 = y 0
        ring
      · change (y 0 + y 1) / 2 - (y 0 - y 1) / 2 = y 1
        ring
      · rfl

/-- The response of the density to a potential, `-(2 n₀ E/ℏ²) (ζ + γ_R)/charPoly`. -/
def densityResponse (q : ℝ) (ζ : ℂ) : ℂ :=
  -(2 * P.n₀ * P.energyE q / P.ℏ ^ 2 : ℝ) * (ζ + P.γR) / P.charPoly q ζ

/-- **The response to a potential.** Away from the zeros of the characteristic polynomial the
amplitudes are determined by the potential `V`. The density perturbation `√n₀ (u + w)` is
`densityResponse` times `V`, and the reservoir follows with
`-(2 γ_in n₀ E/ℏ²)/charPoly`. -/
theorem isMode_iff_of_ne_zero {V : ℂ} {q : ℝ} {ζ u w r : ℂ} (hP : P.charPoly q ζ ≠ 0) :
    P.IsMode V q ζ u w r ↔
      (√P.n₀ : ℝ) * (u + w) = P.densityResponse q ζ * V ∧
      (√P.n₀ : ℝ) * (u - w) = -(2 * P.n₀ / P.ℏ ^ 2 : ℝ) *
        (I * P.ℏ * (ζ + P.damping + I * (P.v * q : ℝ))) * (ζ + P.γR) / P.charPoly q ζ * V ∧
      r = -(2 * P.γin * P.n₀ * P.energyE q / P.ℏ ^ 2 : ℝ) / P.charPoly q ζ * V := by
  have hℏ : (P.ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 P.ℏ_pos.ne'
  have hs : ((√P.n₀ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 P.n₀_pos).ne'
  have hn := P.sqrt_sq'
  have hdet : IsUnit (P.modeMatrix q ζ).det := by
    rw [det_modeMatrix, isUnit_iff_ne_zero, neg_ne_zero]
    exact mul_ne_zero (pow_ne_zero 2 hℏ) hP
  have hsol : P.IsMode V q ζ u w r ↔ (-((P.ℏ : ℂ) ^ 2 * P.charPoly q ζ)) • ![u + w, u - w, r] =
      (P.modeMatrix q ζ).adjugate.mulVec ![0, 2 * (√P.n₀ : ℝ) * V, 0] := by
    rw [isMode_iff_mulVec, ← det_modeMatrix]
    constructor
    · intro h
      rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    · intro h
      have h1 := congrArg (P.modeMatrix q ζ).mulVec h
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul] at h1
      exact smul_right_injective _ hdet.ne_zero h1
  rw [hsol, densityResponse]
  have hadj : (P.modeMatrix q ζ).adjugate.mulVec ![0, 2 * (√P.n₀ : ℝ) * V, 0] =
      ![P.energyE q * (ζ + P.γR) * (2 * (√P.n₀ : ℝ) * V),
        I * P.ℏ * (ζ + P.damping + I * (P.v * q : ℝ)) * (ζ + P.γR) * (2 * (√P.n₀ : ℝ) * V),
        (P.γin * √P.n₀ : ℝ) * P.energyE q * (2 * (√P.n₀ : ℝ) * V)] := by
    rw [Matrix.adjugate_fin_three]
    funext i
    fin_cases i <;> simp [modeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      mul_comm (P.energyE q : ℂ)]
  rw [hadj]
  generalize P.charPoly q ζ = p at hP ⊢
  generalize I * P.ℏ * (ζ + P.damping + I * (P.v * q : ℝ)) = z
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Fin.succ_one_eq_two, Matrix.cons_val]
  have hpn : (P.ℏ : ℂ) ^ 2 * p ≠ 0 := mul_ne_zero (pow_ne_zero 2 hℏ) hP
  push_cast
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [div_mul_eq_mul_div, eq_div_iff hP]
    field_simp
    constructor <;> intro h
    · linear_combination (-(√P.n₀ : ℝ) : ℂ) * h + 2 * P.energyE q * (ζ + P.γR) * V * (-hn)
    · refine mul_left_cancel₀ hs ?_
      linear_combination -h + 2 * P.energyE q * (ζ + P.γR) * V * (-hn)
  · rw [div_mul_eq_mul_div, eq_div_iff hP]
    field_simp
    constructor <;> intro h
    · linear_combination (-(√P.n₀ : ℝ) : ℂ) * h + 2 * z * (ζ + P.γR) * V * (-hn)
    · refine mul_left_cancel₀ hs ?_
      linear_combination -h + 2 * z * (ζ + P.γR) * V * (-hn)
  · rw [div_mul_eq_mul_div, eq_div_iff hP]
    field_simp
    constructor <;> intro h
    · linear_combination -h + 2 * P.γin * P.energyE q * V * (-hn)
    · linear_combination -h + 2 * P.γin * P.energyE q * V * (-hn)

end Params

/-! ## Stability at rest -/

private lemma exists_real_root (b c d : ℝ) : ∃ x : ℝ, x ^ 3 + b * x ^ 2 + c * x + d = 0 := by
  set N := |b| + |c| + |d| with hN
  have hb := abs_le.1 (le_refl |b|)
  have hc := abs_le.1 (le_refl |c|)
  have hd := abs_le.1 (le_refl |d|)
  have b0 := abs_nonneg b
  have c0 := abs_nonneg c
  have d0 := abs_nonneg d
  have hN0 : 0 ≤ N := by positivity
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 + b * x ^ 2 + c * x + d)
      (Set.Icc (-(1 + N)) (1 + N)) := by fun_prop
  have h1 : 1 ≤ (1 + N) ^ 2 := by nlinarith
  have h2 : 1 + N ≤ (1 + N) ^ 2 := by nlinarith
  have hbb := mul_le_mul_of_nonneg_right hb.1 (sq_nonneg (1 + N))
  have hbb' := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg (1 + N))
  have hcc := mul_le_mul_of_nonneg_right hc.1 (by positivity : 0 ≤ 1 + N)
  have hcc' := mul_le_mul_of_nonneg_right hc.2 (by positivity : 0 ≤ 1 + N)
  have h3 := mul_le_mul_of_nonneg_left h2 c0
  have h4 := mul_le_mul_of_nonneg_left h1 d0
  have h5 : (1 + N) ^ 3 = (1 + N) ^ 2 + |b| * (1 + N) ^ 2 + |c| * (1 + N) ^ 2 +
      |d| * (1 + N) ^ 2 := by
    rw [pow_succ]
    nth_rewrite 2 [hN]
    ring
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -(1 + N) ≤ 1 + N) hcont
    (show (0 : ℝ) ∈ _ from ⟨by
      rw [show (-(1 + N)) ^ 3 = -(1 + N) ^ 3 by ring, neg_sq]
      linarith, by linarith⟩)
  exact ⟨x, hx⟩

/-- A real cubic polynomial with a negative constant term has a positive root. -/
private lemma exists_pos_root (b c : ℝ) {d : ℝ} (hd : d < 0) :
    ∃ x : ℝ, 0 < x ∧ x ^ 3 + b * x ^ 2 + c * x + d = 0 := by
  have hlim : Tendsto (fun x : ℝ => x ^ 3 + b * x ^ 2 + c * x + d) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => x * (x * (x + b) + c) + d) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_atTop₀
        (tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_atTop₀
          (tendsto_atTop_add_const_right _ _ tendsto_id))))
    exact h1.congr fun x => by ring
  obtain ⟨y, hy0, hy⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually_ge_atTop 0)).exists
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hy0
    (by fun_prop : ContinuousOn (fun x : ℝ => x ^ 3 + b * x ^ 2 + c * x + d) (Set.Icc 0 y))
    (show (0 : ℝ) ∈ _ from ⟨by simpa using hd.le, hy⟩)
  refine ⟨x, hx.1.lt_of_ne fun h => ?_, hx0⟩
  rw [← h] at hx0
  exact hd.ne (by simpa using hx0)

/-- **Criterion of Routh and Hurwitz in degree three.** All complex roots of the real polynomial
`ζ³ + b ζ² + c ζ + d` have a negative real part if and only if `b > 0`, `d > 0` and `d < b c`. -/
theorem cubic_roots_neg_iff (b c d : ℝ) :
    (∀ ζ : ℂ, ζ ^ 3 + b * ζ ^ 2 + c * ζ + d = 0 → ζ.re < 0) ↔ 0 < b ∧ 0 < d ∧ d < b * c := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_real_root b c d
    have hx0 : x < 0 := by
      have := h x (by exact_mod_cast hx)
      rwa [Complex.ofReal_re] at this
    set p := x + b with hp
    set s := x ^ 2 + b * x + c with hs
    have hfac (ζ : ℂ) : ζ ^ 3 + b * ζ ^ 2 + c * ζ + d = (ζ - x) * (ζ ^ 2 + p * ζ + s) := by
      have hx' : (x : ℂ) ^ 3 + b * x ^ 2 + c * x + d = 0 := by exact_mod_cast hx
      rw [hp, hs]
      push_cast
      linear_combination hx'
    have hq (ζ : ℂ) (h0 : ζ ^ 2 + p * ζ + s = 0) : ζ.re < 0 := h ζ (by rw [hfac, h0, mul_zero])
    have hp0 : 0 < p := by
      obtain ⟨y, z, hyz⟩ := exists_quadratic_roots (p : ℂ) s
      have h1 := hq y (by rw [hyz]; ring)
      have h2 := hq z (by rw [hyz]; ring)
      have h3 : (p : ℂ) = -(y + z) := by linear_combination hyz 1 - hyz 0
      have h4 := congrArg Complex.re h3
      rw [Complex.ofReal_re, Complex.neg_re, Complex.add_re] at h4
      linarith
    have hs0 : 0 < s := by
      by_contra hs'
      push Not at hs'
      have h1 : p ≤ √(p ^ 2 - 4 * s) := Real.le_sqrt_of_sq_le (by linarith)
      have h2 : √(p ^ 2 - 4 * s) ^ 2 = p ^ 2 - 4 * s := Real.sq_sqrt (by nlinarith)
      have h3 := hq ((-p + √(p ^ 2 - 4 * s)) / 2 : ℝ) (by
        have h4 : ((-p + √(p ^ 2 - 4 * s)) / 2) ^ 2 + p * ((-p + √(p ^ 2 - 4 * s)) / 2) + s =
            0 := by
          linear_combination h2 / 4
        exact_mod_cast h4)
      rw [Complex.ofReal_re] at h3
      linarith
    have hd : d = -x * s := by
      rw [hs]
      linear_combination hx
    have hbc : b * c - d = p * (s + -x * p + x ^ 2) := by
      rw [hd, hp, hs]
      ring
    refine ⟨by linarith, ?_, ?_⟩
    · rw [hd]
      exact mul_pos (by linarith) hs0
    · have : 0 < p * (s + -x * p + x ^ 2) := by
        have h5 : 0 < -x * p := mul_pos (by linarith) hp0
        positivity
      linarith
  · rintro ⟨hb, hd, hbc⟩ ζ hζ
    have hc : 0 < c := by
      by_contra h
      push Not at h
      nlinarith
    by_contra h0
    push Not at h0
    have hre := congrArg Complex.re hζ
    have him := congrArg Complex.im hζ
    simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
      at hre him
    set x := ζ.re
    set y := ζ.im
    have h1 : y * (3 * x ^ 2 - y ^ 2 + 2 * b * x + c) = 0 := by linear_combination him
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [h2] at hre
      have : 0 < x ^ 3 + b * x ^ 2 + c * x + d := by positivity
      linarith
    · have h3 : 8 * x ^ 3 + 8 * b * x ^ 2 + (2 * c + 2 * b ^ 2) * x + (b * c - d) = 0 := by
        linear_combination -hre + (3 * x + b) * h2
      have h4 : 0 < b * c - d := by linarith
      have : 0 < 8 * x ^ 3 + 8 * b * x ^ 2 + (2 * c + 2 * b ^ 2) * x + (b * c - d) := by positivity
      linarith

namespace Params

variable (P : Params)

/-- All plane waves of nonzero momentum `q` that solve the linearised equations without a potential
decay in time. -/
def WavesDecay (q : ℝ) : Prop :=
  ∀ ζ u w r : ℂ, (u, w, r) ≠ 0 →
    P.IsPerturbation (realWave 0 q ζ) (wave u w q ζ) (realWave r q ζ) → ζ.re < 0

/-- The squared frequency `E S/ℏ²` without loss and feedback. -/
def freqSq (q : ℝ) : ℝ := P.energyE q * P.energyS q / P.ℏ ^ 2

/-- The feedback term `2 C E/ℏ²` of the characteristic polynomial. -/
def feedbackTerm (q : ℝ) : ℝ := 2 * P.feedback * P.energyE q / P.ℏ ^ 2

lemma wavesDecay_iff_charPoly {q : ℝ} (hq : q ≠ 0) :
    P.WavesDecay q ↔ ∀ ζ : ℂ, P.charPoly q ζ = 0 → ζ.re < 0 := by
  constructor
  · intro h ζ hζ
    obtain ⟨u, w, r, hne, hm⟩ := P.exists_isMode_iff.2 hζ
    exact h ζ u w r hne ((P.isPerturbation_wave_iff hq).2 hm)
  · intro h ζ u w r hne hm
    exact h ζ (P.exists_isMode_iff.1 ⟨u, w, r, hne, (P.isPerturbation_wave_iff hq).1 hm⟩)

/-- At rest the characteristic polynomial is a real cubic polynomial. -/
private lemma charPoly_of_rest (hv : P.v = 0) (q : ℝ) (ζ : ℂ) :
    P.charPoly q ζ = ζ ^ 3 + ((2 * P.damping + P.γR : ℝ) : ℂ) * ζ ^ 2 +
      ((P.damping ^ 2 + P.freqSq q + 2 * P.damping * P.γR : ℝ) : ℂ) * ζ +
        ((P.γR * (P.damping ^ 2 + P.freqSq q) + P.feedbackTerm q : ℝ) : ℂ) := by
  rw [charPoly, drivenCubic, ← freqSq, ← feedbackTerm, hv]
  push_cast
  ring

/-- **The criterion at one momentum**, for every stationary state at rest, on the compensated branch
or not. With `a = Γ/2` all waves of momentum `q` decay if and only if the three inequalities hold.
The second is the static condition; the third limits the feedback of the reservoir. -/
theorem waves_decay_iff (hv : P.v = 0) {q : ℝ} (hq : q ≠ 0) :
    P.WavesDecay q ↔
      0 < P.γR * (P.damping ^ 2 + P.freqSq q) + P.feedbackTerm q ∧
      P.feedbackTerm q < 2 * P.damping * ((P.damping + P.γR) ^ 2 + P.freqSq q) := by
  have ha := P.damping_nonneg
  have hg := P.γR_pos
  rw [P.wavesDecay_iff_charPoly hq]
  simp only [P.charPoly_of_rest hv]
  rw [cubic_roots_neg_iff]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by positivity, h1, by linarith⟩

/-- **Stability of the compensated branch at rest.** Let `Δ = U_eff n₀`, `v = 0` and
`Γ = γ₀ + γ_in`. All plane waves of nonzero momentum decay if and only if
`U_R γ_in n₀ < Γ (U n₀ + ℏ (Γ/2 + γ_R))`. At and above the threshold the wave with the kinetic
energy `ℏ (Γ/2 + γ_R)` does not decay, although for `Γ > 0` all modes decay at zero momentum
(`charPoly_compensated_zero`). Without loss, `Γ = 0`, both sides are false. -/
theorem stable_iff (hv : P.v = 0) (hΔ : P.Δ = P.Ueff * P.n₀) :
    (∀ q : ℝ, q ≠ 0 → P.WavesDecay q) ↔
      P.UR * P.γin * P.n₀ <
        (P.γ₀ + P.γin) * (P.U * P.n₀ + P.ℏ * ((P.γ₀ + P.γin) / 2 + P.γR)) := by
  rcases (add_nonneg P.γ₀_nonneg P.γin_nonneg).eq_or_lt with hΓ0 | hΓ
  · have hin : P.γin = 0 := by linarith [P.γ₀_nonneg, P.γin_nonneg]
    have hd : P.damping = 0 := by rw [damping, ← hΓ0, zero_div]
    refine iff_of_false (fun h => ?_) (by rw [← hΓ0, hin]; simp)
    have h1 := ((P.waves_decay_iff hv one_ne_zero).1 (h 1 one_ne_zero)).2
    rw [feedbackTerm, feedback, hin, hd] at h1
    simp at h1
  have hℏ := P.ℏ_pos
  have hm := P.m_pos
  have hg := P.γR_pos
  have hU := P.U_pos
  have hn := P.n₀_pos
  have hUR := P.UR_nonneg
  have hγin := P.γin_nonneg
  have hE (q : ℝ) : P.energyE q = kinetic P.ℏ P.m q := by
    rw [energyE, hΔ, Ueff, R₀]
    ring
  have ha : 0 < P.damping := by unfold damping; positivity
  have haΓ : P.γ₀ + P.γin = 2 * P.damping := by rw [damping]; ring
  have hcrit (q : ℝ) (hq : q ≠ 0) : P.WavesDecay q ↔ P.feedback * kinetic P.ℏ P.m q <
      P.damping * (P.ℏ ^ 2 * (P.damping + P.γR) ^ 2 +
        kinetic P.ℏ P.m q * (kinetic P.ℏ P.m q + 2 * (P.U * P.n₀))) := by
    have hk : 0 ≤ kinetic P.ℏ P.m q := by unfold kinetic; positivity
    have hC : 0 ≤ P.feedback := by unfold feedback; positivity
    rw [P.waves_decay_iff hv hq, freqSq, feedbackTerm, energyS, hE]
    rw [and_iff_right (by positivity), div_lt_iff₀ (by positivity)]
    have e : 2 * P.damping * ((P.damping + P.γR) ^ 2 + kinetic P.ℏ P.m q *
        (kinetic P.ℏ P.m q + 2 * (P.U * P.n₀)) / P.ℏ ^ 2) * P.ℏ ^ 2 =
        2 * (P.damping * (P.ℏ ^ 2 * (P.damping + P.γR) ^ 2 +
          kinetic P.ℏ P.m q * (kinetic P.ℏ P.m q + 2 * (P.U * P.n₀)))) := by
      field_simp
    rw [e, mul_assoc]
    constructor <;> intro h <;> linarith
  rw [haΓ, mul_div_cancel_left₀ _ two_ne_zero, ← feedback]
  set e := P.ℏ * (P.damping + P.γR) with he
  have he0 : 0 < e := by positivity
  constructor
  · intro h
    have hq0 : √(2 * P.m * e) / P.ℏ ≠ 0 := by positivity
    have hke : kinetic P.ℏ P.m (√(2 * P.m * e) / P.ℏ) = e := by
      rw [kinetic, div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    have h1 := (hcrit _ hq0).1 (h _ hq0)
    rw [hke, ← mul_pow, ← he] at h1
    refine lt_of_mul_lt_mul_right ?_ he0.le
    linarith
  · intro h q hq
    rw [hcrit q hq, ← mul_pow, ← he]
    have hk : 0 < kinetic P.ℏ P.m q := by unfold kinetic; positivity
    have h1 := mul_lt_mul_of_pos_right h hk
    have h2 := mul_nonneg ha.le (sq_nonneg (e - kinetic P.ℏ P.m q))
    linarith

/-- On the compensated branch the modes of zero momentum have the growth rates `-γ_R` and `-Γ/2`. -/
theorem charPoly_compensated_zero (hΔ : P.Δ = P.Ueff * P.n₀) (ζ : ℂ) :
    P.charPoly 0 ζ = (ζ + P.γR) * (ζ + P.damping) ^ 2 := by
  have hE : P.energyE 0 = 0 := by
    rw [energyE, hΔ, Ueff, R₀, kinetic]
    ring
  rw [charPoly, hE]
  simp [drivenCubic]

/-- The slope of the intensity relation at the density `n₀` is `ℏ²/γ_R` times the constant term of
the characteristic polynomial at zero momentum. -/
theorem hasDerivAt_intensity : HasDerivAt P.intensity
    (P.ℏ ^ 2 / P.γR * (P.γR * (P.damping ^ 2 + P.freqSq 0) + P.feedbackTerm 0)) P.n₀ := by
  have hg := P.γR_pos.ne'
  have hℏ := P.ℏ_pos.ne'
  have h1 : HasDerivAt (fun n => P.Δ - P.Ueff * n) (-P.Ueff) P.n₀ := by
    simpa using ((hasDerivAt_id P.n₀).const_mul P.Ueff).const_sub P.Δ
  refine ((hasDerivAt_id P.n₀).mul ((h1.fun_pow 2).add_const
    ((P.ℏ * P.damping) ^ 2))).congr_deriv ?_
  rw [freqSq, feedbackTerm, energyS, energyE, feedback, Ueff, R₀, kinetic]
  simp only [id]
  push_cast
  field_simp
  ring

/-- **At a negative slope some wave grows, for a condensate at rest.** Let `v = 0`. If the intensity
relation falls with the density at `n₀`, then at every sufficiently small nonzero momentum some
plane wave solves the linearised equations and grows in time. Its growth rate `x` is real. -/
theorem exists_growing_wave_of_slope_neg (hv : P.v = 0) (h : deriv P.intensity P.n₀ < 0) :
    ∀ᶠ q in 𝓝[≠] (0 : ℝ), ∃ x : ℝ, 0 < x ∧ ∃ u w r : ℂ, (u, w, r) ≠ 0 ∧
      P.IsPerturbation (realWave 0 q x) (wave u w q x) (realWave r q x) := by
  have hg := P.γR_pos
  have hℏ := P.ℏ_pos
  rw [P.hasDerivAt_intensity.deriv] at h
  have h0 : P.γR * (P.damping ^ 2 + P.freqSq 0) + P.feedbackTerm 0 < 0 := by
    by_contra h'
    push Not at h'
    exact absurd h (not_lt.2 (by positivity))
  have hc : Continuous fun q => P.γR * (P.damping ^ 2 + P.freqSq q) + P.feedbackTerm q := by
    unfold freqSq feedbackTerm energyS energyE kinetic
    fun_prop
  filter_upwards [((hc.tendsto 0).eventually_lt_const h0).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with q h1 hq
  obtain ⟨x, hx, hx0⟩ := exists_pos_root (2 * P.damping + P.γR)
    (P.damping ^ 2 + P.freqSq q + 2 * P.damping * P.γR) h1
  obtain ⟨u, w, r, hne, hm⟩ := P.exists_isMode_iff.2
    ((P.charPoly_of_rest hv q x).trans (by exact_mod_cast hx0))
  exact ⟨x, hx, u, w, r, hne, (P.isPerturbation_wave_iff hq).2 hm⟩

/-- **A negative slope is unstable, for a condensate at rest.** Let `v = 0`. If the intensity
relation falls with the density at `n₀`, then at every sufficiently small nonzero momentum the plane
waves do not all decay; by `exists_growing_wave_of_slope_neg` one of them grows. The converse fails:
`stable_iff` has unstable states with a positive slope. -/
theorem not_stable_of_slope_neg (hv : P.v = 0) (h : deriv P.intensity P.n₀ < 0) :
    ∀ᶠ q in 𝓝[≠] (0 : ℝ), ¬ P.WavesDecay q := by
  filter_upwards [P.exists_growing_wave_of_slope_neg hv h] with q hq hdecay
  obtain ⟨x, hx, u, w, r, hne, hm⟩ := hq
  exact hx.not_gt (by simpa using hdecay x u w r hne hm)

/-! ### The gap at small momentum -/

/-- On the compensated branch the characteristic polynomial and the response are those of
`LossyDensityMode.lean`. -/
theorem charPoly_compensated (hΔ : P.Δ = P.Ueff * P.n₀) (q : ℝ) (ζ : ℂ) :
    P.charPoly q ζ = condensateCubic P.ℏ P.m (P.U * P.n₀) P.feedback P.damping P.γR P.v q ζ ∧
      P.densityResponse q ζ = condensateResponse P.ℏ P.m P.n₀ (P.U * P.n₀) P.feedback P.damping
        P.γR P.v q ζ := by
  have hE : P.energyE q = kinetic P.ℏ P.m q := by
    rw [energyE, hΔ, Ueff, R₀]
    ring
  have h1 : P.charPoly q ζ =
      condensateCubic P.ℏ P.m (P.U * P.n₀) P.feedback P.damping P.γR P.v q ζ := by
    rw [charPoly, condensateCubic, energyS, hE]
  exact ⟨h1, by rw [densityResponse, condensateResponse, hE, h1]⟩

/-- **No wave approaches zero frequency.** On the compensated branch, with any flow velocity, and
for every radius `r` below `Γ/2` and `γ_R`, all plane waves at sufficiently small nonzero momentum
have `|ω| = |ζ| > r`. So no wave has the frequency `-i D q²` of a diffusion pole as `q → 0`. -/
theorem exists_wave_gap (hΔ : P.Δ = P.Ueff * P.n₀) {ρ : ℝ} (h1 : ρ < P.damping) (h2 : ρ < P.γR) :
    ∃ κ > 0, ∀ q : ℝ, q ≠ 0 → |q| ≤ κ → ∀ ζ u w r : ℂ, (u, w, r) ≠ 0 →
      P.IsPerturbation (realWave 0 q ζ) (wave u w q ζ) (realWave r q ζ) → ρ < ‖ζ‖ := by
  have hC : 0 ≤ P.feedback := mul_nonneg (mul_nonneg P.UR_nonneg P.γin_nonneg) P.n₀_pos.le
  obtain ⟨κ, hκ, h⟩ := exists_pole_free_disk (ℏ := P.ℏ) P.m_pos.le
    (mul_pos P.U_pos P.n₀_pos).le hC h1 h2
  refine ⟨κ, hκ, fun q hq hqκ ζ u w r hne hp => ?_⟩
  by_contra hζ
  push Not at hζ
  refine h P.v q hqκ ζ hζ ?_
  rw [← (P.charPoly_compensated hΔ q ζ).1]
  exact P.exists_isMode_iff.1 ⟨u, w, r, hne, (P.isPerturbation_wave_iff hq).1 hp⟩

/-! ### Examples -/

/-- The parameters `ℏ = m = U = γ_in = γ_R = 1`, `U_R = 10`, `γ₀ = 0` on the compensated branch at
rest, for the density `n`. -/
def exampleParams (n : ℝ) (hn : 0 < n) : Params where
  ℏ := 1
  m := 1
  U := 1
  UR := 10
  γ₀ := 0
  γin := 1
  γR := 1
  n₀ := n
  Δ := 11 * n
  v := 0
  ℏ_pos := one_pos
  m_pos := one_pos
  U_pos := one_pos
  UR_nonneg := by norm_num
  γ₀_nonneg := le_rfl
  γin_nonneg := zero_le_one
  γR_pos := one_pos
  n₀_pos := hn

/-- **Both cases of the criterion occur**, for the same rates and interactions: with the parameters
of `exampleParams` the state of density `n` is stable if and only if `n < 1/6`. The static ratio
`U_R γ_in/(U γ_R)` is 10 at every density, so it does not decide the stability. -/
theorem exampleParams_stable_iff (n : ℝ) (hn : 0 < n) :
    (∀ q : ℝ, q ≠ 0 → (exampleParams n hn).WavesDecay q) ↔ n < 1 / 6 := by
  rw [stable_iff _ rfl (by simp only [exampleParams, Ueff]; norm_num)]
  simp only [exampleParams]
  constructor <;> intro h <;> linarith

end Params

end SKEFTHawking.DarkReservoir
