import Mathlib
import SKEFTHawking.SecondOrderSK

/-!
# An entropy current for the damped phonon, and its local second law

The quadratic action of a phonon `φ` with the noise field `ψ` and the two damping terms that the
dynamical KMS symmetry ties to the noise is

`L = ψ (-∂_t² + c² ∂_x²) φ + 2 ψ [γ₁ ∂_t ∂_x² + (γ₂/c²) ∂_t³] φ
      + (2 i / β) [γ₁ (∂_x ψ)² + (γ₂/c²) (∂_t ψ)²]`.

The form of the damping and noise terms follows the dynamical KMS symmetry of P. Glorioso and
H. Liu. The action replaces the damping terms of the library's `SKDoubling.FirstOrderKMS`, which
have an even number of derivatives, `-γ₁ ψ ∂_x² φ + (γ₁ + γ₂) ψ ∂_t² φ`, and do not damp
(issue #763).

In the library it is `fullSecondOrderAction (phononCoeffs c γ₁ γ₂ β)`. The equation of motion is
derived from it: it says that the first variation in `ψ` at `ψ = 0` vanishes (`IsSolution`,
`isSolution_iff`). With

* `S^t = -β [(∂_t φ)²/2 + c² (∂_x φ)²/2 - (2 γ₂/c²) ∂_t φ ∂_t² φ]`,
* `S^x = β [c² ∂_t φ ∂_x φ + 2 γ₁ ∂_t φ ∂_x ∂_t φ]`

every solution of class `C³` satisfies
`∂_t S^t + ∂_x S^x = 2 β [γ₁ (∂_x ∂_t φ)² + (γ₂/c²) (∂_t² φ)²]` (`divergence_entropyCurrent`). The
right side is the noise term of the same action at the one field `ψ = β ∂_t φ`, and it is not
negative for `γ₁, γ₂ ≥ 0` and `β > 0` (`phonon_local_second_law`).

* `exists_damped_planeWave`: with the coefficients `ε γ₁`, `ε γ₂` there is a branch of plane waves
  whose growth rate has the derivative `-(γ₁ + γ₂) k²` at `ε = 0`.
* `growing_solution`: for `γ₂ > 0` the function `exp (c² t / (2 γ₂))` is a solution. It satisfies
  the second law and grows without bound, so the second law does not give stability. The solution
  lies outside the range of the derivative expansion.
* `dampedCos_spec`: the solution `exp (-t) cos x` for `c = γ₁ = 1`, `γ₂ = 0` as an instance with
  nonzero entropy production.

**Scope.** Flat space, a uniform medium at rest, quadratic action, classical solutions. The action
is an input: its damping terms have an odd number of derivatives, as the dynamical KMS symmetry
asks, and that it has this symmetry up to total derivatives is not proved here. It does not satisfy
the condition `FullSecondOrderKMS` of this library for any `c ≠ 0`, with or without damping
(`not_fullSecondOrderKMS`): that condition ties the term `c² ψ ∂_x² φ` of the undamped wave equation
to a noise term `ψ²`, which is absent here. It also sets the two damping terms to zero.

Credit: the general construction of an entropy current from the dynamical KMS symmetry is by
P. Glorioso and H. Liu, arXiv:1612.07705. This file is an explicit case for a quadratic action and
does not prove their theorem.
-/

set_option autoImplicit false

namespace SKEFTHawking.GloriosoLiu.PhononEntropyCurrent

open SKEFTHawking.SecondOrderSK Filter Topology

/-! ## 1. Partial derivatives -/

/-- The time derivative of a field. -/
noncomputable def dt (φ : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun t x => deriv (fun s => φ s x) t

/-- The space derivative of a field. -/
noncomputable def dx (φ : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun t x => deriv (fun y => φ t y) x

/-- The field as a function on the plane is of class `C^n`. -/
def Smooth (n : ℕ) (φ : ℝ → ℝ → ℝ) : Prop := ContDiff ℝ n fun p : ℝ × ℝ => φ p.1 p.2

section Calculus

variable {φ : ℝ → ℝ → ℝ} {n : ℕ}

private theorem hasDerivAt_t (h : Smooth (n + 1) φ) (t x : ℝ) :
    HasDerivAt (fun s => φ s x) (fderiv ℝ (fun p : ℝ × ℝ => φ p.1 p.2) (t, x) (1, 0)) t := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => φ p.1 p.2) (t, x) :=
    (h.differentiable (by simp)).differentiableAt
  exact h1.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private theorem hasDerivAt_x (h : Smooth (n + 1) φ) (t x : ℝ) :
    HasDerivAt (fun y => φ t y) (fderiv ℝ (fun p : ℝ × ℝ => φ p.1 p.2) (t, x) (0, 1)) x := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => φ p.1 p.2) (t, x) :=
    (h.differentiable (by simp)).differentiableAt
  exact h1.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

private theorem dt_eq (h : Smooth (n + 1) φ) (t x : ℝ) :
    dt φ t x = fderiv ℝ (fun p : ℝ × ℝ => φ p.1 p.2) (t, x) (1, 0) := (hasDerivAt_t h t x).deriv

private theorem dx_eq (h : Smooth (n + 1) φ) (t x : ℝ) :
    dx φ t x = fderiv ℝ (fun p : ℝ × ℝ => φ p.1 p.2) (t, x) (0, 1) := (hasDerivAt_x h t x).deriv

private theorem has_dt (h : Smooth (n + 1) φ) (t x : ℝ) :
    HasDerivAt (fun s => φ s x) (dt φ t x) t := by
  rw [dt_eq h]; exact hasDerivAt_t h t x

private theorem has_dx (h : Smooth (n + 1) φ) (t x : ℝ) :
    HasDerivAt (fun y => φ t y) (dx φ t x) x := by
  rw [dx_eq h]; exact hasDerivAt_x h t x

private theorem Smooth.dt (h : Smooth (n + 1) φ) : Smooth n (dt φ) := by
  have h1 : ContDiff ℝ n (fderiv ℝ fun p : ℝ × ℝ => φ p.1 p.2) :=
    ContDiff.fderiv_right h (by norm_cast)
  have h2 := h1.clm_apply (contDiff_const (c := ((1, 0) : ℝ × ℝ)))
  have e : (fun p : ℝ × ℝ => PhononEntropyCurrent.dt φ p.1 p.2) =
      fun p => fderiv ℝ (fun p : ℝ × ℝ => φ p.1 p.2) p (1, 0) := funext fun p => dt_eq h p.1 p.2
  rw [Smooth, e]
  exact h2

private theorem Smooth.dx (h : Smooth (n + 1) φ) : Smooth n (dx φ) := by
  have h1 : ContDiff ℝ n (fderiv ℝ fun p : ℝ × ℝ => φ p.1 p.2) :=
    ContDiff.fderiv_right h (by norm_cast)
  have h2 := h1.clm_apply (contDiff_const (c := ((0, 1) : ℝ × ℝ)))
  have e : (fun p : ℝ × ℝ => PhononEntropyCurrent.dx φ p.1 p.2) =
      fun p => fderiv ℝ (fun p : ℝ × ℝ => φ p.1 p.2) p (0, 1) := funext fun p => dx_eq h p.1 p.2
  rw [Smooth, e]
  exact h2

/-- The mixed derivatives agree. -/
private theorem dt_dx_comm (h : Smooth (0 + 1 + 1) φ) (t x : ℝ) :
    dt (dx φ) t x = dx (dt φ) t x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ fun p : ℝ × ℝ => φ p.1 p.2) :=
    ContDiff.fderiv_right h (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ fun p : ℝ × ℝ => φ p.1 p.2) (t, x) :=
    (h1.differentiable (by norm_num)).differentiableAt
  have hs : IsSymmSndFDerivAt ℝ (fun p : ℝ × ℝ => φ p.1 p.2) (t, x) :=
    (ContDiff.contDiffAt h).isSymmSndFDerivAt (by simp)
  have e1 : (fun p : ℝ × ℝ => dt φ p.1 p.2) =
      fun p => fderiv ℝ (fun p : ℝ × ℝ => φ p.1 p.2) p (1, 0) := funext fun p => dt_eq h p.1 p.2
  have e2 : (fun p : ℝ × ℝ => dx φ p.1 p.2) =
      fun p => fderiv ℝ (fun p : ℝ × ℝ => φ p.1 p.2) p (0, 1) := funext fun p => dx_eq h p.1 p.2
  rw [dt_eq h.dx, dx_eq h.dt, e1, e2, fderiv_clm_apply h2 (differentiableAt_const _),
    fderiv_clm_apply h2 (differentiableAt_const _)]
  simpa using hs (1, 0) (0, 1)

end Calculus

/-! ## 2. The action and its equation of motion -/

/-- The coefficients of the phonon action with the speed `c`, the damping coefficients `γ₁`, `γ₂`
and the inverse temperature `β`. -/
noncomputable def phononCoeffs (c γ₁ γ₂ β : ℝ) : FullSecondOrderCoeffs where
  r1 := -1
  r2 := c ^ 2
  r3 := 0
  r4 := 0
  r5 := 0
  r6 := 0
  i1 := 0
  i2 := 2 / β * (γ₂ / c ^ 2)
  i3 := 2 / β * γ₁
  s1 := 0
  s2 := 2 * γ₁
  s3 := 0
  s4 := 2 * (γ₂ / c ^ 2)
  j_tx := 0

/-- The library's condition `FullSecondOrderKMS` fails for the phonon action at every speed `c ≠ 0`,
whatever the damping coefficients are. Its relation `fdr_i1` asks for a noise term `ψ²` with the
coefficient `-c² / β`; for this action it reads `0 * β = -c²`. -/
theorem not_fullSecondOrderKMS {c : ℝ} (hc : c ≠ 0) (γ₁ γ₂ β : ℝ) :
    ¬ FullSecondOrderKMS (phononCoeffs c γ₁ γ₂ β) β := fun hk => by
  have h : 0 * β = -c ^ 2 := hk.fdr_i1
  rw [zero_mul, zero_eq_neg] at h
  exact pow_ne_zero 2 hc h

/-- The values of the fields `φ`, `ψ` and their derivatives at a point. -/
noncomputable def jet (φ ψ : ℝ → ℝ → ℝ) (t x : ℝ) : SKFieldsExt where
  psi_r := φ t x
  psi_a := ψ t x
  dt_psi_r := dt φ t x
  dx_psi_r := dx φ t x
  dt_psi_a := dt ψ t x
  dx_psi_a := dx ψ t x
  dtt_psi_r := dt (dt φ) t x
  dtx_psi_r := dx (dt φ) t x
  dxx_psi_r := dx (dx φ) t x
  dtt_psi_a := dt (dt ψ) t x
  dtx_psi_a := dx (dt ψ) t x
  dxx_psi_a := dx (dx ψ) t x
  dttt_psi_r := dt (dt (dt φ)) t x
  dttx_psi_r := dx (dt (dt φ)) t x
  dtxx_psi_r := dx (dx (dt φ)) t x
  dxxx_psi_r := dx (dx (dx φ)) t x

/-- The Lagrangian density of the fields `φ`, `ψ`, with its real and its imaginary part. -/
noncomputable def density (c γ₁ γ₂ β : ℝ) (φ ψ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ × ℝ :=
  (fullSecondOrderAction (phononCoeffs c γ₁ γ₂ β)).lagrangian (jet φ ψ t x)

/-- `φ` solves the equation of motion: the first variation of the Lagrangian in the noise field
vanishes at `ψ = 0`. The real part contains `ψ` without derivatives and the imaginary part is
quadratic in `ψ`, so the variation of the density gives the equation without integration by
parts. -/
def IsSolution (c γ₁ γ₂ β : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ (χ : ℝ → ℝ → ℝ) (t x : ℝ),
    HasDerivAt (fun ε : ℝ => density c γ₁ γ₂ β φ (fun t x => ε * χ t x) t x) 0 0

/-- **The equation of motion**, derived from the action:
`∂_t² φ - c² ∂_x² φ = 2 γ₁ ∂_t ∂_x² φ + (2 γ₂/c²) ∂_t³ φ`. -/
theorem isSolution_iff (c γ₁ γ₂ β : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsSolution c γ₁ γ₂ β φ ↔ ∀ t x, dt (dt φ) t x - c ^ 2 * dx (dx φ) t x =
      2 * γ₁ * dx (dx (dt φ)) t x + 2 * (γ₂ / c ^ 2) * dt (dt (dt φ)) t x := by
  have key (χ : ℝ → ℝ → ℝ) (t x : ℝ) :
      HasDerivAt (fun ε : ℝ => density c γ₁ γ₂ β φ (fun t x => ε * χ t x) t x)
        (χ t x * (2 * γ₁ * dx (dx (dt φ)) t x + 2 * (γ₂ / c ^ 2) * dt (dt (dt φ)) t x -
          (dt (dt φ) t x - c ^ 2 * dx (dx φ) t x)), 0) 0 := by
    have e : (fun ε : ℝ => density c γ₁ γ₂ β φ (fun t x => ε * χ t x) t x) = fun ε =>
        (ε * (χ t x * (2 * γ₁ * dx (dx (dt φ)) t x + 2 * (γ₂ / c ^ 2) * dt (dt (dt φ)) t x -
          (dt (dt φ) t x - c ^ 2 * dx (dx φ) t x))),
          ε ^ 2 * (2 / β * (γ₂ / c ^ 2) * dt χ t x ^ 2 + 2 / β * γ₁ * dx χ t x ^ 2)) := by
      funext ε
      have h1 : dt (fun t x => ε * χ t x) t x = ε * dt χ t x := deriv_const_mul_field ε
      have h2 : dx (fun t x => ε * χ t x) t x = ε * dx χ t x := deriv_const_mul_field ε
      simp only [density, fullSecondOrderAction, phononCoeffs, jet, h1, h2]
      ext <;> simp only <;> ring
    rw [e]
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using (hasDerivAt_id (0 : ℝ)).mul_const (χ t x * (2 * γ₁ * dx (dx (dt φ)) t x +
        2 * (γ₂ / c ^ 2) * dt (dt (dt φ)) t x - (dt (dt φ) t x - c ^ 2 * dx (dx φ) t x)))
    · simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
        (2 / β * (γ₂ / c ^ 2) * dt χ t x ^ 2 + 2 / β * γ₁ * dx χ t x ^ 2)
  constructor
  · intro h t x
    have h1 := congrArg Prod.fst ((h (fun _ _ => 1) t x).unique (key _ t x))
    simp only [Prod.fst_zero, one_mul] at h1
    linarith
  · intro h χ t x
    have h1 := key χ t x
    rw [h t x, sub_self, mul_zero] at h1
    exact h1

/-! ## 3. The entropy current -/

/-- The entropy density `S^t`. -/
noncomputable def entropyT (c γ₂ β : ℝ) (φ : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun t x =>
  -β * (dt φ t x ^ 2 / 2 + c ^ 2 * dx φ t x ^ 2 / 2 -
    2 * (γ₂ / c ^ 2) * (dt φ t x * dt (dt φ) t x))

/-- The entropy flux `S^x`. -/
noncomputable def entropyX (c γ₁ β : ℝ) (φ : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun t x =>
  β * (c ^ 2 * (dt φ t x * dx φ t x) + 2 * γ₁ * (dt φ t x * dx (dt φ) t x))

/-- **Entropy production.** On every solution of class `C³` the divergence of the entropy current is
`2 β [γ₁ (∂_x ∂_t φ)² + (γ₂/c²) (∂_t² φ)²]`. -/
theorem divergence_entropyCurrent {c γ₁ γ₂ β : ℝ} {φ : ℝ → ℝ → ℝ} (hφ : Smooth 3 φ)
    (h : IsSolution c γ₁ γ₂ β φ) (t x : ℝ) :
    dt (entropyT c γ₂ β φ) t x + dx (entropyX c γ₁ β φ) t x =
      2 * β * (γ₁ * dx (dt φ) t x ^ 2 + γ₂ / c ^ 2 * dt (dt φ) t x ^ 2) := by
  have h3 : Smooth (2 + 1) φ := hφ
  have h2t : Smooth (1 + 1) (dt φ) := h3.dt
  have h2x : Smooth (1 + 1) (dx φ) := h3.dx
  have h1tt : Smooth (0 + 1) (dt (dt φ)) := h2t.dt
  have h1tx : Smooth (0 + 1) (dx (dt φ)) := h2t.dx
  have hs : Smooth (0 + 1 + 1) φ := ContDiff.of_le h3 (by norm_num)
  have e1 := ((((has_dt h2t t x).pow 2).div_const 2).add
    ((((has_dt h2x t x).pow 2).const_mul (c ^ 2)).div_const 2)).sub
    (((has_dt h2t t x).mul (has_dt h1tt t x)).const_mul (2 * (γ₂ / c ^ 2))) |>.const_mul (-β)
  have e2 := (((has_dx h2t t x).mul (has_dx h2x t x)).const_mul (c ^ 2)).add
    (((has_dx h2t t x).mul (has_dx h1tx t x)).const_mul (2 * γ₁)) |>.const_mul β
  have d1 : dt (entropyT c γ₂ β φ) t x = _ := e1.deriv
  have d2 : dx (entropyX c γ₁ β φ) t x = _ := e2.deriv
  rw [d1, d2, dt_dx_comm hs]
  have he := (isSolution_iff c γ₁ γ₂ β φ).1 h t x
  push_cast
  linear_combination (-β * dt φ t x) * he

/-- The noise term of the action at the field `ψ = β ∂_t φ`. -/
theorem noise_at_dt {β : ℝ} (hβ : β ≠ 0) (c γ₁ γ₂ : ℝ) (φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    (density c γ₁ γ₂ β φ (fun t x => β * dt φ t x) t x).2 =
      2 * β * (γ₁ * dx (dt φ) t x ^ 2 + γ₂ / c ^ 2 * dt (dt φ) t x ^ 2) := by
  have h1 : dt (fun t x => β * dt φ t x) t x = β * dt (dt φ) t x := deriv_const_mul_field β
  have h2 : dx (fun t x => β * dt φ t x) t x = β * dx (dt φ) t x := deriv_const_mul_field β
  simp only [density, fullSecondOrderAction, phononCoeffs, jet, h1, h2]
  field_simp
  ring

/-- **The local second law of the damped phonon.** For `γ₁, γ₂ ≥ 0` and `β > 0`, on every solution
of class `C³`, the divergence of the explicit entropy current is the imaginary part of the action at
`ψ = β ∂_t φ`, and it is not negative at any point. -/
theorem phonon_local_second_law {c γ₁ γ₂ β : ℝ} (h1 : 0 ≤ γ₁) (h2 : 0 ≤ γ₂) (hβ : 0 < β)
    {φ : ℝ → ℝ → ℝ} (hφ : Smooth 3 φ) (h : IsSolution c γ₁ γ₂ β φ) (t x : ℝ) :
    dt (entropyT c γ₂ β φ) t x + dx (entropyX c γ₁ β φ) t x =
        (density c γ₁ γ₂ β φ (fun t x => β * dt φ t x) t x).2 ∧
      0 ≤ dt (entropyT c γ₂ β φ) t x + dx (entropyX c γ₁ β φ) t x := by
  refine ⟨by rw [divergence_entropyCurrent hφ h, noise_at_dt hβ.ne'], ?_⟩
  rw [divergence_entropyCurrent hφ h]
  positivity

/-! ## 4. Plane waves -/

/-- The plane wave `Re (A exp (s t + i k x))` with the complex rate `s` and the wave number `k`. -/
noncomputable def planeWave (A s : ℂ) (k : ℝ) : ℝ → ℝ → ℝ := fun t x =>
  (A * Complex.exp (s * t + Complex.I * k * x)).re

private theorem dt_planeWave (A s : ℂ) (k : ℝ) :
    dt (planeWave A s k) = planeWave (A * s) s k := by
  funext t x
  have h1 : HasDerivAt (fun z : ℂ => A * Complex.exp (s * z + Complex.I * k * x))
      (A * (Complex.exp (s * t + Complex.I * k * x) * s)) (t : ℂ) := by
    have := ((((hasDerivAt_id (t : ℂ)).const_mul s).add_const (Complex.I * k * x)).cexp).const_mul A
    simpa using this
  have h2 := h1.real_of_complex.deriv
  rw [dt]
  refine Eq.trans h2 ?_
  rw [planeWave]
  congr 1
  ring

private theorem dx_planeWave (A s : ℂ) (k : ℝ) :
    dx (planeWave A s k) = planeWave (A * (Complex.I * k)) s k := by
  funext t x
  have h1 : HasDerivAt (fun z : ℂ => A * Complex.exp (s * t + Complex.I * k * z))
      (A * (Complex.exp (s * t + Complex.I * k * x) * (Complex.I * k))) (x : ℂ) := by
    have := ((((hasDerivAt_id (x : ℂ)).const_mul (Complex.I * k)).const_add (s * t)).cexp).const_mul
      A
    simpa using this
  have h2 := h1.real_of_complex.deriv
  rw [dx]
  refine Eq.trans h2 ?_
  rw [planeWave]
  congr 1
  ring

/-- Plane waves are smooth. -/
theorem smooth_planeWave (A s : ℂ) (k : ℝ) (n : ℕ) : Smooth n (planeWave A s k) := by
  have h : ContDiff ℝ n fun p : ℝ × ℝ =>
      A * Complex.exp (s * (p.1 : ℂ) + Complex.I * k * (p.2 : ℂ)) := by
    have h1 : ContDiff ℝ n fun p : ℝ × ℝ => (p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ n fun p : ℝ × ℝ => (p.2 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact contDiff_const.mul (((contDiff_const.mul h1).add (contDiff_const.mul h2)).cexp)
  exact Complex.reCLM.contDiff.comp h

/-- **The dispersion relation.** A plane wave with
`s² + c² k² = -2 γ₁ k² s + (2 γ₂/c²) s³` solves the equation of motion. -/
theorem isSolution_planeWave {c γ₁ γ₂ k : ℝ} {s : ℂ} (β : ℝ) (A : ℂ)
    (h : s ^ 2 + c ^ 2 * k ^ 2 = -2 * γ₁ * k ^ 2 * s + 2 * (γ₂ / c ^ 2) * s ^ 3) :
    IsSolution c γ₁ γ₂ β (planeWave A s k) := by
  rw [isSolution_iff]
  intro t x
  simp only [dt_planeWave, dx_planeWave, planeWave]
  have hI := Complex.I_sq
  have e (r : ℝ) (z : ℂ) : r * z.re = ((r : ℂ) * z).re := by simp
  rw [e, e, e, ← Complex.sub_re, ← Complex.add_re]
  congr 1
  push_cast
  linear_combination (A * Complex.exp (s * t + Complex.I * k * x)) * h -
    (A * Complex.exp (s * t + Complex.I * k * x) * k ^ 2 * (c ^ 2 + 2 * γ₁ * s)) * hI

/-- **The damping rate to first order.** Let the damping coefficients be `ε γ₁` and `ε γ₂`. There is
a branch `s ε` of complex rates with `s 0 = i c k`, such that for small `ε` the plane waves with the
rate `s ε` are solutions for every amplitude `A` and every `β`, and the derivative of `s` at `ε = 0`
is `-(γ₁ + γ₂) k²`. So to first
order the wave is damped with the rate `(γ₁ + γ₂) k²` and its frequency does not change. -/
theorem exists_damped_planeWave {c γ₁ γ₂ k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0)
    (hγ : γ₁ + γ₂ ≠ 0) : ∃ s : ℝ → ℂ, s 0 = Complex.I * c * k ∧
      HasDerivAt s (-((γ₁ + γ₂) * k ^ 2 : ℝ) : ℂ) 0 ∧
      ∀ᶠ ε : ℝ in 𝓝 0, ∀ (β : ℝ) (A : ℂ),
        IsSolution c (ε * γ₁) (ε * γ₂) β (planeWave A (s ε) k) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
  have hγ' : (γ₁ : ℂ) + γ₂ ≠ 0 := by exact_mod_cast hγ
  have hI := Complex.I_sq
  set s₀ : ℂ := Complex.I * c * k with hs₀
  have hs0 : s₀ ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc') hk'
  have hsq : s₀ ^ 2 = -(c ^ 2 * k ^ 2) := by rw [hs₀]; linear_combination c ^ 2 * k ^ 2 * hI
  -- the relation is linear in `ε`, so it gives `ε` as a function `N / M` of the rate
  let N : ℂ → ℂ := fun s => s ^ 2 + c ^ 2 * k ^ 2
  let M : ℂ → ℂ := fun s => -2 * γ₁ * k ^ 2 * s + 2 * (γ₂ / c ^ 2) * s ^ 3
  have hM : M s₀ = -2 * (γ₁ + γ₂) * k ^ 2 * s₀ := by
    change -2 * γ₁ * k ^ 2 * s₀ + 2 * (γ₂ / c ^ 2) * s₀ ^ 3 = _
    rw [pow_succ s₀ 2, hsq]
    field_simp
    ring
  have hM0 : M s₀ ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hγ') (pow_ne_zero _ hk')) hs0
  have hN0 : N s₀ = 0 := by
    change s₀ ^ 2 + c ^ 2 * k ^ 2 = 0
    rw [hsq]; ring
  have dN : HasStrictDerivAt N (2 * s₀) s₀ :=
    (((hasStrictDerivAt_id s₀).pow 2).add_const ((c : ℂ) ^ 2 * k ^ 2)).congr_deriv (by simp)
  have dM : HasStrictDerivAt M (-2 * γ₁ * k ^ 2 + 2 * (γ₂ / c ^ 2) * (3 * s₀ ^ 2)) s₀ :=
    (((hasStrictDerivAt_id s₀).const_mul (-2 * (γ₁ : ℂ) * k ^ 2)).add
      (((hasStrictDerivAt_id s₀).pow 3).const_mul (2 * ((γ₂ : ℂ) / c ^ 2)))).congr_deriv (by simp)
  have hg : HasStrictDerivAt (fun s => N s / M s) (-((γ₁ + γ₂ : ℂ) * k ^ 2))⁻¹ s₀ := by
    have := dN.div dM hM0
    rw [hN0, zero_mul, sub_zero] at this
    have e : 2 * s₀ * M s₀ / M s₀ ^ 2 = (-((γ₁ + γ₂ : ℂ) * k ^ 2))⁻¹ := by
      rw [hM]
      field_simp
    rwa [e] at this
  have hne : (-((γ₁ + γ₂ : ℂ) * k ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (neg_ne_zero.2 (mul_ne_zero hγ' (pow_ne_zero _ hk')))
  have hg0 : N s₀ / M s₀ = 0 := by rw [hN0, zero_div]
  let S := hg.localInverse (fun s => N s / M s) _ s₀ hne
  have hS : HasStrictDerivAt S (-((γ₁ + γ₂ : ℂ) * k ^ 2)) 0 := by
    have := hg.to_localInverse hne
    rwa [inv_inv, hg0] at this
  have hS0 : S 0 = s₀ := by
    have := (hg.hasStrictFDerivAt_equiv hne).localInverse_apply_image
    rw [hg0] at this
    exact this
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), N (S z) / M (S z) = z := by
    have := (hg.hasStrictFDerivAt_equiv hne).eventually_right_inverse
    rw [hg0] at this
    exact this
  have hevM : ∀ᶠ z in 𝓝 (0 : ℂ), M (S z) ≠ 0 := by
    have hcont : ContinuousAt (fun z => M (S z)) 0 := by
      refine ContinuousAt.comp (g := M) ?_ hS.hasDerivAt.continuousAt
      rw [hS0]
      exact dM.hasDerivAt.continuousAt
    exact hcont.eventually_ne (by rw [hS0]; exact hM0)
  have hcoe : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  refine ⟨fun ε => S ε, by simpa using hS0, ?_, ?_⟩
  · have h1 : HasDerivAt S (-((γ₁ + γ₂ : ℂ) * k ^ 2)) ((0 : ℝ) : ℂ) := by
      simpa using hS.hasDerivAt
    have h2 := h1.comp_ofReal
    push_cast
    exact h2
  · filter_upwards [hcoe.eventually hev, hcoe.eventually hevM] with ε h1 h2 β A
    refine isSolution_planeWave β A ?_
    have h3 : N (S ε) = ε * M (S ε) := (div_eq_iff h2).1 h1
    change S ε ^ 2 + c ^ 2 * k ^ 2 = ε * (-2 * γ₁ * k ^ 2 * S ε + 2 * (γ₂ / c ^ 2) * S ε ^ 3) at h3
    rw [h3]
    push_cast
    ring

/-! ## 5. Controls -/

/-- **The second law does not give stability.** For `γ₂ > 0` the function
`φ = exp (c² t / (2 γ₂))` is a solution. Its entropy production is
`2 β (γ₂/c²) (c²/(2 γ₂))⁴ φ²`, which is positive for `β > 0`, and it grows without bound. -/
theorem growing_solution {c γ₂ : ℝ} (hc : c ≠ 0) (h2 : 0 < γ₂) (γ₁ β : ℝ) :
    Smooth 3 (fun t _ => Real.exp (c ^ 2 / (2 * γ₂) * t)) ∧
      IsSolution c γ₁ γ₂ β (fun t _ => Real.exp (c ^ 2 / (2 * γ₂) * t)) ∧
      (∀ t x, dt (entropyT c γ₂ β fun t _ => Real.exp (c ^ 2 / (2 * γ₂) * t)) t x +
        dx (entropyX c γ₁ β fun t _ => Real.exp (c ^ 2 / (2 * γ₂) * t)) t x =
          2 * β * (γ₂ / c ^ 2) * (c ^ 2 / (2 * γ₂)) ^ 4 *
            Real.exp (c ^ 2 / (2 * γ₂) * t) ^ 2) ∧
      Tendsto (fun t => Real.exp (c ^ 2 / (2 * γ₂) * t)) atTop atTop := by
  have e : (fun t _ => Real.exp (c ^ 2 / (2 * γ₂) * t)) =
      planeWave 1 ((c ^ 2 / (2 * γ₂) : ℝ) : ℂ) 0 := by
    funext t x
    rw [planeWave, one_mul, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
      ← Complex.ofReal_mul, Complex.exp_ofReal_re]
  have hs : Smooth 3 (fun t _ => Real.exp (c ^ 2 / (2 * γ₂) * t)) := by
    rw [e]; exact smooth_planeWave _ _ _ _
  have hsol : IsSolution c γ₁ γ₂ β (fun t _ => Real.exp (c ^ 2 / (2 * γ₂) * t)) := by
    rw [e]
    refine isSolution_planeWave β 1 ?_
    have h : (c ^ 2 / (2 * γ₂)) ^ 2 = 2 * (γ₂ / c ^ 2) * (c ^ 2 / (2 * γ₂)) ^ 3 := by
      field_simp
    have h' := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at h' ⊢
    linear_combination h'
  refine ⟨hs, hsol, fun t x => ?_, ?_⟩
  · rw [divergence_entropyCurrent hs hsol]
    have d1 (a : ℝ) : dt (fun t _ => a * Real.exp (c ^ 2 / (2 * γ₂) * t)) =
        fun t _ => a * (c ^ 2 / (2 * γ₂)) * Real.exp (c ^ 2 / (2 * γ₂) * t) := by
      funext t x
      have := (((hasDerivAt_id t).const_mul (c ^ 2 / (2 * γ₂))).exp.const_mul a).deriv
      refine Eq.trans this ?_
      simp only [id_eq, mul_one]
      ring
    have d0 : dt (fun t _ => Real.exp (c ^ 2 / (2 * γ₂) * t)) =
        fun t _ => c ^ 2 / (2 * γ₂) * Real.exp (c ^ 2 / (2 * γ₂) * t) := by
      have := d1 1
      simpa only [one_mul] using this
    have d2 : dx (fun t (_ : ℝ) => c ^ 2 / (2 * γ₂) * Real.exp (c ^ 2 / (2 * γ₂) * t)) t x = 0 :=
      deriv_const x _
    rw [d0, d2, d1]
    ring
  · have hp : 0 < c ^ 2 / (2 * γ₂) := by positivity
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hp)

/-- **An instance that depends on `t` and `x`.** For `c = γ₁ = 1`, `γ₂ = 0` the function
`exp (-t) cos x` is a smooth solution with the entropy production `2 β exp (-t)² sin² x`. -/
theorem dampedCos_spec (β : ℝ) :
    Smooth 3 (fun t x => Real.exp (-t) * Real.cos x) ∧
      IsSolution 1 1 0 β (fun t x => Real.exp (-t) * Real.cos x) ∧
      ∀ t x, dt (entropyT 1 0 β fun t x => Real.exp (-t) * Real.cos x) t x +
        dx (entropyX 1 1 β fun t x => Real.exp (-t) * Real.cos x) t x =
          2 * β * (Real.exp (-t) * Real.sin x) ^ 2 := by
  have e : (fun t x => Real.exp (-t) * Real.cos x) = planeWave 1 (-1) 1 := by
    funext t x
    rw [planeWave, one_mul, Complex.exp_re]
    simp
  have hs : Smooth 3 (fun t x => Real.exp (-t) * Real.cos x) := by
    rw [e]; exact smooth_planeWave _ _ _ _
  have hsol : IsSolution 1 1 0 β (fun t x => Real.exp (-t) * Real.cos x) := by
    rw [e]
    refine isSolution_planeWave β 1 ?_
    push_cast
    ring
  refine ⟨hs, hsol, fun t x => ?_⟩
  rw [divergence_entropyCurrent hs hsol]
  have d1 : dt (fun t x => Real.exp (-t) * Real.cos x) =
      fun t x => -(Real.exp (-t)) * Real.cos x := by
    funext t x
    have := ((hasDerivAt_neg t).exp.mul_const (Real.cos x)).deriv
    refine Eq.trans this ?_
    ring
  have d2 : dx (fun t x => -(Real.exp (-t)) * Real.cos x) t x = Real.exp (-t) * Real.sin x := by
    have := ((Real.hasDerivAt_cos x).const_mul (-(Real.exp (-t)))).deriv
    refine Eq.trans this ?_
    ring
  rw [d1, d2]
  ring

end SKEFTHawking.GloriosoLiu.PhononEntropyCurrent
