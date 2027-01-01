import SKEFTHawking.DKMBootstrap.Predicates
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Density modes with loss have no diffusion pole at small momentum

Two linear models of a density with loss are treated. Frequencies are written as growth rates
`ζ = -i ω`, so a diffusion pole `ω = -i D k²` is `ζ = -D k²`, and a distance of `ζ` from zero is the
same distance of `ω` from zero.

## A density with a uniform loss rate and a relaxing current

`∂ₜ n + ∂ₓ j = -Γ n`, `τ ∂ₜ j + j = -D ∂ₓ n` on a line. For `Γ = 0` the plane waves have the
denominator `D k² - τ ω² - i ω` of the retarded diffusion model of CHHK (arXiv:2509.18255). A
current that relaxes in this way is the model of C. Cattaneo (1948), and the density then obeys a
telegraph equation. This source is given from memory and was not checked.

* `IsLossyDensity.lossyFactor_eq_zero`, `exists_planeWave_iff`: the exact dispersion relation
  `(ζ + Γ)(1 + τ ζ) + D k² = 0`.
* `IsLossyDensity.re_le_neg`: every density wave decays at least at the rate `min(Γ, 1/τ)`, at every
  momentum.
* `exists_diffusive_root`: for `Γ τ < 1` there is a pole at `-Γ - D k²/(1 - Γ τ) + O(k⁴)`, with an
  explicit error. At `Γ = 0` it is the diffusion pole.

## The driven condensate with a dark reservoir

On the statically compensated branch the plane waves of the linearised equations have the
characteristic polynomial
`P(ζ) = (ζ + g) [(ζ + a + i v q)² + ε (ε + 2B)/ℏ²] + 2 C ε/ℏ²`, `ε = ℏ² q²/2m`,
with half the loss rate `a`, the relaxation rate `g` of the reservoir and the flow velocity `v`.
`DarkReservoir.lean` derives `P` and the response from the rate equations. Here they are
definitions.

* `condensateMargin_le`, `norm_condensateResponse_le`: an explicit disk without poles, and the bound
  on the response there, for every flow velocity.
* `gapped_iff_loss`: **for a reservoir that relaxes at a rate `g > 0`, a disk around `ζ = 0` that no
  pole enters at small nonzero momentum exists if and only if `a > 0`.** So at fixed `g > 0` the
  loss decides.
* `re_eq_zero_of_lossless`: without loss and feedback the poles that return to zero are undamped
  Bogoliubov waves of the condensate (sound at small `q` for `B > 0`). The diffusion pole does not
  return in this model; it returns in the first model.
* `tendsto_dkm_ray`, `tendsto_condensateResponse_ray`, `not_eventually_eq_dkm`: on the curves
  `ω = c k²` the spectral function of the diffusion model tends to `χ D c/(c² + D²)`, which is
  positive for `c > 0`, and the response of the condensate tends to zero. So they are not
  proportional near `k = 0`.

The source of the second part is `E1_DKM_DIFFUSION_OBSTRUCTION.md` in
`docs/audits/2026-10-17-publication-substance-construction/`, whose disk of radius `min(a, g)/2` is
extended here to every radius below `min(a, g)`. The equations there are those of Falque et al.
(arXiv:2311.01392), appendix B.

Not covered: the branch that is not compensated, a bound on the distance from a diffusion model on a
band away from `k = 0`, the exclusion of exact equality with the diffusion model on an open set of
`(ω, k)`, and inhomogeneous states. Nothing is said about stability at larger momenta.
-/

noncomputable section

namespace SKEFTHawking.LossyDensityMode

open Filter Topology
open SKEFTHawking.DKMBootstrap (DKMParameters dkmImGRetarded)

/-! ## Roots of monic polynomials of degree two and three -/

/-- A monic quadratic polynomial over `ℂ` is a product of two linear factors. -/
lemma exists_quadratic_roots (p q : ℂ) :
    ∃ y z : ℂ, ∀ w, w ^ 2 + p * w + q = (w - y) * (w - z) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (p ^ 2 - 4 * q) two_pos
  exact ⟨(-p + s) / 2, (-p - s) / 2, fun w => by linear_combination hs / 4⟩

/-- A monic cubic polynomial over `ℂ` is a product of three linear factors. -/
lemma exists_cubic_roots (b c d : ℂ) :
    ∃ x y z : ℂ, ∀ w, w ^ 3 + b * w ^ 2 + c * w + d = (w - x) * (w - y) * (w - z) := by
  have hdeg : (Cubic.toPoly ⟨1, b, c, d⟩ : Polynomial ℂ).degree ≠ 0 := by
    rw [Cubic.degree_of_a_ne_zero' one_ne_zero]
    decide
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  have hx' : x ^ 3 + b * x ^ 2 + c * x + d = 0 := by
    simpa [Cubic.toPoly, Polynomial.IsRoot] using hx
  obtain ⟨y, z, h⟩ := exists_quadratic_roots (x + b) (x ^ 2 + b * x + c)
  refine ⟨x, y, z, fun w => ?_⟩
  rw [mul_assoc, ← h]
  linear_combination hx'

/-- A monic cubic polynomial has a root `x` with `|x|³` at most the modulus of its constant term. -/
lemma exists_small_cubic_root (b c d : ℂ) :
    ∃ x : ℂ, x ^ 3 + b * x ^ 2 + c * x + d = 0 ∧ ‖x‖ ^ 3 ≤ ‖d‖ := by
  obtain ⟨x, y, z, h⟩ := exists_cubic_roots b c d
  have hd : ‖d‖ = ‖x‖ * ‖y‖ * ‖z‖ := by
    have h0 := h 0
    rw [show d = -(x * y * z) by linear_combination h0, norm_neg, norm_mul, norm_mul]
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have hz := norm_nonneg z
  have hmin (u : ℂ) (h1 : ‖u‖ ≤ ‖x‖) (h2 : ‖u‖ ≤ ‖y‖) (h3 : ‖u‖ ≤ ‖z‖) : ‖u‖ ^ 3 ≤ ‖d‖ := by
    rw [hd, show ‖u‖ ^ 3 = ‖u‖ * ‖u‖ * ‖u‖ by ring]
    gcongr
  rcases le_total ‖x‖ ‖y‖ with h1 | h1
  · rcases le_total ‖x‖ ‖z‖ with h2 | h2
    · exact ⟨x, by rw [h]; ring, hmin x le_rfl h1 h2⟩
    · exact ⟨z, by rw [h]; ring, hmin z h2 (h2.trans h1) le_rfl⟩
  · rcases le_total ‖y‖ ‖z‖ with h2 | h2
    · exact ⟨y, by rw [h]; ring, hmin y h1 le_rfl h2⟩
    · exact ⟨z, by rw [h]; ring, hmin z (h2.trans h1) h2 le_rfl⟩

/-! ## A density with a uniform loss rate -/

/-- The plane wave `A exp(i k x + ζ t)`, as a function of `t` and `x`. -/
def planeWave (A : ℂ) (k : ℝ) (ζ : ℂ) (t x : ℝ) : ℂ :=
  A * Complex.exp (Complex.I * k * x + ζ * t)

/-- **The linear density equation assumed here**: the continuity equation with the uniform loss
rate `Γ`, and a current that relaxes to `-D ∂ₓ n` in the time `τ`:
`∂ₜ n + ∂ₓ j = -Γ n` and `τ ∂ₜ j + j = -D ∂ₓ n`. For `τ = 0` this is
`∂ₜ n = D ∂ₓ² n - Γ n`. It is used for plane waves, which are differentiable. -/
structure IsLossyDensity (Γ D τ : ℝ) (n j : ℝ → ℝ → ℂ) : Prop where
  continuity : ∀ t x, deriv (fun s => n s x) t + deriv (fun y => j t y) x = -(Γ * n t x)
  current : ∀ t x, τ * deriv (fun s => j s x) t + j t x = -(D * deriv (fun y => n t y) x)

/-- The dispersion function `(ζ + Γ)(1 + τ ζ) + D k²`. With `ζ = -i ω` and `Γ = 0` it is
`D k² - τ ω² - i ω`. -/
def lossyFactor (Γ D τ k : ℝ) (ζ : ℂ) : ℂ := (ζ + Γ) * (1 + τ * ζ) + D * k ^ 2

lemma hasDerivAt_planeWave_time (A : ℂ) (k : ℝ) (ζ : ℂ) (t x : ℝ) :
    HasDerivAt (fun s => planeWave A k ζ s x) (ζ * planeWave A k ζ t x) t := by
  have h : HasDerivAt (fun s : ℝ => Complex.I * k * x + ζ * s) ζ t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ζ).const_add (Complex.I * k * x)
  refine (h.cexp.const_mul A).congr_deriv ?_
  rw [planeWave]
  ring

lemma hasDerivAt_planeWave_space (A : ℂ) (k : ℝ) (ζ : ℂ) (t x : ℝ) :
    HasDerivAt (fun y => planeWave A k ζ t y) (Complex.I * k * planeWave A k ζ t x) x := by
  have h : HasDerivAt (fun y : ℝ => Complex.I * k * y + ζ * t) (Complex.I * k) x := by
    simpa using
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * k)).add_const (ζ * t)
  refine (h.cexp.const_mul A).congr_deriv ?_
  rw [planeWave]
  ring

lemma deriv_planeWave_time (A : ℂ) (k : ℝ) (ζ : ℂ) (t x : ℝ) :
    deriv (fun s => planeWave A k ζ s x) t = ζ * planeWave A k ζ t x :=
  (hasDerivAt_planeWave_time A k ζ t x).deriv

lemma deriv_planeWave_space (A : ℂ) (k : ℝ) (ζ : ℂ) (t x : ℝ) :
    deriv (fun y => planeWave A k ζ t y) x = Complex.I * k * planeWave A k ζ t x :=
  (hasDerivAt_planeWave_space A k ζ t x).deriv

section Telegraph

variable {Γ D τ k : ℝ} {ζ A J : ℂ}

/-- The plane waves that solve the density equation, in terms of their amplitudes. -/
lemma isLossyDensity_planeWave_iff :
    IsLossyDensity Γ D τ (planeWave A k ζ) (planeWave J k ζ) ↔
      (ζ + Γ) * A + Complex.I * k * J = 0 ∧ (1 + τ * ζ) * J + D * (Complex.I * k * A) = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1 := h1 0 0
    have h2 := h2 0 0
    rw [deriv_planeWave_time, deriv_planeWave_space] at h1 h2
    simp only [planeWave, Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one]
      at h1 h2
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    constructor <;> intro t x <;> rw [deriv_planeWave_time, deriv_planeWave_space] <;>
      simp only [planeWave] <;> set e := Complex.exp (Complex.I * k * x + ζ * t)
    · linear_combination e * h1
    · linear_combination e * h2

/-- **Every density wave obeys the dispersion relation** `(ζ + Γ)(1 + τ ζ) + D k² = 0`. -/
theorem IsLossyDensity.lossyFactor_eq_zero (hA : A ≠ 0)
    (h : IsLossyDensity Γ D τ (planeWave A k ζ) (planeWave J k ζ)) :
    lossyFactor Γ D τ k ζ = 0 := by
  obtain ⟨h1, h2⟩ := isLossyDensity_planeWave_iff.1 h
  refine (mul_eq_zero.1 ?_).resolve_right hA
  rw [lossyFactor]
  linear_combination (1 + τ * ζ) * h1 - Complex.I * k * h2 + D * k ^ 2 * A * Complex.I_sq

/-- **Exact dispersion.** At nonzero momentum a density wave with the growth rate `ζ` exists if and
only if `(ζ + Γ)(1 + τ ζ) + D k² = 0`. -/
theorem exists_planeWave_iff (hk : k ≠ 0) :
    (∃ A J : ℂ, A ≠ 0 ∧ IsLossyDensity Γ D τ (planeWave A k ζ) (planeWave J k ζ)) ↔
      lossyFactor Γ D τ k ζ = 0 := by
  refine ⟨fun ⟨A, J, hA, h⟩ => h.lossyFactor_eq_zero hA, fun h => ?_⟩
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
  refine ⟨1, Complex.I * (ζ + Γ) / k, one_ne_zero, isLossyDensity_planeWave_iff.2 ⟨?_, ?_⟩⟩
  · field_simp
    linear_combination (ζ + Γ) * Complex.I_sq
  · rw [lossyFactor] at h
    field_simp
    linear_combination Complex.I * h

/-- **Every density wave decays at least at the rate `min(Γ, 1/τ)`**, at every momentum `k`. The
rate `m` is any number with `m ≤ Γ` and `m τ ≤ 1`; for `τ = 0` it is `Γ` itself. In particular
`|ω| = |ζ| ≥ m`, so no pole `ω = -i D k²` closes the gap as `k → 0`. -/
theorem IsLossyDensity.re_le_neg (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hA : A ≠ 0)
    (h : IsLossyDensity Γ D τ (planeWave A k ζ) (planeWave J k ζ)) {m : ℝ} (hm : m ≤ Γ)
    (hmτ : m * τ ≤ 1) : ζ.re ≤ -m := by
  have h0 := h.lossyFactor_eq_zero hA
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [lossyFactor, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re,
    Complex.zero_im, ← Complex.ofReal_pow] at hre him
  by_contra hlt
  push Not at hlt
  have hp : 0 < ζ.re + Γ := by linarith
  have hs : 0 < 1 + τ * ζ.re := by
    rcases hτ.eq_or_lt with h1 | h1
    · rw [← h1]
      norm_num
    · nlinarith
  have hsum : 0 < τ * (ζ.re + Γ) + (1 + τ * ζ.re) := by positivity
  have hy : ζ.im = 0 := by
    refine (mul_eq_zero.1 (?_ : ζ.im * (τ * (ζ.re + Γ) + (1 + τ * ζ.re)) = 0)).resolve_right
      hsum.ne'
    linear_combination him
  rw [hy] at hre
  have h1 : 0 < (ζ.re + Γ) * (1 + τ * ζ.re) := mul_pos hp hs
  have h2 : 0 ≤ D * k ^ 2 := by positivity
  linarith

/-- **The diffusive pole, shifted by the loss.** For `Γ τ < 1` and small `k` there is a real pole
`ζ = -Γ - D k²/(1 - Γ τ)` up to `4 τ D² k⁴/(1 - Γ τ)³`. For `Γ = 0` it is the diffusion pole
`ω = -i D k² + O(k⁴)`. For `Γ > 0` it tends to `-Γ` as `k → 0`. -/
theorem exists_diffusive_root (hD : 0 ≤ D) (hτ : 0 < τ) (hΓ : Γ * τ < 1)
    (hk : 4 * τ * D * k ^ 2 ≤ (1 - Γ * τ) ^ 2) :
    ∃ x : ℝ, lossyFactor Γ D τ k x = 0 ∧
      |x + Γ + D * k ^ 2 / (1 - Γ * τ)| ≤ 4 * τ * D ^ 2 * k ^ 4 / (1 - Γ * τ) ^ 3 := by
  have hu : 0 < 1 - Γ * τ := by linarith
  set u := 1 - Γ * τ with hudef
  set y := 4 * τ * D * k ^ 2 / u ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by rwa [hy, div_le_one (by positivity)]
  set s := √(1 - y) with hs
  have hs2 : s ^ 2 = 1 - y := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hup : s ≤ 1 - y / 2 := by
    refine (Real.sqrt_le_left (by linarith)).2 ?_
    nlinarith
  have hlo : 1 - y / 2 - y ^ 2 / 2 ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_nonneg (sq_nonneg y) (mul_nonneg (sub_nonneg.2 hy1) (by linarith : 0 ≤ 3 + y))]
  have hyu : y * u ^ 2 = 4 * τ * D * k ^ 2 := by
    rw [hy]
    field_simp
  refine ⟨-Γ - u * (1 - s) / (2 * τ), ?_, ?_⟩
  · have h : (-Γ - u * (1 - s) / (2 * τ) + Γ) * (1 + τ * (-Γ - u * (1 - s) / (2 * τ))) +
        D * k ^ 2 = 0 := by
      have e : 1 + τ * (-Γ - u * (1 - s) / (2 * τ)) = u * (1 + s) / 2 := by
        field_simp
        rw [hudef]
        ring
      rw [e]
      field_simp
      linear_combination u ^ 2 * hs2 - hyu
    rw [lossyFactor]
    exact_mod_cast h
  · have e1 : D * k ^ 2 / u = u / (2 * τ) * (y / 2) := by
      field_simp
      linear_combination -hyu
    have e2 : 4 * τ * D ^ 2 * k ^ 4 / u ^ 3 = u / (2 * τ) * (y ^ 2 / 2) := by
      rw [hy]
      field_simp
      ring
    have hc : 0 < u / (2 * τ) := by positivity
    rw [e1, e2, show -Γ - u * (1 - s) / (2 * τ) + Γ + u / (2 * τ) * (y / 2) =
      u / (2 * τ) * (s - 1 + y / 2) by ring, abs_mul, abs_of_pos hc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [abs_le]
    constructor <;> nlinarith

end Telegraph

/-! ## The driven condensate with a dark reservoir -/

/-- The polynomial `(ζ + g) [(ζ + a + i δ)² + Ω²] + K`: a pair of modes with damping `a`, Doppler
shift `δ` and squared frequency `Ω²`, coupled to a reservoir that relaxes at the rate `g`. -/
def drivenCubic (a δ Ωsq g K : ℝ) (ζ : ℂ) : ℂ :=
  (ζ + g) * ((ζ + a + Complex.I * δ) ^ 2 + Ωsq) + K

/-- Near `ζ = 0` the polynomial is bounded below, whatever the Doppler shift. -/
lemma drivenCubic_ge {a g Ωsq K r : ℝ} (δ : ℝ) (hra : r ≤ a) (hrg : r < g) (hΩ : 0 ≤ Ωsq)
    (hK : 0 ≤ K) {ζ : ℂ} (hζ : ‖ζ‖ ≤ r) :
    0 < ‖ζ + g‖ ∧ ((a - r) ^ 2 - Ωsq - K / (g - r)) * ‖ζ + g‖ ≤ ‖drivenCubic a δ Ωsq g K ζ‖ := by
  have hre := (abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ)).1
  have h1 : g - r ≤ ‖ζ + g‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have h2 : a - r ≤ ‖ζ + a + Complex.I * δ‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    linarith
  have hgr : 0 < g - r := by linarith
  refine ⟨by linarith, ?_⟩
  have h3 : (a - r) ^ 2 ≤ ‖ζ + a + Complex.I * δ‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) h2 2
  have h4 : ‖ζ + a + Complex.I * δ‖ ^ 2 - Ωsq ≤ ‖(ζ + a + Complex.I * δ) ^ 2 + Ωsq‖ := by
    have h := norm_sub_norm_le ((ζ + a + Complex.I * δ) ^ 2) (-(Ωsq : ℂ))
    rwa [norm_neg, sub_neg_eq_add, norm_pow, Complex.norm_real, Real.norm_of_nonneg hΩ] at h
  have h5 := norm_sub_norm_le ((ζ + g) * ((ζ + a + Complex.I * δ) ^ 2 + Ωsq)) (-(K : ℂ))
  rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK] at h5
  have h6 : K ≤ K / (g - r) * ‖ζ + g‖ := by
    have h := mul_le_mul_of_nonneg_left h1 (div_nonneg hK hgr.le)
    rwa [div_mul_cancel₀ _ hgr.ne'] at h
  have h7 := mul_le_mul_of_nonneg_right ((sub_le_sub_right h3 Ωsq).trans h4) (norm_nonneg (ζ + g))
  rw [drivenCubic]
  linarith

/-- The kinetic energy `ε = ℏ² q²/2m`. -/
def kinetic (ℏ m q : ℝ) : ℝ := ℏ ^ 2 * q ^ 2 / (2 * m)

/-- The characteristic polynomial of a plane wave of momentum `q` on the compensated branch:
`(ζ + g) [(ζ + a + i v q)² + ε (ε + 2B)/ℏ²] + 2 C ε/ℏ²`. Here `a` is half the loss rate, `g` the
relaxation rate of the reservoir, `B = U n₀` the interaction energy, `C = U_R γ_in n₀` the feedback
of the reservoir and `v` the flow velocity. -/
def condensateCubic (ℏ m B C a g v q : ℝ) (ζ : ℂ) : ℂ :=
  drivenCubic a (v * q) (kinetic ℏ m q * (kinetic ℏ m q + 2 * B) / ℏ ^ 2) g
    (2 * C * kinetic ℏ m q / ℏ ^ 2) ζ

/-- The response of the density to a potential, `-(2 n₀ ε/ℏ²) (ζ + g)/P(ζ)`. -/
def condensateResponse (ℏ m n₀ B C a g v q : ℝ) (ζ : ℂ) : ℂ :=
  -(2 * n₀ * kinetic ℏ m q / ℏ ^ 2 : ℝ) * (ζ + g) / condensateCubic ℏ m B C a g v q ζ

/-- The margin `(a - r)² - ε (ε + 2B)/ℏ² - 2 C ε/(ℏ² (g - r))` of the disk of radius `r`. -/
def condensateMargin (ℏ m B C a g r q : ℝ) : ℝ :=
  (a - r) ^ 2 - kinetic ℏ m q * (kinetic ℏ m q + 2 * B) / ℏ ^ 2 -
    2 * C * kinetic ℏ m q / ℏ ^ 2 / (g - r)

section Condensate

variable {ℏ m n₀ B C a g r : ℝ}

/-- At zero momentum the poles are `-g` and, twice, `-a`. By continuity of the roots the distance of
the poles from zero tends to `min(a, g)` as `q → 0` (not proved here), the limit of the radii in
`condensateMargin_le`. -/
theorem condensateCubic_zero (ℏ m B C a g v : ℝ) (ζ : ℂ) :
    condensateCubic ℏ m B C a g v 0 ζ = (ζ + g) * (ζ + a) ^ 2 := by
  simp [condensateCubic, drivenCubic, kinetic]

lemma continuous_condensateMargin (ℏ m B C a g r : ℝ) :
    Continuous (condensateMargin ℏ m B C a g r) := by
  unfold condensateMargin kinetic
  fun_prop

/-- **A disk without poles.** In the disk `|ζ| ≤ r`, with `r ≤ a` and `r < g`, the characteristic
polynomial is at least the margin times `|ζ + g| > 0`. The margin does not depend on the flow
velocity `v` and tends to `(a - r)²` as `q → 0`. -/
theorem condensateMargin_le (hm : 0 ≤ m) (hB : 0 ≤ B) (hC : 0 ≤ C) (hra : r ≤ a) (hrg : r < g)
    (v q : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ ≤ r) :
    0 < ‖ζ + g‖ ∧ condensateMargin ℏ m B C a g r q * ‖ζ + g‖ ≤
      ‖condensateCubic ℏ m B C a g v q ζ‖ := by
  have hk : 0 ≤ kinetic ℏ m q := by unfold kinetic; positivity
  exact drivenCubic_ge (v * q) hra hrg (by positivity) (by positivity) hζ

/-- **The response in the disk** is at most `2 n₀ ε/ℏ²` divided by the margin, so it is of the order
`q²` at small momentum. For `r = min(a, g)/2` and a margin of at least `a²/8` this is the bound
`16 n₀ ε/(ℏ² a²)`. -/
theorem norm_condensateResponse_le (hm : 0 ≤ m) (hn : 0 ≤ n₀) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hra : r ≤ a) (hrg : r < g) (v q : ℝ) (hM : 0 < condensateMargin ℏ m B C a g r q) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ r) :
    ‖condensateResponse ℏ m n₀ B C a g v q ζ‖ ≤
      2 * n₀ * kinetic ℏ m q / ℏ ^ 2 / condensateMargin ℏ m B C a g r q := by
  obtain ⟨h1, h2⟩ := condensateMargin_le (ℏ := ℏ) hm hB hC hra hrg v q hζ
  have hk : 0 ≤ kinetic ℏ m q := by unfold kinetic; positivity
  have h3 : 0 < ‖condensateCubic ℏ m B C a g v q ζ‖ := lt_of_lt_of_le (mul_pos hM h1) h2
  rw [condensateResponse, norm_div, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_le_div_iff₀ h3 hM, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rwa [mul_comm]

/-- **No pole approaches zero.** For every radius `r` below `min(a, g)` there is a momentum `κ > 0`
such that at every momentum up to `κ` the disk `|ω| ≤ r` contains no pole, whatever the flow
velocity. -/
theorem exists_pole_free_disk (hm : 0 ≤ m) (hB : 0 ≤ B) (hC : 0 ≤ C) (hra : r < a)
    (hrg : r < g) :
    ∃ κ > 0, ∀ v q : ℝ, |q| ≤ κ → ∀ ζ : ℂ, ‖ζ‖ ≤ r →
      condensateCubic ℏ m B C a g v q ζ ≠ 0 := by
  have h0 : 0 < condensateMargin ℏ m B C a g r 0 := by
    have : 0 < a - r := by linarith
    simp only [condensateMargin, kinetic]
    norm_num
    positivity
  obtain ⟨κ, hκ, h⟩ := Metric.eventually_nhds_iff.1
    (((continuous_condensateMargin ℏ m B C a g r).tendsto 0).eventually_const_lt h0)
  refine ⟨κ / 2, by positivity, fun v q hq ζ hζ hP => ?_⟩
  have hM := h (y := q) (by rw [Real.dist_eq, sub_zero]; linarith)
  obtain ⟨h1, h2⟩ := condensateMargin_le (ℏ := ℏ) hm hB hC hra.le hrg v q hζ
  rw [hP, norm_zero] at h2
  exact (mul_pos hM h1).not_ge h2

/-- At every momentum there is a pole `ζ` with `|ζ|³ ≤ |P(0)|`. -/
lemma exists_small_pole (ℏ m B C a g v q : ℝ) :
    ∃ ζ : ℂ, condensateCubic ℏ m B C a g v q ζ = 0 ∧
      ‖ζ‖ ^ 3 ≤ ‖condensateCubic ℏ m B C a g v q 0‖ := by
  simp only [condensateCubic, drivenCubic]
  generalize kinetic ℏ m q * (kinetic ℏ m q + 2 * B) / ℏ ^ 2 = W
  generalize 2 * C * kinetic ℏ m q / ℏ ^ 2 = K
  generalize Complex.I * ((v * q : ℝ) : ℂ) = d
  obtain ⟨x, h1, h2⟩ := exists_small_cubic_root (2 * (a + d) + g)
    ((a + d) ^ 2 + W + 2 * g * (a + d)) (g * ((a + d) ^ 2 + W) + K)
  refine ⟨x, by linear_combination h1, h2.trans_eq ?_⟩
  congr 1
  ring

/-- **The gap exists exactly when there is loss.** Let the reservoir relax at a rate `g > 0`. There
is a disk `|ω| ≤ r` that contains no pole at any small nonzero momentum if and only if the loss rate
`2a` is positive. So a diffusion pole `ω = -i D q²`, which enters every such disk, is excluded by
the loss, and for `a = 0` some pole enters every disk. -/
theorem gapped_iff_loss (hm : 0 ≤ m) (hB : 0 ≤ B) (hC : 0 ≤ C) (ha : 0 ≤ a) (hg : 0 < g) (v : ℝ) :
    (∃ r > 0, ∃ κ > 0, ∀ q : ℝ, q ≠ 0 → |q| ≤ κ → ∀ ζ : ℂ, ‖ζ‖ ≤ r →
      condensateCubic ℏ m B C a g v q ζ ≠ 0) ↔ 0 < a := by
  constructor
  · rintro ⟨r, hr, κ, hκ, h⟩
    refine ha.lt_of_ne fun h0 => ?_
    subst h0
    have hc : Continuous fun q : ℝ => ‖condensateCubic ℏ m B C 0 g v q 0‖ := by
      unfold condensateCubic drivenCubic kinetic
      fun_prop
    have h1 : ‖condensateCubic ℏ m B C 0 g v 0 0‖ < r ^ 3 := by
      rw [condensateCubic_zero]
      simpa using pow_pos hr 3
    obtain ⟨κ', hκ', h2⟩ := Metric.eventually_nhds_iff.1 ((hc.tendsto 0).eventually_lt_const h1)
    have hq0 : 0 < min κ (κ' / 2) := by positivity
    have hq1 : |min κ (κ' / 2)| = min κ (κ' / 2) := abs_of_pos hq0
    obtain ⟨ζ, hζ, hζ'⟩ := exists_small_pole ℏ m B C 0 g v (min κ (κ' / 2))
    have h3 := h2 (y := min κ (κ' / 2)) (by
      rw [Real.dist_eq, sub_zero, hq1]
      exact (min_le_right _ _).trans_lt (by linarith))
    exact h _ hq0.ne' (hq1.trans_le (min_le_left _ _)) ζ
      (lt_of_pow_lt_pow_left₀ 3 hr.le (hζ'.trans_lt h3)).le hζ
  · intro ha
    have hr : 0 < min a g / 2 := by positivity
    have h1 := min_le_left a g
    have h2 := min_le_right a g
    obtain ⟨κ, hκ, h⟩ := exists_pole_free_disk (ℏ := ℏ) (a := a) (g := g) (r := min a g / 2) hm
      hB hC (by linarith) (by linarith)
    exact ⟨_, hr, κ, hκ, fun q _ hq => h v q hq⟩

/-- **The lossless poles are undamped Bogoliubov waves** (sound at small `q` for `B > 0`). For
`a = 0` and no feedback every pole other than `-g` is purely imaginary in `ζ`, that is, the
frequency is real and the wave is undamped. So the poles that return to zero with the loss removed
are not diffusion poles. -/
theorem re_eq_zero_of_lossless (hm : 0 ≤ m) (hB : 0 ≤ B) {v q : ℝ} {ζ : ℂ} (hζ : ζ ≠ -g)
    (h : condensateCubic ℏ m B 0 0 g v q ζ = 0) : ζ.re = 0 := by
  have hk : 0 ≤ kinetic ℏ m q := by unfold kinetic; positivity
  have hW : 0 ≤ kinetic ℏ m q * (kinetic ℏ m q + 2 * B) / ℏ ^ 2 := by positivity
  simp only [condensateCubic, drivenCubic, mul_zero, zero_mul, zero_div, Complex.ofReal_zero,
    add_zero] at h
  generalize kinetic ℏ m q * (kinetic ℏ m q + 2 * B) / ℏ ^ 2 = W at h hW
  have h1 := (mul_eq_zero.1 h).resolve_left fun h0 => hζ (eq_neg_of_add_eq_zero_left h0)
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
    Complex.zero_im] at hre him
  by_contra h0
  have h2 : ζ.im + v * q = 0 := by
    refine (mul_eq_zero.1 (?_ : ζ.re * (ζ.im + v * q) = 0)).resolve_left h0
    linear_combination him / 2
  have h3 : 0 < ζ.re * ζ.re := mul_self_pos.2 h0
  nlinarith

/-! ### Comparison with the diffusion model on the curves `ω = c k²` -/

/-- On `ω = c k²` the signed spectral function of the diffusion model tends to `χ D c/(c² + D²)`. -/
theorem tendsto_dkm_ray (p : DKMParameters) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun k : ℝ => dkmImGRetarded p (c * k ^ 2) k) (𝓝[≠] 0)
      (𝓝 (p.χ * p.D * c / (c ^ 2 + p.D ^ 2))) := by
  have hden (k : ℝ) : c ^ 2 + (p.D - p.τ * c ^ 2 * k ^ 2) ^ 2 ≠ 0 := by positivity
  have hden' : Continuous fun k : ℝ => c ^ 2 + (p.D - p.τ * c ^ 2 * k ^ 2) ^ 2 := by
    generalize p.D = D
    generalize p.τ = τ
    fun_prop
  have hcont : Continuous fun k : ℝ =>
      p.χ * p.D * c / (c ^ 2 + (p.D - p.τ * c ^ 2 * k ^ 2) ^ 2) :=
    continuous_const.div hden' hden
  have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [show p.D - p.τ * c ^ 2 * 0 ^ 2 = p.D by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk' : k ≠ 0 := hk
  have hden2 : (c * k ^ 2) ^ 2 + (p.D * k ^ 2 - p.τ * (c * k ^ 2) ^ 2) ^ 2 ≠ 0 := by positivity
  rw [dkmImGRetarded, div_eq_div_iff (hden k) hden2]
  ring

/-- On `ω = c k²` the response of the condensate with loss tends to zero. -/
theorem tendsto_condensateResponse_ray (ℏ m n₀ B C v c : ℝ) (ha : a ≠ 0) (hg : g ≠ 0) :
    Tendsto (fun k : ℝ => condensateResponse ℏ m n₀ B C a g v k
      (-(Complex.I * ((c * k ^ 2 : ℝ) : ℂ)))) (𝓝 0) (𝓝 0) := by
  have h1 : Continuous fun k : ℝ => -((2 * n₀ * kinetic ℏ m k / ℏ ^ 2 : ℝ) : ℂ) *
      (-(Complex.I * ((c * k ^ 2 : ℝ) : ℂ)) + g) := by
    unfold kinetic
    fun_prop
  have h2 : Continuous fun k : ℝ => condensateCubic ℏ m B C a g v k
      (-(Complex.I * ((c * k ^ 2 : ℝ) : ℂ))) := by
    unfold condensateCubic drivenCubic kinetic
    fun_prop
  have h3 : condensateCubic ℏ m B C a g v 0 (-(Complex.I * ((c * 0 ^ 2 : ℝ) : ℂ))) ≠ 0 := by
    rw [condensateCubic_zero]
    simp [ha, hg]
  have h := (h1.tendsto 0).div (h2.tendsto 0) h3
  have e : -((2 * n₀ * kinetic ℏ m 0 / ℏ ^ 2 : ℝ) : ℂ) = 0 := by simp [kinetic]
  rw [e, zero_mul, zero_div] at h
  exact h

/-- **The condensate with loss does not realise the diffusion model near `k = 0`.** On no curve
`ω = c k²` with `c ≠ 0` is the spectral function of the diffusion model equal to a constant multiple
of the imaginary part of the response at all small nonzero `k`. -/
theorem not_eventually_eq_dkm (p : DKMParameters) (ℏ m n₀ B C v conv : ℝ) {c : ℝ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hg : g ≠ 0) :
    ¬ ∀ᶠ k in 𝓝[≠] (0 : ℝ), dkmImGRetarded p (c * k ^ 2) k =
      conv * (condensateResponse ℏ m n₀ B C a g v k
        (-(Complex.I * ((c * k ^ 2 : ℝ) : ℂ)))).im := by
  intro h
  have h1 := (tendsto_dkm_ray p hc).congr' h
  have h2 := (((Complex.continuous_im.tendsto 0).comp
    (tendsto_condensateResponse_ray (a := a) (g := g) ℏ m n₀ B C v c ha hg)).const_mul
      conv).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [Complex.zero_im, mul_zero] at h2
  have h3 := tendsto_nhds_unique h1 h2
  have hχ := p.χ_pos.ne'
  have hD := p.D_pos.ne'
  have hden : c ^ 2 + p.D ^ 2 ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hχ hD) hc) hden h3

end Condensate

end SKEFTHawking.LossyDensityMode
