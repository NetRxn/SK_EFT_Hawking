import SKEFTHawking.OscillatorFDT
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Quantum noise and response of one mode with a quadratic Hamiltonian and a thermal loss channel

The model is one bosonic mode with `[d, d†] = 1`, the Hamiltonian
`H = A d† d + (B/2) (d†² + d²)` and the Markov generator
`L ρ = -(i/ℏ) [H, ρ] + γ (n + 1) D[d] ρ + γ n D[d†] ρ`, `D[c] ρ = c ρ c† - (c† c ρ + ρ c† c)/2`. The
observable is `X = √N (d + d†)`. The bath is part of the model: a white input with a constant
occupation `n`. The coupling to the bath is linear in `d`; "quadratic" refers to `H`.

Write `E = A - B`, `η = ℏ γ/2`, `x = ℏ ω` and `D(ω) = (x + i η)² - A² + B²`. Under the condition of
stability `B² < A² + η²`:

* `generator_annihilate`, `generator_create`, `evolvedX_heisenberg`: the adjoint generator moves `d`
  and `d†` linearly, with the drift `-γ/2` for every `n`, and `evolvedX` solves the resulting
  Heisenberg equation for `X`.
* `spectrum_eq`: **the noise spectrum** `S(ω) = ∫ e^{i ω t} ⟨X(t) X(0)⟩ dt` of the stationary state
  is `ℏ² γ N {(n + 1) [(x + E)² + η²] + n [(x - E)² + η²]}/|D(ω)|²`, and the integral converges.
* `response_eq`: the retarded response to `+V X` is `χ(ω) = 2 N (A - B)/D(ω)`.
* `spectrum_sub_neg`: `S(ω) - S(-ω) = -2 ℏ Im χ(ω)`, independent of `n`.
* `symSpectrum_eq`: `(S(ω) + S(-ω))/2 = ℏ² γ N (2 n + 1) (x² + η² + E²)/|D(ω)|²`.
* `not_thermal_noise`: no positive temperature gives the relation
  `S_sym = -ℏ coth (β ℏ ω/2) Im χ` of `OscillatorFDT` at all frequencies.

How the operators are treated. `d` and `d†` are two elements of a complex algebra with
`d d† - d† d = 1`, and the stationary state enters through a linear functional `φ`, its mean values.
Only `φ 1 = 1` and the stationarity of the means of `d²`, `d† d` and `d†²` are used
(`IsStationaryMean`); positivity of the state is not needed. `exists_isStationaryMean` gives such a
functional for all parameters in the stable range, and `isStationaryMean_vacuum` the vacuum state
for `B = 0`, `n = 0`. The correlation at two times is defined by the quantum regression formula:
`⟨X(t) X(0)⟩ = φ (X(t) X(0))` for `t ≥ 0`, with `X(t)` evolved by the adjoint generator, and
`⟨X(0) X(-t)⟩` for `t < 0`. That this is the correlation of the mode coupled to a microscopic bath
is not derived. The response is defined by the commutator formula and is not derived here from the
driven dynamics; for a closed system that is `OscillatorFDT.hasDerivAt_driven_expectation`.

Limits. Time averages and a detector are not modelled: `S` is a two-sided spectrum in the angular
frequency with the unit of time. Marginal stability, `γ = 0`, the convergence of other states to
the stationary one and the validity of the white bath at high frequency are not treated. The
quadratic model is assumed, not derived from a nonlinear condensate or a reservoir. Spatial modes, a
horizon, the equivalent Langevin equation with its input correlations, the sum rule for the variance
and the ratio of noise to response for the repulsive case are not covered.

The derivation follows `E1_QUADRATIC_QUANTUM_NOISE.md` in
`docs/audits/2026-10-17-publication-substance-construction/`. The model is standard: C. Gardiner and
M. Collett, Phys. Rev. A 31, 3761 (1985), cited from memory. No novelty is claimed.
-/

noncomputable section

namespace SKEFTHawking.QuadraticBathNoise

open MeasureTheory Filter Topology Set
open OscillatorFDT (halfLineTransform)
open Complex (I)

/-! ## The model -/

/-- The parameters of the mode and its bath. -/
structure Params where
  /-- The reduced Planck constant. -/
  ℏ : ℝ
  /-- The energy `A` in front of `d† d`. -/
  A : ℝ
  /-- The energy `B` in front of `(d†² + d²)/2`. -/
  B : ℝ
  /-- The loss rate. -/
  γ : ℝ
  /-- The occupation of the bath. -/
  nb : ℝ
  /-- The squared amplitude of the background, the normalization of `X`. -/
  N : ℝ
  ℏ_pos : 0 < ℏ
  γ_pos : 0 < γ
  nb_nonneg : 0 ≤ nb
  N_pos : 0 < N

namespace Params

variable (P : Params)

/-- **Stability**: `B² < A² + η²` with `η = ℏ γ/2`. Both eigenvalues of the drift then have a
negative real part. -/
def Stable : Prop := P.B ^ 2 < P.A ^ 2 + (P.ℏ * P.γ / 2) ^ 2

/-- A condensate with repulsive interaction is stable: there `B = U N ≥ 0` and `A = ε + B` with the
kinetic energy `ε > 0`. In this case `E = A - B` is `ε`. -/
theorem stable_of_repulsive (hB : 0 ≤ P.B) (hAB : P.B < P.A) : P.Stable := by
  have h := mul_pos P.ℏ_pos P.γ_pos
  unfold Stable
  nlinarith [sq_nonneg (P.ℏ * P.γ / 2)]

/-- The denominator `D(ω) = (ℏ ω + i η)² - A² + B²`. -/
def denom (ω : ℝ) : ℂ :=
  ((P.ℏ * ω : ℝ) + (P.ℏ * P.γ / 2 : ℝ) * I) ^ 2 - (P.A : ℂ) ^ 2 + (P.B : ℂ) ^ 2

section Algebra

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (d d' : 𝒜)

/-- The Hamiltonian `A d† d + (B/2) (d†² + d²)`. The element `d'` stands for `d†`. -/
def hamiltonian : 𝒜 := (P.A : ℂ) • (d' * d) + (P.B / 2 : ℂ) • (d' * d' + d * d)

/-- The Markov generator on states, `-(i/ℏ) [H, ρ] + γ (n + 1) D[d] ρ + γ n D[d†] ρ`. -/
def lindbladian (ρ : 𝒜) : 𝒜 :=
  (-(I / P.ℏ)) • (P.hamiltonian d d' * ρ - ρ * P.hamiltonian d d') +
    (P.γ * (P.nb + 1) : ℂ) • (d * ρ * d' - (1 / 2 : ℂ) • (d' * d * ρ + ρ * (d' * d))) +
    (P.γ * P.nb : ℂ) • (d' * ρ * d - (1 / 2 : ℂ) • (d * d' * ρ + ρ * (d * d')))

/-- The adjoint generator on observables,
`(i/ℏ) [H, x] + γ (n + 1) (d† x d - {d† d, x}/2) + γ n (d x d† - {d d†, x}/2)`. -/
def generator (x : 𝒜) : 𝒜 :=
  (I / P.ℏ) • (P.hamiltonian d d' * x - x * P.hamiltonian d d') +
    (P.γ * (P.nb + 1) : ℂ) • (d' * x * d - (1 / 2 : ℂ) • (d' * d * x + x * (d' * d))) +
    (P.γ * P.nb : ℂ) • (d * x * d' - (1 / 2 : ℂ) • (d * d' * x + x * (d * d')))

/-- `generator` is the adjoint of `lindbladian` for every trace, that is for every linear functional
with `tr (x y) = tr (y x)`. -/
theorem trace_lindbladian_mul {tr : 𝒜 →ₗ[ℂ] ℂ} (htr : ∀ x y, tr (x * y) = tr (y * x)) (ρ x : 𝒜) :
    tr (P.lindbladian d d' ρ * x) = tr (ρ * P.generator d d' x) := by
  have h (a b : 𝒜) : tr (a * ρ * b * x) = tr (ρ * (b * x * a)) := by
    rw [show a * ρ * b * x = a * (ρ * (b * x)) by simp only [mul_assoc], htr]
    simp only [mul_assoc]
  have h1 (a : 𝒜) : tr (a * ρ * x) = tr (ρ * (x * a)) := by simpa using h a 1
  have h2 (b : 𝒜) : tr (ρ * b * x) = tr (ρ * (b * x)) := by rw [mul_assoc]
  simp only [lindbladian, generator, add_mul, sub_mul, smul_mul_assoc, mul_add, mul_sub,
    mul_smul_comm, map_add, map_sub, map_smul, h, h1, h2, smul_eq_mul]
  ring

variable {d d'}

omit [Algebra ℂ 𝒜] in
/-- The normal form of products: `d d† = d† d + 1`. -/
private theorem normal (hcc : d * d' - d' * d = 1) :
    d * d' = d' * d + 1 ∧ ∀ x, d * (d' * x) = d' * (d * x) + x := by
  have h : d * d' = d' * d + 1 := by rw [← hcc]; abel
  exact ⟨h, fun x => by rw [← mul_assoc, h, add_mul, one_mul, mul_assoc]⟩

/-- **Drift of `d`**: `L† d = -(i/ℏ) (A d + B d†) - (γ/2) d`, for every occupation of the bath. -/
theorem generator_annihilate (hcc : d * d' - d' * d = 1) : P.generator d d' d =
    (-(I * P.A / P.ℏ) - P.γ / 2 : ℂ) • d + (-(I * P.B / P.ℏ) : ℂ) • d' := by
  obtain ⟨h1, h2⟩ := normal hcc
  simp only [generator, hamiltonian, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc,
    h1, h2, mul_one, one_mul]
  module

/-- **Drift of `d†`**: `L† d† = (i/ℏ) (B d + A d†) - (γ/2) d†`. -/
theorem generator_create (hcc : d * d' - d' * d = 1) : P.generator d d' d' =
    (I * P.B / P.ℏ : ℂ) • d + (I * P.A / P.ℏ - P.γ / 2 : ℂ) • d' := by
  obtain ⟨h1, h2⟩ := normal hcc
  simp only [generator, hamiltonian, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc,
    h1, h2, mul_one, one_mul]
  module

/-- The generator on `d²`. The bath does not add a source. -/
theorem generator_sq (hcc : d * d' - d' * d = 1) : P.generator d d' (d * d) =
    (2 * (-(I * P.A / P.ℏ) - P.γ / 2) : ℂ) • (d * d) +
      (-(I * P.B / P.ℏ) : ℂ) • ((2 : ℂ) • (d' * d) + 1) := by
  obtain ⟨h1, h2⟩ := normal hcc
  simp only [generator, hamiltonian, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc,
    h1, h2, mul_one, one_mul]
  module

/-- The generator on `d†²`. -/
theorem generator_sq' (hcc : d * d' - d' * d = 1) : P.generator d d' (d' * d') =
    (2 * (I * P.A / P.ℏ - P.γ / 2) : ℂ) • (d' * d') +
      (I * P.B / P.ℏ : ℂ) • ((2 : ℂ) • (d' * d) + 1) := by
  obtain ⟨h1, h2⟩ := normal hcc
  simp only [generator, hamiltonian, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc,
    h1, h2, mul_one, one_mul]
  module

/-- The generator on `d† d`. The bath adds the source `γ n`. -/
theorem generator_number (hcc : d * d' - d' * d = 1) : P.generator d d' (d' * d) =
    (I * P.B / P.ℏ : ℂ) • (d * d) + (-(I * P.B / P.ℏ) : ℂ) • (d' * d') -
      (P.γ : ℂ) • (d' * d) + (P.γ * P.nb : ℂ) • 1 := by
  obtain ⟨h1, h2⟩ := normal hcc
  simp only [generator, hamiltonian, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc,
    h1, h2, mul_one, one_mul]
  module

end Algebra

/-! ## The evolved observable -/

/-- The squared frequency `(A² - B²)/ℏ²`. It may be negative. -/
def freqSq : ℝ := (P.A ^ 2 - P.B ^ 2) / P.ℏ ^ 2

/-- A square root of `freqSq`, imaginary if `A² < B²`. -/
def freq : ℂ := if 0 ≤ P.freqSq then (√P.freqSq : ℝ) else (√(-P.freqSq) : ℝ) * I

/-- `e^{-γ t/2} cos (Ω t)` with `Ω = freq`. -/
def cosPart (t : ℝ) : ℂ := Complex.exp (-(P.γ / 2 : ℝ) * t) * Complex.cos (P.freq * t)

/-- `e^{-γ t/2} sin (Ω t)/Ω`, with the value `t e^{-γ t/2}` for `Ω = 0`. -/
def sinPart (t : ℝ) : ℂ :=
  Complex.exp (-(P.γ / 2 : ℝ) * t) *
    if P.freq = 0 then (t : ℂ) else Complex.sin (P.freq * t) / P.freq

lemma freq_sq : P.freq ^ 2 = P.freqSq := by
  unfold freq
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring

private lemma hasDerivAt_decay (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-(P.γ / 2 : ℝ) * t))
      (-(P.γ / 2 : ℝ) * Complex.exp (-(P.γ / 2 : ℝ) * t)) t := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(P.γ / 2 : ℝ) : ℂ)).cexp
  refine h.congr_deriv ?_
  simp
  ring

private lemma hasDerivAt_arg (t : ℝ) : HasDerivAt (fun t : ℝ => P.freq * t) P.freq t := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul P.freq

lemma hasDerivAt_cosPart (t : ℝ) : HasDerivAt P.cosPart
    (-(P.γ / 2 : ℝ) * P.cosPart t - P.freqSq * P.sinPart t) t := by
  refine ((P.hasDerivAt_decay t).mul
    ((Complex.hasDerivAt_cos _).comp t (P.hasDerivAt_arg t))).congr_deriv ?_
  rw [← P.freq_sq, cosPart, sinPart]
  split_ifs with h
  · rw [h]; simp
  · simp only [Function.comp]
    field_simp
    ring

lemma hasDerivAt_sinPart (t : ℝ) : HasDerivAt P.sinPart
    (P.cosPart t - (P.γ / 2 : ℝ) * P.sinPart t) t := by
  unfold sinPart cosPart
  split_ifs with h
  · refine ((P.hasDerivAt_decay t).mul (Complex.ofRealCLM.hasDerivAt (x := t))).congr_deriv ?_
    simp [h]
    ring
  · refine ((P.hasDerivAt_decay t).mul
      (((Complex.hasDerivAt_sin _).comp t (P.hasDerivAt_arg t)).div_const P.freq)).congr_deriv ?_
    simp only [Function.comp]
    field_simp
    ring

@[local simp] private lemma cosPart_zero : P.cosPart 0 = 1 := by simp [cosPart]

@[local simp] private lemma sinPart_zero : P.sinPart 0 = 0 := by simp [sinPart]

/-- The coefficient of `d` in the evolved quadrature `d + d†`. -/
def coeffAnn (t : ℝ) : ℂ := P.cosPart t - I * ((P.A - P.B) / P.ℏ : ℝ) * P.sinPart t

/-- The coefficient of `d†` in the evolved quadrature `d + d†`. -/
def coeffCre (t : ℝ) : ℂ := P.cosPart t + I * ((P.A - P.B) / P.ℏ : ℝ) * P.sinPart t

section Evolved

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (d d' : 𝒜)

/-- The observable `X = √N (d + d†)` after the time `t`, evolved by the adjoint generator. -/
def evolvedX (t : ℝ) : 𝒜 := (√P.N : ℂ) • (P.coeffAnn t • d + P.coeffCre t • d')

/-- At time zero the observable is `X = √N (d + d†)`. -/
theorem evolvedX_zero : P.evolvedX d d' 0 = (√P.N : ℂ) • (d + d') := by
  simp [evolvedX, coeffAnn, coeffCre]

variable {d d'}

/-- **The Heisenberg equation** `dX/dt = L† X(t)`: the coefficients of `X(t)` in `d` and `d†` are
differentiable, and their derivatives are the coefficients of `L† X(t)`. -/
theorem evolvedX_heisenberg (hcc : d * d' - d' * d = 1) (t : ℝ) :
    ∃ u v : ℂ, HasDerivAt P.coeffAnn u t ∧ HasDerivAt P.coeffCre v t ∧
      P.generator d d' (P.evolvedX d d' t) = (√P.N : ℂ) • (u • d + v • d') := by
  have hℏ : (P.ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 P.ℏ_pos.ne'
  have h1 := P.hasDerivAt_cosPart t
  have h2 := (P.hasDerivAt_sinPart t).const_mul (I * ((P.A - P.B) / P.ℏ : ℝ))
  refine ⟨_, _, h1.sub h2, h1.add h2, ?_⟩
  have hlin (r a b : ℂ) : P.generator d d' (r • (a • d + b • d')) =
      r • (a • P.generator d d' d + b • P.generator d d' d') := by
    simp only [generator, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
    module
  rw [evolvedX, hlin, P.generator_annihilate hcc, P.generator_create hcc]
  congr 1
  simp only [smul_add, smul_smul, coeffAnn, coeffCre, freqSq]
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  congr 2
  · push_cast
    field_simp
    linear_combination (P.sinPart t * (P.A ^ 2 - P.B ^ 2) * 2 : ℂ) * Complex.I_sq
  · push_cast
    field_simp
    linear_combination (P.sinPart t * (P.A ^ 2 - P.B ^ 2) * 2 : ℂ) * Complex.I_sq

end Evolved

/-! ## Decay and transforms -/

private lemma abs_im_freq_lt (h : P.Stable) : |P.freq.im| < P.γ / 2 := by
  have hγ := P.γ_pos
  have hℏ := P.ℏ_pos
  unfold freq
  split_ifs with h0
  · rw [Complex.ofReal_im, abs_zero]; linarith
  · have h1 : ((√(-P.freqSq) : ℝ) * I : ℂ).im = √(-P.freqSq) := by simp
    rw [h1, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' (by positivity), freqSq, ← neg_div,
      div_lt_iff₀ (by positivity)]
    unfold Stable at h
    nlinarith

private lemma norm_cos_sin_le (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.exp |z.im| ∧ ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp_mul_I]
    exact Real.exp_le_exp.2 (neg_le_abs _)
  have h2 : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp_mul_I, Complex.neg_im, neg_neg]
    exact Real.exp_le_exp.2 (le_abs_self _)
  constructor
  · rw [Complex.cos, norm_div, Complex.norm_two]
    have := norm_add_le (Complex.exp (z * I)) (Complex.exp (-z * I))
    linarith
  · rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
    have := norm_sub_le (Complex.exp (-z * I)) (Complex.exp (z * I))
    linarith

/-- In the stable range both parts of the evolution decay exponentially. -/
private lemma exists_decay (h : P.Stable) : ∃ δ > 0, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    ‖P.cosPart t‖ ≤ C * Real.exp (-δ * t) ∧ ‖P.sinPart t‖ ≤ C * Real.exp (-δ * t) := by
  have hm := P.abs_im_freq_lt h
  set m := |P.freq.im| with hmdef
  have hm0 : 0 ≤ m := abs_nonneg _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (P.γ / 2 - m) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨δ, hδ0, 1 + 1 / ‖P.freq‖ + 1 / δ, fun t ht => ?_⟩
  have hE : ‖Complex.exp (-(P.γ / 2 : ℝ) * t)‖ = Real.exp (-(P.γ / 2) * t) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  have him : |(P.freq * t).im| = m * t := by
    rw [Complex.im_mul_ofReal, abs_mul, abs_of_nonneg ht]
  obtain ⟨h1, h2⟩ := norm_cos_sin_le (P.freq * t)
  rw [him] at h1 h2
  have hp : Real.exp (-(P.γ / 2) * t) * Real.exp (m * t) ≤ Real.exp (-δ * t) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ δ * t := by positivity
    have e : -(P.γ / 2) * t + m * t = -(2 * δ) * t := by rw [hδ]; ring
    rw [e]
    linarith
  have hx := Real.exp_pos (-δ * t)
  have hf : 0 ≤ 1 / ‖P.freq‖ := by positivity
  have hd : 0 ≤ 1 / δ := by positivity
  constructor
  · rw [cosPart, norm_mul, hE]
    calc _ ≤ Real.exp (-(P.γ / 2) * t) * Real.exp (m * t) := by gcongr
      _ ≤ 1 * Real.exp (-δ * t) := by rw [one_mul]; exact hp
      _ ≤ _ := by gcongr; linarith
  · rw [sinPart, norm_mul, hE]
    split_ifs with h0
    · have h3 : m = 0 := by rw [hmdef, h0]; simp
      have h4 : δ * t ≤ Real.exp (δ * t) := by linarith [Real.add_one_le_exp (δ * t)]
      have h5 : -(P.γ / 2) * t = -δ * t + -(δ * t) := by rw [hδ, h3]; ring
      rw [Complex.norm_of_nonneg ht, h5, Real.exp_add, Real.exp_neg (δ * t)]
      calc Real.exp (-δ * t) * (Real.exp (δ * t))⁻¹ * t
          = 1 / δ * Real.exp (-δ * t) * ((δ * t) / Real.exp (δ * t)) := by field_simp
        _ ≤ 1 / δ * Real.exp (-δ * t) * 1 := by
            gcongr
            exact (div_le_one (Real.exp_pos _)).2 h4
        _ ≤ _ := by rw [mul_one]; gcongr; linarith
    · rw [norm_div]
      calc _ ≤ Real.exp (-(P.γ / 2) * t) * (Real.exp (m * t) / ‖P.freq‖) := by gcongr
        _ = 1 / ‖P.freq‖ * (Real.exp (-(P.γ / 2) * t) * Real.exp (m * t)) := by ring
        _ ≤ 1 / ‖P.freq‖ * Real.exp (-δ * t) := by gcongr
        _ ≤ _ := by gcongr; linarith

private lemma integrableOn_of_decay {f : ℝ → ℂ} (hf : Continuous f) {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (-δ * t)) (ω : ℝ) :
    IntegrableOn (fun t : ℝ => f t * Complex.exp (I * ω * t)) (Ioi 0) ∧
      Tendsto (fun t : ℝ => f t * Complex.exp (I * ω * t)) atTop (𝓝 0) := by
  have hn (t : ℝ) : ‖f t * Complex.exp (I * ω * t)‖ = ‖f t‖ := by
    rw [norm_mul, show I * (ω : ℂ) * t = ((ω * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  constructor
  · refine ((exp_neg_integrableOn_Ioi 0 hδ).const_mul C).mono'
      (by fun_prop : Continuous fun t : ℝ => f t * Complex.exp (I * ω * t)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hn]
    exact h t (le_of_lt ht)
  · refine squeeze_zero_norm' (a := fun t => C * Real.exp (-δ * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      rw [hn]
      exact h t ht
    · have h1 : Tendsto (fun t : ℝ => -δ * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C

lemma continuous_cosPart : Continuous P.cosPart :=
  continuous_iff_continuousAt.2 fun t => (P.hasDerivAt_cosPart t).continuousAt

lemma continuous_sinPart : Continuous P.sinPart :=
  continuous_iff_continuousAt.2 fun t => (P.hasDerivAt_sinPart t).continuousAt

/-- **The transforms of the evolution.** With `k = γ/2` and `s = (k - i ω)² + (A² - B²)/ℏ²` the
half-line transforms at the real frequency `ω` converge, that of `sinPart` is `1/s` and that of
`cosPart` is `(k - i ω)/s`. -/
theorem halfLineTransform_parts (h : P.Stable) (ω : ℝ) :
    IntegrableOn (fun t : ℝ => P.cosPart t * Complex.exp (I * ω * t)) (Ioi 0) ∧
    IntegrableOn (fun t : ℝ => P.sinPart t * Complex.exp (I * ω * t)) (Ioi 0) ∧
    halfLineTransform P.sinPart ω * (((P.γ / 2 : ℝ) - I * ω) ^ 2 + P.freqSq) = 1 ∧
    halfLineTransform P.cosPart ω =
      ((P.γ / 2 : ℝ) - I * ω) * halfLineTransform P.sinPart ω := by
  obtain ⟨δ, hδ, C, hC⟩ := P.exists_decay h
  obtain ⟨i1, l1⟩ := integrableOn_of_decay P.continuous_cosPart hδ (fun t ht => (hC t ht).1) ω
  obtain ⟨i2, l2⟩ := integrableOn_of_decay P.continuous_sinPart hδ (fun t ht => (hC t ht).2) ω
  have hE (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (I * ω * t))
      (I * ω * Complex.exp (I * ω * t)) t := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (I * ω : ℂ)).cexp
    refine h.congr_deriv ?_
    simp
    ring
  have d1 (t : ℝ) := (P.hasDerivAt_cosPart t).mul (hE t)
  have d2 (t : ℝ) := (P.hasDerivAt_sinPart t).mul (hE t)
  have e1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
    (f := fun t => P.cosPart t * Complex.exp (I * ω * t))
    (f' := fun t => (I * ω - (P.γ / 2 : ℝ)) * (P.cosPart t * Complex.exp (I * ω * t)) -
      P.freqSq * (P.sinPart t * Complex.exp (I * ω * t)))
    (fun t _ => (d1 t).congr_deriv (by ring)) ((i1.const_mul _).sub (i2.const_mul _)) l1
  have e2 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
    (f := fun t => P.sinPart t * Complex.exp (I * ω * t))
    (f' := fun t => P.cosPart t * Complex.exp (I * ω * t) +
      (I * ω - (P.γ / 2 : ℝ)) * (P.sinPart t * Complex.exp (I * ω * t)))
    (fun t _ => (d2 t).congr_deriv (by ring)) (i1.add (i2.const_mul _)) l2
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at e1
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at e2
  simp only [cosPart_zero, sinPart_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    zero_sub, sub_zero] at e1 e2
  refine ⟨i1, i2, ?_, ?_⟩
  · unfold halfLineTransform
    linear_combination -e1 - ((P.γ / 2 : ℝ) - I * ω) * e2
  · unfold halfLineTransform
    linear_combination e2

/-- The transform of `sinPart` in terms of `D(ω)`. -/
private lemma halfLineTransform_sinPart (h : P.Stable) (ω : ℝ) :
    P.denom ω ≠ 0 ∧ halfLineTransform P.sinPart ω = -(P.ℏ : ℂ) ^ 2 / P.denom ω := by
  obtain ⟨-, -, h1, -⟩ := P.halfLineTransform_parts h ω
  have hℏ : (P.ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 P.ℏ_pos.ne'
  have hD : P.denom ω = -(P.ℏ : ℂ) ^ 2 * (((P.γ / 2 : ℝ) - I * ω) ^ 2 + P.freqSq) := by
    unfold denom freqSq
    push_cast
    field_simp
    linear_combination ((P.ℏ : ℂ) ^ 2 * (P.γ ^ 2 + 4 * ω ^ 2)) * Complex.I_sq
  have hne : ((P.γ / 2 : ℝ) - I * ω : ℂ) ^ 2 + P.freqSq ≠ 0 := right_ne_zero_of_mul_eq_one h1
  refine ⟨by rw [hD]; exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hℏ)) hne, ?_⟩
  rw [hD, eq_div_iff (mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hℏ)) hne)]
  linear_combination -(P.ℏ : ℂ) ^ 2 * h1

/-! ## The stationary state, its noise and its response -/

section State

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (d d' : 𝒜) (φ : 𝒜 →ₗ[ℂ] ℂ)

/-- `φ` gives the mean values of a state in which the means of `d²`, `d† d` and `d†²` do not change
in time. Every state with `φ (L† x) = 0` for all observables `x` has this property. -/
structure IsStationaryMean : Prop where
  map_one : φ 1 = 1
  sq : φ (P.generator d d' (d * d)) = 0
  number : φ (P.generator d d' (d' * d)) = 0
  sq' : φ (P.generator d d' (d' * d')) = 0

/-- **The stationary correlation** `⟨X(t) X(0)⟩` by the quantum regression formula. For `t ≥ 0` the
observable evolves by the adjoint generator, and for `t < 0` the value is `⟨X(0) X(-t)⟩`. -/
def correlation (t : ℝ) : ℂ :=
  if 0 ≤ t then φ (P.evolvedX d d' t * P.evolvedX d d' 0)
  else φ (P.evolvedX d d' 0 * P.evolvedX d d' (-t))

/-- **The noise spectrum** `S(ω) = ∫ ⟨X(t) X(0)⟩ e^{i ω t} dt` over all times. -/
def spectrum (ω : ℝ) : ℂ := ∫ t : ℝ, P.correlation d d' φ t * Complex.exp (I * ω * t)

/-- The symmetrized spectrum `(S(ω) + S(-ω))/2`. -/
def symSpectrum (ω : ℝ) : ℂ := (P.spectrum d d' φ ω + P.spectrum d d' φ (-ω)) / 2

/-- **The retarded response** `χ(ω) = ∫₀^∞ (-(i/ℏ)) ⟨[X(t), X(0)]⟩ e^{i ω t} dt` of `X` to a term
`+V X` in the Hamiltonian. -/
def response (ω : ℝ) : ℂ :=
  halfLineTransform (fun t => -(I / P.ℏ) *
    φ (P.evolvedX d d' t * P.evolvedX d d' 0 - P.evolvedX d d' 0 * P.evolvedX d d' t)) ω

variable {d d' φ}

/-- The two orderings of `X(t) X(0)` in the means of the quadratic products. -/
private lemma map_evolvedX_mul (hcc : d * d' - d' * d = 1) (h1 : φ 1 = 1) (t : ℝ) :
    φ (P.evolvedX d d' t * P.evolvedX d d' 0) = P.N * (P.cosPart t *
      (φ (d * d) + φ (d' * d') + 2 * φ (d' * d) + 1) + ((P.A - P.B) / P.ℏ : ℝ) * P.sinPart t *
        (I * (φ (d' * d') - φ (d * d)) - I)) ∧
    φ (P.evolvedX d d' 0 * P.evolvedX d d' t) = P.N * (P.cosPart t *
      (φ (d * d) + φ (d' * d') + 2 * φ (d' * d) + 1) + ((P.A - P.B) / P.ℏ : ℝ) * P.sinPart t *
        (I * (φ (d' * d') - φ (d * d)) + I)) := by
  have hN : (√P.N : ℂ) * (√P.N : ℂ) = P.N := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt P.N_pos.le]
  obtain ⟨hdd, -⟩ := normal hcc
  constructor <;>
  · rw [P.evolvedX_zero, evolvedX, ← hN]
    simp only [map_smul, smul_eq_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add,
      hdd, h1, coeffAnn, coeffCre]
    ring

/-- **The stationary second moments.** With `Q = ⟨(d + d†)²⟩`, `J = i (⟨d†²⟩ - ⟨d²⟩)`, `k = γ/2` and
`a = (A - B)/ℏ`: `k Q = a J + k (2 n + 1)` and `J (k² + (A² - B²)/ℏ²) = -k (B/ℏ) (2 n + 1)`. -/
theorem IsStationaryMean.moments (hφ : P.IsStationaryMean d d' φ) (hcc : d * d' - d' * d = 1) :
    (P.γ / 2 : ℂ) * (φ (d * d) + φ (d' * d') + 2 * φ (d' * d) + 1) =
      (P.A - P.B) / P.ℏ * (I * (φ (d' * d') - φ (d * d))) + P.γ / 2 * (2 * P.nb + 1) ∧
    I * (φ (d' * d') - φ (d * d)) * ((P.γ / 2) ^ 2 + P.freqSq) =
      -(P.γ / 2 * (P.B / P.ℏ) * (2 * P.nb + 1)) := by
  have hℏ : (P.ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 P.ℏ_pos.ne'
  have g1 := hφ.sq
  have g2 := hφ.sq'
  have g3 := hφ.number
  rw [P.generator_sq hcc] at g1
  rw [P.generator_sq' hcc] at g2
  rw [P.generator_number hcc] at g3
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hφ.map_one] at g1 g2 g3
  have hw : (P.freqSq : ℂ) = (P.A / P.ℏ) ^ 2 - (P.B / P.ℏ) ^ 2 := by
    unfold freqSq
    push_cast
    ring
  rw [hw]
  generalize φ (d * d) = S at *
  generalize φ (d' * d') = S' at *
  generalize φ (d' * d) = m at *
  have h3 : (P.γ : ℂ) * (I * (S' - S)) =
      -2 * (P.A / P.ℏ) * (S + S') - 2 * (P.B / P.ℏ) * (2 * m + 1) := by
    linear_combination -I * (g2 - g1) +
      2 * (P.A / P.ℏ * (S + S') + P.B / P.ℏ * (2 * m + 1)) * Complex.I_sq
  constructor
  · linear_combination (-1 / 2 : ℂ) * (g1 + g2 + 2 * g3)
  · linear_combination (P.γ / 4 : ℂ) * h3 + (P.A - P.B) / P.ℏ / 4 * (g1 + g2 - 2 * g3) +
      (P.A + P.B) / P.ℏ / 4 * (g1 + g2 + 2 * g3)

/-- The transform of a combination of the two parts of the evolution. -/
private lemma integral_combination (h : P.Stable) (ω : ℝ) (p q : ℂ) :
    IntegrableOn (fun t : ℝ => (p * P.cosPart t + q * P.sinPart t) * Complex.exp (I * ω * t))
      (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (p * P.cosPart t + q * P.sinPart t) * Complex.exp (I * ω * t) =
      (p * ((P.γ / 2 : ℝ) - I * ω) + q) * halfLineTransform P.sinPart ω := by
  obtain ⟨i1, i2, -, h2⟩ := P.halfLineTransform_parts h ω
  have e : (fun t : ℝ => (p * P.cosPart t + q * P.sinPart t) * Complex.exp (I * ω * t)) =
      fun t : ℝ => p * (P.cosPart t * Complex.exp (I * ω * t)) +
        q * (P.sinPart t * Complex.exp (I * ω * t)) := by
    funext t; ring
  rw [e]
  refine ⟨(i1.const_mul p).add (i2.const_mul q), ?_⟩
  rw [integral_add (i1.const_mul p) (i2.const_mul q), integral_const_mul, integral_const_mul]
  unfold halfLineTransform at h2 ⊢
  rw [h2]
  ring

/-- **The noise spectrum of the stationary state.** In the stable range the integral that defines
`S(ω)` converges absolutely, and with `E = A - B`, `η = ℏ γ/2`, `x = ℏ ω` it is
`ℏ² γ N {(n + 1) [(x + E)² + η²] + n [(x - E)² + η²]}/|D(ω)|²`. The value is real and not
negative. -/
theorem spectrum_eq (hcc : d * d' - d' * d = 1) (hφ : P.IsStationaryMean d d' φ) (h : P.Stable)
    (ω : ℝ) :
    Integrable (fun t : ℝ => P.correlation d d' φ t * Complex.exp (I * ω * t)) ∧
    P.spectrum d d' φ ω = ((P.ℏ ^ 2 * P.γ * P.N *
      ((P.nb + 1) * ((P.ℏ * ω + (P.A - P.B)) ^ 2 + (P.ℏ * P.γ / 2) ^ 2) +
        P.nb * ((P.ℏ * ω - (P.A - P.B)) ^ 2 + (P.ℏ * P.γ / 2) ^ 2)) /
      Complex.normSq (P.denom ω) : ℝ) : ℂ) := by
  have hℏ : (P.ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 P.ℏ_pos.ne'
  obtain ⟨m1, m2⟩ := hφ.moments P hcc
  have hmap := P.map_evolvedX_mul hcc hφ.map_one
  generalize φ (d * d) + φ (d' * d') + 2 * φ (d' * d) + 1 = Q at *
  generalize I * (φ (d' * d') - φ (d * d)) = J at *
  obtain ⟨i1, e1⟩ := P.integral_combination h ω (P.N * Q)
    (P.N * (((P.A - P.B) / P.ℏ : ℝ) * (J - I)))
  obtain ⟨i2, e2⟩ := P.integral_combination h (-ω) (P.N * Q)
    (P.N * (((P.A - P.B) / P.ℏ : ℝ) * (J + I)))
  set g : ℝ → ℂ := fun t => P.correlation d d' φ t * Complex.exp (I * ω * t) with hg
  have c1 : ∀ t ∈ Ioi (0 : ℝ), (P.N * Q * P.cosPart t +
      P.N * (((P.A - P.B) / P.ℏ : ℝ) * (J - I)) * P.sinPart t) * Complex.exp (I * ω * t) = g t := by
    intro t ht
    rw [hg]
    simp only [correlation, ite_eq_left (le_of_lt (mem_Ioi.1 ht)), (hmap t).1]
    ring
  have c2 : ∀ t ∈ Ioi (0 : ℝ), (P.N * Q * P.cosPart t +
      P.N * (((P.A - P.B) / P.ℏ : ℝ) * (J + I)) * P.sinPart t) *
        Complex.exp (I * ((-ω : ℝ) : ℂ) * t) = g (-t) := by
    intro t ht
    have ht' : ¬ 0 ≤ -t := by linarith [mem_Ioi.1 ht]
    have he : I * ((-ω : ℝ) : ℂ) * t = I * ω * ((-t : ℝ) : ℂ) := by push_cast; ring
    rw [hg]
    simp only [correlation, ite_eq_right ht', neg_neg, (hmap t).2, he]
    ring
  have j1 : IntegrableOn g (Ioi 0) := i1.congr_fun c1 measurableSet_Ioi
  have j2 : IntegrableOn g (Iic 0) := by
    have h3 : IntegrableOn (fun t => g (-t)) (Ioi 0) := i2.congr_fun c2 measurableSet_Ioi
    have h4 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 h3
    simp only [Function.comp_def, neg_neg, neg_preimage, neg_Ioi, neg_zero] at h4
    exact (integrableOn_Iic_iff_integrableOn_Iio eNorm_ne_top).2 h4
  refine ⟨by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact j2.union j1, ?_⟩
  have hsum : P.spectrum d d' φ ω = (P.N * Q * ((P.γ / 2 : ℝ) - I * ω) +
      P.N * (((P.A - P.B) / P.ℏ : ℝ) * (J - I))) * halfLineTransform P.sinPart ω +
      (P.N * Q * ((P.γ / 2 : ℝ) - I * ((-ω : ℝ) : ℂ)) +
        P.N * (((P.A - P.B) / P.ℏ : ℝ) * (J + I))) * halfLineTransform P.sinPart (-ω : ℝ) := by
    have e3 : ∫ t in Iic (0 : ℝ), g t = ∫ t in Ioi (0 : ℝ), g (-t) := by
      rw [integral_comp_neg_Ioi, neg_zero]
    rw [← e1, ← e2, setIntegral_congr_fun measurableSet_Ioi c1,
      setIntegral_congr_fun measurableSet_Ioi c2, ← e3, add_comm]
    exact (intervalIntegral.integral_Iic_add_Ioi j2 j1).symm
  obtain ⟨-, -, t1, -⟩ := P.halfLineTransform_parts h ω
  obtain ⟨-, -, t2, -⟩ := P.halfLineTransform_parts h (-ω)
  obtain ⟨n1, r1⟩ := P.halfLineTransform_sinPart h ω
  obtain ⟨n2, r2⟩ := P.halfLineTransform_sinPart h (-ω)
  have hw : (P.freqSq : ℂ) = ((P.A - P.B) / P.ℏ) * ((P.A + P.B) / P.ℏ) := by
    unfold freqSq
    push_cast
    field_simp
    ring
  -- the spectrum as a product of the two transforms
  have hprod : P.spectrum d d' φ ω = P.N * P.γ *
      ((P.nb + 1) * ((ω + (P.A - P.B) / P.ℏ) ^ 2 + (P.γ / 2) ^ 2) +
        P.nb * ((ω - (P.A - P.B) / P.ℏ) ^ 2 + (P.γ / 2) ^ 2)) *
      (halfLineTransform P.sinPart ω * halfLineTransform P.sinPart (-ω : ℝ)) := by
    rw [hsum]
    rw [hw] at t1 t2 m2
    push_cast at t1 t2 m1 m2 ⊢
    generalize halfLineTransform P.sinPart (ω : ℂ) = H₁ at *
    generalize halfLineTransform P.sinPart (-(ω : ℂ)) = H₂ at *
    have hb : ((P.A + P.B) / P.ℏ : ℂ) = (P.A - P.B) / P.ℏ + 2 * (P.B / P.ℏ) := by ring
    rw [hb] at t1 t2 m2
    generalize ((P.A - P.B) / P.ℏ : ℂ) = a at *
    generalize (P.B / P.ℏ : ℂ) = b at *
    generalize (P.γ : ℂ) = γ at *
    have hB : (Q * (γ / 2 - I * ω) + a * (J - I)) * ((γ / 2 + I * ω) ^ 2 + a * (a + 2 * b)) +
        (Q * (γ / 2 + I * ω) + a * (J + I)) * ((γ / 2 - I * ω) ^ 2 + a * (a + 2 * b)) =
        γ * ((P.nb + 1) * ((ω + a) ^ 2 + (γ / 2) ^ 2) +
          P.nb * ((ω - a) ^ 2 + (γ / 2) ^ 2)) := by
      linear_combination 2 * ((γ / 2) ^ 2 + ω ^ 2 + a * (a + 2 * b)) * m1 + 4 * a * m2 +
        (-γ * Q * ω ^ 2 + 2 * a * J * ω ^ 2 - 2 * a * γ * ω) * Complex.I_sq
    linear_combination P.N * H₁ * H₂ * hB - P.N * (Q * (γ / 2 - I * ω) + a * (J - I)) * H₁ * t2 -
      P.N * (Q * (γ / 2 + I * ω) + a * (J + I)) * H₂ * t1
  have hconj : (starRingEnd ℂ) (P.denom ω) = P.denom (-ω) := by
    simp only [denom, map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hprod, r1, r2]
  push_cast
  rw [← Complex.mul_conj, hconj]
  field_simp

/-- **The retarded response** to `+V X` is `χ(ω) = 2 N (A - B)/D(ω)` in the stable range. The state
enters only through its normalization, because `[X(t), X(0)]` is a number. -/
theorem response_eq (hcc : d * d' - d' * d = 1) (h1 : φ 1 = 1) (h : P.Stable) (ω : ℝ) :
    P.response d d' φ ω = 2 * P.N * (P.A - P.B) / P.denom ω := by
  have hℏ : (P.ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 P.ℏ_pos.ne'
  obtain ⟨n1, r1⟩ := P.halfLineTransform_sinPart h ω
  have hk : (fun t => -(I / P.ℏ) * φ (P.evolvedX d d' t * P.evolvedX d d' 0 -
      P.evolvedX d d' 0 * P.evolvedX d d' t)) =
      fun t => (-(2 * P.N * ((P.A - P.B) / P.ℏ) / P.ℏ) : ℂ) * P.sinPart t := by
    funext t
    obtain ⟨e1, e2⟩ := P.map_evolvedX_mul hcc h1 t
    rw [map_sub, e1, e2]
    push_cast
    linear_combination (2 * P.N * ((P.A - P.B) / P.ℏ) / P.ℏ * P.sinPart t : ℂ) * Complex.I_sq
  have ht : halfLineTransform (fun t => (-(2 * P.N * ((P.A - P.B) / P.ℏ) / P.ℏ) : ℂ) * P.sinPart t)
      ω = -(2 * P.N * ((P.A - P.B) / P.ℏ) / P.ℏ) * halfLineTransform P.sinPart ω := by
    unfold halfLineTransform
    rw [← integral_const_mul]
    simp only [mul_assoc]
  rw [response, hk, ht, r1]
  field_simp

private lemma normSq_denom (ω : ℝ) : Complex.normSq (P.denom ω) =
    ((P.ℏ * ω) ^ 2 - (P.ℏ * P.γ / 2) ^ 2 - P.A ^ 2 + P.B ^ 2) ^ 2 +
      (2 * (P.ℏ * ω) * (P.ℏ * P.γ / 2)) ^ 2 ∧
    (P.denom ω).im = 2 * (P.ℏ * ω) * (P.ℏ * P.γ / 2) := by
  have e : P.denom ω = (((P.ℏ * ω) ^ 2 - (P.ℏ * P.γ / 2) ^ 2 - P.A ^ 2 + P.B ^ 2 : ℝ) : ℂ) +
      ((2 * (P.ℏ * ω) * (P.ℏ * P.γ / 2) : ℝ) : ℂ) * I := by
    unfold denom
    push_cast
    linear_combination ((P.ℏ : ℂ) * P.γ / 2) ^ 2 * Complex.I_sq
  rw [e, Complex.normSq_add_mul_I]
  exact ⟨rfl, by rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring⟩

private lemma normSq_denom_neg (ω : ℝ) :
    Complex.normSq (P.denom (-ω)) = Complex.normSq (P.denom ω) := by
  rw [(P.normSq_denom _).1, (P.normSq_denom _).1]
  ring

/-- The imaginary part of the response, `-2 N E (2 x η)/|D|²`. -/
private lemma response_im (hcc : d * d' - d' * d = 1) (h1 : φ 1 = 1) (h : P.Stable) (ω : ℝ) :
    (P.response d d' φ ω).im = -(2 * P.N * (P.A - P.B) * (2 * (P.ℏ * ω) * (P.ℏ * P.γ / 2))) /
      Complex.normSq (P.denom ω) := by
  rw [P.response_eq hcc h1 h, show (2 * P.N * (P.A - P.B) : ℂ) =
    ((2 * P.N * (P.A - P.B) : ℝ) : ℂ) by push_cast; ring, div_eq_mul_inv, Complex.im_ofReal_mul,
    Complex.inv_im, (P.normSq_denom ω).2]
  ring

/-- **The symmetrized spectrum** is `ℏ² γ N (2 n + 1) (x² + η² + E²)/|D(ω)|²`. -/
theorem symSpectrum_eq (hcc : d * d' - d' * d = 1) (hφ : P.IsStationaryMean d d' φ) (h : P.Stable)
    (ω : ℝ) : P.symSpectrum d d' φ ω = ((P.ℏ ^ 2 * P.γ * P.N * (2 * P.nb + 1) *
      ((P.ℏ * ω) ^ 2 + (P.ℏ * P.γ / 2) ^ 2 + (P.A - P.B) ^ 2) /
        Complex.normSq (P.denom ω) : ℝ) : ℂ) := by
  rw [symSpectrum, (P.spectrum_eq hcc hφ h ω).2, (P.spectrum_eq hcc hφ h (-ω)).2,
    normSq_denom_neg]
  push_cast
  ring

/-- **The commutator and the response.** `S(ω) - S(-ω) = -2 ℏ Im χ(ω)`, independent of the
occupation of the bath and of the temperature. The sign belongs to the response to `+V X`. -/
theorem spectrum_sub_neg (hcc : d * d' - d' * d = 1) (hφ : P.IsStationaryMean d d' φ)
    (h : P.Stable) (ω : ℝ) : P.spectrum d d' φ ω - P.spectrum d d' φ (-ω) =
      ((-(2 * P.ℏ * (P.response d d' φ ω).im) : ℝ) : ℂ) := by
  rw [(P.spectrum_eq hcc hφ h ω).2, (P.spectrum_eq hcc hφ h (-ω)).2, normSq_denom_neg,
    P.response_im hcc hφ.map_one h, ← Complex.ofReal_sub]
  congr 1
  ring

private lemma coth_le {y : ℝ} (hy : 0 < y) : Real.cosh y / Real.sinh y ≤ 1 + 1 / y := by
  have hs : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy
  have h1 : y ≤ Real.sinh y := Real.self_le_sinh_iff.2 hy.le
  have h2 : Real.cosh y - Real.sinh y ≤ 1 := by
    rw [Real.cosh_sub_sinh]
    exact Real.exp_le_one_iff.2 (by linarith)
  have h3 : 1 ≤ Real.sinh y / y := (one_le_div hy).2 h1
  rw [div_le_iff₀ hs, add_mul, one_mul, one_div_mul_eq_div]
  linarith

/-- For `E = A - B ≤ 0` the response has the wrong sign or vanishes: at `ω > 0` the right side of
the fluctuation-dissipation relation is at most zero, and the noise is positive. -/
private lemma not_thermal_of_le (hcc : d * d' - d' * d = 1) (hφ : P.IsStationaryMean d d' φ)
    (h : P.Stable) (hE : P.A ≤ P.B) {β : ℝ} (hβ : 0 < β) {ω : ℝ} (hω : 0 < ω) :
    P.symSpectrum d d' φ ω ≠
      ((P.ℏ * (Real.cosh (β * P.ℏ * ω / 2) / Real.sinh (β * P.ℏ * ω / 2)) *
        -(P.response d d' φ ω).im : ℝ) : ℂ) := by
  intro h1
  have hℏ := P.ℏ_pos
  have hγ := P.γ_pos
  have hN := P.N_pos
  have hnb := P.nb_nonneg
  rw [P.symSpectrum_eq hcc hφ h, P.response_im hcc hφ.map_one h] at h1
  have h2 := Complex.ofReal_injective h1
  have hD : 0 < Complex.normSq (P.denom ω) :=
    Complex.normSq_pos.2 (P.halfLineTransform_sinPart h _).1
  have hs : 0 < Real.sinh (β * P.ℏ * ω / 2) := Real.sinh_pos_iff.2 (by positivity)
  have hc : 0 ≤ Real.cosh (β * P.ℏ * ω / 2) / Real.sinh (β * P.ℏ * ω / 2) :=
    div_nonneg (Real.cosh_pos _).le hs.le
  have hl : 0 < P.ℏ ^ 2 * P.γ * P.N * (2 * P.nb + 1) *
      ((P.ℏ * ω) ^ 2 + (P.ℏ * P.γ / 2) ^ 2 + (P.A - P.B) ^ 2) /
        Complex.normSq (P.denom ω) := by positivity
  have hi : -(-(2 * P.N * (P.A - P.B) * (2 * (P.ℏ * ω) * (P.ℏ * P.γ / 2))) /
      Complex.normSq (P.denom ω)) ≤ 0 := by
    rw [neg_div, neg_neg]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hD.le
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hE)) (by positivity)
  have hr := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hℏ.le hc) hi
  linarith

/-- **The noise is not thermal.** There is no inverse temperature `β > 0` for which the noise and
the response satisfy the fluctuation-dissipation relation `S_sym(ω) = ℏ coth (β ℏ ω/2) (-Im χ(ω))`
at all frequencies `ω > 0`, whatever the occupation of the bath is. For the closed oscillator in
equilibrium the relation holds (`OscillatorFDT.full_fluctuation_dissipation`). For `E = A - B > 0`
the reason is the white bath: the ratio of noise and response grows with the frequency, and the
argument uses high frequencies, where a white bath is an idealization. For `E < 0` the response
has the wrong sign at every frequency, and for `E = 0` it vanishes while the noise does not. -/
theorem not_thermal_noise (hcc : d * d' - d' * d = 1) (hφ : P.IsStationaryMean d d' φ)
    (h : P.Stable) : ¬ ∃ β > 0, ∀ ω > 0, P.symSpectrum d d' φ ω =
      ((P.ℏ * (Real.cosh (β * P.ℏ * ω / 2) / Real.sinh (β * P.ℏ * ω / 2)) *
        -(P.response d d' φ ω).im : ℝ) : ℂ) := by
  rintro ⟨β, hβ, hall⟩
  rcases le_or_gt P.A P.B with hE | hE
  · exact P.not_thermal_of_le hcc hφ h hE hβ one_pos (hall 1 one_pos)
  have hℏ := P.ℏ_pos
  have hγ := P.γ_pos
  have hN := P.N_pos
  have hnb := P.nb_nonneg
  have hE' : 0 < P.A - P.B := sub_pos.2 hE
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * (P.A - P.B) + 4 / β := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have h1 := hall (x / P.ℏ) (by positivity)
  rw [P.symSpectrum_eq hcc hφ h, P.response_im hcc hφ.map_one h] at h1
  have h2 := Complex.ofReal_injective h1
  have hxx : P.ℏ * (x / P.ℏ) = x := by field_simp
  have hβx : β * P.ℏ * (x / P.ℏ) / 2 = β * x / 2 := by field_simp
  have hD : 0 < Complex.normSq (P.denom (x / P.ℏ)) :=
    Complex.normSq_pos.2 (P.halfLineTransform_sinPart h _).1
  rw [hxx, hβx] at h2
  generalize Complex.normSq (P.denom (x / P.ℏ)) = D at *
  have hc := coth_le (y := β * x / 2) (by positivity)
  generalize Real.cosh (β * x / 2) / Real.sinh (β * x / 2) = c at *
  have h3 : (2 * P.nb + 1) * (x ^ 2 + (P.ℏ * P.γ / 2) ^ 2 + (P.A - P.B) ^ 2) =
      2 * (P.A - P.B) * x * c := by
    field_simp at h2
    linear_combination (1 / 4 : ℝ) * h2
  have h5 : 2 * (P.A - P.B) * x * c ≤ 2 * (P.A - P.B) * x + 4 * (P.A - P.B) / β := by
    calc _ ≤ 2 * (P.A - P.B) * x * (1 + 1 / (β * x / 2)) := by gcongr
      _ = _ := by field_simp; ring
  have h6 : x ^ 2 ≤ (2 * P.nb + 1) * (x ^ 2 + (P.ℏ * P.γ / 2) ^ 2 + (P.A - P.B) ^ 2) := by
    nlinarith [sq_nonneg x, sq_nonneg (P.ℏ * P.γ / 2), sq_nonneg (P.A - P.B),
      mul_nonneg hnb (add_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg (P.ℏ * P.γ / 2)))
        (sq_nonneg (P.A - P.B)))]
  have h7 : x ^ 2 = 2 * (P.A - P.B) * x + 4 / β * x := by rw [sq]; nth_rw 1 [hx]; ring
  have h8 : 4 / β * (2 * (P.A - P.B)) < 4 / β * x := by
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [hx]
    linarith [show 0 < 4 / β by positivity]
  have h9 : 4 / β * (2 * (P.A - P.B)) = 2 * (4 * (P.A - P.B) / β) := by ring
  have h10 : 0 < 4 * (P.A - P.B) / β := by positivity
  linarith

end State

/-! ## The hypotheses can be met -/

section Instances

open Polynomial

/-- The annihilation operator on polynomials: the derivative. -/
def annihilate : Module.End ℂ ℂ[X] := derivative

/-- The creation operator on polynomials: multiplication by the variable. -/
def create : Module.End ℂ ℂ[X] := LinearMap.mulLeft ℂ X

/-- The derivative and the multiplication by the variable satisfy `d d† - d† d = 1`. -/
theorem annihilate_create : annihilate * create - create * annihilate = 1 := by
  refine LinearMap.ext fun p => ?_
  simp [annihilate, create]

/-- The mean value in the vacuum: the constant coefficient of the image of the polynomial `1`. -/
def vacuumMean : Module.End ℂ ℂ[X] →ₗ[ℂ] ℂ := (lcoeff ℂ 0).comp (LinearMap.applyₗ (1 : ℂ[X]))

/-- **The vacuum is stationary** for `B = 0` and `n = 0`, for all observables: a lossy oscillator at
zero temperature. -/
theorem vacuumMean_generator (hB : P.B = 0) (hn : P.nb = 0) (x : Module.End ℂ ℂ[X]) :
    vacuumMean (P.generator annihilate create x) = 0 := by
  have h0 (p : ℂ[X]) : (X * p).coeff 0 = 0 := by simp
  simp [generator, hamiltonian, hB, hn, vacuumMean, annihilate, create, h0]

/-- The vacuum satisfies `IsStationaryMean` for `B = 0` and `n = 0`. -/
theorem isStationaryMean_vacuum (hB : P.B = 0) (hn : P.nb = 0) :
    P.IsStationaryMean annihilate create vacuumMean :=
  ⟨by simp [vacuumMean], P.vacuumMean_generator hB hn _, P.vacuumMean_generator hB hn _,
    P.vacuumMean_generator hB hn _⟩

/-- The coefficient `k` of the image of the polynomial `p`. -/
private def imageCoeff (p : ℂ[X]) (k : ℕ) : Module.End ℂ ℂ[X] →ₗ[ℂ] ℂ :=
  (lcoeff ℂ k).comp (LinearMap.applyₗ p)

/-- The means of `1`, `d²`, `d† d` and `d†²` can be prescribed independently. -/
private lemma exists_mean (S m S' : ℂ) : ∃ φ : Module.End ℂ ℂ[X] →ₗ[ℂ] ℂ, φ 1 = 1 ∧
    φ (annihilate * annihilate) = S ∧ φ (create * annihilate) = m ∧ φ (create * create) = S' := by
  refine ⟨imageCoeff 1 0 + m • (imageCoeff X 1 - imageCoeff 1 0) + S' • imageCoeff 1 2 +
    (S / 2) • imageCoeff (X ^ 2) 0, ?_, ?_, ?_, ?_⟩ <;>
  simp [imageCoeff, annihilate, create, coeff_X, coeff_one]
  ring

/-- **Stationary means exist for all parameters in the stable range**, for `d` and `d†` as above.
Nothing is said here about the positivity of the functional. -/
theorem exists_isStationaryMean (h : P.Stable) :
    ∃ φ : Module.End ℂ ℂ[X] →ₗ[ℂ] ℂ, P.IsStationaryMean annihilate create φ := by
  have hℏ : (P.ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 P.ℏ_pos.ne'
  obtain ⟨W, hW⟩ : ∃ W : ℂ, W = (P.γ / 2) ^ 2 + (P.A / P.ℏ) ^ 2 - (P.B / P.ℏ) ^ 2 := ⟨_, rfl⟩
  have hW0 : W ≠ 0 := by
    have h1 : 0 < (P.γ / 2) ^ 2 + (P.A / P.ℏ) ^ 2 - (P.B / P.ℏ) ^ 2 := by
      have h2 : (P.γ / 2) ^ 2 + (P.A / P.ℏ) ^ 2 - (P.B / P.ℏ) ^ 2 =
          (P.A ^ 2 + (P.ℏ * P.γ / 2) ^ 2 - P.B ^ 2) / P.ℏ ^ 2 := by
        have := P.ℏ_pos.ne'
        field_simp
        ring
      rw [h2]
      exact div_pos (sub_pos.2 h) (pow_pos P.ℏ_pos 2)
    rw [hW]
    exact_mod_cast h1.ne'
  obtain ⟨φ, h1, hS, hm, hS'⟩ := exists_mean
    (I * (P.B / P.ℏ) * (2 * P.nb + 1) * (I * (P.A / P.ℏ) - P.γ / 2) / (2 * W))
    (((2 * P.nb + 1) * ((P.γ / 2) ^ 2 + (P.A / P.ℏ) ^ 2) / W - 1) / 2)
    (I * (P.B / P.ℏ) * (2 * P.nb + 1) * (I * (P.A / P.ℏ) + P.γ / 2) / (2 * W))
  have hcc := annihilate_create
  have hW' : W * P.ℏ ^ 2 = (P.ℏ * P.γ / 2) ^ 2 + P.A ^ 2 - P.B ^ 2 := by
    rw [hW]
    field_simp
  refine ⟨φ, h1, ?_, ?_, ?_⟩
  · rw [P.generator_sq hcc]
    simp only [map_add, map_smul, smul_eq_mul, hS, hm, h1]
    field_simp
    linear_combination (-4 * I * P.B * P.A ^ 2 * (1 + 2 * P.nb) : ℂ) * Complex.I_sq
  · rw [P.generator_number hcc]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hS, hm, hS', h1]
    field_simp
    linear_combination (-4 * P.B ^ 2 * P.ℏ * P.γ * (1 + 2 * P.nb) : ℂ) * Complex.I_sq +
      (4 * P.ℏ * P.γ * (1 + 2 * P.nb) : ℂ) * hW'
  · rw [P.generator_sq' hcc]
    simp only [map_add, map_smul, smul_eq_mul, hS', hm, h1]
    field_simp
    linear_combination (4 * I * P.B * P.A ^ 2 * (1 + 2 * P.nb) : ℂ) * Complex.I_sq

end Instances

end Params

end SKEFTHawking.QuadraticBathNoise
