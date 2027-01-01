import SKEFTHawking.DrivenKerrTail
import SKEFTHawking.GrapheneNoiseFormula
import SKEFTHawking.QuantumNetwork.FiniteGibbsClock
import SKEFTHawking.QuantumNetwork.QuantumFDTFloor
import Mathlib.Analysis.ODE.Gronwall

/-!
# Fluctuation-dissipation theorem of the harmonic oscillator, from its Hamiltonian

The model is one undamped oscillator of mass `m` and frequency `Ω` in the thermal state at inverse
temperature `β`, first on the levels `0, …, M` and then without a cutoff. With `r = e^{-β ℏ Ω}` the
thermal weights are proportional to `rⁿ`.

* `correlation_eq`, `symCorrelation_eq`: the position correlations in the thermal state of the
  cut-off Hamiltonian matrix.
* `response_eq`: the response function `(i / ℏ) ⟨[X(t), X(0)]⟩`. `oscillator_linear_response`
  derives that this function is the response: it is the derivative of `⟨X(t)⟩` in the strength
  of a force that enters the Hamiltonian as `-a f(t) X`.
* `hasLineWeight_symCorrelation`, `hasLineWeight_response`: the weights of the spectral lines at
  `± Ω`.
* `fluctuation_dissipation`, `full_fluctuation_dissipation`: `S(ω) = ℏ coth (β ℏ ω / 2) Im χ(ω)` as
  a relation between these weights, at every cutoff and without a cutoff.
* `lowering_commutator`, `raisingMean_gap`, `norm_fullCorrelation_sub_le`,
  `norm_fullResponse_sub_le`: the top level breaks `[a, a†] = 1`, and the errors that this causes
  at the cutoff `M`.
* `fullSymCorrelation_zero_eq_meanEnergy`: the thermal factor is the one of the mean energy in
  `QuantumFDTFloor.lean`.
* `coth_sub_classical_bounds`, `tendsto_coth_classical`: the classical limit
  `ℏ coth (β ℏ ω / 2) → 2 / (β ω)`, which is `2 k_B T / ω`.

An undamped oscillator has line spectra, so `S` and `Im χ` are not functions of `ω`. In place of
delta functions the file uses line weights. `HasLineWeight g ω w` says that `π η` times the
half-line transform `∫₀^∞ g(t) e^{i (ω + i η) t} dt` tends to `w` as `η` falls to zero. For
`g(t) = c e^{-i ω₀ t}` the weight at `ω₀` is `π c`, and it is zero at every other frequency. The
noise `S(ω) = ∫ C(t) e^{i ω t} dt` over all times of the symmetrized correlation, which is real and
even, is twice the real part of its half-line transform. So the coefficient of the delta function
in `S` is twice the real part of its line weight, and the coefficient in `Im χ` is the imaginary
part of the line weight of the response function.

The fluctuation-dissipation relation is a conclusion here and is not assumed. The response of the
oscillator without a cutoff is defined by the sum over levels and is the uniform limit of the
responses of the cut-off systems (`tendstoUniformly_response`). The driven dynamics is constructed
at a finite cutoff and for a constant force; for a general force the solutions are a hypothesis.
There is no bath, no linewidth and no electrical port in this file.
-/

namespace SKEFTHawking.OscillatorFDT

open Matrix Filter Topology MeasureTheory
open SKEFTHawking.QuantumNetwork SKEFTHawking.LossyPairWarm

noncomputable section

/-! ## The oscillator cut off at the level `M` -/

/-- The oscillator Hamiltonian `ℏ Ω (n + 1/2)` on the levels `0, …, M`. -/
def oscHamiltonian (ℏ Ω : ℝ) (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  diagonal fun n : Fin (M + 1) => ((ℏ * Ω * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)

/-- The square `ℏ / (2 m Ω)` of the zero-point length. -/
def zeroPointSq (ℏ m Ω : ℝ) : ℝ := ℏ / (2 * m * Ω)

/-- The position `√(ℏ / (2 m Ω)) (a + a†)` on the levels `0, …, M`. -/
def position (ℏ m Ω : ℝ) (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  ((√(zeroPointSq ℏ m Ω) : ℝ) : ℂ) • (lowering (M + 1) + (lowering (M + 1))ᴴ)

/-- The ratio `e^{-β ℏ Ω}` of neighbouring Boltzmann weights. -/
def boltzmannFactor (ℏ Ω β : ℝ) : ℝ := Real.exp (-(β * (ℏ * Ω)))

/-- The normalized weights `(1 - r) rⁿ / (1 - r^(M + 1))` of the levels `0, …, M`. -/
def cutoffWeight (r : ℝ) (M n : ℕ) : ℝ := (1 - r) * r ^ n / (1 - r ^ (M + 1))

/-- The thermal mean `⟨a a†⟩ = ∑ (n + 1) p n` over `n < M` of the oscillator cut off at the level
`M`. The top level does not contribute, because `a†` annihilates it. -/
def raisingMean (r : ℝ) (M : ℕ) : ℝ := ∑ n ∈ Finset.range M, ((n : ℝ) + 1) * cutoffWeight r M n

variable {M : ℕ}

/-- The ratio of neighbouring weights is positive. -/
theorem boltzmannFactor_pos (ℏ Ω β : ℝ) : 0 < boltzmannFactor ℏ Ω β := Real.exp_pos _

/-- The ratio of neighbouring weights is below one at positive temperature. -/
theorem boltzmannFactor_lt_one {ℏ Ω β : ℝ} (hℏ : 0 < ℏ) (hΩ : 0 < Ω) (hβ : 0 < β) :
    boltzmannFactor ℏ Ω β < 1 := by
  rw [boltzmannFactor, Real.exp_lt_one_iff, neg_lt_zero]
  positivity

private theorem lowering_mul_raising (M : ℕ) :
    lowering (M + 1) * (lowering (M + 1))ᴴ =
      diagonal fun n : Fin (M + 1) => if (n : ℕ) < M then ((n : ℕ) : ℂ) + 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [conjTranspose_apply]
  by_cases h : (i : ℕ) < M
  · rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin (M + 1))]
    · by_cases hij : i = j
      · subst hij
        simp only [lowering, Matrix.of_apply, ite_true, h]
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by positivity)]
        push_cast
        rfl
      · have : ¬(i : ℕ) + 1 = j + 1 := fun h' => hij (Fin.ext (by omega))
        simp only [lowering, Matrix.of_apply, ite_eq_right this, star_zero, mul_zero,
          ite_eq_right hij]
    · intro k _ hk
      have : ¬(k : ℕ) = i + 1 := fun h' => hk (Fin.ext h')
      simp only [lowering, Matrix.of_apply, ite_eq_right this, zero_mul]
    · simp
  · rw [ite_eq_right h, ite_self]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : ¬(k : ℕ) = i + 1 := fun h' => by omega
    simp only [lowering, Matrix.of_apply, ite_eq_right this, zero_mul]

/-- **The commutator of the cut-off ladder matrices** is the identity except on the top level,
`[a, a†] = 1 - (M + 1) |M⟩⟨M|`. -/
theorem lowering_commutator (M : ℕ) :
    lowering (M + 1) * (lowering (M + 1))ᴴ - (lowering (M + 1))ᴴ * lowering (M + 1) =
      1 - ((M : ℂ) + 1) • diagonal fun n : Fin (M + 1) => if (n : ℕ) = M then (1 : ℂ) else 0 := by
  rw [lowering_mul_raising, DrivenKerrTail.raising_mul_lowering, numberOp,
    ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.diagonal_sub]
  congr 1
  funext n
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h : (n : ℕ) = M
  · simp [h]
  · have h' : (n : ℕ) < M := by omega
    simp [h, h']

private theorem trace_diagonal_mul (p q : Fin (M + 1) → ℂ) :
    (diagonal p * diagonal q).trace = ∑ i, p i * q i := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

private theorem trace_lowering_sq (p : Fin (M + 1) → ℂ) :
    (diagonal p * (lowering (M + 1) * lowering (M + 1))).trace = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [diag_apply, diagonal_mul, Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]
  intro k _
  by_cases h : (k : ℕ) = i + 1
  · have : ¬(i : ℕ) = k + 1 := by omega
    simp only [lowering, Matrix.of_apply, ite_eq_right this, mul_zero]
  · simp only [lowering, Matrix.of_apply, ite_eq_right h, zero_mul]

private theorem trace_raising_sq (p : Fin (M + 1) → ℂ) :
    (diagonal p * ((lowering (M + 1))ᴴ * (lowering (M + 1))ᴴ)).trace = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [diag_apply, diagonal_mul, Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]
  intro k _
  by_cases h : (i : ℕ) = k + 1
  · have : ¬(k : ℕ) = i + 1 := by omega
    simp only [lowering, conjTranspose_apply, Matrix.of_apply, ite_eq_right this, star_zero,
      mul_zero]
  · simp only [lowering, conjTranspose_apply, Matrix.of_apply, ite_eq_right h, star_zero,
      zero_mul]

private theorem trace_lowering_raising (r : ℝ) (M : ℕ) :
    ((diagonal fun n : Fin (M + 1) => ((cutoffWeight r M n : ℝ) : ℂ)) *
      (lowering (M + 1) * (lowering (M + 1))ᴴ)).trace = (raisingMean r M : ℝ) := by
  rw [lowering_mul_raising, trace_diagonal_mul, raisingMean, Fin.sum_univ_castSucc,
    ← Fin.sum_univ_eq_sum_range (fun n => ((n : ℝ) + 1) * cutoffWeight r M n) M]
  simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl, ite_false, mul_zero,
    add_zero]
  push_cast
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem trace_raising_lowering (r : ℝ) (M : ℕ) :
    ((diagonal fun n : Fin (M + 1) => ((cutoffWeight r M n : ℝ) : ℂ)) *
      ((lowering (M + 1))ᴴ * lowering (M + 1))).trace = (r * raisingMean r M : ℝ) := by
  rw [DrivenKerrTail.raising_mul_lowering, numberOp, trace_diagonal_mul, raisingMean,
    Fin.sum_univ_eq_sum_range (fun n => ((cutoffWeight r M n : ℝ) : ℂ) * (n : ℂ)) (M + 1),
    Finset.sum_range_succ', Finset.mul_sum]
  push_cast
  rw [mul_zero, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [cutoffWeight, cutoffWeight]
  push_cast
  ring

/-- The thermal state `e^{-β H} / Z` of the cut-off Hamiltonian is diagonal, with the normalized
geometric weights. -/
theorem gibbs_eq {ℏ Ω β : ℝ} (M : ℕ) (hr : boltzmannFactor ℏ Ω β < 1) :
    FiniteGibbsClock.gibbs (oscHamiltonian ℏ Ω M) β =
      diagonal fun n : Fin (M + 1) => ((cutoffWeight (boltzmannFactor ℏ Ω β) M n : ℝ) : ℂ) := by
  set r := boltzmannFactor ℏ Ω β with hrdef
  have hb : FiniteGibbsClock.boltzmann (oscHamiltonian ℏ Ω M) β =
      diagonal fun n : Fin (M + 1) => ((Real.exp (-(β * (ℏ * Ω)) / 2) * r ^ (n : ℕ) : ℝ) : ℂ) := by
    rw [FiniteGibbsClock.boltzmann, oscHamiltonian, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext n
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, Complex.real_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp, hrdef, boltzmannFactor, ← Real.exp_natCast_mul,
      ← Real.exp_add]
    congr 2
    ring
  have hr0 : r ^ (M + 1) < 1 := pow_lt_one₀ (boltzmannFactor_pos _ _ _).le hr (by omega)
  have hZ : FiniteGibbsClock.partition (oscHamiltonian ℏ Ω M) β =
      Real.exp (-(β * (ℏ * Ω)) / 2) * ((1 - r ^ (M + 1)) / (1 - r)) := by
    rw [FiniteGibbsClock.partition, hb, Matrix.trace_diagonal, ← Complex.ofReal_sum,
      Complex.ofReal_re, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun n => r ^ n) (M + 1),
      geom_sum_eq hr.ne]
    congr 1
    rw [div_eq_div_iff (sub_neg.2 hr).ne (sub_pos.2 hr).ne']
    ring
  rw [FiniteGibbsClock.gibbs, hb, hZ, ← Matrix.diagonal_smul]
  congr 1
  funext n
  rw [Pi.smul_apply, Complex.real_smul, ← Complex.ofReal_mul, cutoffWeight]
  congr 1
  have h1 : 1 - r ≠ 0 := (sub_pos.2 hr).ne'
  have h2 : 1 - r ^ (M + 1) ≠ 0 := (sub_pos.2 hr0).ne'
  have h3 := (Real.exp_pos (-(β * (ℏ * Ω)) / 2)).ne'
  field_simp

/-- **Ladder matrices in time**: `X(t) = √(ℏ / (2 m Ω)) (e^{-i Ω t} a + e^{i Ω t} a†)`. -/
theorem heisenberg_position {ℏ : ℝ} (hℏ : ℏ ≠ 0) (m Ω : ℝ) (M : ℕ) (t : ℝ) :
    FiniteGibbsClock.heisenberg (oscHamiltonian ℏ Ω M) ℏ t (position ℏ m Ω M) =
      ((√(zeroPointSq ℏ m Ω) : ℝ) : ℂ) • (Complex.exp (-(Complex.I * (Ω * t))) • lowering (M + 1) +
        Complex.exp (Complex.I * (Ω * t)) • (lowering (M + 1))ᴴ) := by
  have hc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  ext i j
  rw [FiniteGibbsClock.heisenberg, oscHamiltonian, FiniteGibbsClock.diagonal_conjugate_entry,
    position]
  simp only [Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, smul_eq_mul, lowering,
    Matrix.of_apply]
  by_cases h1 : (j : ℕ) = i + 1
  · have h2 : ¬(i : ℕ) = j + 1 := by omega
    have h3 : Complex.I * ((t : ℂ) / ℏ) * (((ℏ * Ω * ((i : ℝ) + 1 / 2) : ℝ) : ℂ) -
        ((ℏ * Ω * ((j : ℝ) + 1 / 2) : ℝ) : ℂ)) = -(Complex.I * (Ω * t)) := by
      rw [h1]
      push_cast
      field_simp
      ring
    rw [h3, ite_eq_left h1, ite_eq_right h2, star_zero]
    ring
  · by_cases h2 : (i : ℕ) = j + 1
    · have h3 : Complex.I * ((t : ℂ) / ℏ) * (((ℏ * Ω * ((i : ℝ) + 1 / 2) : ℝ) : ℂ) -
          ((ℏ * Ω * ((j : ℝ) + 1 / 2) : ℝ) : ℂ)) = Complex.I * (Ω * t) := by
        rw [h2]
        push_cast
        field_simp
        ring
      rw [h3, ite_eq_right h1, ite_eq_left h2]
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, star_zero]
      ring

/-! ## Correlation and response of the cut-off oscillator -/

/-- The thermal correlation `⟨X(t) X(0)⟩` of the position. -/
def correlation (ℏ m Ω β : ℝ) (M : ℕ) (t : ℝ) : ℂ :=
  (FiniteGibbsClock.gibbs (oscHamiltonian ℏ Ω M) β *
    (FiniteGibbsClock.heisenberg (oscHamiltonian ℏ Ω M) ℏ t (position ℏ m Ω M) *
      position ℏ m Ω M)).trace

/-- The thermal correlation `⟨X(0) X(t)⟩` of the position. -/
def reversedCorrelation (ℏ m Ω β : ℝ) (M : ℕ) (t : ℝ) : ℂ :=
  (FiniteGibbsClock.gibbs (oscHamiltonian ℏ Ω M) β * (position ℏ m Ω M *
    FiniteGibbsClock.heisenberg (oscHamiltonian ℏ Ω M) ℏ t (position ℏ m Ω M))).trace

/-- The symmetrized correlation `⟨X(t) X + X X(t)⟩ / 2`. -/
def symCorrelation (ℏ m Ω β : ℝ) (M : ℕ) (t : ℝ) : ℂ :=
  (correlation ℏ m Ω β M t + reversedCorrelation ℏ m Ω β M t) / 2

/-- The response function `(i / ℏ) ⟨[X(t), X(0)]⟩`. -/
def response (ℏ m Ω β : ℝ) (M : ℕ) (t : ℝ) : ℂ :=
  Complex.I / ℏ * (correlation ℏ m Ω β M t - reversedCorrelation ℏ m Ω β M t)

private theorem ladder_trace (p : Fin (M + 1) → ℂ) (l u v x y : ℂ) :
    (diagonal p * ((l • (u • lowering (M + 1) + v • (lowering (M + 1))ᴴ)) *
      (l • (x • lowering (M + 1) + y • (lowering (M + 1))ᴴ)))).trace =
      l * l * (u * y * (diagonal p * (lowering (M + 1) * (lowering (M + 1))ᴴ)).trace +
        v * x * (diagonal p * ((lowering (M + 1))ᴴ * lowering (M + 1))).trace) := by
  have h1 := trace_lowering_sq p
  have h2 := trace_raising_sq p
  simp only [smul_mul_smul_comm, add_mul, mul_add, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_add, smul_eq_mul, h1, h2]
  ring

private theorem position_eq (ℏ m Ω : ℝ) (M : ℕ) : position ℏ m Ω M =
    ((√(zeroPointSq ℏ m Ω) : ℝ) : ℂ) •
      ((1 : ℂ) • lowering (M + 1) + (1 : ℂ) • (lowering (M + 1))ᴴ) := by
  rw [position, one_smul, one_smul]

private theorem sqrt_sq_cast {x : ℝ} (hx : 0 ≤ x) : ((√x : ℝ) : ℂ) * ((√x : ℝ) : ℂ) = x := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- The squared zero-point length is positive. -/
theorem zeroPointSq_pos {ℏ m Ω : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) :
    0 < zeroPointSq ℏ m Ω := by
  unfold zeroPointSq
  positivity

section Closed

variable {ℏ m Ω β : ℝ}

/-- **Correlation of the cut-off oscillator**:
`⟨X(t) X⟩ = (ℏ / (2 m Ω)) ⟨a a†⟩ (e^{-i Ω t} + r e^{i Ω t})`. -/
theorem correlation_eq (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (M : ℕ) (t : ℝ) :
    correlation ℏ m Ω β M t =
      (zeroPointSq ℏ m Ω * raisingMean (boltzmannFactor ℏ Ω β) M : ℝ) *
        (Complex.exp (-(Complex.I * (Ω * t))) +
          (boltzmannFactor ℏ Ω β : ℝ) * Complex.exp (Complex.I * (Ω * t))) := by
  rw [correlation, gibbs_eq M (boltzmannFactor_lt_one hℏ hΩ hβ), heisenberg_position hℏ.ne',
    position_eq, ladder_trace, sqrt_sq_cast (zeroPointSq_pos hℏ hm hΩ).le, trace_lowering_raising,
    trace_raising_lowering]
  push_cast
  ring

private theorem reversedCorrelation_eq (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (M : ℕ)
    (t : ℝ) :
    reversedCorrelation ℏ m Ω β M t =
      (zeroPointSq ℏ m Ω * raisingMean (boltzmannFactor ℏ Ω β) M : ℝ) *
        (Complex.exp (Complex.I * (Ω * t)) +
          (boltzmannFactor ℏ Ω β : ℝ) * Complex.exp (-(Complex.I * (Ω * t)))) := by
  rw [reversedCorrelation, gibbs_eq M (boltzmannFactor_lt_one hℏ hΩ hβ),
    heisenberg_position hℏ.ne',
    position_eq, ladder_trace, sqrt_sq_cast (zeroPointSq_pos hℏ hm hΩ).le, trace_lowering_raising,
    trace_raising_lowering]
  push_cast
  ring

/-- The correlation is stationary: `⟨X X(t)⟩ = ⟨X(-t) X⟩`. -/
theorem reversedCorrelation_eq_neg (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (M : ℕ)
    (t : ℝ) : reversedCorrelation ℏ m Ω β M t = correlation ℏ m Ω β M (-t) := by
  rw [reversedCorrelation_eq hℏ hm hΩ hβ, correlation_eq hℏ hm hΩ hβ, Complex.ofReal_neg, mul_neg,
    mul_neg, neg_neg]

/-- **Symmetrized correlation of the cut-off oscillator**:
`(ℏ / (2 m Ω)) ⟨a a†⟩ (1 + r) cos (Ω t)`. -/
theorem symCorrelation_eq (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (M : ℕ) (t : ℝ) :
    symCorrelation ℏ m Ω β M t =
      (zeroPointSq ℏ m Ω * raisingMean (boltzmannFactor ℏ Ω β) M *
        (1 + boltzmannFactor ℏ Ω β) * Real.cos (Ω * t) : ℝ) := by
  rw [symCorrelation, correlation_eq hℏ hm hΩ hβ, reversedCorrelation_eq hℏ hm hΩ hβ]
  push_cast
  rw [Complex.cos, mul_comm Complex.I, ← neg_mul]
  ring

/-- **Response function of the cut-off oscillator**: `⟨[a, a†]⟩ sin (Ω t) / (m Ω)`, where the mean
commutator is `(1 - r) ⟨a a†⟩` and is below one at a finite cutoff (`commutatorMean_eq`). -/
theorem response_eq (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (M : ℕ) (t : ℝ) :
    response ℏ m Ω β M t =
      ((1 - boltzmannFactor ℏ Ω β) * raisingMean (boltzmannFactor ℏ Ω β) M *
        (Real.sin (Ω * t) / (m * Ω)) : ℝ) := by
  have h1 : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ.ne'
  have h2 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have h3 : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΩ.ne'
  rw [response, correlation_eq hℏ hm hΩ hβ, reversedCorrelation_eq hℏ hm hΩ hβ, zeroPointSq]
  push_cast
  rw [Complex.sin, mul_comm Complex.I ((Ω : ℂ) * t), ← neg_mul]
  field_simp
  ring

end Closed

/-! ### The thermal mean and its error at a finite cutoff -/

/-- **Error of the cutoff**: without a cutoff `⟨a a†⟩ = 1 / (1 - r)`, and the value at the cutoff
`M` is smaller by exactly `(M + 1) r^M / (1 - r^(M + 1))`. -/
theorem raisingMean_gap {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (M : ℕ) :
    1 / (1 - r) - raisingMean r M = ((M : ℝ) + 1) * r ^ M / (1 - r ^ (M + 1)) := by
  have h1 : 1 - r ≠ 0 := (sub_pos.2 hr).ne'
  have h2 : 1 - r ^ (M + 1) ≠ 0 := (sub_pos.2 (pow_lt_one₀ hr0 hr (by omega))).ne'
  have hs (K : ℕ) : (1 - r) ^ 2 * ∑ n ∈ Finset.range K, ((n : ℝ) + 1) * r ^ n =
      1 - (K + 1) * r ^ K + K * r ^ (K + 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h3 : raisingMean r M = (1 - (M + 1) * r ^ M + M * r ^ (M + 1)) /
      ((1 - r) * (1 - r ^ (M + 1))) := by
    rw [eq_div_iff (mul_ne_zero h1 h2), ← hs, raisingMean, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [cutoffWeight]
    field_simp
  rw [h3]
  field_simp
  ring

/-- The mean `⟨a a†⟩` is positive at every cutoff `M ≥ 1`. The lines of the cut-off oscillator at
`± Ω` are therefore not zero. -/
theorem raisingMean_pos {r : ℝ} (hr0 : 0 < r) (hr : r < 1) (hM : 1 ≤ M) : 0 < raisingMean r M := by
  refine Finset.sum_pos (fun n _ => mul_pos (by positivity) ?_) ⟨0, Finset.mem_range.2 hM⟩
  exact div_pos (mul_pos (sub_pos.2 hr) (pow_pos hr0 n))
    (sub_pos.2 (pow_lt_one₀ hr0.le hr (by omega)))

/-- The mean commutator `⟨[a, a†]⟩` is one minus `M + 1` times the weight of the top level. -/
theorem commutatorMean_eq {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (M : ℕ) :
    (1 - r) * raisingMean r M = 1 - ((M : ℝ) + 1) * cutoffWeight r M M := by
  have h1 : 1 - r ≠ 0 := (sub_pos.2 hr).ne'
  have h := raisingMean_gap hr0 hr M
  rw [sub_eq_iff_eq_add] at h
  have h2 : (1 - r) * (1 / (1 - r)) = 1 := mul_one_div_cancel h1
  rw [h] at h2
  rw [cutoffWeight]
  linear_combination h2

/-- The mean `⟨a a†⟩` tends to `1 / (1 - r)` as the cutoff is removed. -/
theorem tendsto_raisingMean {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Tendsto (raisingMean r) atTop (𝓝 (1 / (1 - r))) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h1 : Tendsto (fun M : ℕ => ((M : ℝ) + 1) * r ^ M) atTop (𝓝 0) := by
    have ha := tendsto_self_mul_const_pow_of_lt_one hr0 hr
    have hb := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr
    simpa [add_mul] using ha.add hb
  have h2 : Tendsto (fun M : ℕ => 1 - r ^ (M + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).2
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr)).const_sub 1
  have h3 := (h1.div h2 one_ne_zero).const_sub (1 / (1 - r))
  rw [zero_div, sub_zero] at h3
  refine h3.congr fun M => ?_
  change 1 / (1 - r) - ((M : ℝ) + 1) * r ^ M / (1 - r ^ (M + 1)) = raisingMean r M
  rw [← raisingMean_gap hr0 hr M]
  ring

/-! ## The response function from the driven dynamics -/

section LinearResponse

open scoped Matrix.Norms.Operator
open FiniteGibbsClock (expCoeff heisenberg)

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The rate `-(i / ℏ) [H - F X, ρ]` of the von Neumann equation with the force `F` on `X`. -/
def drivenRate (ℏ : ℝ) (H X : Matrix d d ℂ) (F : ℝ) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  (-(Complex.I / ℏ)) • ((H - (F : ℂ) • X) * ρ - ρ * (H - (F : ℂ) • X))

private theorem hasDerivAt_expCoeff (A : Matrix d d ℂ) (c : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => expCoeff A (c * s)) (c • A * expCoeff A (c * s)) s := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (c • A) s
  have he (s : ℝ) : NormedSpace.exp (s • (c • A)) = expCoeff A (c * s) := by
    rw [FiniteGibbsClock.expCoeff, mul_comm, mul_smul, Complex.coe_smul]
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun s => (he s).symm)).congr_deriv
    (congrArg (c • A * ·) (he s))

private theorem expCoeff_comm (A : Matrix d d ℂ) (c : ℂ) : A * expCoeff A c = expCoeff A c * A :=
  (((Commute.refl A).smul_right c).exp_right).eq

private theorem heisenberg_eq (H : Matrix d d ℂ) (ℏ s : ℝ) (X : Matrix d d ℂ) :
    heisenberg H ℏ s X =
      expCoeff H (Complex.I / ℏ * s) * X * expCoeff H (-(Complex.I / ℏ) * s) := by
  rw [FiniteGibbsClock.heisenberg, FiniteGibbsClock.conjugate]
  congr 3 <;> ring

private theorem hasDerivAt_heisenberg (H : Matrix d d ℂ) (ℏ : ℝ) {Y : ℝ → Matrix d d ℂ}
    {Y' : Matrix d d ℂ} {s : ℝ} (hY : HasDerivAt Y Y' s) :
    HasDerivAt (fun s => heisenberg H ℏ s (Y s))
      (heisenberg H ℏ s ((Complex.I / ℏ) • (H * Y s - Y s * H) + Y')) s := by
  have h := ((hasDerivAt_expCoeff H (Complex.I / ℏ) s).mul hY).mul
    (hasDerivAt_expCoeff H (-(Complex.I / ℏ)) s)
  simp only [heisenberg_eq]
  refine h.congr_deriv ?_
  have c1 := expCoeff_comm H (Complex.I / ℏ * s)
  simp only [Pi.mul_apply, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul,
    smul_sub]
  rw [c1]
  simp only [mul_assoc]
  module

private theorem heisenberg_mul (H : Matrix d d ℂ) (ℏ s : ℝ) (X Y : Matrix d d ℂ) :
    heisenberg H ℏ s (X * Y) = heisenberg H ℏ s X * heisenberg H ℏ s Y :=
  FiniteGibbsClock.conjugate_mul _ _ _ _

private theorem heisenberg_sub (H : Matrix d d ℂ) (ℏ s : ℝ) (X Y : Matrix d d ℂ) :
    heisenberg H ℏ s (X - Y) = heisenberg H ℏ s X - heisenberg H ℏ s Y := by
  rw [heisenberg_eq, heisenberg_eq, heisenberg_eq, mul_sub, sub_mul]

private theorem trace_heisenberg (H : Matrix d d ℂ) (ℏ s : ℝ) (X : Matrix d d ℂ) :
    (heisenberg H ℏ s X).trace = X.trace := by
  have h := FiniteGibbsClock.expCoeff_cancel H (-(Complex.I * (s / ℏ)))
  rw [neg_neg] at h
  rw [FiniteGibbsClock.heisenberg, FiniteGibbsClock.conjugate, Matrix.trace_mul_cycle, h, one_mul]

private theorem heisenberg_fixed {H ρ₀ : Matrix d d ℂ} (h0 : H * ρ₀ = ρ₀ * H) (ℏ s : ℝ) :
    heisenberg H ℏ s ρ₀ = ρ₀ := by
  have hc : Commute ρ₀ (expCoeff H (Complex.I * (s / ℏ))) :=
    ((show Commute ρ₀ H from h0.symm).smul_right _).exp_right
  rw [FiniteGibbsClock.heisenberg, FiniteGibbsClock.conjugate, ← hc.eq, mul_assoc,
    FiniteGibbsClock.expCoeff_cancel, mul_one]

/-- In the interaction picture only the force drives the state. -/
private theorem hasDerivAt_interaction {H X : Matrix d d ℂ} {ℏ F : ℝ} {ρ : ℝ → Matrix d d ℂ}
    {s : ℝ} (h : HasDerivAt ρ (drivenRate ℏ H X F (ρ s)) s) :
    HasDerivAt (fun s => heisenberg H ℏ s (ρ s)) ((F : ℂ) • (Complex.I / ℏ) •
      (heisenberg H ℏ s X * heisenberg H ℏ s (ρ s) -
        heisenberg H ℏ s (ρ s) * heisenberg H ℏ s X)) s := by
  refine (hasDerivAt_heisenberg H ℏ h).congr_deriv ?_
  rw [← heisenberg_mul, ← heisenberg_mul]
  have he : (Complex.I / ℏ) • (H * ρ s - ρ s * H) + drivenRate ℏ H X F (ρ s) =
      (F : ℂ) • (Complex.I / ℏ) • (X * ρ s - ρ s * X) := by
    simp only [drivenRate, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    module
  rw [he]
  simp only [heisenberg_eq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]

private theorem continuous_heisenberg (H : Matrix d d ℂ) (ℏ : ℝ) (X : Matrix d d ℂ) :
    Continuous fun s => heisenberg H ℏ s X :=
  continuous_iff_continuousAt.2 fun s =>
    (hasDerivAt_heisenberg H ℏ (hasDerivAt_const s X)).continuousAt

/-- The integrand of the response in the interaction picture. -/
private def responseKernel (ℏ : ℝ) (H X : Matrix d d ℂ) (f : ℝ → ℝ) (t : ℝ) (Y : Matrix d d ℂ)
    (s : ℝ) : ℂ :=
  (f s : ℂ) * (Complex.I / ℏ * (Y * (heisenberg H ℏ t X * heisenberg H ℏ s X -
    heisenberg H ℏ s X * heisenberg H ℏ t X)).trace)

private theorem continuous_responseKernel (ℏ : ℝ) (H X : Matrix d d ℂ) {f : ℝ → ℝ}
    (hf : Continuous f) (t : ℝ) {Y : ℝ → Matrix d d ℂ} (hY : Continuous Y) :
    Continuous fun s => responseKernel ℏ H X f t (Y s) s := by
  have hX := continuous_heisenberg H ℏ X
  have hZ : Continuous fun s => Y s * (heisenberg H ℏ t X * heisenberg H ℏ s X -
      heisenberg H ℏ s X * heisenberg H ℏ t X) :=
    hY.mul ((continuous_const.mul hX).sub (hX.mul continuous_const))
  exact (Complex.continuous_ofReal.comp hf).mul (continuous_const.mul
    ((Matrix.traceLinearMap d ℂ ℂ).continuous_of_finiteDimensional.comp hZ))

private theorem responseKernel_stationary {ℏ : ℝ} {H ρ₀ : Matrix d d ℂ} (h0 : H * ρ₀ = ρ₀ * H)
    (X : Matrix d d ℂ) (f : ℝ → ℝ) (t s : ℝ) :
    responseKernel ℏ H X f t ρ₀ s = (f s : ℂ) * (Complex.I / ℏ *
      (ρ₀ * (heisenberg H ℏ (t - s) X * X - X * heisenberg H ℏ (t - s) X)).trace) := by
  have e : heisenberg H ℏ t X = heisenberg H ℏ s (heisenberg H ℏ (t - s) X) := by
    simp only [FiniteGibbsClock.heisenberg]
    rw [← FiniteGibbsClock.conjugate_group]
    congr 1
    push_cast
    ring
  have e2 : heisenberg H ℏ s (ρ₀ * (heisenberg H ℏ (t - s) X * X - X * heisenberg H ℏ (t - s) X)) =
      ρ₀ * (heisenberg H ℏ t X * heisenberg H ℏ s X - heisenberg H ℏ s X * heisenberg H ℏ t X) := by
    rw [heisenberg_mul, heisenberg_fixed h0, e, heisenberg_sub, heisenberg_mul, heisenberg_mul]
  have e3 := (congrArg Matrix.trace e2).symm.trans (trace_heisenberg H ℏ s _)
  rw [responseKernel, e3]

omit [DecidableEq d] in
private theorem trace_commutator_mul (A Z S : Matrix d d ℂ) :
    ((A * S - S * A) * Z).trace = (S * (Z * A - A * Z)).trace := by
  have h1 : (A * S * Z).trace = (S * (Z * A)).trace := by
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, h1, mul_assoc]

/-- Duhamel's formula for the expectation value of `X` in the driven state. -/
private theorem driven_expectation_eq {ℏ a : ℝ} {H X ρ₀ : Matrix d d ℂ} (h0 : H * ρ₀ = ρ₀ * H)
    {f : ℝ → ℝ} (hf : Continuous f) {ρ : ℝ → Matrix d d ℂ} (hi : ρ 0 = ρ₀)
    (hρ : ∀ s, HasDerivAt ρ (drivenRate ℏ H X (a * f s) (ρ s)) s) (t : ℝ) :
    (ρ t * X).trace = (ρ₀ * heisenberg H ℏ t X).trace +
      (a : ℂ) * ∫ s in (0 : ℝ)..t, responseKernel ℏ H X f t (heisenberg H ℏ s (ρ s)) s := by
  have hσ (s : ℝ) := hasDerivAt_interaction (hρ s)
  have hσc : Continuous fun s => heisenberg H ℏ s (ρ s) :=
    continuous_iff_continuousAt.2 fun s => (hσ s).continuousAt
  let τ : Matrix d d ℂ →L[ℝ] ℂ :=
    (Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ
  have hd (s : ℝ) : HasDerivAt (fun s => (heisenberg H ℏ s (ρ s) * heisenberg H ℏ t X).trace)
      ((a : ℂ) * responseKernel ℏ H X f t (heisenberg H ℏ s (ρ s)) s) s := by
    have h := τ.hasFDerivAt.comp_hasDerivAt s ((hσ s).mul_const (heisenberg H ℏ t X))
    refine h.congr_deriv ?_
    change Matrix.trace _ = _
    rw [responseKernel, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul,
      trace_commutator_mul, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((continuous_const.mul (continuous_responseKernel ℏ H X hf t hσc)).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul, hi, heisenberg_fixed h0, ← heisenberg_mul,
    trace_heisenberg] at hint
  rw [hint]
  ring

private theorem exists_trace_bound (d : Type*) [Fintype d] [DecidableEq d] :
    ∃ C, 0 < C ∧ ∀ Y : Matrix d d ℂ, ‖Y.trace‖ ≤ C * ‖Y‖ :=
  ContinuousLinearMap.bound (Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap

private theorem exists_kernel_bound (ℏ : ℝ) (H X : Matrix d d ℂ) {f : ℝ → ℝ} (hf : Continuous f)
    (t : ℝ) : ∃ B, 0 ≤ B ∧ ∀ s ∈ Set.Icc 0 t, ∀ Y, ‖responseKernel ℏ H X f t Y s‖ ≤ B * ‖Y‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_trace_bound d
  have hX := continuous_heisenberg H ℏ X
  have hc : Continuous fun s => |f s| * (‖Complex.I / (ℏ : ℂ)‖ * (C *
      ‖heisenberg H ℏ t X * heisenberg H ℏ s X - heisenberg H ℏ s X * heisenberg H ℏ t X‖)) :=
    hf.abs.mul (continuous_const.mul (continuous_const.mul
      ((continuous_const.mul hX).sub (hX.mul continuous_const)).norm))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun s hs Y => ?_⟩
  have h1 := (le_abs_self _).trans (hB s hs)
  have h2 : ‖(Y * (heisenberg H ℏ t X * heisenberg H ℏ s X -
      heisenberg H ℏ s X * heisenberg H ℏ t X)).trace‖ ≤ C * (‖Y‖ *
      ‖heisenberg H ℏ t X * heisenberg H ℏ s X - heisenberg H ℏ s X * heisenberg H ℏ t X‖) :=
    (hC _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hC0.le)
  rw [responseKernel, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |f s| * (‖Complex.I / (ℏ : ℂ)‖ * (C * (‖Y‖ *
        ‖heisenberg H ℏ t X * heisenberg H ℏ s X - heisenberg H ℏ s X * heisenberg H ℏ t X‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (abs_nonneg _)
    _ = |f s| * (‖Complex.I / (ℏ : ℂ)‖ * (C *
        ‖heisenberg H ℏ t X * heisenberg H ℏ s X - heisenberg H ℏ s X * heisenberg H ℏ t X‖)) *
        ‖Y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (norm_nonneg _)

private theorem exists_state_bound {ℏ : ℝ} {H X ρ₀ : Matrix d d ℂ} (h0 : H * ρ₀ = ρ₀ * H)
    {f : ℝ → ℝ} (hf : Continuous f) {ρ : ℝ → ℝ → Matrix d d ℂ} (hi : ∀ a, ρ a 0 = ρ₀)
    (hρ : ∀ a s, HasDerivAt (ρ a) (drivenRate ℏ H X (a * f s) (ρ a s)) s) (t : ℝ) :
    ∃ K, 0 < K ∧ ∀ a, ∀ s ∈ Set.Icc 0 t,
      ‖heisenberg H ℏ s (ρ a s) - ρ₀‖ ≤ ‖ρ₀‖ * (Real.exp (|a| * K * s) - 1) := by
  have hX := continuous_heisenberg H ℏ X
  have hc : Continuous fun s => |f s| * (‖Complex.I / (ℏ : ℂ)‖ * (2 * ‖heisenberg H ℏ s X‖)) :=
    hf.abs.mul (continuous_const.mul (continuous_const.mul hX.norm))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max K 1, lt_max_of_lt_right one_pos, fun a s hs => ?_⟩
  set L := max K 1 with hL
  have hL0 : 0 < L := lt_max_of_lt_right one_pos
  have hd (s : ℝ) := (hasDerivAt_interaction (hρ a s)).sub_const ρ₀
  have hstart : ‖heisenberg H ℏ 0 (ρ a 0) - ρ₀‖ ≤ 0 := by
    rw [hi, heisenberg_fixed h0, sub_self, norm_zero]
  have hrate (s : ℝ) (hs : s ∈ Set.Ico 0 t) : ‖(((a * f s : ℝ) : ℂ)) • (Complex.I / ℏ) •
      (heisenberg H ℏ s X * heisenberg H ℏ s (ρ a s) -
        heisenberg H ℏ s (ρ a s) * heisenberg H ℏ s X)‖ ≤
      |a| * L * ‖heisenberg H ℏ s (ρ a s) - ρ₀‖ + |a| * L * ‖ρ₀‖ := by
    have h1 := ((le_abs_self _).trans (hK s (Set.Ico_subset_Icc_self hs))).trans (le_max_left K 1)
    have h2 : ‖heisenberg H ℏ s X * heisenberg H ℏ s (ρ a s) -
        heisenberg H ℏ s (ρ a s) * heisenberg H ℏ s X‖ ≤
        2 * ‖heisenberg H ℏ s X‖ * ‖heisenberg H ℏ s (ρ a s)‖ := by
      refine (norm_sub_le _ _).trans ?_
      have h3 := norm_mul_le (heisenberg H ℏ s X) (heisenberg H ℏ s (ρ a s))
      have h4 := norm_mul_le (heisenberg H ℏ s (ρ a s)) (heisenberg H ℏ s X)
      linarith
    have h5 : ‖heisenberg H ℏ s (ρ a s)‖ ≤ ‖heisenberg H ℏ s (ρ a s) - ρ₀‖ + ‖ρ₀‖ := by
      simpa using norm_add_le (heisenberg H ℏ s (ρ a s) - ρ₀) ρ₀
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ |a| * |f s| * (‖Complex.I / (ℏ : ℂ)‖ *
          (2 * ‖heisenberg H ℏ s X‖ * ‖heisenberg H ℏ s (ρ a s)‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity)
      _ = |a| * (|f s| * (‖Complex.I / (ℏ : ℂ)‖ * (2 * ‖heisenberg H ℏ s X‖))) *
          ‖heisenberg H ℏ s (ρ a s)‖ := by ring
      _ ≤ |a| * L * (‖heisenberg H ℏ s (ρ a s) - ρ₀‖ + ‖ρ₀‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h5 (norm_nonneg _)
          (by positivity)
      _ = _ := by ring
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
    hstart hrate s hs
  refine h.trans_eq ?_
  rw [sub_zero]
  rcases eq_or_ne a 0 with rfl | ha
  · simp [gronwallBound_K0]
  · have h6 : |a| * L ≠ 0 := by positivity
    rw [gronwallBound_of_K_ne_0 h6]
    field_simp
    ring

/-- **Linear response.** Let the states `ρ a` solve the von Neumann equation with the Hamiltonian
`H - a f(t) X` in finite dimension, from one initial state `ρ₀` that commutes with `H`. Then the
derivative of `⟨X(t)⟩` in the strength `a`, at `a = 0`, is
`∫₀ᵗ f(s) (i / ℏ) ⟨[X(t - s), X(0)]⟩ ds` in the state `ρ₀`. `exists_driven_family` gives such states
for a constant force. -/
theorem hasDerivAt_driven_expectation {ℏ : ℝ} {H X ρ₀ : Matrix d d ℂ} (h0 : H * ρ₀ = ρ₀ * H)
    {f : ℝ → ℝ} (hf : Continuous f) {ρ : ℝ → ℝ → Matrix d d ℂ} (hi : ∀ a, ρ a 0 = ρ₀)
    (hρ : ∀ a s, HasDerivAt (ρ a) (drivenRate ℏ H X (a * f s) (ρ a s)) s) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun a => (ρ a t * X).trace)
      (∫ s in (0 : ℝ)..t, (f s : ℂ) * (Complex.I / ℏ * (ρ₀ * (heisenberg H ℏ (t - s) X * X -
        X * heisenberg H ℏ (t - s) X)).trace)) 0 := by
  have hlim : (∫ s in (0 : ℝ)..t, (f s : ℂ) * (Complex.I / ℏ * (ρ₀ * (heisenberg H ℏ (t - s) X * X -
      X * heisenberg H ℏ (t - s) X)).trace)) = ∫ s in (0 : ℝ)..t, responseKernel ℏ H X f t ρ₀ s :=
    intervalIntegral.integral_congr fun s _ => (responseKernel_stationary h0 X f t s).symm
  rw [hlim, hasDerivAt_iff_tendsto_slope]
  obtain ⟨B, hB0, hB⟩ := exists_kernel_bound ℏ H X hf t
  obtain ⟨K, hK0, hK⟩ := exists_state_bound h0 hf hi hρ t
  have hc (a : ℝ) : Continuous fun s => heisenberg H ℏ s (ρ a s) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_interaction (hρ a s)).continuousAt
  have hz : Tendsto (fun a : ℝ => B * (‖ρ₀‖ * (Real.exp (|a| * K * t) - 1)) * t) (𝓝[≠] 0)
      (𝓝 0) := by
    have hcont : Continuous fun a : ℝ => B * (‖ρ₀‖ * (Real.exp (|a| * K * t) - 1)) * t := by
      fun_prop
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _) ?_ hz
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  have hs : slope (fun a => (ρ a t * X).trace) 0 a =
      ∫ s in (0 : ℝ)..t, responseKernel ℏ H X f t (heisenberg H ℏ s (ρ a s)) s := by
    rw [slope_def_module, driven_expectation_eq h0 hf (hi a) (hρ a) t,
      driven_expectation_eq h0 hf (hi 0) (hρ 0) t, Complex.ofReal_zero, zero_mul, add_zero,
      add_sub_cancel_left, sub_zero, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      inv_mul_cancel₀ ha', one_mul]
  rw [hs, ← intervalIntegral.integral_sub
    ((continuous_responseKernel ℏ H X hf t (hc a)).intervalIntegrable 0 t)
    ((continuous_responseKernel ℏ H X hf t continuous_const).intervalIntegrable 0 t)]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := B * (‖ρ₀‖ * (Real.exp (|a| * K * t) - 1)))
    (f := fun s => responseKernel ℏ H X f t (heisenberg H ℏ s (ρ a s)) s -
      responseKernel ℏ H X f t ρ₀ s) fun s hs => by
    rw [Set.uIoc_of_le ht] at hs
    have hs' : s ∈ Set.Icc 0 t := ⟨hs.1.le, hs.2⟩
    have e : responseKernel ℏ H X f t (heisenberg H ℏ s (ρ a s)) s -
        responseKernel ℏ H X f t ρ₀ s =
        responseKernel ℏ H X f t (heisenberg H ℏ s (ρ a s) - ρ₀) s := by
      simp only [responseKernel, sub_mul, Matrix.trace_sub]
      ring
    rw [e]
    refine (hB s hs' _).trans (mul_le_mul_of_nonneg_left ((hK a s hs').trans ?_) hB0)
    refine mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.2 ?_) _) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
  rwa [sub_zero, abs_of_nonneg ht] at hbound

/-- **The driven states exist** for a constant force: the propagation with `H - a X` from `ρ₀`. -/
theorem exists_driven_family (ℏ : ℝ) (H X ρ₀ : Matrix d d ℂ) :
    ∃ ρ : ℝ → ℝ → Matrix d d ℂ, (∀ a, ρ a 0 = ρ₀) ∧
      ∀ a s, HasDerivAt (ρ a) (drivenRate ℏ H X (a * 1) (ρ a s)) s := by
  refine ⟨fun a s => heisenberg (H - (a : ℂ) • X) ℏ (-s) ρ₀, fun a => ?_, fun a s => ?_⟩
  · simp [FiniteGibbsClock.heisenberg, FiniteGibbsClock.conjugate_zero]
  · set A := H - (a : ℂ) • X with hA
    have h := (hasDerivAt_heisenberg A ℏ (hasDerivAt_const (-s) ρ₀)).scomp s (hasDerivAt_neg s)
    refine h.congr_deriv ?_
    have hAA : heisenberg A ℏ (-s) A = A := heisenberg_fixed rfl ℏ (-s)
    have he : heisenberg A ℏ (-s) ((Complex.I / ℏ) • (A * ρ₀ - ρ₀ * A) + 0) =
        (Complex.I / ℏ) • (A * heisenberg A ℏ (-s) ρ₀ - heisenberg A ℏ (-s) ρ₀ * A) := by
      have e1 := heisenberg_mul A ℏ (-s) A ρ₀
      have e2 := heisenberg_mul A ℏ (-s) ρ₀ A
      rw [hAA] at e1 e2
      rw [add_zero, ← e1, ← e2, ← heisenberg_sub]
      exact FiniteGibbsClock.conjugate_smul _ _ _ _
    rw [he, drivenRate, mul_one, ← hA, neg_smul, neg_smul, one_smul]

/-- **The response function of the oscillator is its linear response.** For the cut-off oscillator
that starts in its thermal state and is driven by the force `a f(t)`, the derivative of `⟨X(t)⟩` in
`a` at `a = 0` is `∫₀ᵗ f(s) χ(t - s) ds` with `χ = response`. The driven states are constructed at a
finite cutoff and for a constant force (`exists_driven_family`); for a general force the solutions
`ρ` are a hypothesis. -/
theorem oscillator_linear_response {ℏ m Ω β : ℝ} (hℏ : 0 < ℏ) (hΩ : 0 < Ω) (hβ : 0 < β) (M : ℕ)
    {f : ℝ → ℝ} (hf : Continuous f) {ρ : ℝ → ℝ → Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ}
    (hi : ∀ a, ρ a 0 = FiniteGibbsClock.gibbs (oscHamiltonian ℏ Ω M) β)
    (hρ : ∀ a s, HasDerivAt (ρ a) (drivenRate ℏ (oscHamiltonian ℏ Ω M) (position ℏ m Ω M)
      (a * f s) (ρ a s)) s) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun a => (ρ a t * position ℏ m Ω M).trace)
      (∫ s in (0 : ℝ)..t, (f s : ℂ) * response ℏ m Ω β M (t - s)) 0 := by
  have h0 : oscHamiltonian ℏ Ω M * FiniteGibbsClock.gibbs (oscHamiltonian ℏ Ω M) β =
      FiniteGibbsClock.gibbs (oscHamiltonian ℏ Ω M) β * oscHamiltonian ℏ Ω M := by
    rw [gibbs_eq M (boltzmannFactor_lt_one hℏ hΩ hβ), oscHamiltonian, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun n => mul_comm _ _)
  refine (hasDerivAt_driven_expectation h0 hf hi hρ ht).congr_deriv ?_
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [response, correlation, reversedCorrelation, mul_sub, Matrix.trace_sub]

end LinearResponse

/-! ## Spectral lines -/

/-- The half-line transform `∫₀^∞ g(t) e^{i z t} dt`. -/
def halfLineTransform (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), g t * Complex.exp (Complex.I * z * t)

/-- `w` is the weight of the spectral line of `g` at the frequency `ω`: `π η` times the half-line
transform at `ω + i η` tends to `w` as `η` falls to zero. A term `c e^{-i ω₀ t}` of `g` has
the weight `π c` at `ω₀` and the weight zero elsewhere. -/
def HasLineWeight (g : ℝ → ℂ) (ω : ℝ) (w : ℂ) : Prop :=
  Tendsto (fun η : ℝ => (Real.pi * η : ℂ) * halfLineTransform g (ω + η * Complex.I)) (𝓝[>] 0) (𝓝 w)

private theorem transform_line {x : ℝ} {z : ℂ} (hz : 0 < z.im) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(Complex.I * (x * t))) *
      Complex.exp (Complex.I * z * t)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(Complex.I * (x * t))) *
      Complex.exp (Complex.I * z * t) = Complex.I / (z - x) := by
  have hre : (Complex.I * (z - x)).re < 0 := by simpa using hz
  have he : (fun t : ℝ => Complex.exp (-(Complex.I * (x * t))) *
      Complex.exp (Complex.I * z * t)) = fun t : ℝ => Complex.exp (Complex.I * (z - x) * t) := by
    funext t
    rw [← Complex.exp_add]
    congr 1
    ring
  have h0 : z - x ≠ 0 := fun h => by
    rw [h, mul_zero, Complex.zero_re] at hre
    exact lt_irrefl _ hre
  rw [he, integral_exp_mul_complex_Ioi hre]
  refine ⟨integrableOn_exp_mul_complex_Ioi hre 0, ?_⟩
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, one_div, mul_inv, Complex.inv_I]
  ring

/-- Transform of two lines at `Ω` and `-Ω`. -/
private theorem transform_two_lines (a b : ℂ) (Ω : ℝ) {z : ℂ} (hz : 0 < z.im) :
    halfLineTransform (fun t => a * Complex.exp (-(Complex.I * (Ω * t))) +
      b * Complex.exp (Complex.I * (Ω * t))) z =
      a * (Complex.I / (z - Ω)) + b * (Complex.I / (z + Ω)) := by
  obtain ⟨i1, e1⟩ := transform_line (x := Ω) hz
  obtain ⟨i2, e2⟩ := transform_line (x := -Ω) hz
  have h : (fun t : ℝ => (a * Complex.exp (-(Complex.I * (Ω * t))) +
      b * Complex.exp (Complex.I * (Ω * t))) * Complex.exp (Complex.I * z * t)) = fun t : ℝ =>
      a * (Complex.exp (-(Complex.I * (Ω * t))) * Complex.exp (Complex.I * z * t)) +
      b * (Complex.exp (-(Complex.I * (((-Ω : ℝ) : ℂ) * t))) *
        Complex.exp (Complex.I * z * t)) := by
    funext t
    rw [show -(Complex.I * (((-Ω : ℝ) : ℂ) * t)) = Complex.I * (Ω * t) by push_cast; ring]
    ring
  rw [halfLineTransform, h, integral_add (i1.const_mul a) (i2.const_mul b),
    integral_const_mul, integral_const_mul, e1, e2, Complex.ofReal_neg, sub_neg_eq_add]

private theorem tendsto_line (c : ℂ) (x : ℝ) :
    Tendsto (fun η : ℝ => (Real.pi * η : ℂ) * (c * (Complex.I / (x + η * Complex.I)))) (𝓝[>] 0)
      (𝓝 (if x = 0 then Real.pi * c else 0)) := by
  split_ifs with hx
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have h : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hη)
    rw [hx, Complex.ofReal_zero, zero_add]
    have := Complex.I_ne_zero
    field_simp
  · have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
    have h1 : Tendsto (fun η : ℝ => (η : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun η : ℝ => (x : ℂ) + η * Complex.I) (𝓝[>] 0) (𝓝 x) := by
      simpa using (h1.mul_const Complex.I).const_add (x : ℂ)
    have h3 : Tendsto (fun η : ℝ => Complex.I / ((x : ℂ) + η * Complex.I)) (𝓝[>] 0)
        (𝓝 (Complex.I / x)) := by
      simpa only [← div_eq_mul_inv] using (h2.inv₀ hx').const_mul Complex.I
    have h4 := (h1.const_mul (Real.pi : ℂ)).mul (h3.const_mul c)
    rwa [mul_zero, zero_mul] at h4

private theorem hasLineWeight_two_lines (a b : ℂ) (Ω ω : ℝ) :
    HasLineWeight (fun t => a * Complex.exp (-(Complex.I * (Ω * t))) +
      b * Complex.exp (Complex.I * (Ω * t))) ω
      ((if ω - Ω = 0 then Real.pi * a else 0) + if ω + Ω = 0 then Real.pi * b else 0) := by
  have h := (tendsto_line a (ω - Ω)).add (tendsto_line b (ω + Ω))
  unfold HasLineWeight
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη' : 0 < η := hη
  have hz : 0 < ((ω : ℂ) + η * Complex.I).im := by simpa using hη'
  have e1 : ((ω - Ω : ℝ) : ℂ) + η * Complex.I = ω + η * Complex.I - Ω := by push_cast; ring
  have e2 : ((ω + Ω : ℝ) : ℂ) + η * Complex.I = ω + η * Complex.I + Ω := by push_cast; ring
  rw [transform_two_lines a b Ω hz, mul_add, e1, e2]

/-- The lines of `K cos (Ω t)` at `± Ω`. -/
theorem hasLineWeight_cos (K : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (ω : ℝ) :
    HasLineWeight (fun t => ((K * Real.cos (Ω * t) : ℝ) : ℂ)) ω
      ((if ω = Ω ∨ ω = -Ω then Real.pi * K / 2 else 0 : ℝ) : ℂ) := by
  have h := hasLineWeight_two_lines ((K / 2 : ℝ) : ℂ) ((K / 2 : ℝ) : ℂ) Ω ω
  have hg : (fun t : ℝ => ((K * Real.cos (Ω * t) : ℝ) : ℂ)) = fun t : ℝ =>
      ((K / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (Ω * t))) +
      ((K / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (Ω * t)) := by
    funext t
    push_cast
    rw [Complex.cos, mul_comm Complex.I ((Ω : ℂ) * t), ← neg_mul ((Ω : ℂ) * t) Complex.I]
    ring
  rw [hg]
  convert h using 1
  by_cases h1 : ω = Ω
  · have h2 : ¬ω + Ω = 0 := by linarith
    rw [ite_eq_left (Or.inl h1), ite_eq_left (sub_eq_zero.2 h1), ite_eq_right h2]
    push_cast
    ring
  · by_cases h2 : ω = -Ω
    · rw [ite_eq_left (Or.inr h2), ite_eq_right (sub_ne_zero.2 h1),
        ite_eq_left (by linarith : ω + Ω = 0)]
      push_cast
      ring
    · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right (sub_ne_zero.2 h1),
        ite_eq_right fun h3 => h2 (by linarith)]
      simp

/-- The lines of `c sin (Ω t)` at `± Ω`. -/
theorem hasLineWeight_sin (c : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (ω : ℝ) :
    HasLineWeight (fun t => ((c * Real.sin (Ω * t) : ℝ) : ℂ)) ω
      (((if ω = Ω then Real.pi * c / 2 else if ω = -Ω then -(Real.pi * c / 2) else 0 : ℝ) : ℂ) *
        Complex.I) := by
  have h := hasLineWeight_two_lines (((c / 2 : ℝ) : ℂ) * Complex.I)
    (-(((c / 2 : ℝ) : ℂ) * Complex.I)) Ω ω
  have hg : (fun t : ℝ => ((c * Real.sin (Ω * t) : ℝ) : ℂ)) = fun t : ℝ =>
      ((c / 2 : ℝ) : ℂ) * Complex.I * Complex.exp (-(Complex.I * (Ω * t))) +
      -(((c / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (Complex.I * (Ω * t)) := by
    funext t
    push_cast
    rw [Complex.sin, mul_comm Complex.I ((Ω : ℂ) * t), ← neg_mul ((Ω : ℂ) * t) Complex.I]
    ring
  rw [hg]
  convert h using 1
  by_cases h1 : ω = Ω
  · have h2 : ¬ω + Ω = 0 := by linarith
    rw [ite_eq_left h1, ite_eq_left (sub_eq_zero.2 h1), ite_eq_right h2]
    push_cast
    ring
  · by_cases h2 : ω = -Ω
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (sub_ne_zero.2 h1),
        ite_eq_left (by linarith : ω + Ω = 0)]
      push_cast
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (sub_ne_zero.2 h1),
        ite_eq_right fun h3 => h2 (by linarith)]
      simp

private theorem HasLineWeight.unique {g : ℝ → ℂ} {ω : ℝ} {w w' : ℂ} (h : HasLineWeight g ω w)
    (h' : HasLineWeight g ω w') : w = w' := tendsto_nhds_unique h h'

private theorem one_add_eq_coth {ℏ Ω β : ℝ} (hℏ : 0 < ℏ) (hΩ : 0 < Ω) (hβ : 0 < β) :
    1 + boltzmannFactor ℏ Ω β = (1 - boltzmannFactor ℏ Ω β) *
      (Real.cosh (β * ℏ * Ω / 2) / Real.sinh (β * ℏ * Ω / 2)) := by
  have hs : 0 < Real.sinh (β * ℏ * Ω / 2) := Real.sinh_pos_iff.2 (by positivity)
  rw [mul_div_assoc', eq_div_iff hs.ne', boltzmannFactor,
    show -(β * (ℏ * Ω)) = -(β * ℏ * Ω / 2) + -(β * ℏ * Ω / 2) by ring, Real.exp_add, Real.cosh_eq,
    Real.sinh_eq]
  have h : Real.exp (β * ℏ * Ω / 2) * Real.exp (-(β * ℏ * Ω / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination Real.exp (-(β * ℏ * Ω / 2)) * h

/-- The relation between the two sets of lines, for the amplitude `A` of the lines. -/
private theorem fdt_core {ℏ m Ω β : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (A ω : ℝ)
    {s x : ℂ}
    (hs : HasLineWeight (fun t => ((zeroPointSq ℏ m Ω * A * (1 + boltzmannFactor ℏ Ω β) *
      Real.cos (Ω * t) : ℝ) : ℂ)) ω s)
    (hx : HasLineWeight (fun t => (((1 - boltzmannFactor ℏ Ω β) * A / (m * Ω) *
      Real.sin (Ω * t) : ℝ) : ℂ)) ω x) :
    2 * s.re = ℏ * (Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2)) * x.im := by
  rw [hs.unique (hasLineWeight_cos _ hΩ ω), hx.unique (hasLineWeight_sin _ hΩ ω),
    one_add_eq_coth hℏ hΩ hβ, zeroPointSq, Complex.ofReal_re, Complex.im_ofReal_mul, Complex.I_im,
    mul_one]
  by_cases h1 : ω = Ω
  · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, h1]
    field_simp
  · by_cases h2 : ω = -Ω
    · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, h2,
        show β * ℏ * -Ω / 2 = -(β * ℏ * Ω / 2) by ring, Real.cosh_neg, Real.sinh_neg]
      have hs : Real.sinh (β * ℏ * Ω / 2) ≠ 0 := (Real.sinh_pos_iff.2 (by positivity)).ne'
      field_simp
    · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2]
      ring

section Lines

variable {ℏ m Ω β : ℝ}

/-- **Lines of the symmetrized noise** of the cut-off oscillator: equal weights at `± Ω`, and zero
weight at every other frequency. -/
theorem hasLineWeight_symCorrelation (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (M : ℕ)
    (ω : ℝ) :
    HasLineWeight (symCorrelation ℏ m Ω β M) ω
      ((if ω = Ω ∨ ω = -Ω then
        Real.pi * (zeroPointSq ℏ m Ω * raisingMean (boltzmannFactor ℏ Ω β) M *
          (1 + boltzmannFactor ℏ Ω β)) / 2 else 0 : ℝ) : ℂ) := by
  rw [show symCorrelation ℏ m Ω β M = _ from funext (symCorrelation_eq hℏ hm hΩ hβ M)]
  exact hasLineWeight_cos _ hΩ ω

private theorem response_eq' (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (M : ℕ) :
    response ℏ m Ω β M = fun t => (((1 - boltzmannFactor ℏ Ω β) *
      raisingMean (boltzmannFactor ℏ Ω β) M / (m * Ω) * Real.sin (Ω * t) : ℝ) : ℂ) := by
  funext t
  rw [response_eq hℏ hm hΩ hβ]
  congr 1
  ring

/-- **Lines of the response** of the cut-off oscillator: imaginary weights, positive at `Ω`,
opposite at `-Ω`, and zero at every other frequency. -/
theorem hasLineWeight_response (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (M : ℕ)
    (ω : ℝ) :
    HasLineWeight (response ℏ m Ω β M) ω
      (((if ω = Ω then Real.pi * ((1 - boltzmannFactor ℏ Ω β) *
          raisingMean (boltzmannFactor ℏ Ω β) M / (m * Ω)) / 2 else
        if ω = -Ω then -(Real.pi * ((1 - boltzmannFactor ℏ Ω β) *
          raisingMean (boltzmannFactor ℏ Ω β) M / (m * Ω)) / 2) else 0 : ℝ) : ℂ) * Complex.I) := by
  rw [response_eq' hℏ hm hΩ hβ]
  exact hasLineWeight_sin _ hΩ ω

/-- **Fluctuation-dissipation theorem at a finite cutoff.** At every frequency `ω` the line weights
satisfy `S = ℏ coth (β ℏ ω / 2) Im χ`, where `S = 2 Re s` is the weight of the symmetrized noise and
`Im x` the weight of `Im χ`. The relation is exact for every cutoff `M`, because the error of the
top level enters both sides through the same factor `⟨a a†⟩`. The weights exist by
`hasLineWeight_symCorrelation` and `hasLineWeight_response`. At `ω = 0` both weights vanish and
the quotient in the statement is zero by convention. -/
theorem fluctuation_dissipation (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (M : ℕ)
    (ω : ℝ) {s x : ℂ} (hs : HasLineWeight (symCorrelation ℏ m Ω β M) ω s)
    (hx : HasLineWeight (response ℏ m Ω β M) ω x) :
    2 * s.re = ℏ * (Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2)) * x.im := by
  rw [show symCorrelation ℏ m Ω β M = _ from funext (symCorrelation_eq hℏ hm hΩ hβ M)] at hs
  rw [response_eq' hℏ hm hΩ hβ] at hx
  exact fdt_core hℏ hm hΩ hβ _ ω hs hx

end Lines

/-! ## The oscillator without a cutoff -/

/-- Matrix elements `⟨j| X |k⟩` of the position on the whole number ladder. -/
def positionElement (ℏ m Ω : ℝ) (j k : ℕ) : ℝ :=
  √(zeroPointSq ℏ m Ω) * if k = j + 1 then √(k : ℝ) else if j = k + 1 then √(j : ℝ) else 0

/-- The term `p j |⟨j| X |k⟩|² e^{i (E j - E k) t / ℏ}` of the spectral sum of `⟨X(t) X⟩`, with
`E n = ℏ Ω (n + 1/2)`. -/
def spectralTerm (ℏ m Ω : ℝ) (p : ℕ → ℝ) (t : ℝ) (x : ℕ × ℕ) : ℂ :=
  ((p x.1 * positionElement ℏ m Ω x.1 x.2 ^ 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((ℏ * Ω * ((x.1 : ℝ) + 1 / 2) - ℏ * Ω * ((x.2 : ℝ) + 1 / 2)) / ℏ * t :
      ℝ) : ℂ))

private theorem spectralTerm_eq {ℏ m Ω : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (p : ℕ → ℝ)
    (t : ℝ) (x : ℕ × ℕ) :
    spectralTerm ℏ m Ω p t x =
      (if x.2 = x.1 + 1 then ((zeroPointSq ℏ m Ω * (((x.1 : ℝ) + 1) * p x.1) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (Ω * t))) else 0) +
      if x.1 = x.2 + 1 then ((zeroPointSq ℏ m Ω * (((x.2 : ℝ) + 1) * p x.1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Ω * t)) else 0 := by
  rcases x with ⟨j, k⟩
  have hz := (zeroPointSq_pos hℏ hm hΩ).le
  simp only [spectralTerm, positionElement]
  by_cases h1 : k = j + 1
  · have h2 : ¬j = k + 1 := by omega
    rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, add_zero, mul_pow, Real.sq_sqrt hz,
      Real.sq_sqrt (by positivity), h1]
    congr 1
    · push_cast
      ring
    · congr 1
      push_cast
      have : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ.ne'
      field_simp
      ring
  · by_cases h2 : j = k + 1
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, zero_add, mul_pow,
        Real.sq_sqrt hz, Real.sq_sqrt (by positivity), h2]
      congr 1
      · push_cast
        ring
      · congr 1
        push_cast
        have : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ.ne'
        field_simp
        ring
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]
      simp

/-- **Spectral sum at a finite cutoff.** The trace that defines `correlation` is the sum of
`spectralTerm` over the pairs of levels, which is the form used without a cutoff. -/
theorem correlation_eq_spectralSum {ℏ m Ω β : ℝ} (hℏ : 0 < ℏ) (hΩ : 0 < Ω) (hβ : 0 < β) (M : ℕ)
    (t : ℝ) :
    correlation ℏ m Ω β M t = ∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
      spectralTerm ℏ m Ω (cutoffWeight (boltzmannFactor ℏ Ω β) M) t (i, j) := by
  have hX (i j : Fin (M + 1)) : position ℏ m Ω M i j = (positionElement ℏ m Ω i j : ℝ) := by
    simp only [position, positionElement, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply,
      lowering, Matrix.of_apply, smul_eq_mul]
    by_cases h1 : (j : ℕ) = i + 1
    · have h2 : ¬(i : ℕ) = j + 1 := by omega
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, star_zero, add_zero,
        Complex.ofReal_mul]
    · by_cases h2 : (i : ℕ) = j + 1
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, zero_add,
          Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, star_zero, add_zero,
          mul_zero, mul_zero, Complex.ofReal_zero]
  have hsymm (j k : ℕ) : positionElement ℏ m Ω j k = positionElement ℏ m Ω k j := by
    unfold positionElement
    congr 1
    split_ifs <;> first | rfl | omega
  rw [correlation, gibbs_eq M (boltzmannFactor_lt_one hℏ hΩ hβ), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FiniteGibbsClock.heisenberg, oscHamiltonian, FiniteGibbsClock.diagonal_conjugate_entry, hX,
    hX, hsymm j i, spectralTerm]
  have h : Complex.I * ((t : ℂ) / ℏ) * (((ℏ * Ω * ((i : ℝ) + 1 / 2) : ℝ) : ℂ) -
      ((ℏ * Ω * ((j : ℝ) + 1 / 2) : ℝ) : ℂ)) = Complex.I *
      (((ℏ * Ω * ((i : ℝ) + 1 / 2) - ℏ * Ω * ((j : ℝ) + 1 / 2)) / ℏ * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h]
  push_cast
  ring

/-- **The correlation `⟨X(t) X⟩` of the oscillator without a cutoff**, as a sum over all pairs of
levels with the weights `(1 - r) rⁿ`. -/
def fullCorrelation (ℏ m Ω β t : ℝ) : ℂ :=
  ∑' x, spectralTerm ℏ m Ω
    (fun n => (1 - boltzmannFactor ℏ Ω β) * boltzmannFactor ℏ Ω β ^ n) t x

/-- The symmetrized correlation without a cutoff, with `⟨X X(t)⟩ = ⟨X(-t) X⟩` as at a finite cutoff
(`reversedCorrelation_eq_neg`). -/
def fullSymCorrelation (ℏ m Ω β t : ℝ) : ℂ :=
  (fullCorrelation ℏ m Ω β t + fullCorrelation ℏ m Ω β (-t)) / 2

/-- The response function `(i / ℏ) (⟨X(t) X⟩ - ⟨X(-t) X⟩)` without a cutoff. It is the uniform limit
of the response functions of the cut-off systems (`norm_fullResponse_sub_le`). -/
def fullResponse (ℏ m Ω β t : ℝ) : ℂ :=
  Complex.I / ℏ * (fullCorrelation ℏ m Ω β t - fullCorrelation ℏ m Ω β (-t))

private theorem hasSum_raisingMean {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * ((1 - r) * r ^ n)) (1 / (1 - r)) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h1 : 1 - r ≠ 0 := (sub_pos.2 hr).ne'
  have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    (hasSum_geometric_of_lt_one hr0 hr)).mul_left (1 - r)
  rw [show (1 - r) * (r / (1 - r) ^ 2 + (1 - r)⁻¹) = 1 / (1 - r) by field_simp; ring] at h
  refine h.congr_fun fun n => ?_
  ring

section Full

variable {ℏ m Ω β : ℝ}

/-- **Correlation without a cutoff**: the sum over all pairs of levels converges absolutely to
`(ℏ / (2 m Ω)) (e^{-i Ω t} + r e^{i Ω t}) / (1 - r)`. -/
theorem hasSum_fullCorrelation (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (t : ℝ) :
    HasSum (spectralTerm ℏ m Ω
      (fun n => (1 - boltzmannFactor ℏ Ω β) * boltzmannFactor ℏ Ω β ^ n) t)
      ((zeroPointSq ℏ m Ω * (1 / (1 - boltzmannFactor ℏ Ω β)) : ℝ) *
        (Complex.exp (-(Complex.I * (Ω * t))) +
          (boltzmannFactor ℏ Ω β : ℝ) * Complex.exp (Complex.I * (Ω * t)))) := by
  have hr0 := (boltzmannFactor_pos ℏ Ω β).le
  have hr := boltzmannFactor_lt_one hℏ hΩ hβ
  generalize boltzmannFactor ℏ Ω β = r at *
  have hS := (hasSum_raisingMean hr0 hr).mul_left (zeroPointSq ℏ m Ω)
  have i1 : Function.Injective fun j : ℕ => (j, j + 1) := fun a b h => congrArg Prod.fst h
  have i2 : Function.Injective fun j : ℕ => (j + 1, j) := fun a b h => congrArg Prod.snd h
  have h1 : HasSum (fun x : ℕ × ℕ => if x.2 = x.1 + 1 then
      ((zeroPointSq ℏ m Ω * (((x.1 : ℝ) + 1) * ((1 - r) * r ^ x.1)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (Ω * t))) else 0)
      (((zeroPointSq ℏ m Ω * (1 / (1 - r)) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (Ω * t)))) := by
    refine (i1.hasSum_iff fun x hx => ?_).1 ?_
    · exact ite_eq_right fun h => hx ⟨x.1, Prod.ext rfl h.symm⟩
    · refine ((Complex.hasSum_ofReal.2 hS).mul_right _).congr_fun fun n => ?_
      simp only [Function.comp, ite_true]
  have h2 : HasSum (fun x : ℕ × ℕ => if x.1 = x.2 + 1 then
      ((zeroPointSq ℏ m Ω * (((x.2 : ℝ) + 1) * ((1 - r) * r ^ x.1)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Ω * t)) else 0)
      (((r * (zeroPointSq ℏ m Ω * (1 / (1 - r))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Ω * t))) := by
    refine (i2.hasSum_iff fun x hx => ?_).1 ?_
    · exact ite_eq_right fun h => hx ⟨x.2, Prod.ext h.symm rfl⟩
    · refine ((Complex.hasSum_ofReal.2 (hS.mul_left r)).mul_right _).congr_fun fun n => ?_
      simp only [Function.comp, ite_true]
      congr 2
      ring
  have h3 := h1.add h2
  rw [show ((zeroPointSq ℏ m Ω * (1 / (1 - r)) : ℝ) : ℂ) * (Complex.exp (-(Complex.I * (Ω * t))) +
      (r : ℂ) * Complex.exp (Complex.I * (Ω * t))) =
      ((zeroPointSq ℏ m Ω * (1 / (1 - r)) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (Ω * t))) +
      ((r * (zeroPointSq ℏ m Ω * (1 / (1 - r))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Ω * t)) by push_cast; ring]
  exact h3.congr_fun fun x => spectralTerm_eq hℏ hm hΩ _ t x

private theorem fullCorrelation_eq (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (t : ℝ) :
    fullCorrelation ℏ m Ω β t =
      (zeroPointSq ℏ m Ω * (1 / (1 - boltzmannFactor ℏ Ω β)) : ℝ) *
        (Complex.exp (-(Complex.I * (Ω * t))) +
          (boltzmannFactor ℏ Ω β : ℝ) * Complex.exp (Complex.I * (Ω * t))) :=
  (hasSum_fullCorrelation hℏ hm hΩ hβ t).tsum_eq

/-- **Uniform error of the cutoff in the correlation.** The bound does not depend on the time and
is at most of the order `M r^M`. -/
theorem norm_fullCorrelation_sub_le (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (M : ℕ)
    (t : ℝ) :
    ‖fullCorrelation ℏ m Ω β t - correlation ℏ m Ω β M t‖ ≤
      zeroPointSq ℏ m Ω * (1 + boltzmannFactor ℏ Ω β) *
        (((M : ℝ) + 1) * boltzmannFactor ℏ Ω β ^ M / (1 - boltzmannFactor ℏ Ω β ^ (M + 1))) := by
  have hr0 := (boltzmannFactor_pos ℏ Ω β).le
  have hr := boltzmannFactor_lt_one hℏ hΩ hβ
  rw [fullCorrelation_eq hℏ hm hΩ hβ, correlation_eq hℏ hm hΩ hβ, ← raisingMean_gap hr0 hr,
    ← sub_mul, ← Complex.ofReal_sub, ← mul_sub, norm_mul, Complex.norm_real]
  have hgap : 0 ≤ 1 / (1 - boltzmannFactor ℏ Ω β) - raisingMean (boltzmannFactor ℏ Ω β) M := by
    rw [raisingMean_gap hr0 hr]
    have := (pow_lt_one₀ hr0 hr (show M + 1 ≠ 0 by omega))
    exact div_nonneg (by positivity) (by linarith)
  have hz := (zeroPointSq_pos hℏ hm hΩ).le
  have hn (x : ℂ) (s : ℝ) (hx : x = s * Complex.I) : ‖Complex.exp x‖ = 1 := by
    rw [hx, Complex.norm_exp_ofReal_mul_I]
  have h1 := hn (-(Complex.I * (Ω * t))) (-(Ω * t)) (by push_cast; ring)
  have h2 := hn (Complex.I * (Ω * t)) (Ω * t) (by push_cast; ring)
  have h3 : ‖Complex.exp (-(Complex.I * (Ω * t))) +
      (boltzmannFactor ℏ Ω β : ℝ) * Complex.exp (Complex.I * (Ω * t))‖ ≤
      1 + boltzmannFactor ℏ Ω β := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, h1, h2, Complex.norm_real, Real.norm_of_nonneg hr0, mul_one]
  rw [Real.norm_of_nonneg (mul_nonneg hz hgap)]
  refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg hz hgap)).trans_eq ?_
  ring

/-- **Symmetrized correlation without a cutoff**:
`(ℏ / (2 m Ω)) coth (β ℏ Ω / 2) cos (Ω t)`. -/
theorem fullSymCorrelation_eq (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (t : ℝ) :
    fullSymCorrelation ℏ m Ω β t = (ℏ / (2 * m * Ω) *
      (Real.cosh (β * ℏ * Ω / 2) / Real.sinh (β * ℏ * Ω / 2)) * Real.cos (Ω * t) : ℝ) := by
  have h1 : 1 - boltzmannFactor ℏ Ω β ≠ 0 := (sub_pos.2 (boltzmannFactor_lt_one hℏ hΩ hβ)).ne'
  have h2 : Real.cosh (β * ℏ * Ω / 2) / Real.sinh (β * ℏ * Ω / 2) =
      1 / (1 - boltzmannFactor ℏ Ω β) * (1 + boltzmannFactor ℏ Ω β) := by
    rw [one_add_eq_coth hℏ hΩ hβ, ← mul_assoc, one_div_mul_cancel h1, one_mul]
  rw [h2, fullSymCorrelation, fullCorrelation_eq hℏ hm hΩ hβ, fullCorrelation_eq hℏ hm hΩ hβ,
    ← zeroPointSq]
  push_cast
  rw [Complex.cos, show Complex.I * ((Ω : ℂ) * -t) = -(Complex.I * (Ω * t)) by ring, neg_neg,
    show -((Ω : ℂ) * t) * Complex.I = -(Complex.I * (Ω * t)) by ring,
    mul_comm ((Ω : ℂ) * t) Complex.I]
  ring

/-- **Response function without a cutoff**: `sin (Ω t) / (m Ω)`, the response of the classical
oscillator, independent of the temperature and of `ℏ`. -/
theorem fullResponse_eq (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (t : ℝ) :
    fullResponse ℏ m Ω β t = (Real.sin (Ω * t) / (m * Ω) : ℝ) := by
  have h1 : 1 - boltzmannFactor ℏ Ω β ≠ 0 := (sub_pos.2 (boltzmannFactor_lt_one hℏ hΩ hβ)).ne'
  have h1' : (1 : ℂ) - (boltzmannFactor ℏ Ω β : ℝ) ≠ 0 := by exact_mod_cast h1
  have h2 : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ.ne'
  have h3 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have h4 : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΩ.ne'
  rw [fullResponse, fullCorrelation_eq hℏ hm hΩ hβ, fullCorrelation_eq hℏ hm hΩ hβ, zeroPointSq]
  push_cast
  rw [Complex.sin, show Complex.I * ((Ω : ℂ) * -t) = -(Complex.I * (Ω * t)) by ring, neg_neg,
    show -((Ω : ℂ) * t) * Complex.I = -(Complex.I * (Ω * t)) by ring,
    mul_comm ((Ω : ℂ) * t) Complex.I]
  generalize Complex.exp (-(Complex.I * (Ω * t))) = u
  generalize Complex.exp (Complex.I * (Ω * t)) = v
  field_simp
  ring

/-- **Uniform error of the cutoff in the response**: at most `(M + 1) p M / (m Ω)`, where `p M` is
the weight of the top level. -/
theorem norm_fullResponse_sub_le (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (M : ℕ)
    (t : ℝ) :
    ‖fullResponse ℏ m Ω β t - response ℏ m Ω β M t‖ ≤
      ((M : ℝ) + 1) * cutoffWeight (boltzmannFactor ℏ Ω β) M M / (m * Ω) := by
  have hr0 := (boltzmannFactor_pos ℏ Ω β).le
  have hr := boltzmannFactor_lt_one hℏ hΩ hβ
  have hw : 0 ≤ cutoffWeight (boltzmannFactor ℏ Ω β) M M := by
    have h1 := pow_lt_one₀ hr0 hr (show M + 1 ≠ 0 by omega)
    exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
  rw [fullResponse_eq hℏ hm hΩ hβ, response_eq hℏ hm hΩ hβ, commutatorMean_eq hr0 hr,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show Real.sin (Ω * t) / (m * Ω) -
      (1 - ((M : ℝ) + 1) * cutoffWeight (boltzmannFactor ℏ Ω β) M M) *
        (Real.sin (Ω * t) / (m * Ω)) = ((M : ℝ) + 1) * cutoffWeight (boltzmannFactor ℏ Ω β) M M /
      (m * Ω) * Real.sin (Ω * t) by ring, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- **The correlations at the cutoff `M` tend to the correlation without a cutoff**, uniformly in
the time. -/
theorem tendstoUniformly_correlation (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) :
    TendstoUniformly (fun M => correlation ℏ m Ω β M) (fullCorrelation ℏ m Ω β) atTop := by
  have hr0 := (boltzmannFactor_pos ℏ Ω β).le
  have hr := boltzmannFactor_lt_one hℏ hΩ hβ
  have h := ((tendsto_raisingMean hr0 hr).const_sub
    (1 / (1 - boltzmannFactor ℏ Ω β))).const_mul
      (zeroPointSq ℏ m Ω * (1 + boltzmannFactor ℏ Ω β))
  rw [sub_self, mul_zero] at h
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [h.eventually_lt_const hε] with M hM t
  rw [raisingMean_gap hr0 hr] at hM
  rw [dist_eq_norm]
  exact (norm_fullCorrelation_sub_le hℏ hm hΩ hβ M t).trans_lt hM

/-- **The response functions at the cutoff `M` tend to the response without a cutoff**, uniformly
in the time. -/
theorem tendstoUniformly_response (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) :
    TendstoUniformly (fun M => response ℏ m Ω β M) (fullResponse ℏ m Ω β) atTop := by
  have hr0 := (boltzmannFactor_pos ℏ Ω β).le
  have hr := boltzmannFactor_lt_one hℏ hΩ hβ
  have h := (((tendsto_raisingMean hr0 hr).const_mul
    (1 - boltzmannFactor ℏ Ω β)).const_sub 1).div_const (m * Ω)
  rw [mul_one_div_cancel (sub_pos.2 hr).ne', sub_self, zero_div] at h
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [h.eventually_lt_const hε] with M hM t
  rw [commutatorMean_eq hr0 hr, sub_sub_cancel] at hM
  rw [dist_eq_norm]
  exact (norm_fullResponse_sub_le hℏ hm hΩ hβ M t).trans_lt hM

/-- At every time the correlation and the response at the cutoff `M` tend to those without a
cutoff. -/
theorem tendsto_correlation_response (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β)
    (t : ℝ) :
    Tendsto (fun M => correlation ℏ m Ω β M t) atTop (𝓝 (fullCorrelation ℏ m Ω β t)) ∧
      Tendsto (fun M => response ℏ m Ω β M t) atTop (𝓝 (fullResponse ℏ m Ω β t)) :=
  ⟨(tendstoUniformly_correlation hℏ hm hΩ hβ).tendsto_at t,
    (tendstoUniformly_response hℏ hm hΩ hβ).tendsto_at t⟩

/-- **Lines of the noise and of the response without a cutoff**, at every frequency `ω`. They lie
at `± Ω`. At `Ω` the coefficients of the delta function in `S` and `Im χ` are
`(π ℏ / (2 m Ω)) coth (β ℏ Ω / 2)` and `π / (2 m Ω)`; at `-Ω` the first is the same and the second
has the opposite sign. -/
theorem hasLineWeight_full (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (ω : ℝ) :
    HasLineWeight (fullSymCorrelation ℏ m Ω β) ω
      ((if ω = Ω ∨ ω = -Ω then Real.pi * ℏ / (4 * m * Ω) *
        (Real.cosh (β * ℏ * Ω / 2) / Real.sinh (β * ℏ * Ω / 2)) else 0 : ℝ) : ℂ) ∧
      HasLineWeight (fullResponse ℏ m Ω β) ω
        (((if ω = Ω then Real.pi / (2 * m * Ω) else
          if ω = -Ω then -(Real.pi / (2 * m * Ω)) else 0 : ℝ) : ℂ) * Complex.I) := by
  constructor
  · have h := hasLineWeight_cos (ℏ / (2 * m * Ω) *
      (Real.cosh (β * ℏ * Ω / 2) / Real.sinh (β * ℏ * Ω / 2))) hΩ ω
    rw [show fullSymCorrelation ℏ m Ω β = _ from funext (fullSymCorrelation_eq hℏ hm hΩ hβ),
      show Real.pi * ℏ / (4 * m * Ω) *
        (Real.cosh (β * ℏ * Ω / 2) / Real.sinh (β * ℏ * Ω / 2)) = Real.pi * (ℏ / (2 * m * Ω) *
          (Real.cosh (β * ℏ * Ω / 2) / Real.sinh (β * ℏ * Ω / 2))) / 2 by ring]
    exact h
  · have h := hasLineWeight_sin (1 / (m * Ω)) hΩ ω
    rw [show fullResponse ℏ m Ω β = fun t : ℝ => ((1 / (m * Ω) * Real.sin (Ω * t) : ℝ) : ℂ) from
      funext fun t => by rw [fullResponse_eq hℏ hm hΩ hβ]; congr 1; ring,
      show Real.pi / (2 * m * Ω) = Real.pi * (1 / (m * Ω)) / 2 by ring]
    exact h

/-- **Fluctuation-dissipation theorem for the oscillator** without a cutoff: the line weights
satisfy `S = ℏ coth (β ℏ ω / 2) Im χ` at every frequency, where `S = 2 Re s` is the weight of the
noise and `Im x` the weight of `Im χ`. `hasLineWeight_full` gives the weights at every frequency.
They are not zero at `± Ω`. -/
theorem full_fluctuation_dissipation (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω) (hβ : 0 < β) (ω : ℝ)
    {s x : ℂ} (hs : HasLineWeight (fullSymCorrelation ℏ m Ω β) ω s)
    (hx : HasLineWeight (fullResponse ℏ m Ω β) ω x) :
    2 * s.re = ℏ * (Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2)) * x.im := by
  have h1 : 1 - boltzmannFactor ℏ Ω β ≠ 0 := (sub_pos.2 (boltzmannFactor_lt_one hℏ hΩ hβ)).ne'
  refine fdt_core hℏ hm hΩ hβ (1 / (1 - boltzmannFactor ℏ Ω β)) ω ?_ ?_
  · rw [show fullSymCorrelation ℏ m Ω β = _ from funext (fullSymCorrelation_eq hℏ hm hΩ hβ)] at hs
    convert hs using 4 with t
    rw [one_add_eq_coth hℏ hΩ hβ, zeroPointSq]
    field_simp
  · rw [show fullResponse ℏ m Ω β = _ from funext (fullResponse_eq hℏ hm hΩ hβ)] at hx
    convert hx using 4 with t
    field_simp

/-- **The thermal factor is the mean energy of the oscillator**: `m Ω² ⟨X²⟩` without a cutoff equals
the mean energy of the canonical ensemble `qhoEnsemble (ℏ Ω)` at the temperature `T`. -/
theorem fullSymCorrelation_zero_eq_meanEnergy (hℏ : 0 < ℏ) (hm : 0 < m) (hΩ : 0 < Ω)
    {T : Temperature} (hT : 0 < T.val) :
    m * Ω ^ 2 * (fullSymCorrelation ℏ m Ω (T.β (boltzmannConstant LTMCTUnitChoices.SI) : ℝ) 0).re =
      (qhoEnsemble (ℏ * Ω)).meanEnergy (boltzmannConstant LTMCTUnitChoices.SI) T := by
  have hβ := Temperature.beta_pos (boltzmannConstant LTMCTUnitChoices.SI) T hT
  rw [fullSymCorrelation_eq hℏ hm hΩ hβ, qho_meanEnergy (mul_pos hℏ hΩ) hT, Complex.ofReal_re,
    mul_zero, Real.cos_zero, mul_one, ← mul_assoc _ ℏ Ω]
  field_simp

end Full

/-! ## The classical limit -/

/-- **The thermal factor and its classical value**: `ℏ coth (β ℏ ω / 2)` exceeds `2 / (β ω)`, which
is `2 k_B T / ω`, by at most `β ℏ² ω / 6`. -/
theorem coth_sub_classical_bounds {ℏ β ω : ℝ} (hℏ : 0 < ℏ) (hβ : 0 < β) (hω : 0 < ω) :
    0 ≤ ℏ * (Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2)) - 2 / (β * ω) ∧
      ℏ * (Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2)) - 2 / (β * ω) ≤
        β * ℏ ^ 2 * ω / 6 := by
  have hx : 0 < β * ℏ * ω / 2 := by positivity
  obtain ⟨h1, h2⟩ := GrapheneNoiseFormula.mul_coth_bounds hx
  have he : ℏ * (Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2)) = 2 / (β * ω) *
      (β * ℏ * ω / 2 * Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2)) := by
    field_simp
  have hc : 0 < 2 / (β * ω) := by positivity
  rw [he]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h1 hc.le]
  · have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    have h4 : 2 / (β * ω) * (1 + (β * ℏ * ω / 2) ^ 2 / 3) = 2 / (β * ω) + β * ℏ ^ 2 * ω / 6 := by
      field_simp
      ring
    linarith

/-- **Classical limit**: the factor between `S` and `Im χ` tends to `2 k_B T / ω` as `ℏ` falls to
zero, with `β = 1 / (k_B T)`. -/
theorem tendsto_coth_classical {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
    Tendsto (fun ℏ => ℏ * (Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2))) (𝓝[>] 0)
      (𝓝 (2 / (β * ω))) := by
  have hc : Continuous fun ℏ : ℝ => 2 / (β * ω) + β * ℏ ^ 2 * ω / 6 := by fun_prop
  have hu := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [show 2 / (β * ω) + β * (0 : ℝ) ^ 2 * ω / 6 = 2 / (β * ω) by ring] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ℏ hℏ
    linarith [(coth_sub_classical_bounds hℏ hβ hω).1]
  · filter_upwards [self_mem_nhdsWithin] with ℏ hℏ
    linarith [(coth_sub_classical_bounds hℏ hβ hω).2]

end

end SKEFTHawking.OscillatorFDT
