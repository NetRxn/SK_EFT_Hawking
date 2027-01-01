import SKEFTHawking.OscillatorBath
import SKEFTHawking.OscillatorFDT
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Moments.Variance

/-!
# A bath of acoustic phonons: spectral density, power law and detailed balance

## Any finite bath in thermal equilibrium

The force of a finite oscillator bath (`OscillatorBath.Bath`) on the system is `V = Σ_j c_j q_j`. In
the thermal state the modes are independent with mean zero, so `⟨V(t) V(0)⟩` is the sum of the
correlations `c_j² ⟨q_j(t) q_j(0)⟩` of `OscillatorFDT.fullCorrelation`. This sum is the definition
of `forceCorrelation`. The product state of the modes is not constructed. With
`|g_j|² = c_j² ℏ/(2 m_j ω_j)`:

* `hasLineWeight_forceCorrelation`: the spectral lines. At `ω > 0` the bath takes up the energy
  `ℏ ω` with the weight `π |g|² (n + 1)` (emission of a phonon), at `-ω` it gives it up with the
  weight `π |g|² n` (absorption).
* `detailed_balance`: **absorption is `e^{-β ℏ ω}` times emission**, at every frequency.
* `noise_eq_coth`: the sum of the two weights is `coth (β ℏ ω/2)` times their difference, and the
  difference does not depend on the temperature.

## Longitudinal acoustic phonons at zero in-plane momentum

A slab of area `A`, length `L`, mass density `ρ` and sound velocity `u` has the modes `k = ± 2π j/L`
with the frequencies `u |k|`. A deformation potential `D` and a confined density `w(z)` with the
form factor `F(k) = ∫ w(z) e^{i k z} dz` give `|g_k|² = ℏ D² |k| |F(k)|²/(2 ρ A L u)`.

* `one_sub_norm_sq_charFun_le`: `0 ≤ 1 - |F(k)|² ≤ k² σ²` with the variance `σ²` of `w`.
* `abs_cumulativeWeight_sub_le`: **the power law at finite `L`.** The total `|g|²` of the modes up
  to the frequency `ω` is `ℏ D² ω²/(4π ρ A u³)` up to the relative error `2π u/(ω L) + (σ ω/u)²`.
  For `ω ≪ u/σ` and `L → ∞` the spectral density is therefore linear in the frequency (Ohmic).
* `tendsto_cumulativeWeight`: as `L → ∞` the total weight tends to `∫₀^ω J` with
  `J(Ω) = ℏ D² Ω |F(Ω/u)|²/(2π ρ A u³)`.
* `abs_noise_ratio_sub_one_le`: `π J(ω) coth (β ℏ ω/2)` is the constant `D² k_B T/(ρ A u³)` up to
  the relative error `(σ ω/u)² + (β ℏ ω/2)²/3`.

The derivation follows sections 1 to 3 of `E1_ACOUSTIC_PHONON_BATH.md` in
`docs/audits/2026-10-17-publication-substance-construction/`, which starts from the coupling in
Stepanov et al., Nat. Commun. 10, 3869 (2019), supplementary note 8. Not covered: nonzero in-plane
momentum `q`, where the spectral density starts at `ω = u |q|` with an inverse square root and is
not a power law; several phonon branches and anisotropy; the response of the driven system to this
noise; the retarded response of the bath, its dispersive part, and the identification of the
difference of the two weights with the dissipative part of that response. The relation between the
noise and the commutator spectrum (`noise_eq_coth`) holds for the bath in equilibrium only.
-/

noncomputable section

namespace SKEFTHawking.PhononBath

open MeasureTheory Filter Topology ProbabilityTheory Set
open OscillatorFDT OscillatorBath
open Complex (I)

/-! ## Lines of a finite sum of exponentials -/

private lemma tendsto_line (c : ℂ) (x ω : ℝ) :
    Tendsto (fun η : ℝ => (Real.pi * η : ℂ) * (c * (I / (ω + η * I - x)))) (𝓝[>] 0)
      (𝓝 (if x = ω then Real.pi * c else 0)) := by
  split_ifs with hx
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have h : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hη)
    have hI := Complex.I_ne_zero
    rw [hx, add_sub_cancel_left]
    field_simp
  · have hx' : (ω : ℂ) - x ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm hx))
    have h1 : Tendsto (fun η : ℝ => (η : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun η : ℝ => (ω : ℂ) + η * I - x) (𝓝[>] 0) (𝓝 (ω - x)) := by
      simpa using ((h1.mul_const I).const_add (ω : ℂ)).sub_const (x : ℂ)
    have h3 : Tendsto (fun η : ℝ => I / ((ω : ℂ) + η * I - x)) (𝓝[>] 0) (𝓝 (I / (ω - x))) := by
      simpa only [← div_eq_mul_inv] using (h2.inv₀ hx').const_mul I
    have h4 := (h1.const_mul (Real.pi : ℂ)).mul (h3.const_mul c)
    rwa [mul_zero, zero_mul] at h4

/-- **The lines of a finite sum** `Σ_j c_j e^{-i x_j t}`: the weight at `ω` is `π` times the sum of
the `c_j` with `x_j = ω`. -/
theorem hasLineWeight_sum {κ : Type*} [Fintype κ] (c : κ → ℂ) (x : κ → ℝ) (ω : ℝ) :
    HasLineWeight (fun t => ∑ j, c j * Complex.exp (-(I * (x j * t)))) ω
      (∑ j, if x j = ω then Real.pi * c j else 0) := by
  have h := tendsto_finsetSum Finset.univ fun j _ => tendsto_line (c j) (x j) ω
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη' : 0 < η := hη
  have hz : 0 < ((ω : ℂ) + η * I).im := by simpa using hη'
  rw [halfLineTransform, ← Finset.mul_sum]
  congr 1
  have e : (fun t : ℝ => (∑ j, c j * Complex.exp (-(I * (x j * t)))) *
      Complex.exp (I * (ω + η * I) * t)) = fun t : ℝ => ∑ j, c j *
        (Complex.exp (-(I * (x j * t))) * Complex.exp (I * (ω + η * I) * t)) := by
    funext t
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [e, integral_finsetSum _ fun j _ => (transform_line hz).1.const_mul (c j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (transform_line hz).2]

private lemma hasLineWeight_sum_of {κ : Type*} [Fintype κ] {c p : κ → ℂ} {x : κ → ℝ} {ω : ℝ}
    (h1 : ∀ j, x j = ω → p j = Real.pi * c j) (h2 : ∀ j, x j ≠ ω → p j = 0) :
    HasLineWeight (fun t => ∑ j, c j * Complex.exp (-(I * (x j * t)))) ω (∑ j, p j) := by
  have h := hasLineWeight_sum c x ω
  rwa [Finset.sum_congr rfl fun j _ => show (if x j = ω then Real.pi * c j else 0) = p j by
    split_ifs with h3
    · exact (h1 j h3).symm
    · exact (h2 j h3).symm] at h

/-! ## The force of a finite bath in equilibrium -/

section Thermal

variable {ι : Type*} [Fintype ι] (B : Bath ι) {ℏ β : ℝ}

/-- The squared coupling `|g_j|² = c_j² ℏ/(2 m_j ω_j)` of the mode `j` to its ladder operators. -/
def couplingSq (ℏ : ℝ) (j : ι) : ℝ := B.coupling j ^ 2 * zeroPointSq ℏ (B.mass j) (B.freq j)

/-- The thermal correlation `⟨V(t) V(0)⟩ = Σ_j c_j² ⟨q_j(t) q_j(0)⟩` of the force `V = Σ_j c_j q_j`.
The absence of cross terms expresses that the modes are independent and have mean zero. -/
def forceCorrelation (ℏ β t : ℝ) : ℂ :=
  ∑ j, ((B.coupling j ^ 2 : ℝ) : ℂ) * fullCorrelation ℏ (B.mass j) (B.freq j) β t

/-- The mean occupation `1/(e^{β ℏ ω} - 1)`. -/
def occupation (ℏ β ω : ℝ) : ℝ := 1 / (Real.exp (β * (ℏ * ω)) - 1)

/-- The coefficient of `δ(Ω - ω)` in the spectral density `J(Ω) = Σ_j |g_j|² δ(Ω - ω_j)`. -/
def lineDensity (ℏ ω : ℝ) : ℝ := ∑ j, if B.freq j = ω then couplingSq B ℏ j else 0

private lemma forceCorrelation_eq (hℏ : 0 < ℏ) (hβ : 0 < β) (t : ℝ) :
    forceCorrelation B ℏ β t = ∑ x : ι ⊕ ι,
      Sum.elim (fun j => ((couplingSq B ℏ j * (occupation ℏ β (B.freq j) + 1) : ℝ) : ℂ))
        (fun j => ((couplingSq B ℏ j * occupation ℏ β (B.freq j) : ℝ) : ℂ)) x *
      Complex.exp (-(I * ((Sum.elim B.freq (fun j => -B.freq j) x : ℝ) * t))) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, forceCorrelation]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw := B.freq_pos j
  have h1 : 1 < Real.exp (β * (ℏ * B.freq j)) := Real.one_lt_exp_iff.2 (by positivity)
  have h2 : Real.exp (β * (ℏ * B.freq j)) - 1 ≠ 0 := by linarith
  have h3 := (Real.exp_pos (β * (ℏ * B.freq j))).ne'
  have e1 : 1 / (1 - boltzmannFactor ℏ (B.freq j) β) = occupation ℏ β (B.freq j) + 1 := by
    have h4 : 1 - (Real.exp (β * (ℏ * B.freq j)))⁻¹ ≠ 0 := by
      have : (Real.exp (β * (ℏ * B.freq j)))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith
    rw [boltzmannFactor, Real.exp_neg, occupation]
    generalize Real.exp (β * (ℏ * B.freq j)) = E at h2 h3 h4 ⊢
    field_simp
    ring
  have e2 : (occupation ℏ β (B.freq j) + 1) * boltzmannFactor ℏ (B.freq j) β =
      occupation ℏ β (B.freq j) := by
    rw [boltzmannFactor, Real.exp_neg, occupation]
    generalize Real.exp (β * (ℏ * B.freq j)) = E at h2 h3 ⊢
    field_simp
    ring
  have e2' : ((occupation ℏ β (B.freq j) : ℝ) + 1 : ℂ) * (boltzmannFactor ℏ (B.freq j) β : ℝ) =
      (occupation ℏ β (B.freq j) : ℝ) := by exact_mod_cast e2
  rw [fullCorrelation, (hasSum_fullCorrelation hℏ (B.mass_pos j) hw hβ t).tsum_eq, e1]
  simp only [Sum.elim_inl, Sum.elim_inr, couplingSq, Complex.ofReal_neg]
  rw [show -(I * (-(B.freq j : ℂ) * t)) = I * (B.freq j * t) by ring]
  push_cast
  linear_combination ((B.coupling j : ℂ) ^ 2 * zeroPointSq ℏ (B.mass j) (B.freq j) *
    Complex.exp (I * (B.freq j * t))) * e2'

/-- **Emission and absorption.** At the frequency `ω > 0` the line weight of the thermal force is
`π J (n + 1)`, and at `-ω` it is `π J n`, with the thermal occupation `n` of the modes at `ω` and
the coefficient `J` of the spectral density there. The first belongs to transitions in which the
bath takes up `ℏ ω`, the second to transitions in which it gives up `ℏ ω`. -/
theorem hasLineWeight_forceCorrelation (hℏ : 0 < ℏ) (hβ : 0 < β) {ω : ℝ} (hω : 0 < ω) :
    HasLineWeight (forceCorrelation B ℏ β) ω
      ((Real.pi * (lineDensity B ℏ ω * (occupation ℏ β ω + 1)) : ℝ) : ℂ) ∧
    HasLineWeight (forceCorrelation B ℏ β) (-ω)
      ((Real.pi * (lineDensity B ℏ ω * occupation ℏ β ω) : ℝ) : ℂ) := by
  rw [show forceCorrelation B ℏ β = _ from funext (forceCorrelation_eq B hℏ hβ)]
  have e (c : ℝ) : ((Real.pi * (lineDensity B ℏ ω * c) : ℝ) : ℂ) =
      ∑ j, ((Real.pi * ((if B.freq j = ω then couplingSq B ℏ j else 0) * c) : ℝ) : ℂ) := by
    rw [lineDensity, Finset.sum_mul, Finset.mul_sum, Complex.ofReal_sum]
  constructor
  · have h := hasLineWeight_sum_of (ω := ω) (x := Sum.elim B.freq fun j => -B.freq j)
      (c := Sum.elim (fun j => ((couplingSq B ℏ j * (occupation ℏ β (B.freq j) + 1) : ℝ) : ℂ))
        fun j => ((couplingSq B ℏ j * occupation ℏ β (B.freq j) : ℝ) : ℂ))
      (p := Sum.elim (fun j => ((Real.pi * ((if B.freq j = ω then couplingSq B ℏ j else 0) *
        (occupation ℏ β ω + 1)) : ℝ) : ℂ)) fun _ => 0)
      (by
        rintro (j | j) hj
        · have hj : B.freq j = ω := hj
          simp only [Sum.elim_inl, hj, ite_true, Complex.ofReal_mul]
        · have hj : -B.freq j = ω := hj
          linarith [B.freq_pos j])
      (by
        rintro (j | j) hj
        · have hj : B.freq j ≠ ω := hj
          simp only [Sum.elim_inl, hj, ite_false, zero_mul, mul_zero, Complex.ofReal_zero]
        · rfl)
    rw [Fintype.sum_sum_type (Sum.elim _ _)] at h
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero] at h
    rw [e]
    exact h
  · have h := hasLineWeight_sum_of (ω := -ω) (x := Sum.elim B.freq fun j => -B.freq j)
      (c := Sum.elim (fun j => ((couplingSq B ℏ j * (occupation ℏ β (B.freq j) + 1) : ℝ) : ℂ))
        fun j => ((couplingSq B ℏ j * occupation ℏ β (B.freq j) : ℝ) : ℂ))
      (p := Sum.elim (fun _ => 0) fun j =>
        ((Real.pi * ((if B.freq j = ω then couplingSq B ℏ j else 0) * occupation ℏ β ω) : ℝ) : ℂ))
      (by
        rintro (j | j) hj
        · have hj : B.freq j = -ω := hj
          linarith [B.freq_pos j]
        · have hj : B.freq j = ω := neg_injective hj
          simp only [Sum.elim_inr, hj, ite_true, Complex.ofReal_mul])
      (by
        rintro (j | j) hj
        · rfl
        · have hj : B.freq j ≠ ω := fun h => hj (congrArg Neg.neg h)
          simp only [Sum.elim_inr, hj, ite_false, zero_mul, mul_zero, Complex.ofReal_zero])
    rw [Fintype.sum_sum_type (Sum.elim _ _)] at h
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add] at h
    rw [e]
    exact h

private lemma occupation_detailed (hℏ : 0 < ℏ) (hβ : 0 < β) {ω : ℝ} (hω : 0 < ω) :
    occupation ℏ β ω = Real.exp (-(β * ℏ * ω)) * (occupation ℏ β ω + 1) := by
  have h1 : 1 < Real.exp (β * (ℏ * ω)) := Real.one_lt_exp_iff.2 (by positivity)
  have h2 : Real.exp (β * (ℏ * ω)) - 1 ≠ 0 := by linarith
  have h3 := (Real.exp_pos (β * (ℏ * ω))).ne'
  rw [occupation, mul_assoc, Real.exp_neg]
  generalize Real.exp (β * (ℏ * ω)) = E at h2 h3 ⊢
  field_simp
  ring

/-- **Detailed balance.** The line weight of the thermal force at `-ω` is `e^{-β ℏ ω}` times the
line weight at `ω`, for every finite bath and every real `ω`. The weights exist by
`hasLineWeight_forceCorrelation`. -/
theorem detailed_balance (hℏ : 0 < ℏ) (hβ : 0 < β) {ω : ℝ} {w w' : ℂ}
    (hw : HasLineWeight (forceCorrelation B ℏ β) ω w)
    (hw' : HasLineWeight (forceCorrelation B ℏ β) (-ω) w') :
    w' = (Real.exp (-(β * ℏ * ω)) : ℝ) * w := by
  have key {ω : ℝ} {w w' : ℂ} (hω : 0 < ω) (hw : HasLineWeight (forceCorrelation B ℏ β) ω w)
      (hw' : HasLineWeight (forceCorrelation B ℏ β) (-ω) w') :
      w' = (Real.exp (-(β * ℏ * ω)) : ℝ) * w := by
    obtain ⟨h1, h2⟩ := hasLineWeight_forceCorrelation B hℏ hβ hω
    rw [hw.unique h1, hw'.unique h2, ← Complex.ofReal_mul]
    congr 1
    linear_combination Real.pi * lineDensity B ℏ ω * occupation_detailed hℏ hβ hω
  rcases lt_trichotomy ω 0 with h | h | h
  · have h0 : HasLineWeight (forceCorrelation B ℏ β) (- -ω) w := by
      rw [neg_neg]
      exact hw
    have h1 : w = (Real.exp (-(β * ℏ * -ω)) : ℝ) * w' := key (neg_pos.2 h) hw' h0
    rw [h1, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show -(β * ℏ * ω) + -(β * ℏ * -ω) = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]
  · subst h
    rw [neg_zero] at hw'
    rw [hw'.unique hw, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  · exact key h hw hw'

/-- **Noise and commutator spectrum.** The difference of the line weights at `ω` and `-ω` is `π J`,
independent of the temperature, and their sum is `coth (β ℏ ω/2)` times the difference. The
difference is the spectrum of the commutator of the force. It is not identified here with the
dissipative part of a response function. -/
theorem noise_eq_coth (hℏ : 0 < ℏ) (hβ : 0 < β) {ω : ℝ} (hω : 0 < ω) {w w' : ℂ}
    (hw : HasLineWeight (forceCorrelation B ℏ β) ω w)
    (hw' : HasLineWeight (forceCorrelation B ℏ β) (-ω) w') :
    w - w' = (Real.pi * lineDensity B ℏ ω : ℝ) ∧
      w + w' = (Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2) : ℝ) * (w - w') := by
  obtain ⟨h1, h2⟩ := hasLineWeight_forceCorrelation B hℏ hβ hω
  have hd : w - w' = (Real.pi * lineDensity B ℏ ω : ℝ) := by
    rw [hw.unique h1, hw'.unique h2, ← Complex.ofReal_sub]
    congr 1
    ring
  refine ⟨hd, ?_⟩
  have hs : 0 < Real.sinh (β * ℏ * ω / 2) := Real.sinh_pos_iff.2 (by positivity)
  have hc : Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2) = 2 * occupation ℏ β ω + 1 := by
    have h3 : Real.exp (β * (ℏ * ω)) = Real.exp (β * ℏ * ω / 2) * Real.exp (β * ℏ * ω / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 : Real.exp (β * (ℏ * ω)) - 1 ≠ 0 := by
      have : 1 < Real.exp (β * (ℏ * ω)) := Real.one_lt_exp_iff.2 (by positivity)
      linarith
    have h5 : Real.exp (β * ℏ * ω / 2) * Real.exp (-(β * ℏ * ω / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h6 := one_div_mul_cancel h4
    rw [div_eq_iff hs.ne', occupation, Real.cosh_eq, Real.sinh_eq]
    rw [h3] at h6 ⊢
    generalize 1 / (Real.exp (β * ℏ * ω / 2) * Real.exp (β * ℏ * ω / 2) - 1) = n at h6 ⊢
    linear_combination n * Real.exp (β * ℏ * ω / 2) * h5 - Real.exp (-(β * ℏ * ω / 2)) * h6
  rw [hd, hc, hw.unique h1, hw'.unique h2, ← Complex.ofReal_add,
    ← Complex.ofReal_mul]
  congr 1
  ring

end Thermal

/-! ## The form factor of a confined density -/

/-- **The form factor at small wavevector.** For a probability law `μ` with finite variance `σ²`,
such as a Gaussian law, the form factor `F(k) = ∫ e^{i k z} dμ(z)` satisfies
`0 ≤ 1 - |F(k)|² ≤ k² σ²`. -/
theorem one_sub_norm_sq_charFun_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (k : ℝ) : 0 ≤ 1 - ‖charFun μ k‖ ^ 2 ∧ 1 - ‖charFun μ k‖ ^ 2 ≤ k ^ 2 * Var[id; μ] := by
  have h1 : ‖charFun μ k‖ ≤ 1 := norm_charFun_le_one k
  have h0 := norm_nonneg (charFun μ k)
  refine ⟨by nlinarith, ?_⟩
  set a := ∫ z, id z ∂μ with ha
  have hsq : Integrable (fun z : ℝ => (z - a) ^ 2) μ := (hμ.sub (memLp_const a)).integrable_sq
  have hv : Var[id; μ] = ∫ z, (z - a) ^ 2 ∂μ := variance_eq_integral measurable_id.aemeasurable
  have hexp : Integrable (fun z : ℝ => Complex.exp ((k * (z - a) : ℝ) * I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have e : charFun μ k * Complex.exp ((-(k * a) : ℝ) * I) =
      ∫ z, Complex.exp ((k * (z - a) : ℝ) * I) ∂μ := by
    rw [charFun_apply_real, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hn : ‖charFun μ k‖ = ‖∫ z, Complex.exp ((k * (z - a) : ℝ) * I) ∂μ‖ := by
    rw [← e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre : (∫ z, Complex.exp ((k * (z - a) : ℝ) * I) ∂μ).re = ∫ z, Real.cos (k * (z - a)) ∂μ := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hexp]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Complex.reCLM_apply]
    rw [Complex.exp_ofReal_mul_I_re]
  have hcos : 1 - k ^ 2 * Var[id; μ] / 2 ≤ ‖charFun μ k‖ := by
    rw [hn]
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [hre]
    have hi : Integrable (fun z : ℝ => 1 - k ^ 2 / 2 * (z - a) ^ 2) μ :=
      (integrable_const 1).sub (hsq.const_mul _)
    have hi2 : Integrable (fun z : ℝ => Real.cos (k * (z - a))) μ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _)
    have h2 := integral_mono hi hi2 fun z => by
      have := Real.one_sub_sq_div_two_le_cos (x := k * (z - a))
      simp only
      linarith
    rw [integral_sub (integrable_const 1) (hsq.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul, ← hv] at h2
    linarith
  nlinarith [sq_nonneg (1 - ‖charFun μ k‖)]

/-! ## Acoustic phonons of a slab -/

/-- The parameters of the slab and of the coupling: mass density `ρ`, area `A`, sound velocity `u`
and deformation potential `D`. -/
structure Slab where
  /-- The mass density. -/
  ρ : ℝ
  /-- The area. -/
  A : ℝ
  /-- The sound velocity. -/
  u : ℝ
  /-- The deformation potential. -/
  D : ℝ
  ρ_pos : 0 < ρ
  A_pos : 0 < A
  u_pos : 0 < u

namespace Slab

variable (S : Slab) (μ : Measure ℝ) {ℏ L : ℝ}

/-- The wavevector `2π (j + 1)/L`. -/
def wavevector (L : ℝ) (j : ℕ) : ℝ := 2 * Real.pi * (j + 1) / L

/-- **The phonons of a slab of length `L`** with zero in-plane momentum: for each `j < N` two modes
of the frequency `u k_j` with `k_j = 2π (j + 1)/L`, of the mass `ρ A L` and the coupling
`D k_j |F(k_j)|`. By `couplingSq_bath` this is `|g|² = ℏ D² k |F(k)|²/(2 ρ A L u)`. The uniform mode
`k = 0` does not couple and is left out.

Why `|F(k)|` and two oscillators for each `k`: the travelling waves `k` and `-k` have the same
frequency and couplings proportional to `F(k)` and `F(-k) = F(k)*`, whose phases can be absorbed in
the phonon operators. In real form the pair consists of a sine and a cosine mode with the
couplings `√2 D k Re F(k)` and `√2 D k Im F(k)` up to signs. The correlation of the force contains
only the sum of the squares of the couplings at one frequency, `2 (D k |F(k)|)²`, and it is divided
here equally between two oscillators. This reduction is part of the model and is not derived in
this file. -/
def bath (hL : 0 < L) (N : ℕ) : Bath (Fin N × Fin 2) where
  mass := fun _ => S.ρ * S.A * L
  freq := fun j => S.u * wavevector L j.1
  coupling := fun j => S.D * wavevector L j.1 * ‖charFun μ (wavevector L j.1)‖
  mass_pos := fun _ => mul_pos (mul_pos S.ρ_pos S.A_pos) hL
  freq_pos := fun j => mul_pos S.u_pos (by
    have := Real.pi_pos
    unfold wavevector
    positivity)

/-- The coupling of one phonon, `|g|² = ℏ D² k |F(k)|²/(2 ρ A L u)`. -/
theorem couplingSq_bath (hL : 0 < L) (N : ℕ) (j : Fin N × Fin 2) :
    couplingSq (S.bath μ hL N) ℏ j = ℏ * S.D ^ 2 * wavevector L j.1 *
      ‖charFun μ (wavevector L j.1)‖ ^ 2 / (2 * S.ρ * S.A * L * S.u) := by
  have hk : 0 < wavevector L j.1 := by
    have := Real.pi_pos
    unfold wavevector
    positivity
  have h1 := S.ρ_pos.ne'
  have h2 := S.A_pos.ne'
  have h3 := S.u_pos.ne'
  simp only [couplingSq, zeroPointSq, bath]
  field_simp

/-- **The spectral density of the long slab**, `J(ω) = ℏ D² ω |F(ω/u)|²/(2π ρ A u³)`. -/
def density (ℏ ω : ℝ) : ℝ :=
  ℏ * S.D ^ 2 * ω * ‖charFun μ (ω / S.u)‖ ^ 2 / (2 * Real.pi * S.ρ * S.A * S.u ^ 3)

end Slab

/-- The total `Σ |g_j|²` of the modes with a frequency up to `ω`, the integral of the spectral
density `J` from zero to `ω`. -/
def cumulativeWeight {ι : Type*} [Fintype ι] (B : Bath ι) (ℏ ω : ℝ) : ℝ :=
  ∑ j, if B.freq j ≤ ω then couplingSq B ℏ j else 0

namespace Slab

variable (S : Slab) (μ : Measure ℝ) {ℏ L : ℝ}

/-- The weight up to `ω` is a Riemann sum of the density with the spacing `2π u/L`. -/
lemma cumulativeWeight_eq (hL : 0 < L) {ω : ℝ} {N : ℕ} (hN : ω * L / (2 * Real.pi * S.u) ≤ N) :
    cumulativeWeight (S.bath μ hL N) ℏ ω =
      ∑ j ∈ Finset.range ⌊ω / (2 * Real.pi * S.u / L)⌋₊, 2 * Real.pi * S.u / L *
        S.density μ ℏ (2 * Real.pi * S.u / L * (j + 1)) := by
  have hpi := Real.pi_pos
  have hu := S.u_pos
  have h1 := S.ρ_pos.ne'
  have h2 := S.A_pos.ne'
  have hδ : 0 < 2 * Real.pi * S.u / L := by positivity
  set δ := 2 * Real.pi * S.u / L with hδdef
  have hfreq (j : ℕ) : S.u * wavevector L j = δ * (j + 1) := by
    rw [wavevector, hδdef]
    ring
  have hterm (j : ℕ) : ℏ * S.D ^ 2 * wavevector L j * ‖charFun μ (wavevector L j)‖ ^ 2 /
      (2 * S.ρ * S.A * L * S.u) + ℏ * S.D ^ 2 * wavevector L j *
        ‖charFun μ (wavevector L j)‖ ^ 2 / (2 * S.ρ * S.A * L * S.u) =
      δ * S.density μ ℏ (δ * (j + 1)) := by
    have e : δ * (j + 1) / S.u = wavevector L j := by
      rw [← hfreq]
      field_simp
    rw [density, e, ← hfreq, hδdef]
    field_simp
    ring
  have hle (j : ℕ) : δ * (j + 1) ≤ ω ↔ j < ⌊ω / δ⌋₊ := by
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff' (by omega), le_div_iff₀ hδ, mul_comm]
    push_cast
    rfl
  have hn : ⌊ω / δ⌋₊ ≤ N := by
    refine Nat.floor_le_of_le (le_trans (le_of_eq ?_) hN)
    rw [hδdef]
    field_simp
  rw [cumulativeWeight, Fintype.sum_prod_type]
  simp only [couplingSq_bath, Fin.sum_univ_two]
  simp only [bath, hfreq, hle]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (if j < ⌊ω / δ⌋₊ then ℏ * S.D ^ 2 * wavevector L j *
    ‖charFun μ (wavevector L j)‖ ^ 2 / (2 * S.ρ * S.A * L * S.u) else 0) +
      if j < ⌊ω / δ⌋₊ then ℏ * S.D ^ 2 * wavevector L j *
        ‖charFun μ (wavevector L j)‖ ^ 2 / (2 * S.ρ * S.A * L * S.u) else 0) N]
  rw [← Finset.sum_subset (Finset.range_mono hn) fun j _ hj => by
    rw [Finset.mem_range] at hj
    simp only [hj, ite_false, add_zero]]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [hj, ite_true]
  exact hterm j

private lemma two_mul_sum_range (n : ℕ) :
    2 * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma abs_weighted_sum_sub_le {x e : ℝ} (hx : 0 < x) (he0 : 0 ≤ e) {f : ℕ → ℝ}
    (hf1 : ∀ j, f j ≤ 1) (hf0 : ∀ j, 0 ≤ f j) (hfe : ∀ j < ⌊x⌋₊, 1 - f j ≤ e) :
    |2 * ∑ j ∈ Finset.range ⌊x⌋₊, ((j : ℝ) + 1) * f j - x ^ 2| ≤ x + e * x ^ 2 := by
  have hn1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx.le
  have hn2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hn0 : (0 : ℝ) ≤ ⌊x⌋₊ := Nat.cast_nonneg _
  have hs := two_mul_sum_range ⌊x⌋₊
  generalize ⌊x⌋₊ = n at *
  have hup : ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * f j ≤ ∑ j ∈ Finset.range n, ((j : ℝ) + 1) :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (by positivity) (hf1 j)
  have hnn : 0 ≤ ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * f j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hf0 j)
  have hlo : (1 - e) * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ≤
      ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * f j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hfe j (Finset.mem_range.1 hj)]) (by positivity)
  have h1 : (n : ℝ) * (n + 1) ≤ x ^ 2 + x := by nlinarith
  have h2 : x ^ 2 - x ≤ (n : ℝ) * (n + 1) := by nlinarith
  rw [abs_le]
  constructor
  · rcases le_total e 1 with he | he
    · have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 he)
      nlinarith [mul_nonneg he0 hx.le]
    · nlinarith [mul_nonneg (sub_nonneg.2 he) (sq_nonneg x)]
  · nlinarith [mul_nonneg he0 (sq_nonneg x)]

/-- **Power law of the phonon bath at finite length.** For a slab of length `L` and every frequency
`ω > 0` the total coupling `Σ |g|²` of the phonons up to `ω` is `ℏ D² ω²/(4π ρ A u³)` up to the
relative error `2π u/(ω L) + σ² ω²/u²`, where `σ²` is the variance of the confined density. The
first term is the inverse number of phonons up to `ω` in one direction. Every number `N` of modes
that reaches the frequency `ω` gives the same total. -/
theorem abs_cumulativeWeight_sub_le [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hℏ : 0 ≤ ℏ)
    (hL : 0 < L) {ω : ℝ} (hω : 0 < ω) {N : ℕ} (hN : ω * L / (2 * Real.pi * S.u) ≤ N) :
    |cumulativeWeight (S.bath μ hL N) ℏ ω -
        ℏ * S.D ^ 2 * ω ^ 2 / (4 * Real.pi * S.ρ * S.A * S.u ^ 3)| ≤
      (2 * Real.pi * S.u / (ω * L) + Var[id; μ] * (ω / S.u) ^ 2) *
        (ℏ * S.D ^ 2 * ω ^ 2 / (4 * Real.pi * S.ρ * S.A * S.u ^ 3)) := by
  have hpi := Real.pi_pos
  have hu := S.u_pos
  have hρ := S.ρ_pos
  have hA := S.A_pos
  rw [S.cumulativeWeight_eq μ hL hN]
  have hδ : 0 < 2 * Real.pi * S.u / L := by positivity
  have hinv : 2 * Real.pi * S.u / (ω * L) = 2 * Real.pi * S.u / L / ω := by
    field_simp
  rw [hinv]
  generalize 2 * Real.pi * S.u / L = δ at hδ ⊢
  have hV : 0 ≤ Var[id; μ] := variance_nonneg _ _
  have hx : 0 < ω / δ := by positivity
  set f : ℕ → ℝ := fun j => ‖charFun μ (δ * (j + 1) / S.u)‖ ^ 2 with hf
  have hF (j : ℕ) := one_sub_norm_sq_charFun_le μ hμ (δ * (j + 1) / S.u)
  have h := abs_weighted_sum_sub_le (x := ω / δ) (e := Var[id; μ] * (ω / S.u) ^ 2) (f := f) hx
    (by positivity) (fun j => by linarith [(hF j).1]) (fun j => by positivity) fun j hj => by
      refine (hF j).2.trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) hV
      gcongr
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ ω / δ :=
        (Nat.le_floor_iff hx.le).1 (Nat.succ_le_of_lt hj)
      rw [le_div_iff₀ hδ, mul_comm] at h1
      exact_mod_cast h1
  set c := ℏ * S.D ^ 2 * δ ^ 2 / (4 * Real.pi * S.ρ * S.A * S.u ^ 3) with hc
  have hc0 : 0 ≤ c := by positivity
  have e1 : ∑ j ∈ Finset.range ⌊ω / δ⌋₊, δ * S.density μ ℏ (δ * (j + 1)) =
      c * (2 * ∑ j ∈ Finset.range ⌊ω / δ⌋₊, ((j : ℝ) + 1) * f j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [density, hc, hf]
    field_simp
    ring
  have e2 : ℏ * S.D ^ 2 * ω ^ 2 / (4 * Real.pi * S.ρ * S.A * S.u ^ 3) = c * (ω / δ) ^ 2 := by
    rw [hc]
    field_simp
  rw [e1, e2, ← mul_sub, abs_mul, abs_of_nonneg hc0]
  refine (mul_le_mul_of_nonneg_left h hc0).trans_eq ?_
  field_simp

private lemma abs_riemann_sub_le {h : ℝ → ℝ} (hc : Continuous h) {K : ℝ} (hK : 0 < K) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      |∑ j ∈ Finset.range ⌊K / δ⌋₊, δ * h (δ * (j + 1)) - ∫ y in (0 : ℝ)..K, h y| < ε := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := K)).exists_bound_of_continuousOn
    hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hK.le⟩)
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := K)).uniformContinuousOn_of_continuous hc.continuousOn)
    (ε / (2 * K)) (by positivity)
  refine ⟨min η (ε / (2 * (M + 1))), by positivity, fun δ hδ hδ₀ => ?_⟩
  have hδ1 := hδ₀.trans_le (min_le_left _ _)
  have hδ2 := hδ₀.trans_le (min_le_right _ _)
  have hx : 0 < K / δ := by positivity
  have hn1 : δ * (⌊K / δ⌋₊ : ℝ) ≤ K := by
    rw [mul_comm]
    exact (le_div_iff₀ hδ).1 (Nat.floor_le hx.le)
  have hn2 : K < δ * (⌊K / δ⌋₊ + 1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)
  generalize ⌊K / δ⌋₊ = n at hn1 hn2 ⊢
  have hint (a b : ℝ) : IntervalIntegrable h volume a b := hc.intervalIntegrable a b
  have hsplit : ∫ y in (0 : ℝ)..K, h y = (∑ j ∈ Finset.range n,
      ∫ y in δ * (j : ℕ)..δ * ((j + 1 : ℕ) : ℝ), h y) + ∫ y in δ * n..K, h y := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => δ * (j : ℝ))
      fun j _ => hint _ _, Nat.cast_zero, mul_zero,
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have hcell : ∀ j ∈ Finset.range n, ‖δ * h (δ * (j + 1)) -
      ∫ y in δ * (j : ℕ)..δ * ((j + 1 : ℕ) : ℝ), h y‖ ≤ ε / (2 * K) * δ := by
    intro j hj
    have hjn : ((j : ℝ) + 1) ≤ n := by exact_mod_cast Finset.mem_range.1 hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjK : δ * ((j : ℝ) + 1) ≤ K := (mul_le_mul_of_nonneg_left hjn hδ.le).trans hn1
    have e : δ * h (δ * (j + 1)) =
        ∫ _ in δ * (j : ℕ)..δ * ((j + 1 : ℕ) : ℝ), h (δ * (j + 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      push_cast
      ring
    rw [e, ← intervalIntegral.integral_sub (intervalIntegrable_const) (hint _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * K))
      fun y hy => ?_).trans_eq ?_
    · push_cast at hy
      rw [uIoc_of_le (by nlinarith)] at hy
      have hy0 : 0 ≤ y := (mul_nonneg hδ.le hj0).trans hy.1.le
      have := hunif (δ * (j + 1)) ⟨by positivity, hjK⟩ y ⟨hy0, hy.2.trans hjK⟩ (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.2])]
        linarith [hy.1])
      rw [Real.dist_eq] at this
      exact this.le
    · push_cast
      rw [show δ * ((j : ℝ) + 1) - δ * j = δ by ring, abs_of_pos hδ]
  have htail : ‖∫ y in δ * n..K, h y‖ ≤ M * δ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun y hy => ?_).trans ?_
    · rw [uIoc_of_le hn1] at hy
      exact hM y ⟨(by positivity : (0 : ℝ) ≤ δ * n).trans hy.1.le, hy.2⟩
    · rw [abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) hM0
  have hsum := norm_sum_le_of_le _ hcell
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h1 : (n : ℝ) * (ε / (2 * K) * δ) ≤ ε / 2 := by
    have h2 := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ ε / (2 * K))
    have h3 : ε / (2 * K) * K = ε / 2 := by field_simp
    linarith
  have h4 : M * δ < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hδ2
    nlinarith
  rw [hsplit, ← sub_sub, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- **The spectral density of the long slab.** As `L → ∞` the total coupling of the phonons up to
the frequency `ω` tends to `∫₀^ω J(Ω) dΩ` with `J = density`, uniformly in the number of modes `N`
that reaches `ω`. -/
theorem tendsto_cumulativeWeight [IsProbabilityMeasure μ] (ℏ : ℝ) {ω : ℝ} (hω : 0 < ω) {ε : ℝ}
    (hε : 0 < ε) : ∃ L₀ : ℝ, ∀ L (hL : 0 < L), L₀ < L → ∀ N : ℕ,
      ω * L / (2 * Real.pi * S.u) ≤ N →
        |cumulativeWeight (S.bath μ hL N) ℏ ω - ∫ Ω in (0 : ℝ)..ω, S.density μ ℏ Ω| < ε := by
  have hpi := Real.pi_pos
  have hu := S.u_pos
  have hc : Continuous (S.density μ ℏ) := by
    have h1 : Continuous fun ω => charFun μ (ω / S.u) :=
      continuous_charFun.comp (continuous_id.div_const _)
    unfold density
    fun_prop
  obtain ⟨δ₀, hδ₀, h⟩ := abs_riemann_sub_le hc hω hε
  refine ⟨2 * Real.pi * S.u / δ₀, fun L hL hL₀ N hN => ?_⟩
  rw [S.cumulativeWeight_eq μ hL hN]
  refine h _ (by positivity) ?_
  rw [div_lt_iff₀ hδ₀] at hL₀
  rw [div_lt_iff₀ hL]
  linarith

/-- **The white-noise approximation and its error.** The symmetrized noise
`π J(ω) coth (β ℏ ω/2)` of the long slab is the constant `D²/(β ρ A u³)`, with `1/β = k_B T`, up to
the relative error `σ² ω²/u² + (β ℏ ω/2)²/3`. Both a high temperature and a confinement much
narrower than the wavelength are needed. -/
theorem abs_noise_ratio_sub_one_le [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {β ω : ℝ}
    (hℏ : 0 < ℏ) (hβ : 0 < β) (hω : 0 < ω) (hD : S.D ≠ 0) :
    |Real.pi * S.density μ ℏ ω * (Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2)) /
        (S.D ^ 2 / (β * S.ρ * S.A * S.u ^ 3)) - 1| ≤
      Var[id; μ] * (ω / S.u) ^ 2 + (β * ℏ * ω / 2) ^ 2 / 3 := by
  have hx : 0 < β * ℏ * ω / 2 := by positivity
  obtain ⟨h1, h2⟩ := GrapheneNoiseFormula.mul_coth_bounds hx
  obtain ⟨h3, h4⟩ := one_sub_norm_sq_charFun_le μ hμ (ω / S.u)
  have hs : Real.sinh (β * ℏ * ω / 2) ≠ 0 := (Real.sinh_pos_iff.2 hx).ne'
  have hpi := Real.pi_pos
  have hu := S.u_pos
  have hρ := S.ρ_pos
  have hA := S.A_pos
  have e : Real.pi * S.density μ ℏ ω * (Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2)) /
      (S.D ^ 2 / (β * S.ρ * S.A * S.u ^ 3)) = ‖charFun μ (ω / S.u)‖ ^ 2 *
        (β * ℏ * ω / 2 * Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2)) := by
    rw [density]
    field_simp
  rw [e]
  have hf0 : 0 ≤ ‖charFun μ (ω / S.u)‖ ^ 2 := by positivity
  generalize ‖charFun μ (ω / S.u)‖ ^ 2 = f at *
  generalize β * ℏ * ω / 2 * Real.cosh (β * ℏ * ω / 2) / Real.sinh (β * ℏ * ω / 2) = c at *
  have hV : 0 ≤ Var[id; μ] * (ω / S.u) ^ 2 := by linarith
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hf0 (sub_nonneg.2 h1), mul_nonneg h3 (by linarith : 0 ≤ c)]

end Slab

end SKEFTHawking.PhononBath
