import SKEFTHawking.QuantumCrooks.NoisyWork
import SKEFTHawking.Detection.RelativeEntropyTest

/-!
# Dissipated work and the distinguishability of records that satisfy the Crooks relation

`P_F` is the forward law of a record and `P_R` the reverse law of the same record, with the work of
the reverse run counted with the opposite sign. If `dP_F / dP_R = exp (β (W - ΔF))`, then

  `β (⟨W⟩ - ΔF) = klDiv P_F P_R ≥ klDiv (map g P_F) (map g P_R)`

for every measurable statistic `g` of the record. `β` times the dissipated work therefore limits how
well any test tells a forward run from a reversed one.

* `dissipation_eq_klDiv`, `dissipation_ge_klDiv_map`, `reverse_binary_le`, `reverse_miss_ge`: any
  measurable record space.
* `finite_dissipation_eq_klDiv`, `finite_dissipation_ge_klDiv_map`, `finite_reverse_binary_le`,
  `finite_reverse_miss_ge`: the grouped work laws of the finite Gibbs two-point measurement, at
  every real `β`, from `Noisy.crooks_shifted_of_unitary`.
* `quench_dissipation`, `quench_klDiv`, `quench_dissipation_gt`, `quench_control`: a sudden change
  of a two-level splitting from `0` to `Δ` has `β (⟨W⟩ - ΔF) = log cosh (β Δ / 2)`.
* `Noisy.noisy_dissipation_eq_klDiv`, `Noisy.noisy_reverse_binary_le`,
  `Noisy.noisy_reverse_miss_ge`: the same relations for a trace-preserving channel for which the
  diagonal of `Φ(1)` is one. There `W` includes heat, and the reversed run is the protocol with the
  adjoint family. `Noisy.depolarizing_quench_klDiv_pos` and `Noisy.depolarizing_quench_control` are
  instances with noise. `Noisy.depolarizing_quench_klDiv_pos_iff` says exactly when the relative
  entropy of that quench is positive.
* `klDiv_eq_dissipation_add_mass`, `Noisy.klDiv_eq_dissipation_add_efficacy`: for any
  trace-preserving channel the reversed weights have total mass `g`, which need not be one. Then
  `klDiv P_F P_R = β (⟨W⟩ - ΔF) + g - 1`; Mathlib's `klDiv` of finite measures includes this mass
  term. `Noisy.ampDamp_klDiv` is full amplitude damping, with `g ≠ 1`.

These are standard consequences of the Crooks relation and of data processing. No novelty is
claimed.
-/

noncomputable section

namespace SKEFTHawking.QuantumCrooks

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

section General

variable {Ω : Type*} [MeasurableSpace Ω] {P_F P_R : Measure Ω} [IsProbabilityMeasure P_F]
  [IsProbabilityMeasure P_R] {W : Ω → ℝ} {β ΔF : ℝ}

/-- **`β` times the dissipated work is a relative entropy.** The Crooks relation is the hypothesis
`h`. The divergence is finite and equals `β (⟨W⟩ - ΔF)`, which is therefore nonnegative. -/
theorem dissipation_eq_klDiv (hW : Measurable W) (hint : Integrable W P_F)
    (h : P_F = P_R.withDensity fun ω => ENNReal.ofReal (Real.exp (β * (W ω - ΔF)))) :
    klDiv P_F P_R ≠ ∞ ∧ β * (∫ ω, W ω ∂P_F - ΔF) = (klDiv P_F P_R).toReal := by
  have hac : P_F ≪ P_R := h ▸ withDensity_absolutelyContinuous _ _
  have hd : P_F.rnDeriv P_R =ᵐ[P_R] fun ω => ENNReal.ofReal (Real.exp (β * (W ω - ΔF))) := by
    conv_lhs => rw [h]
    exact Measure.rnDeriv_withDensity _ (by fun_prop)
  have hllr : llr P_F P_R =ᵐ[P_F] fun ω => β * (W ω - ΔF) := by
    filter_upwards [hac.ae_le hd] with ω hω
    rw [llr, hω, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hi : Integrable (fun ω => β * (W ω - ΔF)) P_F :=
    (hint.sub (integrable_const _)).const_mul _
  refine ⟨klDiv_ne_top hac ((integrable_congr hllr).2 hi), ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ]), integral_congr_ae hllr,
    integral_const_mul, integral_sub hint (integrable_const _)]
  simp

/-- **For every statistic of the record the divergence is at most `β` times the dissipated work.**
The divergence between the two laws of `g` is finite and at most `β (⟨W⟩ - ΔF)`. -/
theorem dissipation_ge_klDiv_map {Y : Type*} [MeasurableSpace Y] {g : Ω → Y} (hg : Measurable g)
    (hW : Measurable W) (hint : Integrable W P_F)
    (h : P_F = P_R.withDensity fun ω => ENNReal.ofReal (Real.exp (β * (W ω - ΔF)))) :
    klDiv (P_F.map g) (P_R.map g) ≠ ∞ ∧
      (klDiv (P_F.map g) (P_R.map g)).toReal ≤ β * (∫ ω, W ω ∂P_F - ΔF) := by
  obtain ⟨h1, h2⟩ := dissipation_eq_klDiv hW hint h
  have hle := klDiv_map_le P_F P_R hg
  exact ⟨ne_top_of_le_ne_top h1 hle, h2 ▸ ENNReal.toReal_mono h1 hle⟩

/-- **Dissipation limits every test of the direction, binary form.** The test `δ` reads the record
and answers `true` for "reversed". With `α` the probability that a forward run is called reversed
and `b` the probability that a reversed run is called forward,
`α log (α / (1 - b)) + (1 - α) log ((1 - α) / b) ≤ β (⟨W⟩ - ΔF)`. -/
theorem reverse_binary_le (hW : Measurable W) (hint : Integrable W P_F)
    (h : P_F = P_R.withDensity fun ω => ENNReal.ofReal (Real.exp (β * (W ω - ΔF))))
    (δ : Kernel Ω Bool) [IsMarkovKernel δ] :
    (δ ∘ₘ P_F).real {true} *
        Real.log ((δ ∘ₘ P_F).real {true} / (1 - (δ ∘ₘ P_R).real {false})) +
      (1 - (δ ∘ₘ P_F).real {true}) *
        Real.log ((1 - (δ ∘ₘ P_F).real {true}) / (δ ∘ₘ P_R).real {false}) ≤
      β * (∫ ω, W ω ∂P_F - ΔF) := by
  obtain ⟨h1, h2⟩ := dissipation_eq_klDiv hW hint h
  rw [h2]
  exact Detection.binary_le_of_klDiv_le δ le_rfl h1

/-- **Dissipation limits every test of the direction.** A test that calls a forward run reversed
with probability `α < 1` calls a reversed run forward with probability at least
`exp (-(β (⟨W⟩ - ΔF) + h(α)) / (1 - α))`, with `h` the binary entropy in nats. The bound on the
other error in terms of this one needs the dissipated work of the reverse protocol. -/
theorem reverse_miss_ge (hW : Measurable W) (hint : Integrable W P_F)
    (h : P_F = P_R.withDensity fun ω => ENNReal.ofReal (Real.exp (β * (W ω - ΔF))))
    (δ : Kernel Ω Bool) [IsMarkovKernel δ] (hα : (δ ∘ₘ P_F).real {true} < 1) :
    Real.exp (-(β * (∫ ω, W ω ∂P_F - ΔF) + Real.binEntropy ((δ ∘ₘ P_F).real {true})) /
      (1 - (δ ∘ₘ P_F).real {true})) ≤ (δ ∘ₘ P_R).real {false} := by
  obtain ⟨h1, h2⟩ := dissipation_eq_klDiv hW hint h
  rw [h2]
  exact Detection.miss_ge_of_klDiv δ h1 hα

omit [IsProbabilityMeasure P_R] in
/-- **The identity for a reference measure of any finite mass.** If `P_R` is a finite measure and
not necessarily a probability measure, the divergence is finite and equals
`β (⟨W⟩ - ΔF) + P_R(Ω) - 1`. The last two terms come from the definition of the divergence between
measures of different mass. For `P_R(Ω) = 1` this is `dissipation_eq_klDiv`. -/
theorem klDiv_eq_dissipation_add_mass [IsFiniteMeasure P_R] (hW : Measurable W)
    (hint : Integrable W P_F)
    (h : P_F = P_R.withDensity fun ω => ENNReal.ofReal (Real.exp (β * (W ω - ΔF)))) :
    klDiv P_F P_R ≠ ∞ ∧
      (klDiv P_F P_R).toReal = β * (∫ ω, W ω ∂P_F - ΔF) + P_R.real Set.univ - 1 := by
  have hac : P_F ≪ P_R := h ▸ withDensity_absolutelyContinuous _ _
  have hd : P_F.rnDeriv P_R =ᵐ[P_R] fun ω => ENNReal.ofReal (Real.exp (β * (W ω - ΔF))) := by
    conv_lhs => rw [h]
    exact Measure.rnDeriv_withDensity _ (by fun_prop)
  have hllr : llr P_F P_R =ᵐ[P_F] fun ω => β * (W ω - ΔF) := by
    filter_upwards [hac.ae_le hd] with ω hω
    rw [llr, hω, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hi : Integrable (llr P_F P_R) P_F :=
    (integrable_congr hllr).2 ((hint.sub (integrable_const _)).const_mul _)
  refine ⟨klDiv_ne_top hac hi, ?_⟩
  rw [toReal_klDiv hac hi, integral_congr_ae hllr, integral_const_mul,
    integral_sub hint (integrable_const _)]
  simp

end General

namespace FiniteTPM

/-- The measure on work values with mass `p W` at each `W` in the finite set `S`. -/
def finsetLaw (S : Finset ℝ) (p : ℝ → ℝ) : Measure ℝ :=
  Measure.sum fun W : S => ENNReal.ofReal (p W) • Measure.dirac (W : ℝ)

theorem finsetLaw_isProbabilityMeasure {S : Finset ℝ} {p : ℝ → ℝ} (hp : ∀ W, 0 ≤ p W)
    (h1 : ∑ W ∈ S, p W = 1) : IsProbabilityMeasure (finsetLaw S p) := by
  constructor
  rw [finsetLaw, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun W _ => hp _, Finset.sum_coe_sort S p, h1,
    ENNReal.ofReal_one]

theorem integrable_finsetLaw (S : Finset ℝ) (p f : ℝ → ℝ) : Integrable f (finsetLaw S p) := by
  rw [finsetLaw, Measure.sum_fintype, integrable_finsetSum_measure]
  exact fun W _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem integral_finsetLaw {S : Finset ℝ} {p : ℝ → ℝ} (hp : ∀ W, 0 ≤ p W) (f : ℝ → ℝ) :
    ∫ W, f W ∂finsetLaw S p = ∑ W ∈ S, p W * f W := by
  rw [finsetLaw, Measure.sum_fintype, integral_finsetSum_measure fun W _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  exact Finset.sum_coe_sort S fun W => p W * f W

/-- The mass of a single work value. -/
theorem finsetLaw_real_singleton {S : Finset ℝ} {p : ℝ → ℝ} (hp : ∀ W, 0 ≤ p W) {W : ℝ}
    (hW : W ∈ S) : (finsetLaw S p).real {W} = p W := by
  have h := integral_finsetLaw (S := S) hp (({W} : Set ℝ).indicator 1)
  rw [integral_indicator_one (measurableSet_singleton W)] at h
  rw [h, Finset.sum_eq_single_of_mem W hW fun V _ hV => by simp [hV]]
  simp

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable (U : Matrix.unitaryGroup n ℂ) (E₀ E₁ : n → ℝ) (β : ℝ)

/-- The forward work law as a measure. -/
def forwardLaw : Measure ℝ := finsetLaw (gaps E₀ E₁) (forward U E₀ E₁ β).P

/-- The reverse work law as a measure, with the work counted with the opposite sign. -/
def reverseLaw : Measure ℝ := finsetLaw (gaps E₀ E₁) fun W => (reverse U E₀ E₁ β).P (-W)

instance : IsProbabilityMeasure (forwardLaw U E₀ E₁ β) :=
  finsetLaw_isProbabilityMeasure (forward U E₀ E₁ β).nonneg (sum_forward U E₀ E₁ β)

instance : IsProbabilityMeasure (reverseLaw U E₀ E₁ β) := by
  refine finsetLaw_isProbabilityMeasure (fun W => (reverse U E₀ E₁ β).nonneg _) ?_
  rw [← sum_reverse U E₀ E₁ β]
  refine Finset.sum_bij (fun W _ => -W) ?_ (fun _ _ _ _ h => neg_inj.1 h) ?_ fun _ _ => rfl
  · intro W hW
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hW
    exact Finset.mem_image.2 ⟨p.swap, Finset.mem_univ _, by simp⟩
  · intro W hW
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hW
    exact ⟨E₁ p.1 - E₀ p.2, Finset.mem_image.2 ⟨p.swap, Finset.mem_univ _, by simp⟩, by ring⟩

/-- The grouped Crooks law as a density between the two measures, at every real `β`. -/
theorem forwardLaw_eq_withDensity :
    forwardLaw U E₀ E₁ β = (reverseLaw U E₀ E₁ β).withDensity fun W =>
      ENNReal.ofReal (Real.exp (β * (W - deltaF E₀ E₁ β))) := by
  rw [forwardLaw, reverseLaw, finsetLaw, finsetLaw, withDensity_sum]
  congr 1
  funext W
  rw [withDensity_smul_measure, dirac_withDensity, smul_smul,
    Noisy.crooks_shifted_of_unitary E₀ E₁ β U, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- **`β` times the dissipated work of the finite Gibbs protocol.** With `⟨W⟩ = ∑ P_F(W) W`,
`β (⟨W⟩ - ΔF)` is the relative entropy of the forward work law from the reverse one. At `β = 0` both
sides are zero. -/
theorem finite_dissipation_eq_klDiv :
    klDiv (forwardLaw U E₀ E₁ β) (reverseLaw U E₀ E₁ β) ≠ ∞ ∧
      β * (∑ W ∈ gaps E₀ E₁, (forward U E₀ E₁ β).P W * W - deltaF E₀ E₁ β) =
        (klDiv (forwardLaw U E₀ E₁ β) (reverseLaw U E₀ E₁ β)).toReal := by
  rw [← integral_finsetLaw (forward U E₀ E₁ β).nonneg fun W => W]
  exact dissipation_eq_klDiv measurable_id (integrable_finsetLaw _ _ _)
    (forwardLaw_eq_withDensity U E₀ E₁ β)

/-- **Any statistic of the work** distinguishes the two directions by at most `β` times the
dissipated work, measured by the relative entropy. -/
theorem finite_dissipation_ge_klDiv_map {Y : Type*} [MeasurableSpace Y] {g : ℝ → Y}
    (hg : Measurable g) :
    klDiv ((forwardLaw U E₀ E₁ β).map g) ((reverseLaw U E₀ E₁ β).map g) ≠ ∞ ∧
      (klDiv ((forwardLaw U E₀ E₁ β).map g) ((reverseLaw U E₀ E₁ β).map g)).toReal ≤
        β * (∑ W ∈ gaps E₀ E₁, (forward U E₀ E₁ β).P W * W - deltaF E₀ E₁ β) := by
  rw [← integral_finsetLaw (forward U E₀ E₁ β).nonneg fun W => W]
  exact dissipation_ge_klDiv_map hg measurable_id (integrable_finsetLaw _ _ _)
    (forwardLaw_eq_withDensity U E₀ E₁ β)

/-- `reverse_binary_le` for the finite Gibbs protocol: every test `δ` of the work value, with `true`
for "reversed". -/
theorem finite_reverse_binary_le (δ : Kernel ℝ Bool) [IsMarkovKernel δ] :
    (δ ∘ₘ forwardLaw U E₀ E₁ β).real {true} *
        Real.log ((δ ∘ₘ forwardLaw U E₀ E₁ β).real {true} /
          (1 - (δ ∘ₘ reverseLaw U E₀ E₁ β).real {false})) +
      (1 - (δ ∘ₘ forwardLaw U E₀ E₁ β).real {true}) *
        Real.log ((1 - (δ ∘ₘ forwardLaw U E₀ E₁ β).real {true}) /
          (δ ∘ₘ reverseLaw U E₀ E₁ β).real {false}) ≤
      β * (∑ W ∈ gaps E₀ E₁, (forward U E₀ E₁ β).P W * W - deltaF E₀ E₁ β) := by
  rw [← integral_finsetLaw (forward U E₀ E₁ β).nonneg fun W => W]
  exact reverse_binary_le (P_F := forwardLaw U E₀ E₁ β) measurable_id (integrable_finsetLaw _ _ _)
    (forwardLaw_eq_withDensity U E₀ E₁ β) δ

/-- **Dissipated work limits every test of the direction of the finite Gibbs protocol.** A test that
calls a forward run reversed with probability `α < 1` calls a reversed run forward with probability
at least `exp (-(β (⟨W⟩ - ΔF) + h(α)) / (1 - α))`. -/
theorem finite_reverse_miss_ge (δ : Kernel ℝ Bool) [IsMarkovKernel δ]
    (hα : (δ ∘ₘ forwardLaw U E₀ E₁ β).real {true} < 1) :
    Real.exp (-(β * (∑ W ∈ gaps E₀ E₁, (forward U E₀ E₁ β).P W * W - deltaF E₀ E₁ β) +
        Real.binEntropy ((δ ∘ₘ forwardLaw U E₀ E₁ β).real {true})) /
      (1 - (δ ∘ₘ forwardLaw U E₀ E₁ β).real {true})) ≤
        (δ ∘ₘ reverseLaw U E₀ E₁ β).real {false} := by
  rw [← integral_finsetLaw (forward U E₀ E₁ β).nonneg fun W => W]
  exact reverse_miss_ge (P_F := forwardLaw U E₀ E₁ β) measurable_id (integrable_finsetLaw _ _ _)
    (forwardLaw_eq_withDensity U E₀ E₁ β) δ hα

/-! ## A sudden change of a two-level splitting -/

/-- The average of the grouped work is the average over the pairs of outcomes. -/
theorem sum_forward_mul : ∑ W ∈ gaps E₀ E₁, (forward U E₀ E₁ β).P W * W =
    ∑ i, ∑ f, joint U E₀ β i f * (E₁ f - E₀ i) := by
  simp only [forward, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hm : E₁ f - E₀ i ∈ gaps E₀ E₁ := Finset.mem_image.mpr ⟨(i, f), Finset.mem_univ _, rfl⟩
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left hm]

/-- The two Gibbs weights of levels `0` and `Δ`. -/
theorem gibbsWeights_zero_gap (Δ : ℝ) :
    FinitePositiveKernel.GibbsReset.gibbsWeights ![0, Δ] β 0 = (1 + Real.exp (-β * Δ))⁻¹ ∧
      FinitePositiveKernel.GibbsReset.gibbsWeights ![0, Δ] β 1 =
        (1 + Real.exp (-β * Δ))⁻¹ * Real.exp (-β * Δ) := by
  have hZ : Z ![0, Δ] β = 1 + Real.exp (-β * Δ) := by
    rw [Noisy.Z_eq_sum, Fin.sum_univ_two]; simp
  constructor
  · change (Z ![0, Δ] β)⁻¹ * Real.exp (-β * 0) = _
    rw [hZ]; simp
  · change (Z ![0, Δ] β)⁻¹ * Real.exp (-β * Δ) = _
    rw [hZ]

/-- **Dissipated work of a sudden two-level change.** With `U = 1`, initial levels `0, 0` and final
levels `0, Δ`, `β (⟨W⟩ - ΔF) = log cosh (β Δ / 2)` at every real `β` and `Δ`. -/
theorem quench_dissipation (Δ : ℝ) :
    β * (∑ W ∈ gaps ![0, 0] ![0, Δ], (forward (1 : Matrix.unitaryGroup (Fin 2) ℂ)
      ![0, 0] ![0, Δ] β).P W * W - deltaF ![0, 0] ![0, Δ] β) =
        Real.log (Real.cosh (β * Δ / 2)) := by
  have hZ0 : Z (![0, 0] : Fin 2 → ℝ) β = 2 := by
    rw [Noisy.Z_eq_sum, Fin.sum_univ_two]; norm_num
  have hZ1 : Z ![0, Δ] β = 1 + Real.exp (-β * Δ) := by
    rw [Noisy.Z_eq_sum, Fin.sum_univ_two]; simp
  have hw := (gibbsWeights_zero_gap β 0).2
  have hW : ∑ W ∈ gaps ![0, 0] ![0, Δ], (forward (1 : Matrix.unitaryGroup (Fin 2) ℂ)
      ![0, 0] ![0, Δ] β).P W * W = Δ / 2 := by
    rw [sum_forward_mul]
    norm_num [joint, transition, Fin.sum_univ_two, hw]
    ring
  have hc : Real.cosh (β * Δ / 2) =
      Real.exp (β * Δ / 2) * (1 + Real.exp (-β * Δ)) / 2 := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
    congr 3; ring
  have hp : 0 < 1 + Real.exp (-β * Δ) := by positivity
  rw [hW, hc, Real.log_div (by positivity) two_ne_zero,
    Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, deltaF, hZ0, hZ1]
  rcases eq_or_ne β 0 with rfl | hβ
  · norm_num
  · field_simp
    ring

/-- `log cosh (β Δ / 2)` is positive when `β Δ ≠ 0`. -/
theorem log_cosh_half_pos {Δ : ℝ} (h : β * Δ ≠ 0) : 0 < Real.log (Real.cosh (β * Δ / 2)) :=
  Real.log_pos (Real.one_lt_cosh.2 (div_ne_zero h two_ne_zero))

/-- **The sudden change dissipates unless `β Δ = 0`.** -/
theorem quench_dissipation_pos_iff (Δ : ℝ) :
    0 < β * (∑ W ∈ gaps ![0, 0] ![0, Δ], (forward (1 : Matrix.unitaryGroup (Fin 2) ℂ)
      ![0, 0] ![0, Δ] β).P W * W - deltaF ![0, 0] ![0, Δ] β) ↔ β * Δ ≠ 0 := by
  rw [quench_dissipation]
  exact ⟨fun h h0 => by simp [h0] at h, log_cosh_half_pos β⟩

/-- The relative entropy of the two work laws of the sudden change is `log cosh (β Δ / 2)`. -/
theorem quench_klDiv (Δ : ℝ) :
    (klDiv (forwardLaw (1 : Matrix.unitaryGroup (Fin 2) ℂ) ![0, 0] ![0, Δ] β)
      (reverseLaw 1 ![0, 0] ![0, Δ] β)).toReal = Real.log (Real.cosh (β * Δ / 2)) := by
  rw [← (finite_dissipation_eq_klDiv _ _ _ _).2, quench_dissipation]

/-- **The dissipated work is positive.** At `β = 1` and `Δ = 1` the sudden change has
`β (⟨W⟩ - ΔF) = log cosh (1 / 2) > 0.12`. -/
theorem quench_dissipation_gt :
    0.12 < (1 : ℝ) * (∑ W ∈ gaps ![0, 0] ![0, 1], (forward (1 : Matrix.unitaryGroup (Fin 2) ℂ)
      ![0, 0] ![0, 1] 1).P W * W - deltaF ![0, 0] ![0, 1] 1) := by
  rw [quench_dissipation, Real.lt_log_iff_exp_lt (Real.cosh_pos _)]
  have h1 := Real.exp_bound' (x := 0.12) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  have h2 := Real.sum_le_exp_of_nonneg (x := 1 / 2) (by norm_num) 6
  have h3 := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2 h3
  have h4 : (0.6065 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    norm_num at h3 ⊢
    linarith
  rw [Real.cosh_eq, show (1 : ℝ) * 1 / 2 = 1 / 2 by norm_num]
  norm_num at h4 ⊢
  linarith

/-- **The test hypothesis is not vacuous.** For the sudden change at `β = 1`, `Δ = 1`, the test that
answers "reversed" when the work is zero calls a forward run reversed with probability `1/2` and a
reversed run forward with probability `b = 1 / (1 + e)`. With these values the left side of
`finite_reverse_binary_le` is `log cosh (1 / 2)`, which is the right side by `quench_dissipation`,
so the binary bound is attained. -/
theorem quench_control : (∃ (g : ℝ → Bool) (hg : Measurable g),
    (Kernel.deterministic g hg ∘ₘ forwardLaw (1 : Matrix.unitaryGroup (Fin 2) ℂ)
      ![0, 0] ![0, 1] 1).real {true} = 1 / 2 ∧
    (Kernel.deterministic g hg ∘ₘ reverseLaw (1 : Matrix.unitaryGroup (Fin 2) ℂ)
      ![0, 0] ![0, 1] 1).real {false} = 1 / (1 + Real.exp 1)) ∧
    1 / 2 * Real.log (1 / 2 / (1 - 1 / (1 + Real.exp 1))) +
      (1 - 1 / 2) * Real.log ((1 - 1 / 2) / (1 / (1 + Real.exp 1))) =
        Real.log (Real.cosh (1 / 2)) := by
  have hc : Real.cosh (1 / 2) ^ 2 = (1 + Real.exp 1) ^ 2 / (4 * Real.exp 1) := by
    have e2 : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have hp := Real.exp_pos (1 / 2)
    rw [Real.cosh_eq, Real.exp_neg, e2]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  swap
  · have h0 := Real.exp_pos 1
    have hl := congrArg Real.log hc
    have e1 : (1 / 2 / (1 - 1 / (1 + Real.exp 1)) : ℝ) = (1 + Real.exp 1) / (2 * Real.exp 1) := by
      have : 1 - 1 / (1 + Real.exp 1) = Real.exp 1 / (1 + Real.exp 1) := by field_simp; ring
      rw [this]; field_simp
    have e2 : ((1 - 1 / 2) / (1 / (1 + Real.exp 1)) : ℝ) = (1 + Real.exp 1) / 2 := by
      field_simp; norm_num
    have e3 : (1 + Real.exp 1) ^ 2 / (4 * Real.exp 1) =
        (1 + Real.exp 1) / (2 * Real.exp 1) * ((1 + Real.exp 1) / 2) := by field_simp; norm_num
    rw [Real.log_pow, e3, Real.log_mul (by positivity) (by positivity)] at hl
    push_cast at hl
    rw [e1, e2]
    linarith
  obtain ⟨g, hg, hr⟩ := Detection.exists_regionTest (measurableSet_singleton (0 : ℝ))
  have hm : (0 : ℝ) ∈ gaps (![0, 0] : Fin 2 → ℝ) ![0, 1] :=
    Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, by simp⟩
  have hw := (gibbsWeights_zero_gap 1 0).1
  have hw' := (gibbsWeights_zero_gap 1 1).1
  refine ⟨g, hg, ?_, ?_⟩
  · rw [Measure.deterministic_comp_eq_map, (hr _).1, forwardLaw,
      finsetLaw_real_singleton (forward _ _ _ _).nonneg hm]
    norm_num [forward, joint, transition, Fin.sum_univ_two, hw]
  · rw [Measure.deterministic_comp_eq_map, (hr _).2,
      probReal_compl_eq_one_sub (measurableSet_singleton _), reverseLaw,
      finsetLaw_real_singleton (fun _ => (reverse _ _ _ _).nonneg _) hm]
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have h0 := Real.exp_pos 1
    have h1 := Real.exp_pos (-1)
    have hP : (reverse (1 : Matrix.unitaryGroup (Fin 2) ℂ) ![0, 0] ![0, 1] 1).P (-0) =
        (1 + Real.exp (-1))⁻¹ := by
      norm_num [reverse, forward, joint, transition, Fin.sum_univ_two, hw']
    rw [hP]
    field_simp
    linear_combination he

/-! ## Channels for which the diagonal of `Φ(1)` is one

`W` is now the total change of the measured energy, heat included (see `NoisyWork`), so
`β (⟨W⟩ - ΔF)` is not the dissipated work alone. "Reversed run" means the two-measurement protocol
with the adjoint family `Kₖᴴ`, started from the Gibbs state at the final energies. It is a formal
reversal and need not be the time reversal of the physical noise. -/

namespace Noisy

open QuantumNetwork

variable {m : ℕ} (K : Fin m → Matrix n n ℂ)

/-- A sum over the grouped values of `W` is a sum over the pairs of outcomes. -/
theorem sum_gaps_forward_mul (φ : ℝ → ℝ) :
    ∑ W ∈ gaps E₀ E₁, (forward K E₀ E₁ β).P W * φ W =
      ∑ i, ∑ f, joint K E₀ β i f * φ (E₁ f - E₀ i) := by
  simp only [forward, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hm : E₁ f - E₀ i ∈ gaps E₀ E₁ := Finset.mem_image.mpr ⟨(i, f), Finset.mem_univ _, rfl⟩
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left hm]

/-- The grouped backward weights sum to `g = tr[ρ₁ Φ(1)]`, for every family `K`. -/
theorem sum_gaps_backward :
    ∑ W ∈ gaps E₀ E₁, (forward (adjointKraus K) E₁ E₀ β).P (-W) = efficacy K E₁ β := by
  have h := sum_gaps_forward_mul E₁ E₀ β (adjointKraus K) fun _ => 1
  simp only [mul_one] at h
  rw [← sum_joint_adjoint, ← h]
  refine Finset.sum_bij (fun W _ => -W) ?_ (fun _ _ _ _ h => neg_inj.1 h) ?_ fun _ _ => rfl
  · intro W hW
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hW
    exact Finset.mem_image.2 ⟨p.swap, Finset.mem_univ _, by simp⟩
  · intro W hW
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hW
    exact ⟨E₁ p.1 - E₀ p.2, Finset.mem_image.2 ⟨p.swap, Finset.mem_univ _, by simp⟩, by ring⟩

/-- The forward law of `W` for the channel with Kraus operators `K`, as a measure. -/
def forwardLaw : Measure ℝ := finsetLaw (gaps E₀ E₁) (forward K E₀ E₁ β).P

/-- The backward weights of `W` as a measure, with `W` counted with the opposite sign. They belong
to the adjoint family started from the Gibbs weights at the final energies. The total mass is `g`
(`sum_gaps_backward`), so this is a probability law when the diagonal of `Φ(1)` is one
(`isProbabilityMeasure_backwardLaw`). -/
def backwardLaw : Measure ℝ :=
  finsetLaw (gaps E₀ E₁) fun W => (forward (adjointKraus K) E₁ E₀ β).P (-W)

/-- One unitary Kraus operator gives the forward and reverse work laws of the unitary protocol. -/
theorem laws_unitaryFamily (U : Matrix.unitaryGroup n ℂ) :
    forwardLaw E₀ E₁ β (unitaryFamily U) = FiniteTPM.forwardLaw U E₀ E₁ β ∧
      backwardLaw E₀ E₁ β (unitaryFamily U) = reverseLaw U E₀ E₁ β := by
  constructor
  · simp only [forwardLaw, FiniteTPM.forwardLaw, forward, FiniteTPM.forward, joint_unitaryFamily]
  · simp only [backwardLaw, reverseLaw, reverse, adjointKraus_unitaryFamily, forward,
      FiniteTPM.forward, joint_unitaryFamily]

variable {K}

/-- The forward law is a probability law for every trace-preserving channel. -/
theorem isProbabilityMeasure_forwardLaw (hK : IsKrausChannel K) :
    IsProbabilityMeasure (forwardLaw E₀ E₁ β K) := by
  refine finsetLaw_isProbabilityMeasure (forward K E₀ E₁ β).nonneg ?_
  have h := sum_gaps_forward_mul E₀ E₁ β K fun _ => 1
  simpa only [mul_one, sum_joint E₀ β hK] using h

/-- The backward weights are a probability law when the diagonal of `Φ(1)` is one. -/
theorem isProbabilityMeasure_backwardLaw (h : ∀ f, krausMap K 1 f f = 1) :
    IsProbabilityMeasure (backwardLaw E₀ E₁ β K) :=
  finsetLaw_isProbabilityMeasure (fun _ => (forward (adjointKraus K) E₁ E₀ β).nonneg _)
    ((sum_gaps_backward E₀ E₁ β K).trans (efficacy_eq_one_of_diag E₁ β h))

variable (K)

/-- The grouped pair relation as a density between the two measures, for every family `K` and every
real `β`. -/
theorem forwardLaw_eq_withDensity :
    forwardLaw E₀ E₁ β K = (backwardLaw E₀ E₁ β K).withDensity fun W =>
      ENNReal.ofReal (Real.exp (β * (W - deltaF E₀ E₁ β))) := by
  rw [forwardLaw, backwardLaw, finsetLaw, finsetLaw, withDensity_sum]
  congr 1
  funext W
  rw [withDensity_smul_measure, dirac_withDensity, smul_smul, crooks_shifted K E₀ E₁ β,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- The mean of the forward law is the average change of the measured energy. -/
theorem integral_forwardLaw : ∫ W, W ∂forwardLaw E₀ E₁ β K = average K E₀ E₁ β :=
  (integral_finsetLaw (forward K E₀ E₁ β).nonneg fun W => W).trans
    (sum_gaps_forward_mul E₀ E₁ β K fun W => W)

variable {K}

/-- **`β (⟨W⟩ - ΔF)` is a relative entropy for a noisy channel too.** For a trace-preserving channel
for which the diagonal of `Φ(1)` is one, it is the relative entropy of the forward law from the
backward one, at every real `β`. `W` includes any heat exchanged by the noise. -/
theorem noisy_dissipation_eq_klDiv (hK : IsKrausChannel K) (h : ∀ f, krausMap K 1 f f = 1) :
    klDiv (forwardLaw E₀ E₁ β K) (backwardLaw E₀ E₁ β K) ≠ ∞ ∧
      β * (average K E₀ E₁ β - deltaF E₀ E₁ β) =
        (klDiv (forwardLaw E₀ E₁ β K) (backwardLaw E₀ E₁ β K)).toReal := by
  have := isProbabilityMeasure_forwardLaw E₀ E₁ β hK
  have := isProbabilityMeasure_backwardLaw E₀ E₁ β h
  rw [← integral_forwardLaw]
  exact dissipation_eq_klDiv measurable_id (integrable_finsetLaw _ _ _)
    (forwardLaw_eq_withDensity E₀ E₁ β K)

/-- `reverse_binary_le` for a noisy channel for which the diagonal of `Φ(1)` is one: every test `δ`
of the value of `W`, with `true` for "reversed". -/
theorem noisy_reverse_binary_le (hK : IsKrausChannel K) (h : ∀ f, krausMap K 1 f f = 1)
    (δ : Kernel ℝ Bool) [IsMarkovKernel δ] :
    (δ ∘ₘ forwardLaw E₀ E₁ β K).real {true} *
        Real.log ((δ ∘ₘ forwardLaw E₀ E₁ β K).real {true} /
          (1 - (δ ∘ₘ backwardLaw E₀ E₁ β K).real {false})) +
      (1 - (δ ∘ₘ forwardLaw E₀ E₁ β K).real {true}) *
        Real.log ((1 - (δ ∘ₘ forwardLaw E₀ E₁ β K).real {true}) /
          (δ ∘ₘ backwardLaw E₀ E₁ β K).real {false}) ≤
      β * (average K E₀ E₁ β - deltaF E₀ E₁ β) := by
  have := isProbabilityMeasure_forwardLaw E₀ E₁ β hK
  have := isProbabilityMeasure_backwardLaw E₀ E₁ β h
  rw [← integral_forwardLaw]
  exact reverse_binary_le (P_F := forwardLaw E₀ E₁ β K) measurable_id (integrable_finsetLaw _ _ _)
    (forwardLaw_eq_withDensity E₀ E₁ β K) δ

/-- **Limit on every test of the direction of a noisy protocol.** For a trace-preserving channel for
which the diagonal of `Φ(1)` is one, a test that calls a forward run reversed with probability
`α < 1` calls a reversed run forward with probability at least
`exp (-(β (⟨W⟩ - ΔF) + h(α)) / (1 - α))`. -/
theorem noisy_reverse_miss_ge (hK : IsKrausChannel K) (h : ∀ f, krausMap K 1 f f = 1)
    (δ : Kernel ℝ Bool) [IsMarkovKernel δ] (hα : (δ ∘ₘ forwardLaw E₀ E₁ β K).real {true} < 1) :
    Real.exp (-(β * (average K E₀ E₁ β - deltaF E₀ E₁ β) +
        Real.binEntropy ((δ ∘ₘ forwardLaw E₀ E₁ β K).real {true})) /
      (1 - (δ ∘ₘ forwardLaw E₀ E₁ β K).real {true})) ≤
        (δ ∘ₘ backwardLaw E₀ E₁ β K).real {false} := by
  have := isProbabilityMeasure_forwardLaw E₀ E₁ β hK
  have := isProbabilityMeasure_backwardLaw E₀ E₁ β h
  rw [← integral_forwardLaw]
  exact reverse_miss_ge (P_F := forwardLaw E₀ E₁ β K) measurable_id (integrable_finsetLaw _ _ _)
    (forwardLaw_eq_withDensity E₀ E₁ β K) δ hα

/-! ### Depolarizing noise and a sudden change of the splitting -/

/-- Depolarizing noise changes the level with probability `2 p / 3`. -/
theorem transition_depolarizingKraus {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i f : Fin 2) :
    transition (depolarizingKraus p) i f = if i = f then 1 - 2 * p / 3 else 2 * p / 3 := by
  have h1' : 0 ≤ 1 - p := by linarith
  have h3 : 0 ≤ p / 3 := by linarith
  fin_cases i <;> fin_cases f <;>
    simp [transition, depolarizingKraus, pauliX, pauliY, pauliZ, Fin.sum_univ_four,
      Complex.normSq_ofReal, -Real.sqrt_div', Real.mul_self_sqrt h3, Real.mul_self_sqrt h1'] <;>
    ring

/-- Average energy change when a splitting `a` becomes `b` and depolarizing noise of strength `p`
then acts. In this order of events the term with `p` is the heat. -/
theorem average_depolarizing_quench {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (a b : ℝ) :
    average (depolarizingKraus p) ![0, a] ![0, b] β =
      (b - a) * FinitePositiveKernel.GibbsReset.gibbsWeights ![0, a] β 1 +
        2 * p / 3 * (b * Real.tanh (β * a / 2)) := by
  have hw := gibbsWeights_two_level β ![0, a]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hw
  rw [← hw]
  simp only [average, joint, transition_depolarizingKraus h0 h1, Fin.sum_univ_two]
  norm_num
  ring

/-- **Energy balance with depolarizing noise.** When a splitting `a` becomes `b` and the noise then
acts, `β (⟨W⟩ - ΔF)` is at least the contribution `(2 p / 3) β b tanh (β a / 2)` of the heat, at
every real `β`, `a`, `b`. -/
theorem depolarizing_quench_dissipation_ge {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (a b : ℝ) :
    2 * p / 3 * (β * b * Real.tanh (β * a / 2)) ≤
      β * (average (depolarizingKraus p) ![0, a] ![0, b] β - deltaF ![0, a] ![0, b] β) := by
  have hd : ∀ f, krausMap (depolarizingKraus 0) 1 f f = 1 := fun f => by
    rw [krausMap_depolarizingKraus_one le_rfl zero_le_one, Matrix.one_apply_eq]
  have h := (noisy_dissipation_eq_klDiv ![0, a] ![0, b] β
    (isKrausChannel_depolarizingKraus le_rfl zero_le_one) hd).2.trans_ge ENNReal.toReal_nonneg
  rw [average_depolarizing_quench β le_rfl zero_le_one] at h
  rw [average_depolarizing_quench β h0 h1]
  linarith

/-- **The relative entropy is positive for depolarizing noise.** If `p > 0`, `β ≠ 0` and the
splittings `a` and `b` have the same sign, the forward and backward laws differ. -/
theorem depolarizing_quench_klDiv_pos {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (hβ : β ≠ 0) {a b : ℝ}
    (hab : 0 < a * b) :
    0 < (klDiv (forwardLaw ![0, a] ![0, b] β (depolarizingKraus p))
      (backwardLaw ![0, a] ![0, b] β (depolarizingKraus p))).toReal := by
  have hd : ∀ f, krausMap (depolarizingKraus p) 1 f f = 1 := fun f => by
    rw [krausMap_depolarizingKraus_one h0.le h1, Matrix.one_apply_eq]
  rw [← (noisy_dissipation_eq_klDiv ![0, a] ![0, b] β
    (isKrausChannel_depolarizingKraus h0.le h1) hd).2]
  refine lt_of_lt_of_le ?_ (depolarizing_quench_dissipation_ge β h0.le h1 a b)
  have ht : ∀ x : ℝ, x ≠ 0 → 0 < x * Real.sinh (x / 2) := fun x hx => by
    rcases hx.lt_or_gt with hx | hx
    · exact mul_pos_of_neg_of_neg hx (Real.sinh_neg_iff.2 (by linarith))
    · exact mul_pos hx (Real.sinh_pos_iff.2 (by linarith))
  have ha : a ≠ 0 := fun h => by simp [h] at hab
  have h2 : β * b * Real.tanh (β * a / 2) =
      a * b * (β * a * Real.sinh (β * a / 2)) / (a ^ 2 * Real.cosh (β * a / 2)) := by
    have := (Real.cosh_pos (β * a / 2)).ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have h3 := ht (β * a) (mul_ne_zero hβ ha)
  have h4 := Real.cosh_pos (β * a / 2)
  rw [h2]
  positivity

/-- **The test hypothesis is not vacuous for a noisy channel.** Let the splitting change from `1` to
`2` at `β = 1` while depolarizing noise with `p = 3 / 4` acts. The test that answers "reversed" when
`W = -1` calls a forward run reversed with probability `1 / (2 (1 + e))` and a reversed run forward
with probability `1 - 1 / (2 (1 + exp (-2)))`. -/
theorem depolarizing_quench_control : ∃ (g : ℝ → Bool) (hg : Measurable g),
    (Kernel.deterministic g hg ∘ₘ
      forwardLaw ![0, 1] ![0, 2] 1 (depolarizingKraus (3 / 4))).real {true} =
        1 / (2 * (1 + Real.exp 1)) ∧
    (Kernel.deterministic g hg ∘ₘ
      backwardLaw ![0, 1] ![0, 2] 1 (depolarizingKraus (3 / 4))).real {false} =
        1 - 1 / (2 * (1 + Real.exp (-2))) := by
  have h0 : (0 : ℝ) ≤ 3 / 4 := by norm_num
  have h1 : (3 / 4 : ℝ) ≤ 1 := by norm_num
  have := isProbabilityMeasure_backwardLaw ![0, 1] ![0, 2] 1 (K := depolarizingKraus (3 / 4))
    fun f => by rw [krausMap_depolarizingKraus_one h0 h1, Matrix.one_apply_eq]
  obtain ⟨g, hg, hr⟩ := Detection.exists_regionTest (measurableSet_singleton (-1 : ℝ))
  have hm : (-1 : ℝ) ∈ gaps (![0, 1] : Fin 2 → ℝ) ![0, 2] :=
    Finset.mem_image.mpr ⟨(1, 0), Finset.mem_univ _, by simp⟩
  refine ⟨g, hg, ?_, ?_⟩
  · rw [Measure.deterministic_comp_eq_map, (hr _).1, forwardLaw,
      finsetLaw_real_singleton (forward _ _ _ _).nonneg hm]
    have hw := (gibbsWeights_zero_gap 1 1).2
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have h2 := Real.exp_pos 1
    have h3 := Real.exp_pos (-1)
    have hP : (forward (depolarizingKraus (3 / 4)) ![0, 1] ![0, 2] 1).P (-1) =
        (1 + Real.exp (-1))⁻¹ * Real.exp (-1) * (1 / 2) := by
      norm_num [forward, joint, transition_depolarizingKraus h0 h1, Fin.sum_univ_two, hw]
    rw [hP]
    field_simp
    linear_combination he
  · rw [Measure.deterministic_comp_eq_map, (hr _).2,
      probReal_compl_eq_one_sub (measurableSet_singleton _), backwardLaw,
      finsetLaw_real_singleton (fun _ => (forward _ _ _ _).nonneg _) hm]
    have hw := (gibbsWeights_zero_gap 1 2).1
    have hP : (forward (adjointKraus (depolarizingKraus (3 / 4))) ![0, 2] ![0, 1] 1).P (- -1) =
        (1 + Real.exp (-2))⁻¹ * (1 / 2) := by
      norm_num [forward, joint, transition_adjoint, transition_depolarizingKraus h0 h1,
        Fin.sum_univ_two, hw]
    rw [hP]
    field_simp

/-! ### Every trace-preserving channel -/

variable (K) in
/-- The backward weights are a finite measure of total mass `g`. -/
theorem backwardLaw_real_univ :
    IsFiniteMeasure (backwardLaw E₀ E₁ β K) ∧
      (backwardLaw E₀ E₁ β K).real Set.univ = efficacy K E₁ β := by
  refine ⟨(integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ))).1
    (integrable_finsetLaw _ _ _), ?_⟩
  have h := integral_finsetLaw (S := gaps E₀ E₁)
    (fun W => (forward (adjointKraus K) E₁ E₀ β).nonneg (-W)) fun _ => 1
  simp only [mul_one, integral_const, smul_eq_mul] at h
  exact h.trans (sum_gaps_backward E₀ E₁ β K)

/-- **The relative entropy for every trace-preserving channel.** Without a condition on `Φ(1)` the
backward weights have total mass `g = tr[ρ₁ Φ(1)]` (`efficacy`), and the divergence of the forward
law from them is `β (⟨W⟩ - ΔF) + g - 1`, at every real `β`. If the diagonal of `Φ(1)` is one then
`g = 1`, and this is `noisy_dissipation_eq_klDiv`. -/
theorem klDiv_eq_dissipation_add_efficacy (hK : IsKrausChannel K) :
    klDiv (forwardLaw E₀ E₁ β K) (backwardLaw E₀ E₁ β K) ≠ ∞ ∧
      (klDiv (forwardLaw E₀ E₁ β K) (backwardLaw E₀ E₁ β K)).toReal =
        β * (average K E₀ E₁ β - deltaF E₀ E₁ β) + efficacy K E₁ β - 1 := by
  have := isProbabilityMeasure_forwardLaw E₀ E₁ β hK
  obtain ⟨_, hg⟩ := backwardLaw_real_univ E₀ E₁ β K
  rw [← integral_forwardLaw, ← hg]
  exact klDiv_eq_dissipation_add_mass measurable_id (integrable_finsetLaw _ _ _)
    (forwardLaw_eq_withDensity E₀ E₁ β K)

/-- **Full damping.** For `γ = 1`, `β = 1` and the energies `0, 1` before and after, `⟨W⟩ - ΔF` is
`-1 / (1 + e)` (`ampDamp_control`) and `g - 1 = tanh (1 / 2)`. Their sum, the relative entropy, is
`(e - 2) / (1 + e)`, which is positive although `⟨W⟩ - ΔF` is negative. -/
theorem ampDamp_klDiv :
    (klDiv (forwardLaw ![0, 1] ![0, 1] 1 (ampDampKraus 1))
      (backwardLaw ![0, 1] ![0, 1] 1 (ampDampKraus 1))).toReal =
        (Real.exp 1 - 2) / (1 + Real.exp 1) ∧
      0 < (Real.exp 1 - 2) / (1 + Real.exp 1) := by
  have h0 := Real.exp_pos 1
  constructor
  · have hp := Real.exp_pos (1 / 2)
    have e2 : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have ht : Real.tanh (1 * ((![0, 1] : Fin 2 → ℝ) 1 - (![0, 1] : Fin 2 → ℝ) 0) / 2) =
        (Real.exp 1 - 1) / (1 + Real.exp 1) := by
      rw [show (1 * ((![0, 1] : Fin 2 → ℝ) 1 - (![0, 1] : Fin 2 → ℝ) 0) / 2 : ℝ) = 1 / 2 by simp,
        Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, e2]
      field_simp
      ring
    rw [(klDiv_eq_dissipation_add_efficacy _ _ _
      (isKrausChannel_ampDampKraus zero_le_one le_rfl)).2, ampDamp_control.1, ampDamp_control.2,
      efficacy_ampDampKraus 1 zero_le_one le_rfl, ht]
    field_simp
    ring
  · have := Real.exp_one_gt_d9
    exact div_pos (by linarith) (by positivity)

/-- If the relative entropy vanishes, every transition of positive probability has
`β (W - ΔF) = 0`. -/
theorem gap_eq_of_klDiv_eq_zero (hK : IsKrausChannel K)
    (h : klDiv (forwardLaw E₀ E₁ β K) (backwardLaw E₀ E₁ β K) = 0) {i f : n}
    (hT : 0 < transition K i f) : β * (E₁ f - E₀ i - deltaF E₀ E₁ β) = 0 := by
  have := isProbabilityMeasure_forwardLaw E₀ E₁ β hK
  obtain ⟨_, -⟩ := backwardLaw_real_univ E₀ E₁ β K
  have hm : E₁ f - E₀ i ∈ gaps E₀ E₁ := Finset.mem_image.mpr ⟨(i, f), Finset.mem_univ _, rfl⟩
  have h1 := congrArg (fun μ => μ.real {E₁ f - E₀ i}) (klDiv_eq_zero_iff.1 h)
  simp only [forwardLaw, backwardLaw] at h1
  rw [finsetLaw_real_singleton (forward K E₀ E₁ β).nonneg hm,
    finsetLaw_real_singleton (fun _ => (forward (adjointKraus K) E₁ E₀ β).nonneg _) hm] at h1
  have hpos : 0 < (forward K E₀ E₁ β).P (E₁ f - E₀ i) := by
    have hnn : ∀ i' f', 0 ≤ if E₁ f' - E₀ i' = E₁ f - E₀ i then joint K E₀ β i' f' else 0 :=
      fun i' f' => ite_nonneg (joint_nonneg K E₀ β i' f') le_rfl
    refine Finset.sum_pos' (fun i' _ => Finset.sum_nonneg fun f' _ => hnn i' f')
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun f' _ => hnn i f') ⟨f, Finset.mem_univ _, ?_⟩⟩
    rw [ite_eq_left rfl]
    exact mul_pos (FinitePositiveKernel.GibbsReset.gibbsWeights_pos E₀ β i) hT
  have h2 := crooks_shifted K E₀ E₁ β (E₁ f - E₀ i)
  rw [← h1] at h2
  exact Real.exp_eq_one_iff _ |>.1 (mul_right_cancel₀ hpos.ne' (by rw [one_mul]; exact h2.symm))

/-- **Exactly when the relative entropy is positive for depolarizing noise.** For `0 < p ≤ 1` and
`β ≠ 0` the forward and backward laws of a change of the splitting from `a` to `b` differ unless
both splittings vanish. -/
theorem depolarizing_quench_klDiv_pos_iff {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (hβ : β ≠ 0)
    {a b : ℝ} :
    0 < (klDiv (forwardLaw ![0, a] ![0, b] β (depolarizingKraus p))
      (backwardLaw ![0, a] ![0, b] β (depolarizingKraus p))).toReal ↔ a ≠ 0 ∨ b ≠ 0 := by
  have hK := isKrausChannel_depolarizingKraus h0.le h1
  have hT : ∀ i f, 0 < transition (depolarizingKraus p) i f := fun i f => by
    rw [transition_depolarizingKraus h0.le h1]
    split_ifs <;> linarith
  rw [ENNReal.toReal_pos_iff, and_iff_left
    (klDiv_eq_dissipation_add_efficacy ![0, a] ![0, b] β hK).1.lt_top, pos_iff_ne_zero,
    ← not_and_or, not_iff_not]
  constructor
  · intro h
    have key := fun i f => (mul_eq_zero.1
      (gap_eq_of_klDiv_eq_zero ![0, a] ![0, b] β hK h (hT i f))).resolve_left hβ
    have h00 := key 0 0
    have h10 := key 1 0
    have h01 := key 0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10 h01
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    have h := klDiv_eq_dissipation_add_efficacy ![0, 0] ![0, 0] β hK
    have hd : ∀ f, krausMap (depolarizingKraus p) 1 f f = 1 := fun f => by
      rw [krausMap_depolarizingKraus_one h0.le h1, Matrix.one_apply_eq]
    rw [average_depolarizing_quench β h0.le h1, efficacy_eq_one_of_diag _ β hd] at h
    have h2 := h.2
    simp only [deltaF, sub_self, zero_mul, mul_zero, zero_div, add_zero, zero_add] at h2
    exact ((ENNReal.toReal_eq_zero_iff _).1 h2).resolve_right h.1

/-- `noisy_dissipation_eq_klDiv` covers a channel that is not unital (`plusReset_control`). -/
example (E₀ E₁ : Fin 2 → ℝ) : β * (average plusResetKraus E₀ E₁ β - deltaF E₀ E₁ β) =
    (klDiv (forwardLaw E₀ E₁ β plusResetKraus) (backwardLaw E₀ E₁ β plusResetKraus)).toReal :=
  (noisy_dissipation_eq_klDiv E₀ E₁ β plusReset_control.1
    (fun f => by rw [plusReset_control.2.1]; fin_cases f <;> rfl)).2

end Noisy

end FiniteTPM

end SKEFTHawking.QuantumCrooks

end
