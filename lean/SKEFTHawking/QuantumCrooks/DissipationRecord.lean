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
reversed run forward with probability `1 / (1 + e)`. -/
theorem quench_control : ∃ (g : ℝ → Bool) (hg : Measurable g),
    (Kernel.deterministic g hg ∘ₘ forwardLaw (1 : Matrix.unitaryGroup (Fin 2) ℂ)
      ![0, 0] ![0, 1] 1).real {true} = 1 / 2 ∧
    (Kernel.deterministic g hg ∘ₘ reverseLaw (1 : Matrix.unitaryGroup (Fin 2) ℂ)
      ![0, 0] ![0, 1] 1).real {false} = 1 / (1 + Real.exp 1) := by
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

end FiniteTPM

end SKEFTHawking.QuantumCrooks

end
