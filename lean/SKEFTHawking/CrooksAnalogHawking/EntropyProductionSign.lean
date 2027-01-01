import SKEFTHawking.LDP.MeasuredWorkSymmetry
import SKEFTHawking.LDP.Contraction

/-!
# The sign of the typical entropy production

Let probability laws `μ i` of the entropy production per unit time obey a large deviation principle
with rate `I`, and the detailed fluctuation relation `P(-s) = exp (-s / ε) P(s)` at speed `1 / ε`.
Then `I(-s) - I(s) = s`. Since `I ≥ 0`, this gives two statements:

* `HasLDP.neg_le_rate`: `-s ≤ I(s)`, so negative entropy production is suppressed at least as
  `exp (-|s| / ε)` (`HasLDP.limsup_log_Iic_le` for the measures);
* `HasLDP.nonneg_of_rate_eq_zero`: `I(s) = 0` implies `0 ≤ s`. A value at which the laws concentrate
  is a zero of `I`, so it is not negative (`HasLDP.typical_nonneg`).

The converse fails: independent Gaussians of mean `1` and variance `1` satisfy both conclusions and
neither the symmetry nor the fluctuation relation (`second_law_not_imp_symmetry`).
`gaussian_conditions` separates the three conditions for every Gaussian rate.

The change from work to entropy production `s = β w` carries the laws, the fluctuation relation and
the rate function over, without a change of sign (`DetailedFluctuation.entropyProduction`,
`HasLDP.entropyProduction`). Examples: the linear-response Gaussian (`hasLDP_entropyProduction`),
and the measured work of a finite quantum system under any drive (`le_workRate`,
`log_partition_sub_le_mean_work`).

## Sources

* G. Gallavotti and E. G. D. Cohen, Phys. Rev. Lett. 74, 2694 (1995).
* G. E. Crooks, Phys. Rev. E 60, 2721 (1999).

Both are cited from memory. The derivation of the symmetry from the fluctuation relation is
`HasLDP.gallavottiCohen` in `SKEFTHawking.LDP.FluctuationSymmetry`. No novelty is claimed.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open SKEFTHawking.CrooksAnalogHawking

noncomputable section

namespace SKEFTHawking.LDP

section general

variable {ι : Type*} {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure ℝ} {I : ℝ → ℝ≥0∞}

/-- **The symmetry for entropy production.** A real nonnegative rate function of laws that obey the
detailed fluctuation relation at `β = 1` satisfies `GallavottiCohenSymmetry`:
`I(-s) - I(s) = s`. -/
theorem HasLDP.gallavottiCohenSymmetry {J : ℝ → ℝ} (hJ : ∀ s, 0 ≤ J s)
    (h : HasLDP l ε μ fun s => ENNReal.ofReal (J s))
    (hFT : ∀ᶠ i in l, DetailedFluctuation 1 (ε i) (μ i)) : GallavottiCohenSymmetry J := by
  simpa using (h.wFormGallavottiCohen hJ hFT).to_σForm one_ne_zero

/-- **Negative entropy production has a cost**: `-s ≤ I(s)`. The rate may take the value `∞`. The
bound is trivial for `s ≥ 0`. -/
theorem HasLDP.neg_le_rate (h : HasLDP l ε μ I)
    (hFT : ∀ᶠ i in l, DetailedFluctuation 1 (ε i) (μ i)) (s : ℝ) : ((-s : ℝ) : EReal) ≤ I s := by
  rw [h.gallavottiCohen hFT s, neg_one_mul]
  exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)

/-- **Second law for typical values.** A large deviation principle and the detailed fluctuation
relation force every zero `s` of the rate function to satisfy `0 ≤ s`. -/
theorem HasLDP.nonneg_of_rate_eq_zero (h : HasLDP l ε μ I)
    (hFT : ∀ᶠ i in l, DetailedFluctuation 1 (ε i) (μ i)) {s : ℝ} (h₀ : I s = 0) : 0 ≤ s := by
  have h₁ := h.neg_le_rate hFT s
  rw [h₀, EReal.coe_ennreal_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h₁
  linarith

/-- At a zero `s` of the rate function, the rate of the reversed value is exactly `s`. -/
theorem HasLDP.rate_neg_of_rate_eq_zero (h : HasLDP l ε μ I)
    (hFT : ∀ᶠ i in l, DetailedFluctuation 1 (ε i) (μ i)) {s : ℝ} (h₀ : I s = 0) :
    (I (-s) : EReal) = (s : ℝ) := by
  have h₁ := h.gallavottiCohen hFT (-s)
  rw [neg_neg, h₀, EReal.coe_ennreal_zero, zero_add] at h₁
  rw [h₁]
  congr 1
  ring

/-- **The typical entropy production is not negative.** If the laws concentrate at `m`, then
`0 ≤ m`. -/
theorem HasLDP.typical_nonneg (h : HasLDP l ε μ I) (hε : Tendsto ε l (𝓝 0))
    (hFT : ∀ᶠ i in l, DetailedFluctuation 1 (ε i) (μ i)) {m : ℝ}
    (hm : ∀ C ∈ 𝓝 m, Tendsto (fun i => μ i C) l (𝓝 1)) : 0 ≤ m :=
  h.nonneg_of_rate_eq_zero hFT (h.eq_zero_of_tendsto_one hε hm)

/-- **Suppression of negative entropy production.** The probability that the entropy production is
at most `-a` has exponential rate at least `a`. -/
theorem HasLDP.limsup_log_Iic_le (h : HasLDP l ε μ I)
    (hFT : ∀ᶠ i in l, DetailedFluctuation 1 (ε i) (μ i)) (a : ℝ) :
    limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Iic (-a)))) l ≤
      ((-a : ℝ) : EReal) := by
  refine (h.upper_bound _ isClosed_Iic).trans ?_
  rw [EReal.coe_neg, EReal.neg_le_neg_iff]
  refine coe_le_biInf fun x hx => le_trans ?_ (h.neg_le_rate hFT x)
  rw [EReal.coe_le_coe_iff]
  linarith [mem_Iic.mp hx]

/-! ## From work to entropy production -/

omit [l.NeBot] in
/-- **Fluctuation relation in the entropy production.** If the law `ν` of the work `w` satisfies the
relation at inverse temperature `β`, the law of `s = β w` satisfies it at `1`. -/
theorem DetailedFluctuation.entropyProduction {β : ℝ} {e : ℝ≥0} {ν : Measure ℝ}
    (h : DetailedFluctuation β e ν) : DetailedFluctuation 1 e (ν.map fun w => β * w) := by
  have hm : Measurable fun w : ℝ => β * w := measurable_const_mul β
  have h₁ : (ν.map fun w => β * w).map Neg.neg = (ν.map Neg.neg).map fun w => β * w := by
    rw [Measure.map_map measurable_neg hm, Measure.map_map hm measurable_neg]
    congr 1
    funext w
    simp
  unfold DetailedFluctuation at h ⊢
  rw [h₁, h]
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
    setLIntegral_map hS (by fun_prop) hm]
  refine lintegral_congr fun w => ?_
  congr 3
  ring

omit [l.NeBot] in
/-- **Large deviations in the entropy production.** If the laws of the work have the rate `I`, the
laws of `s = β w` have the rate `s ↦ I(s / β)`. The rate function keeps its sign. -/
theorem HasLDP.entropyProduction {β : ℝ} (hβ : β ≠ 0) (h : HasLDP l ε μ I) :
    HasLDP l ε (fun i => (μ i).map fun w => β * w) fun s => I (s / β) := by
  have hc : Continuous fun w : ℝ => β * w := continuous_const_mul β
  have e : contractedRate (fun w => β * w) I = fun s => I (s / β) := by
    funext s
    have hs : (fun w : ℝ => β * w) ⁻¹' {s} = {s / β} := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, eq_div_iff hβ, mul_comm]
    rw [contractedRate, hs, iInf_singleton]
  have h₁ := fun (G : Set ℝ) (hG : IsOpen G) => h.map_lower_bound hc hG
  have h₂ := fun (F : Set ℝ) (hF : IsClosed F) => h.map_upper_bound hc hF
  rw [e] at h₁ h₂
  exact ⟨h.lowerSemicontinuous.comp (continuous_id.div_const β), h₁, h₂⟩

end general

/-! ## The linear-response Gaussian -/

section linearResponse

variable {β : ℝ} {v : ℝ≥0} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℕ → Ω → ℝ}

/-- **An example with measures.** For independent works of law `N(β σ² / 2, σ²)`, the entropy
production `β` times the mean of `n` works has the rate function `linearResponseRateFunction_σForm`
and satisfies the detailed fluctuation relation at `β = 1`. The works exist by
`exists_linearResponse_works`. For `β ≠ 0` the zero of the rate is at the positive value
`β² σ² / 2`, by `linearResponse_entropyRate_eq_zero_iff` when `β > 0`. -/
theorem hasLDP_entropyProduction (hβ : β ≠ 0) (hv : v ≠ 0) (hind : iIndepFun W P)
    (hW : ∀ i, HasLaw (W i) (gaussianReal (β * v / 2) v) P) :
    HasLDP atTop (fun n : ℕ => (n : ℝ≥0)⁻¹)
        (fun n => (P.map fun ω => (∑ i ∈ Finset.range n, W i ω) / n).map fun w => β * w)
        (fun s => ENNReal.ofReal (linearResponseRateFunction_σForm β v s)) ∧
      ∀ᶠ n : ℕ in atTop, DetailedFluctuation 1 (n : ℝ≥0)⁻¹
        ((P.map fun ω => (∑ i ∈ Finset.range n, W i ω) / n).map fun w => β * w) :=
  ⟨(hasLDP_linearResponse hv hind hW).entropyProduction hβ,
    (eventually_gt_atTop 0).mono fun _ hn =>
      (detailedFluctuation_mean hv hind hW hn).entropyProduction⟩

/-- **Three conditions on a Gaussian rate.** For `J(s) = (s - m)² / (2 v)` with `v > 0`, the
symmetry holds exactly for `m = v / 2`, the lower bound `-s ≤ J(s)` exactly for `m ≥ v / 2`, and the
zero of `J` is nonnegative exactly for `m ≥ 0`. So each condition is strictly weaker than the one
before it. -/
theorem gaussian_conditions (m : ℝ) {v : ℝ} (hv : 0 < v) :
    (GallavottiCohenSymmetry (fun s => (s - m) ^ 2 / (2 * v)) ↔ m = v / 2) ∧
      ((∀ s, -s ≤ (s - m) ^ 2 / (2 * v)) ↔ v / 2 ≤ m) ∧
      ((∀ s, (s - m) ^ 2 / (2 * v) = 0 → 0 ≤ s) ↔ 0 ≤ m) := by
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, fun h s => ?_⟩,
    ⟨fun h => h m (by simp), fun h s hs => ?_⟩⟩
  · have h₁ := h 1
    simp only at h₁
    field_simp at h₁
    linarith
  · rintro rfl s
    simp only
    field_simp
    ring
  · have h₁ := h (m - v)
    rw [le_div_iff₀ (by positivity)] at h₁
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (s - m + v)]
  · rw [div_eq_zero_iff, or_iff_left (by positivity), sq_eq_zero_iff, sub_eq_zero] at hs
    rwa [hs]

/-- **The converse is false.** There are independent variables whose means have a large deviation
principle with rate `I(s) = (s - 1)² / 2`. This rate vanishes only at `s = 1` and satisfies
`-s ≤ I(s)` for all `s`. It does not have the Gallavotti-Cohen symmetry, and the laws do not
eventually satisfy the detailed fluctuation relation. So no equivalence holds between the symmetry
and the sign of the typical entropy production, also when the lower bound is added. -/
theorem second_law_not_imp_symmetry :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (S : ℕ → Ω → ℝ),
      iIndepFun S P ∧ (∀ i, HasLaw (S i) (gaussianReal 1 1) P) ∧
      HasLDP atTop (fun n : ℕ => (n : ℝ≥0)⁻¹)
        (fun n => P.map fun ω => (∑ i ∈ Finset.range n, S i ω) / n)
        (fun s => ENNReal.ofReal ((s - 1) ^ 2 / 2)) ∧
      (∀ s : ℝ, (s - 1) ^ 2 / 2 = 0 ↔ s = 1) ∧ (∀ s : ℝ, -s ≤ (s - 1) ^ 2 / 2) ∧
      ¬ GallavottiCohenSymmetry (fun s => (s - 1) ^ 2 / 2) ∧
      ¬ ∀ᶠ n : ℕ in atTop, DetailedFluctuation 1 (n : ℝ≥0)⁻¹
        (P.map fun ω => (∑ i ∈ Finset.range n, S i ω) / n) := by
  obtain ⟨Ω, mΩ, P, S, -, hS, hind, -⟩ := exists_iid ℕ (gaussianReal 1 1)
  have h := hasLDP_mean_gaussian one_ne_zero hind hS
  simp only [NNReal.coe_one, mul_one] at h
  have hn : ¬ GallavottiCohenSymmetry (fun s : ℝ => (s - 1) ^ 2 / 2) := by
    have h₁ := (gaussian_conditions 1 (v := 1) one_pos).1
    simp only [mul_one] at h₁
    rw [h₁]
    norm_num
  refine ⟨Ω, mΩ, P, S, hind, hS, h, fun s => ?_, fun s => ?_, hn, fun hFT => hn ?_⟩
  · rw [div_eq_zero_iff, or_iff_left two_ne_zero, sq_eq_zero_iff, sub_eq_zero]
  · nlinarith [sq_nonneg s]
  · exact h.gallavottiCohenSymmetry (fun s => by positivity) hFT

end linearResponse

/-! ## Measured work of a finite quantum system -/

section work

open QuantumCrooks QuantumCrooks.FiniteTPM FinitePositiveKernel.GibbsReset

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable (U : Matrix.unitaryGroup n ℂ) (E₀ E₁ : n → ℝ) (β : ℝ)

/-- **Work below the free energy has a cost, for every drive.** The rate function of the mean work
per run satisfies `log Z₀ - log Z₁ - β w ≤ I(w)`, that is `β (ΔF - w) ≤ I(w)` for `β ≠ 0`. No
symmetry of the drive is assumed. If forward and backward work distributions agree, the partition
functions agree (`partition_eq_of_reverse_eq`) and this is the bound `-s ≤ I` for `s = β w`. -/
theorem le_workRate (w : ℝ) :
    ((Real.log (Z E₀ β) - Real.log (Z E₁ β) - β * w : ℝ) : EReal) ≤ workRate U E₀ E₁ β w := by
  have := isProbabilityMeasure_workLaw U⁻¹ E₁ E₀ β
  rw [workRate_forward_reverse]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (cramerRate_nonneg _ _))
  congr 1
  ring

/-- **Second law for measured work.** A zero `w` of the rate function of the mean work per run
satisfies `log Z₀ - log Z₁ ≤ β w`, that is `ΔF ≤ w` for `β > 0`. -/
theorem log_partition_sub_le_of_workRate_eq_zero {w : ℝ} (h : workRate U E₀ E₁ β w = 0) :
    Real.log (Z E₀ β) - Real.log (Z E₁ β) ≤ β * w := by
  have h₁ := le_workRate U E₀ E₁ β w
  rw [h, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h₁
  linarith

/-- The mean of the measured work of one run is a zero of the rate function, so it satisfies
`log Z₀ - log Z₁ ≤ β E[w]` for every drive. For a cyclic drive, `E₀ = E₁`, this says
`0 ≤ β E[w]`. -/
theorem log_partition_sub_le_mean_work :
    workRate U E₀ E₁ β (∫ w, w ∂workLaw U E₀ E₁ β) = 0 ∧
      Real.log (Z E₀ β) - Real.log (Z E₁ β) ≤ β * ∫ w, w ∂workLaw U E₀ E₁ β := by
  have := isProbabilityMeasure_workLaw U E₀ E₁ β
  have h : workRate U E₀ E₁ β (∫ w, w ∂workLaw U E₀ E₁ β) = 0 :=
    cramerRate_mean (integrable_workLaw U E₀ E₁ β id)
  exact ⟨h, log_partition_sub_le_of_workRate_eq_zero U E₀ E₁ β h⟩

end work

end SKEFTHawking.LDP
