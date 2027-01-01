import SKEFTHawking.QuantumCrooks.FiniteWork
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# `β` times the dissipated work bounds the distinguishability of any record that satisfies the Crooks relation

`P_F` is the forward law of a record and `P_R` the reverse law of the same record, with the work of the
reverse run counted with the opposite sign. If `dP_F / dP_R = exp (β (W - ΔF))`, then

  `β (⟨W⟩ - ΔF) = klDiv P_F P_R ≥ klDiv (map g P_F) (map g P_R)`

for every measurable statistic `g` of the record.

* `dissipation_eq_klDiv`, `dissipation_ge_klDiv_map`: any measurable record space.
* `finite_dissipation_eq_klDiv`, `finite_dissipation_ge_klDiv_map`: the grouped work laws of the finite
  Gibbs two-point measurement, from `FiniteTPM.crooks_shifted`.

These are standard consequences of the Crooks relation and of data processing. No novelty is claimed.
-/

noncomputable section

namespace SKEFTHawking.QuantumCrooks

open MeasureTheory InformationTheory
open scoped ENNReal

section General

variable {Ω : Type*} [MeasurableSpace Ω] {P_F P_R : Measure Ω} [IsProbabilityMeasure P_F]
  [IsProbabilityMeasure P_R] {W : Ω → ℝ} {β ΔF : ℝ}

/-- **`β` times the dissipated work is a relative entropy.** The Crooks relation is the hypothesis `h`. The
divergence is finite and equals `β (⟨W⟩ - ΔF)`, which is therefore nonnegative. -/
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

/-- **For every statistic of the record the divergence is at most `β` times the dissipated work.** The
divergence between the two laws of `g` is finite and at most `β (⟨W⟩ - ΔF)`. -/
theorem dissipation_ge_klDiv_map {Y : Type*} [MeasurableSpace Y] {g : Ω → Y} (hg : Measurable g)
    (hW : Measurable W) (hint : Integrable W P_F)
    (h : P_F = P_R.withDensity fun ω => ENNReal.ofReal (Real.exp (β * (W ω - ΔF)))) :
    klDiv (P_F.map g) (P_R.map g) ≠ ∞ ∧
      (klDiv (P_F.map g) (P_R.map g)).toReal ≤ β * (∫ ω, W ω ∂P_F - ΔF) := by
  obtain ⟨h1, h2⟩ := dissipation_eq_klDiv hW hint h
  have hle := klDiv_map_le P_F P_R hg
  exact ⟨ne_top_of_le_ne_top h1 hle, h2 ▸ ENNReal.toReal_mono h1 hle⟩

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

/-- The grouped Crooks law as a density between the two measures. -/
theorem forwardLaw_eq_withDensity (hβ : β ≠ 0) :
    forwardLaw U E₀ E₁ β = (reverseLaw U E₀ E₁ β).withDensity fun W =>
      ENNReal.ofReal (Real.exp (β * (W - deltaF E₀ E₁ β))) := by
  rw [forwardLaw, reverseLaw, finsetLaw, finsetLaw, withDensity_sum]
  congr 1
  funext W
  rw [withDensity_smul_measure, dirac_withDensity, smul_smul, crooks_shifted U E₀ E₁ β hβ,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- **`β` times the dissipated work of the finite Gibbs protocol.** With `⟨W⟩ = ∑ P_F(W) W`,
`β (⟨W⟩ - ΔF)` is the relative entropy of the forward work law from the reverse one. -/
theorem finite_dissipation_eq_klDiv (hβ : β ≠ 0) :
    klDiv (forwardLaw U E₀ E₁ β) (reverseLaw U E₀ E₁ β) ≠ ∞ ∧
      β * (∑ W ∈ gaps E₀ E₁, (forward U E₀ E₁ β).P W * W - deltaF E₀ E₁ β) =
        (klDiv (forwardLaw U E₀ E₁ β) (reverseLaw U E₀ E₁ β)).toReal := by
  rw [← integral_finsetLaw (forward U E₀ E₁ β).nonneg fun W => W]
  exact dissipation_eq_klDiv measurable_id (integrable_finsetLaw _ _ _)
    (forwardLaw_eq_withDensity U E₀ E₁ β hβ)

/-- **Any statistic of the work** distinguishes the two directions by at most `β` times the dissipated
work, measured by the relative entropy. -/
theorem finite_dissipation_ge_klDiv_map (hβ : β ≠ 0) {Y : Type*} [MeasurableSpace Y] {g : ℝ → Y}
    (hg : Measurable g) :
    klDiv ((forwardLaw U E₀ E₁ β).map g) ((reverseLaw U E₀ E₁ β).map g) ≠ ∞ ∧
      (klDiv ((forwardLaw U E₀ E₁ β).map g) ((reverseLaw U E₀ E₁ β).map g)).toReal ≤
        β * (∑ W ∈ gaps E₀ E₁, (forward U E₀ E₁ β).P W * W - deltaF E₀ E₁ β) := by
  rw [← integral_finsetLaw (forward U E₀ E₁ β).nonneg fun W => W]
  exact dissipation_ge_klDiv_map hg measurable_id (integrable_finsetLaw _ _ _)
    (forwardLaw_eq_withDensity U E₀ E₁ β hβ)

end FiniteTPM

end SKEFTHawking.QuantumCrooks

end
