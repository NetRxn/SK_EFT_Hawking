/-
Copyright (c) 2027 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in docs/references/lattice-gauge-dobrushin/LICENSE.
-/
import SKEFTHawking.LDP.CramerTheorem
import SKEFTHawking.LDP.FluctuationSymmetry
import SKEFTHawking.QuantumCrooks.FiniteWork

/-!
# Fluctuation symmetry for the measured work of a finite quantum system

A finite system starts in a Gibbs state, its energy is measured, it is driven by a unitary, and its
energy is measured again. The work of one run is the difference of the two outcomes, with the law
`forward` of `SKEFTHawking.QuantumCrooks.FiniteWork`. This file treats the mean work per run of `n`
independent runs. Work takes finitely many values, so Cramér's theorem applies and the rate
function is the Legendre transform of the cumulant generating function of the work.

The backward protocol starts in the Gibbs state of `E₁` and applies `U⁻¹`. For a Hamiltonian that is
invariant under time reversal this has the same outcome probabilities as the time-reversed drive.
The matrix `U` is written in the energy eigenbases of the two measurements.

## Main results

* `DetailedFluctuation.meanLaw`: a detailed fluctuation relation for one run gives the relation at
  speed `n` for the mean of `n` runs; `cramerRate_gallavottiCohen`: hence the symmetry
  `I(w) = I(-w) - β w` of the Cramér rate, for every law with finite exponential moments.
* `hasLDP_meanWork`: the large deviation principle for the mean measured work.
* `workRate_forward_reverse`: for every drive, `I_F(w) = I_R(-w) - β (w - ΔF)`.
* `workRate_symm`: if the forward and backward work distributions agree, `I(w) = I(-w) - β w`. The
  free energy difference vanishes as a consequence (`partition_eq_of_reverse_eq`).
* `transition_symm_fin_two`, `qubit_workRate_symm`, `qubit_workRate_gap`, `exists_qubit_drive`:
  every cyclic drive of a qubit is of this kind; the rate at the work `Δ` is finite as soon as the
  transition probability is nonzero, and every transition probability in `[0, 1]` occurs.

## Sources

* H. Tasaki, arXiv:cond-mat/0009244 (2000), and J. Kurchan, arXiv:cond-mat/0007360 (2000), for work
  from two measurements; G. E. Crooks, Phys. Rev. E 60, 2721 (1999).
* G. Gallavotti and E. G. D. Cohen, Phys. Rev. Lett. 74, 2694 (1995); H. Touchette, Phys. Rep. 478,
  1 (2009), on fluctuation relations and rate functions.
* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer 1998,
  Theorem 2.2.3 (Cramér).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SKEFTHawking.LDP

section iid
variable {β : ℝ}

/-- The detailed fluctuation relation at speed `1`, tested against functions. -/
private def ReflectionRule (β : ℝ) (ν : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ≥0∞, Measurable f →
    ∫⁻ x, f (-x) ∂ν = ∫⁻ x, f x * ENNReal.ofReal (Real.exp (-β * x)) ∂ν

private theorem DetailedFluctuation.reflectionRule {ν : Measure ℝ}
    (h : DetailedFluctuation β 1 ν) : ReflectionRule β ν := fun f hf => by
  rw [← lintegral_map (g := Neg.neg) hf measurable_neg, h,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  simp [mul_comm]

/-- The rule passes to sums of independent variables. -/
private theorem ReflectionRule.add {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    (hμ : ReflectionRule β μ) (hν : ReflectionRule β ν) :
    ReflectionRule β ((μ.prod ν).map fun z => z.1 + z.2) := fun f hf => by
  rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_map (by fun_prop) (by fun_prop),
    lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  have h1 (x : ℝ) : ∫⁻ y, f (-(x + y)) ∂ν =
      ∫⁻ y, f (-x + y) * ENNReal.ofReal (Real.exp (-β * y)) ∂ν := by
    rw [← hν (fun y => f (-x + y)) (by fun_prop)]
    simp only [neg_add]
  simp only [h1]
  have hm : Measurable fun x => ∫⁻ y, f (x + y) * ENNReal.ofReal (Real.exp (-β * y)) ∂ν :=
    Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ =>
      f (z.1 + z.2) * ENNReal.ofReal (Real.exp (-β * z.2))) (by fun_prop)
  rw [hμ _ hm]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3; ring

/-- **The fluctuation relation for one run gives the relation for means.** If the reflected law of a
variable has density `exp (-β w)` with respect to its law, the reflected law of the mean of `n`
independent copies has density `exp (-n β w)` with respect to the law of the mean. -/
theorem DetailedFluctuation.meanLaw {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : DetailedFluctuation β 1 ν) {n : ℕ} (hn : 0 < n) :
    DetailedFluctuation β (n : ℝ≥0)⁻¹ (LDP.meanLaw ν n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨Ω, mΩ, P, X, hme, hX, hind, hP⟩ := exists_iid ℕ ν
  have hS (k : ℕ) : Measurable fun ω => ∑ i ∈ Finset.range k, X i ω :=
    Finset.measurable_fun_sum _ fun i _ => hme i
  have hsum (k : ℕ) : ReflectionRule β (P.map fun ω => ∑ i ∈ Finset.range k, X i ω) := by
    induction k with
    | zero => intro f hf; simp [lintegral_dirac]
    | succ k ih =>
      have hi : IndepFun (fun ω => ∑ i ∈ Finset.range k, X i ω) (X k) P := by
        have := hind.indepFun_finsetSum_of_notMem₀ (fun i => (hX i).aemeasurable)
          (s := Finset.range k) (i := k) (by simp)
        rwa [show (∑ i ∈ Finset.range k, X i) = fun ω => ∑ i ∈ Finset.range k, X i ω by
          ext; simp] at this
      have h1 := ih.add (show ReflectionRule β (P.map (X k)) by
        rw [(hX k).map_eq]; exact h.reflectionRule)
      rw [← (indepFun_iff_map_prod_eq_prod_map_map (hS k).aemeasurable (hme k).aemeasurable).1 hi,
        Measure.map_map (by fun_prop) ((hS k).prodMk (hme k))] at h1
      simpa only [Finset.sum_range_succ, Function.comp_def] using h1
  rw [← map_mean_eq_meanLaw hind hX]
  refine Measure.ext fun s hs => ?_
  have hg : Measurable fun u : ℝ => s.indicator (1 : ℝ → ℝ≥0∞) (u / n) :=
    (measurable_one.indicator hs).comp (by fun_prop)
  have h1 := hsum n _ hg
  rw [lintegral_map (f := fun u : ℝ => s.indicator (1 : ℝ → ℝ≥0∞) (-u / n))
      (hg.comp measurable_neg) (hS n),
    lintegral_map (f := fun u : ℝ => s.indicator (1 : ℝ → ℝ≥0∞) (u / n) *
      ENNReal.ofReal (Real.exp (-β * u))) (hg.mul (by fun_prop)) (hS n)] at h1
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator_one hs,
    lintegral_map (measurable_one.indicator hs) measurable_neg,
    lintegral_map (f := fun a : ℝ => s.indicator (1 : ℝ → ℝ≥0∞) (-a))
      ((measurable_one.indicator hs).comp measurable_neg) ((hS n).div_const _),
    lintegral_map (Measurable.indicator (by fun_prop) hs) ((hS n).div_const _)]
  simp only [neg_div] at h1
  refine h1.trans (lintegral_congr fun ω => ?_)
  by_cases hω : (∑ i ∈ Finset.range n, X i ω) / n ∈ s
  · simp only [indicator_of_mem hω, Pi.one_apply, one_mul]
    congr 2
    push_cast
    field_simp
  · simp [indicator_of_notMem hω]

/-- **Symmetry of the Cramér rate.** If a probability law on `ℝ` with finite exponential moments
satisfies the detailed fluctuation relation, its Cramér rate satisfies `I(w) = I(-w) - β w`. The
proof applies `HasLDP.gallavottiCohen` to the means of independent copies. -/
theorem cramerRate_gallavottiCohen {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hexp : ∀ t, Integrable (fun x => Real.exp (t * x)) ν) (h : DetailedFluctuation β 1 ν) (w : ℝ) :
    cramerRate id ν w = cramerRate id ν (-w) + ((-β * w : ℝ) : EReal) := by
  have h1 := (hasLDP_meanLaw hexp).gallavottiCohen (β := β)
    ((eventually_gt_atTop 0).mono fun n hn => h.meanLaw hn) w
  rwa [EReal.coe_toENNReal (cramerRate_nonneg _ _),
    EReal.coe_toENNReal (cramerRate_nonneg _ _)] at h1

end iid

/-- Two measures on `ℝ` carried by a finite set are equal if they agree on points. -/
private theorem ext_of_singleton {μ ν : Measure ℝ} (T : Finset ℝ) (hμ : μ (T : Set ℝ)ᶜ = 0)
    (hν : ν (T : Set ℝ)ᶜ = 0) (h : ∀ x, μ {x} = ν {x}) : μ = ν := by
  classical
  refine Measure.ext fun s _ => ?_
  have key (ρ : Measure ℝ) (hρ : ρ (T : Set ℝ)ᶜ = 0) : ρ s = ∑ x ∈ T with x ∈ s, ρ {x} := by
    rw [sum_measure_singleton, ← measure_inter_conull hρ]
    congr 1
    ext x; simp [and_comm]
  rw [key μ hμ, key ν hν]
  exact Finset.sum_congr rfl fun x _ => h x

section work
open QuantumCrooks QuantumCrooks.FiniteTPM FinitePositiveKernel.GibbsReset

variable {n : Type*} [Fintype n] [DecidableEq n]
variable (U : Matrix.unitaryGroup n ℂ) (E₀ E₁ : n → ℝ) (β : ℝ)

/-- The law of the work `E₁ f - E₀ i` of one run, as a measure on `ℝ`. -/
def workLaw : Measure ℝ :=
  ∑ i, ∑ f, ENNReal.ofReal (joint U E₀ β i f) • Measure.dirac (E₁ f - E₀ i)

/-- The rate function of the mean work per run: the Legendre transform of the cumulant generating
function of the work of one run. By `hasLDP_meanWork` and `HasLDP.unique` it is the only one. -/
def workRate (w : ℝ) : EReal := cramerRate id (workLaw U E₀ E₁ β) w

/-- Every function is integrable for the law of the work, which has finite support. -/
theorem integrable_workLaw (g : ℝ → ℝ) : Integrable g (workLaw U E₀ E₁ β) :=
  integrable_finsetSum_measure.2 fun _ _ => integrable_finsetSum_measure.2 fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- A property of all work values holds almost surely. -/
theorem ae_workLaw {q : ℝ → Prop} (h : ∀ i f, q (E₁ f - E₀ i)) : ∀ᵐ w ∂workLaw U E₀ E₁ β, q w := by
  rw [ae_iff, workLaw]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  intro i f
  have : ∀ᵐ w ∂Measure.dirac (E₁ f - E₀ i), q w := by simpa [ae_dirac_eq] using h i f
  rw [ae_iff.1 this, mul_zero]

variable [Nonempty n]

/-- The atoms of the law of the work are the masses of `forward`. -/
theorem workLaw_singleton (W : ℝ) :
    workLaw U E₀ E₁ β {W} = ENNReal.ofReal ((forward U E₀ E₁ β).P W) := by
  simp only [workLaw, forward, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun f _ =>
    ite_nonneg (joint_nonneg U E₀ β i f) le_rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun f _ => ite_nonneg (joint_nonneg U E₀ β i f) le_rfl]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Measure.dirac_apply' _ (measurableSet_singleton W)]
  by_cases h : E₁ f - E₀ i = W <;> simp [h]

/-- The law of the work is a probability measure. -/
theorem isProbabilityMeasure_workLaw : IsProbabilityMeasure (workLaw U E₀ E₁ β) := ⟨by
  simp only [workLaw, _root_.sum_apply, _root_.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  simp_rw [← ENNReal.ofReal_sum_of_nonneg fun f _ => joint_nonneg U E₀ β _ f]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun f _ =>
    joint_nonneg U E₀ β i f, sum_joint, ENNReal.ofReal_one]⟩

/-- **Large deviations of the mean work per run** of `n` independent runs of a two-measurement
protocol on a finite quantum system, from Cramér's theorem. -/
theorem hasLDP_meanWork :
    HasLDP atTop (fun k : ℕ => (k : ℝ≥0)⁻¹) (meanLaw (workLaw U E₀ E₁ β))
      (fun w => (workRate U E₀ E₁ β w).toENNReal) :=
  have := isProbabilityMeasure_workLaw U E₀ E₁ β
  hasLDP_meanLaw fun _ => integrable_workLaw U E₀ E₁ β _

/-- The moment generating function of the work. -/
theorem mgf_workLaw (t : ℝ) : mgf id (workLaw U E₀ E₁ β) t =
    ∑ i, ∑ f, joint U E₀ β i f * Real.exp (t * (E₁ f - E₀ i)) := by
  rw [mgf, workLaw, integral_finsetSum_measure fun _ _ => integrable_finsetSum_measure.2
    fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (joint_nonneg U E₀ β i f)]
  rfl

/-- The Crooks relation for cumulant generating functions:
`cgf_F(t) = cgf_R(-β - t) + log Z₁ - log Z₀`. -/
theorem cgf_workLaw (t : ℝ) : cgf id (workLaw U E₀ E₁ β) t =
    cgf id (workLaw U⁻¹ E₁ E₀ β) (-β - t) + (Real.log (Z E₁ β) - Real.log (Z E₀ β)) := by
  have h0 := Z_pos E₀ β
  have h1 := Z_pos E₁ β
  have hP := isProbabilityMeasure_workLaw U⁻¹ E₁ E₀ β
  have hpos : 0 < mgf id (workLaw U⁻¹ E₁ E₀ β) (-β - t) := mgf_pos (integrable_workLaw _ _ _ _ _)
  have h : mgf id (workLaw U E₀ E₁ β) t =
      mgf id (workLaw U⁻¹ E₁ E₀ β) (-β - t) * (Z E₁ β / Z E₀ β) := by
    rw [mgf_workLaw, mgf_workLaw, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [joint_crooks U E₀ E₁ β i f _ rfl,
      show (-β - t) * (E₀ i - E₁ f) = β * (E₁ f - E₀ i) + t * (E₁ f - E₀ i) by ring, Real.exp_add]
    ring
  rw [cgf, h, Real.log_mul hpos.ne' (by positivity), Real.log_div h1.ne' h0.ne', cgf]

/-- **Forward and backward rates.** For every drive, at every real inverse temperature, the rates
`I_F`, `I_R` of the mean forward and backward work satisfy
`I_F(w) = I_R(-w) - β w + log Z₀ - log Z₁`, possibly with both sides `∞`. -/
theorem workRate_forward_reverse (w : ℝ) :
    workRate U E₀ E₁ β w = workRate U⁻¹ E₁ E₀ β (-w) +
      ((-β * w + (Real.log (Z E₀ β) - Real.log (Z E₁ β)) : ℝ) : EReal) := by
  have key (V : Matrix.unitaryGroup n ℂ) (A B : n → ℝ) (x : ℝ) : workRate V A B β x ≤
      workRate V⁻¹ B A β (-x) + ((-β * x + (Real.log (Z A β) - Real.log (Z B β)) : ℝ) : EReal) := by
    refine iSup₂_le fun t _ => ?_
    refine le_trans (le_of_eq ?_) (add_le_add_left (le_iSup₂_of_le (-β - t)
      (integrable_workLaw V⁻¹ B A β _) le_rfl) _)
    rw [cgf_workLaw, ← EReal.coe_add]
    congr 1; ring
  refine le_antisymm (key U E₀ E₁ w) ?_
  have h := key U⁻¹ E₁ E₀ (-w)
  rw [inv_inv, neg_neg] at h
  refine (add_le_add_left h _).trans (le_of_eq ?_)
  rw [add_assoc, ← EReal.coe_add]
  convert add_zero _ using 2
  rw [← EReal.coe_zero]
  congr 1; ring

/-- The same with the free energy difference `ΔF`, for `β ≠ 0`:
`I_F(w) = I_R(-w) - β (w - ΔF)`. -/
theorem workRate_forward_reverse_deltaF (hβ : β ≠ 0) (w : ℝ) :
    workRate U E₀ E₁ β w =
      workRate U⁻¹ E₁ E₀ β (-w) + ((-β * (w - deltaF E₀ E₁ β) : ℝ) : EReal) := by
  rw [workRate_forward_reverse, deltaF]
  congr 2
  field_simp
  ring

variable {U E₀ E₁ β}

/-- If the forward and backward work distributions agree, the partition functions agree: the free
energy difference is zero. -/
theorem partition_eq_of_reverse_eq
    (h : (reverse U E₀ E₁ β).P = (forward U E₀ E₁ β).P) : Z E₀ β = Z E₁ β := by
  have h0 := Z_pos E₀ β
  have h1 := Z_pos E₁ β
  obtain ⟨W, hW⟩ := exists_positive_atom U E₀ E₁ β
  have e1 := crooks U E₀ E₁ β W
  have e2 := crooks U E₀ E₁ β (-W)
  rw [h] at e1 e2
  rw [neg_neg] at e2
  rw [e2] at e1
  have h2 : (Z E₁ β / Z E₀ β) ^ 2 = 1 := by
    have h3 : (forward U E₀ E₁ β).P W * 1 =
        (forward U E₀ E₁ β).P W * (Z E₁ β / Z E₀ β) ^ 2 := by
      have h4 : Real.exp (β * W) * Real.exp (β * -W) = 1 := by
        rw [← Real.exp_add]; simp
      calc _ = (forward U E₀ E₁ β).P W := mul_one _
        _ = _ := e1
        _ = (Real.exp (β * W) * Real.exp (β * -W)) *
            ((forward U E₀ E₁ β).P W * (Z E₁ β / Z E₀ β) ^ 2) := by ring
        _ = _ := by rw [h4, one_mul]
    exact (mul_left_cancel₀ hW.ne' h3).symm
  exact ((div_eq_one_iff_eq h0.ne').1
    ((pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h2)).symm

/-- If the forward and backward work distributions agree, one run satisfies the detailed fluctuation
relation `P(-w) = exp (-β w) P(w)`. -/
theorem detailedFluctuation_workLaw (h : (reverse U E₀ E₁ β).P = (forward U E₀ E₁ β).P) :
    DetailedFluctuation β 1 (workLaw U E₀ E₁ β) := by
  classical
  have hP := isProbabilityMeasure_workLaw U E₀ E₁ β
  set T : Finset ℝ := gaps E₀ E₁ ∪ (gaps E₀ E₁).image Neg.neg with hT
  have hgap (i f : n) : E₁ f - E₀ i ∈ gaps E₀ E₁ :=
    Finset.mem_image.2 ⟨(i, f), Finset.mem_univ _, rfl⟩
  refine ext_of_singleton T ?_ (withDensity_absolutelyContinuous _ _ ?_) fun x => ?_
  · rw [Measure.map_apply measurable_neg T.measurableSet.compl]
    exact ae_workLaw U E₀ E₁ β (q := fun w => -w ∈ (T : Set ℝ)) fun i f =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hgap i f))
  · exact ae_workLaw U E₀ E₁ β (q := fun w => w ∈ (T : Set ℝ)) fun i f =>
      Finset.mem_union_left _ (hgap i f)
  · rw [Measure.map_apply measurable_neg (measurableSet_singleton x),
      withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
      show (Neg.neg ⁻¹' {x} : Set ℝ) = {-x} by ext; simp,
      workLaw_singleton, workLaw_singleton, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      crooks U E₀ E₁ β (-x), h, neg_neg, partition_eq_of_reverse_eq h]
    congr 1
    have := (Z_pos E₁ β).ne'
    rw [mul_div_cancel_right₀ _ this]
    congr 2
    simp

/-- **Fluctuation symmetry for measured work.** If the forward and backward work distributions of a
two-measurement protocol agree, the rate function of the mean work per run satisfies
`I(w) = I(-w) - β w`. -/
theorem workRate_symm (h : (reverse U E₀ E₁ β).P = (forward U E₀ E₁ β).P) (w : ℝ) :
    workRate U E₀ E₁ β w = workRate U E₀ E₁ β (-w) + ((-β * w : ℝ) : EReal) :=
  have := isProbabilityMeasure_workLaw U E₀ E₁ β
  cramerRate_gallavottiCohen (fun _ => integrable_workLaw U E₀ E₁ β _)
    (detailedFluctuation_workLaw h) w

/-- A cyclic drive, with the same energies at both measurements, whose transition probabilities are
symmetric has equal forward and backward work distributions. -/
theorem reverse_eq_forward_of_symm (E : n → ℝ)
    (h : ∀ i f, transition U i f = transition U f i) :
    (reverse U E E β).P = (forward U E E β).P := by
  funext W
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ => ?_
  rw [joint, joint, transition_reverse U f i, h f i]

end work

section qubit
open QuantumCrooks QuantumCrooks.FiniteTPM FinitePositiveKernel.GibbsReset

variable (U : Matrix.unitaryGroup (Fin 2) ℂ) (E : Fin 2 → ℝ) (β : ℝ)

/-- The transition probabilities of every unitary on a qubit are symmetric, since the rows and
columns of their matrix have sum `1`. -/
theorem transition_symm_fin_two (i f : Fin 2) : transition U i f = transition U f i := by
  have h1 := sum_transition U 0
  have h2 := sum_transition U⁻¹ 0
  simp only [Fin.sum_univ_two] at h1 h2
  rw [transition_reverse U 0 0, transition_reverse U 1 0] at h2
  fin_cases i <;> fin_cases f <;> simp <;> linarith

/-- **Every cyclic drive of a qubit has the fluctuation symmetry**: the rate function of the mean
work per run satisfies `I(w) = I(-w) - β w`, for every unitary. -/
theorem qubit_workRate_symm (w : ℝ) :
    workRate U E E β w = workRate U E E β (-w) + ((-β * w : ℝ) : EReal) :=
  workRate_symm (reverse_eq_forward_of_symm E (transition_symm_fin_two U)) w

variable {U E}

/-- **The symmetry relates finite rates.** For a cyclic drive of a qubit with level spacing
`Δ = E 1 - E 0 > 0` and nonzero transition probability `τ`, the rate at the largest work `Δ` is the
real number `-log (p₀ τ)`, with `p₀` the Gibbs weight of the lower level. By `qubit_workRate_symm`
it is finite at `-Δ` too, and the two values differ by `β Δ`. -/
theorem qubit_workRate_gap (hE : E 0 < E 1) (hU : transition U 0 1 ≠ 0) :
    workRate U E E β (E 1 - E 0) =
      ((-Real.log (gibbsWeights E β 0 * transition U 0 1) : ℝ) : EReal) := by
  have hP := isProbabilityMeasure_workLaw U E E β
  have hpos : 0 < gibbsWeights E β 0 * transition U 0 1 :=
    mul_pos (gibbsWeights_pos E β 0) (lt_of_le_of_ne (Complex.normSq_nonneg _) hU.symm)
  have hle : ∀ᵐ w ∂workLaw U E E β, id w ≤ E 1 - E 0 := ae_workLaw U E E β fun i f => by
    fin_cases i <;> fin_cases f <;> simp <;> linarith
  rw [workRate, cramerRate_eq_neg_log_of_ge aemeasurable_id
    (fun _ => integrable_workLaw U E E β _) hle,
    show {ω : ℝ | id ω = E 1 - E 0} = {E 1 - E 0} from rfl, workLaw_singleton]
  have hW : (forward U E E β).P (E 1 - E 0) = gibbsWeights E β 0 * transition U 0 1 := by
    have h1 : (0 : ℝ) ≠ E 1 - E 0 := by linarith
    have h2 : E 0 - E 1 ≠ E 1 - E 0 := by linarith
    simp [forward, Fin.sum_univ_two, joint, h1, h2]
  rw [hW, ENNReal.log_ofReal_of_pos hpos, EReal.coe_neg]

/-- Every transition probability in `[0, 1]` is that of a drive of a qubit: a real rotation. -/
theorem exists_qubit_drive {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, transition U 0 1 = τ := by
  have hc := Real.mul_self_sqrt (sub_nonneg.2 h1)
  have hs := Real.mul_self_sqrt h0
  have hc' : ((√(1 - τ) : ℝ) : ℂ) * (√(1 - τ) : ℝ) = 1 - τ := by exact_mod_cast hc
  have hs' : ((√τ : ℝ) : ℂ) * (√τ : ℝ) = τ := by exact_mod_cast hs
  refine ⟨⟨!![((√(1 - τ) : ℝ) : ℂ), -((√τ : ℝ) : ℂ); ((√τ : ℝ) : ℂ), ((√(1 - τ) : ℝ) : ℂ)], ?_⟩, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hc', hs', mul_comm]
  · simp [transition, Complex.normSq_ofReal, hs]

end qubit
end SKEFTHawking.LDP
