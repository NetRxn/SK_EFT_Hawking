/-
Copyright (c) 2026 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in docs/references/lattice-gauge-dobrushin/LICENSE.
-/
import SKEFTHawking.LDP.FluctuationSymmetry
import SKEFTHawking.FiniteGibbsReset
import SKEFTHawking.QuantumNetwork.QuantumKlein

/-!
# Finite pair reversal and entropy fluctuations

The first coordinate is the initial label and the second is the final label.
The finite measure identity uses symmetry and the weight ratio independently of normalization.
For Gibbs weights and squared unitary amplitudes, unitarity supplies normalization.
Symmetry of the transition probabilities is a separate assumption.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace SKEFTHawking.QuantumCrooks.FiniteTPM

variable {n : Type*} {p K : n → ℝ} {T : n → n → ℝ}

/-- A common prefactor cancels from the exponential weight identity without division. -/
theorem ratio_of_gibbs {c : ℝ} (hp : ∀ i, p i = c * Real.exp (-K i)) (i f : n) :
    p f = Real.exp (-(K f - K i)) * p i := by
  rw [hp f, hp i, mul_left_comm, ← Real.exp_add, show -(K f - K i) + -K i = -K f by ring]

variable [MeasurableSpace n]

/-- The mass of the ordered pair `(i, f)` is the nonnegative part of `p i * T f i`. -/
def pairMeasure (p : n → ℝ) (T : n → n → ℝ) : Measure (n × n) :=
  Measure.sum fun w : n × n ↦ ENNReal.ofReal (p w.1 * T w.2 w.1) • Measure.dirac w

/-- Column normalization gives total mass one. -/
theorem pairMeasure_isProbabilityMeasure [Fintype n]
    (hp : ∀ i, 0 ≤ p i) (hT : ∀ f i, 0 ≤ T f i)
    (hp1 : ∑ i, p i = 1) (hT1 : ∀ i, ∑ f, T f i = 1) :
    IsProbabilityMeasure (pairMeasure p T) := by
  constructor
  rw [pairMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ mul_nonneg (hp w.1) (hT w.2 w.1)),
    Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hT1, mul_one, hp1, ENNReal.ofReal_one]

variable [MeasurableSingletonClass n]

/-- Swapping the labels tilts the pair law by the exponential of minus the increment. -/
theorem pairMeasure_map_swap (hsym : ∀ i f, T i f = T f i)
    (hratio : ∀ i f, p f = Real.exp (-(K f - K i)) * p i) :
    (pairMeasure p T).map Prod.swap =
      (pairMeasure p T).withDensity fun w ↦ ENNReal.ofReal (Real.exp (-(K w.2 - K w.1))) := by
  rw [pairMeasure, Measure.map_sum measurable_swap.aemeasurable, withDensity_sum,
    ← Measure.sum_comp_equiv (Equiv.prodComm n n)]
  apply congrArg Measure.sum
  funext ⟨i, f⟩
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Measure.map_smul _ measurable_swap.aemeasurable, Measure.map_dirac,
    withDensity_smul_measure, dirac_withDensity, smul_smul]
  rw [hratio i f, hsym i f, mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- The entropy increment on ordered pairs. -/
def entropyIncrement (K : n → ℝ) (w : n × n) : ℝ := K w.2 - K w.1

variable [Fintype n]

/-- The entropy law is the pushforward of the pair law. -/
def entropyLaw (p : n → ℝ) (T : n → n → ℝ) (K : n → ℝ) : Measure ℝ :=
  (pairMeasure p T).map (entropyIncrement K)

/-- Normalization is preserved under the entropy map. -/
theorem entropyLaw_isProbabilityMeasure (K : n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hT : ∀ f i, 0 ≤ T f i)
    (hp1 : ∑ i, p i = 1) (hT1 : ∀ i, ∑ f, T f i = 1) :
    IsProbabilityMeasure (entropyLaw p T K) := by
  have hμ := pairMeasure_isProbabilityMeasure hp hT hp1 hT1
  constructor
  rw [entropyLaw, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ, hμ.measure_univ]

/-- An exponential swap density descends to the law of the increment, even with ties. -/
theorem detailedFluctuation_of_map_swap {μ : Measure (n × n)}
    (hswap : μ.map Prod.swap =
      μ.withDensity fun w ↦ ENNReal.ofReal (Real.exp (-(K w.2 - K w.1)))) :
    LDP.DetailedFluctuation 1 1 (μ.map (entropyIncrement K)) := by
  have hm := measurable_of_countable (entropyIncrement K)
  have he : Neg.neg ∘ entropyIncrement K = entropyIncrement K ∘ Prod.swap := by
    funext w
    exact neg_sub _ _
  unfold LDP.DetailedFluctuation
  rw [Measure.map_map measurable_neg hm, he, ← Measure.map_map hm measurable_swap, hswap]
  simp only [NNReal.coe_one, div_one, neg_one_mul]
  ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    setLIntegral_map hs (by fun_prop) hm]
  rfl

/-- Finite detailed fluctuation for the entropy law at unit inverse temperature and speed. -/
theorem entropyLaw_detailedFluctuation (hsym : ∀ i f, T i f = T f i)
    (hratio : ∀ i f, p f = Real.exp (-(K f - K i)) * p i) :
    LDP.DetailedFluctuation 1 1 (entropyLaw p T K) :=
  detailedFluctuation_of_map_swap (pairMeasure_map_swap hsym hratio)

open FinitePositiveKernel.GibbsReset

variable [DecidableEq n]

/-- Unitarity normalizes the Gibbs entropy law without a reversal hypothesis. -/
theorem unitary_entropyLaw_isProbabilityMeasure [Nonempty n] (K : n → ℝ)
    (U : Matrix.unitaryGroup n ℂ) :
    IsProbabilityMeasure (entropyLaw (gibbsWeights K 1)
      (fun f i ↦ Complex.normSq (U.val f i)) K) :=
  entropyLaw_isProbabilityMeasure K (fun i ↦ (gibbsWeights_pos K 1 i).le)
    (fun _ _ ↦ Complex.normSq_nonneg _) (gibbsWeights_normalized K 1)
    (QuantumNetwork.sum_normSq_col (M := U.val) (Matrix.UnitaryGroup.star_mul_self U))

/-- Symmetric transition probabilities give detailed fluctuation for the Gibbs entropy law.
The observable `K` may have repeated values. -/
theorem unitary_entropyLaw_detailedFluctuation (K : n → ℝ) (U : Matrix.unitaryGroup n ℂ)
    (hsym : ∀ i f, Complex.normSq (U.val i f) = Complex.normSq (U.val f i)) :
    LDP.DetailedFluctuation 1 1 (entropyLaw (gibbsWeights K 1)
      (fun f i ↦ Complex.normSq (U.val f i)) K) := by
  apply entropyLaw_detailedFluctuation hsym
  apply ratio_of_gibbs (c := (QuantumNetwork.FiniteGibbsClock.partition
    (FinitePositiveKernel.DiagonalLindblad.density K) 1)⁻¹)
  simp [gibbsWeights]

end SKEFTHawking.QuantumCrooks.FiniteTPM
