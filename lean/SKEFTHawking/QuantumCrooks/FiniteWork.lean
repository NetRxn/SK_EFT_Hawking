import SKEFTHawking.QuantumCrooks.Tasaki
import SKEFTHawking.FiniteGibbsReset

/-! Finite Gibbs two-point measurements with work grouped by energy difference. -/

noncomputable section

namespace SKEFTHawking.QuantumCrooks.FiniteTPM

open Matrix FinitePositiveKernel.GibbsReset FinitePositiveKernel.DiagonalLindblad
open QuantumNetwork.FiniteGibbsClock

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (U : Matrix.unitaryGroup n ℂ) (E₀ E₁ : n → ℝ) (β : ℝ)

/-- Born probability for a transition from i to f. -/
def transition (i f : n) : ℝ := Complex.normSq (U.val f i)

/-- Unitarity normalizes each column of the transition matrix. -/
theorem sum_transition (i : n) : ∑ f, transition U i f = 1 := by
  have h := congr_fun (congr_fun (UnitaryGroup.star_mul_self U) i) i
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have hr := congr_arg Complex.re h
  rw [Complex.re_sum, Complex.one_re] at hr
  convert hr using 1
  apply Finset.sum_congr rfl
  intro f _
  change Complex.normSq _ = (star (U.val f i) * U.val f i).re
  simp [Complex.normSq_apply]

/-- The adjoint protocol transposes transition probabilities. -/
theorem transition_reverse (i f : n) : transition U⁻¹ f i = transition U i f :=
  Complex.normSq_conj (U.val f i)

/-- Partition function of the diagonal Hamiltonian. -/
def Z (E : n → ℝ) (β : ℝ) : ℝ := partition (density E) β

/-- Joint probability of the two measurement outcomes. -/
def joint (i f : n) : ℝ := gibbsWeights E₀ β i * transition U i f

variable [Nonempty n]

/-- The partition function is strictly positive at every real temperature parameter. -/
theorem Z_pos : 0 < Z E₀ β := partition_pos (energy_hermitian E₀) β

/-- Every outcome pair has nonnegative probability. -/
theorem joint_nonneg (i f : n) : 0 ≤ joint U E₀ β i f :=
  mul_nonneg (gibbsWeights_pos E₀ β i).le (Complex.normSq_nonneg _)

/-- Total probability over all outcome pairs. -/
theorem sum_joint : ∑ i, ∑ f, joint U E₀ β i f = 1 := by
  simp only [joint, ← Finset.mul_sum, sum_transition, mul_one, gibbsWeights_normalized]

/-- Forward mass at W includes every outcome pair with the same energy difference. -/
def forward : WorkDistribution where
  P W := ∑ i, ∑ f, if E₁ f - E₀ i = W then joint U E₀ β i f else 0
  nonneg _ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun f _ ↦
    ite_nonneg (joint_nonneg U E₀ β i f) le_rfl

/-- Reverse the protocol by taking the adjoint and exchanging spectra. -/
def reverse : WorkDistribution := forward U⁻¹ E₁ E₀ β

/-- Distinct work values, including any with zero transition probability. -/
def gaps (A B : n → ℝ) : Finset ℝ :=
  Finset.univ.image fun p : n × n ↦ B p.2 - A p.1

/-- Grouping degenerate gaps preserves total mass. -/
theorem sum_forward : ∑ W ∈ gaps E₀ E₁, (forward U E₀ E₁ β).P W = 1 := by
  change (∑ W ∈ gaps E₀ E₁, ∑ i, ∑ f,
    if E₁ f - E₀ i = W then joint U E₀ β i f else 0) = 1
  rw [Finset.sum_comm, ← sum_joint U E₀ β]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  have hm : E₁ f - E₀ i ∈ gaps E₀ E₁ :=
    Finset.mem_image.mpr ⟨(i, f), Finset.mem_univ _, rfl⟩
  rw [Finset.sum_ite_eq, ite_eq_left hm]

/-- The reverse law has unit mass on the reversed gaps. -/
theorem sum_reverse : ∑ W ∈ gaps E₁ E₀, (reverse U E₀ E₁ β).P W = 1 :=
  sum_forward U⁻¹ E₁ E₀ β

/-- A normalized finite work law has a positive atom. -/
theorem exists_positive_atom : ∃ W, 0 < (forward U E₀ E₁ β).P W := by
  obtain ⟨W, _, hW⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_forward U E₀ E₁ β).trans_ne one_ne_zero)
  exact ⟨W, lt_of_le_of_ne ((forward U E₀ E₁ β).nonneg W) (Ne.symm hW)⟩

/-- Detailed balance for one pair of outcomes at its observed work. -/
theorem joint_crooks (i f : n) (W : ℝ) (h : E₁ f - E₀ i = W) :
    joint U E₀ β i f =
      Real.exp (β * W) * Z E₁ β / Z E₀ β * joint U⁻¹ E₁ β f i := by
  have h₀ := (Z_pos E₀ β).ne'
  have h₁ := (Z_pos E₁ β).ne'
  rw [joint, joint, transition_reverse]
  change (Z E₀ β)⁻¹ * Real.exp (-β * E₀ i) * transition U i f =
    _ * ((Z E₁ β)⁻¹ * Real.exp (-β * E₁ f) * transition U i f)
  rw [show -β * E₀ i = β * W + -β * E₁ f by rw [← h]; ring, Real.exp_add]
  field_simp

/-- Grouped Crooks law, valid also at zero inverse temperature. -/
theorem crooks (W : ℝ) :
    (forward U E₀ E₁ β).P W =
      Real.exp (β * W) * Z E₁ β / Z E₀ β * (reverse U E₀ E₁ β).P (-W) := by
  simp only [reverse, forward, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro f _
  have he : E₀ i - E₁ f = -W ↔ E₁ f - E₀ i = W := by
    rw [← neg_sub (E₁ f) (E₀ i), neg_inj]
  by_cases h : E₁ f - E₀ i = W
  · simpa only [he, h, ↓reduceIte] using joint_crooks U E₀ E₁ β i f W h
  · simp [he, h]

/-- Final minus initial free energy for nonzero β. -/
def deltaF (A B : n → ℝ) (b : ℝ) : ℝ := (Real.log (Z A b) - Real.log (Z B b)) / b

/-- Free-energy form of the grouped law. -/
theorem crooks_shifted (hβ : β ≠ 0) (W : ℝ) :
    (forward U E₀ E₁ β).P W =
      Real.exp (β * (W - deltaF E₀ E₁ β)) * (reverse U E₀ E₁ β).P (-W) := by
  rw [crooks, deltaF, mul_sub, mul_div_cancel₀ _ hβ, sub_sub_eq_add_sub,
    Real.exp_sub, Real.exp_add, Real.exp_log (Z_pos E₁ β), Real.exp_log (Z_pos E₀ β)]

/-- The unshifted predicate holds exactly when the two partition functions agree. -/
theorem isCrooksRatio_iff :
    IsCrooksRatio (forward U E₀ E₁ β) (reverse U E₀ E₁ β) β ↔ Z E₀ β = Z E₁ β := by
  have h₀ := (Z_pos E₀ β).ne'
  constructor
  · intro h
    obtain ⟨W, hW⟩ := exists_positive_atom U⁻¹ E₁ E₀ β
    have hr : (reverse U E₀ E₁ β).P (- -W) ≠ 0 := by
      rw [neg_neg]
      exact hW.ne'
    have he := mul_right_cancel₀ hr ((crooks U E₀ E₁ β (-W)).symm.trans (h (-W)))
    exact (mul_left_cancel₀ (Real.exp_pos _).ne' ((div_eq_iff h₀).mp he)).symm
  · intro h W
    rw [crooks, ← h, mul_div_cancel_right₀ _ h₀]

/-- The Gibbs TPM protocol as a temperature-indexed measurement scheme. -/
def scheme : MeasurementScheme where
  forward b := forward U E₀ E₁ b
  reverse b := reverse U E₀ E₁ b

/-- Stage 1 compatibility requires partition equality at every inverse temperature. -/
theorem isTasakiTPMScheme_iff :
    IsTasakiTPMScheme (scheme U E₀ E₁) ↔ ∀ b : ℝ, Z E₀ b = Z E₁ b :=
  forall_congr' fun b ↦ isCrooksRatio_iff U E₀ E₁ b

end SKEFTHawking.QuantumCrooks.FiniteTPM

end
