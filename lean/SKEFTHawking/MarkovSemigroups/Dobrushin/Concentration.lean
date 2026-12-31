import Mathlib
import SKEFTHawking.MarkovSemigroups.Dobrushin.Comparison

/-!
# Error bars for averages under Dobrushin's condition

For a Gibbs measure on finitely many sites with a finite spin space, whose influence matrix has
row sums and column sums at most `c < 1`, an observable `f` that moves by at most `δ i` when only
the spin at `i` changes satisfies

* `P(|f - E f| ≥ t) ≤ 2 exp(-2 t² (1 - c)² / ∑ i, δ i ^ 2)`,
* `Var f ≤ ∑ i, δ i ^ 2 / (4 (1 - c)²)`.

The proof reveals the spins one at a time. The change of the conditional mean caused by the value
revealed at `i` is at most `r i = ∑ j, δ j * D j i`, where `D` is the sum of the powers of the
influence matrix. Hoeffding's lemma is applied at each step to a variable confined to an interval
of length `r i`, which gives the constant `1/8` in the exponential moment.

In this library `influenceCoeff γ x y` is the influence of the spin at `y` on the law at `x`. The
sum defining `r i` therefore runs over the first index of `D`, and the estimate
`∑ r i ^ 2 ≤ ∑ δ i ^ 2 / (1 - c)²` uses the row bound and the column bound together.

Scope. The site set and the spin space are finite and the result holds only inside a proved
Dobrushin window. It concerns one configuration drawn from the Gibbs measure. It does not cover
hybrid Monte Carlo or an average over a run of correlated configurations.

Concentration under Dobrushin's condition is known: C. Külske, Commun. Math. Phys. 239 (2003), and
S. Chatterjee, *Concentration inequalities with exchangeable pairs* (2005). Chatterjee's bound
(Ph.D. thesis, Stanford, arXiv:math/0507526) has `1 - ‖C‖₂` in place of `2 (1 - c)²` and is
stronger when `c > 1/2`; the constant here is not claimed to be optimal. No novelty is claimed for
the mathematics.
-/

namespace SKEFTHawking.MarkovSemigroups

open MeasureTheory ProbabilityTheory CovarianceBoundMultisite

noncomputable section

/-! ## The deterministic estimate -/

section Deterministic

variable {I : Type*} [Fintype I]

/-- A nonnegative matrix with row and column sums at most `c` has transpose of `ℓ²` norm at most
`c`. -/
theorem sum_sq_transpose_mul_le (A : I → I → ℝ) (c : ℝ) (hA : ∀ i j, 0 ≤ A i j) (hc : 0 ≤ c)
    (hrow : ∀ i, ∑ j, A i j ≤ c) (hcol : ∀ j, ∑ i, A i j ≤ c) (r : I → ℝ) :
    ∑ i, (∑ j, A j i * r j) ^ 2 ≤ c ^ 2 * ∑ i, r i ^ 2 := by
  calc
    _ ≤ ∑ i, c * ∑ j, A j i * r j ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (f := fun j ↦ A j i) (g := fun j ↦ A j i * r j ^ 2) (fun j _ ↦ hA j i)
        (fun j _ ↦ mul_nonneg (hA j i) (sq_nonneg _)) (fun j _ ↦ le_of_eq (by ring))).trans ?_
      exact mul_le_mul_of_nonneg_right (hcol i)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA j i) (sq_nonneg _))
    _ = c * ∑ j, (∑ i, A j i) * r j ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ c * ∑ j, c * r j ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hc
      exact mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- If `0 ≤ r ≤ δ + Aᵀ r` for a nonnegative matrix with row and column sums at most `c < 1`, then
`∑ r i ^ 2 ≤ ∑ δ i ^ 2 / (1 - c) ^ 2`. The bound does not involve the number of sites. -/
theorem sum_sq_le_of_row_col (A : I → I → ℝ) (c : ℝ) (hA : ∀ i j, 0 ≤ A i j) (hc : 0 ≤ c)
    (hc₁ : c < 1) (hrow : ∀ i, ∑ j, A i j ≤ c) (hcol : ∀ j, ∑ i, A i j ≤ c)
    (δ r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (h : ∀ i, r i ≤ δ i + ∑ j, A j i * r j) :
    ∑ i, r i ^ 2 ≤ (∑ i, δ i ^ 2) / (1 - c) ^ 2 := by
  set R := √(∑ i, r i ^ 2)
  set E := √(∑ i, δ i ^ 2)
  have hR : R ^ 2 = ∑ i, r i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hE : E ^ 2 = ∑ i, δ i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hR₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hE₀ : 0 ≤ E := Real.sqrt_nonneg _
  have hT : √(∑ i, (∑ j, A j i * r j) ^ 2) ≤ c * R := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, hR]
    exact sum_sq_transpose_mul_le A c hA hc hrow hcol r
  have key : R ^ 2 ≤ R * E + R * (c * R) := by
    calc
      R ^ 2 ≤ ∑ i, (r i * δ i + r i * ∑ j, A j i * r j) := by
        rw [hR]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← mul_add, sq]
        exact mul_le_mul_of_nonneg_left (h i) (hr i)
      _ ≤ R * E + R * √(∑ i, (∑ j, A j i * r j) ^ 2) := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
          (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
      _ ≤ _ := by gcongr
  have hlin : R * (1 - c) ≤ E := by
    rcases hR₀.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact hE₀
    · refine le_of_mul_le_mul_left ?_ h0
      nlinarith
  rw [← hR, ← hE, le_div_iff₀ (by have : 0 < 1 - c := by linarith
                                  positivity), ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hR₀ (by linarith)) hlin 2

/-- The row bound alone gives no estimate of this kind. With every row sum equal to `1/2`, the
ratio of `∑ r i ^ 2` to `∑ δ i ^ 2` exceeds any prescribed `K`, even when `r = δ + Aᵀ r`. In the
example every site is influenced by site `0` only, so column `0` has a large sum. This is a
statement about nonnegative matrices, not about a Gibbs measure. -/
theorem row_bound_alone_insufficient (K : ℝ) :
    ∃ (n : ℕ) (A : Fin n → Fin n → ℝ) (δ r : Fin n → ℝ),
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1 / 2) ∧ (∀ i, 0 ≤ δ i) ∧ (∀ i, 0 ≤ r i) ∧
      (∀ i, r i = δ i + ∑ j, A j i * r j) ∧ K * ∑ i, δ i ^ 2 < ∑ i, r i ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_ge K
  refine ⟨n + 1, fun _ j ↦ if j = 0 then 1 / 2 else 0, fun _ ↦ 1,
    fun i ↦ if i = 0 then (n : ℝ) + 2 else 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp only; split_ifs <;> norm_num
  · intro i; simp
  · intro i; norm_num
  · intro i; dsimp only; split_ifs <;> positivity
  · intro i
    by_cases hi : i = 0
    · simp [hi, Fin.sum_univ_succ, Fin.succ_ne_zero]; ring
    · simp [hi]
  · have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp [Fin.sum_univ_succ, Fin.succ_ne_zero]
    nlinarith

end Deterministic

/-! ## Revealing the coordinates one at a time -/

section Reveal

variable {I S : Type*} [DecidableEq I] [Fintype I] [Fintype S] [MeasurableSpace S]
  [MeasurableSingletonClass S]

/-- The value revealed at `i`, after the sites in `N`, moves the conditional mean of `f` by at
most `r i`. Only values of positive probability are compared. -/
def ConditionalRangeBound (μ : Measure (SpinConfig I S)) (f : SpinConfig I S → ℝ)
    (r : I → ℝ) : Prop :=
  ∀ (N : Finset I) (i : I), i ∉ N → ∀ a a' : I → S, (∀ j, j ≠ i → a j = a' j) →
    μ (multiFiber (insert i N) a) ≠ 0 → μ (multiFiber (insert i N) a') ≠ 0 →
    |∫ σ, f σ ∂condFiniteSupportMeasure μ (insert i N) a -
      ∫ σ, f σ ∂condFiniteSupportMeasure μ (insert i N) a'| ≤ r i

omit [Fintype I] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
lemma multiFiber_insert_update (N : Finset I) (i : I) (hi : i ∉ N) (a : I → S) (v : S) :
    multiFiber (insert i N) (Function.update a i v) = multiFiber N a ∩ {σ | σ i = v} := by
  ext σ
  simp only [mem_multiFiber, Finset.forall_mem_insert, Function.update_self, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  rw [and_comm]
  refine and_congr_left fun _ ↦ forall₂_congr fun w hw ↦ ?_
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hi)]

omit [Fintype I] [Fintype S] in
/-- The law of the next revealed spin. -/
lemma marginal_cond_singleton (μ : Measure (SpinConfig I S)) (N : Finset I) (i : I) (hi : i ∉ N)
    (a : I → S) (v : S) :
    marginalAtSite (condFiniteSupportMeasure μ N a) i {v} =
      (μ (multiFiber N a))⁻¹ * μ (multiFiber (insert i N) (Function.update a i v)) := by
  rw [marginalAtSite_apply _ _ (measurableSet_singleton v), multiFiber_insert_update N i hi,
    condFiniteSupportMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_multiFiber N a), Set.inter_comm]
  rfl

/-- Averaging over the next revealed spin recovers the conditional mean. -/
lemma integral_cond_eq_integral_reveal (μ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ]
    (N : Finset I) (i : I) (hi : i ∉ N) (a : I → S) (hpos : μ (multiFiber N a) ≠ 0)
    (g : SpinConfig I S → ℝ) :
    ∫ σ, g σ ∂condFiniteSupportMeasure μ N a =
      ∫ v, (∫ σ, g σ ∂condFiniteSupportMeasure μ (insert i N) (Function.update a i v))
        ∂marginalAtSite (condFiniteSupportMeasure μ N a) i := by
  have := isProbabilityMeasure_condFiniteSupportMeasure μ N a hpos (measure_ne_top _ _)
  have hU : multiFiber N a = ⋃ v : S, multiFiber (insert i N) (Function.update a i v) := by
    ext σ; simp [multiFiber_insert_update N i hi]
  have hsum : ∫ σ in multiFiber N a, g σ ∂μ =
      ∑ v, ∫ σ in multiFiber (insert i N) (Function.update a i v), g σ ∂μ := by
    conv_lhs => rw [hU]
    refine integral_iUnion_fintype (fun v ↦ measurableSet_multiFiber _ _) ?_
      (fun v ↦ Integrable.of_finite)
    intro v w hvw
    refine Set.disjoint_left.2 fun σ hv hw ↦ hvw ?_
    change σ ∈ multiFiber _ _ at hv hw
    rw [multiFiber_insert_update N i hi] at hv hw
    exact hv.2.symm.trans hw.2
  have hL : ∫ σ, g σ ∂condFiniteSupportMeasure μ N a =
      (μ (multiFiber N a)).toReal⁻¹ * ∫ σ in multiFiber N a, g σ ∂μ := by
    rw [condFiniteSupportMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rw [hL, hsum, Finset.mul_sum, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Measure.real, marginal_cond_singleton μ N i hi, condFiniteSupportMeasure,
    integral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    smul_eq_mul, smul_eq_mul]
  by_cases h0 : μ (multiFiber (insert i N) (Function.update a i v)) = 0
  · rw [setIntegral_measure_zero _ h0]; simp
  · have : (μ (multiFiber (insert i N) (Function.update a i v))).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩
    field_simp

omit [Fintype I] in
/-- The conditional mean, as a function of the next revealed spin, lies almost surely in an
interval of length `r i`. -/
lemma exists_reveal_interval (μ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ]
    (f : SpinConfig I S → ℝ) (r : I → ℝ) (hr : ConditionalRangeBound μ f r)
    (N : Finset I) (i : I) (hi : i ∉ N) (a : I → S) (hpos : μ (multiFiber N a) ≠ 0) :
    ∃ lo : ℝ, ∀ᵐ v ∂marginalAtSite (condFiniteSupportMeasure μ N a) i,
      (∫ σ, f σ ∂condFiniteSupportMeasure μ (insert i N) (Function.update a i v)) ∈
        Set.Icc lo (lo + r i) := by
  classical
  have := isProbabilityMeasure_condFiniteSupportMeasure μ N a hpos (measure_ne_top _ _)
  set ρ := marginalAtSite (condFiniteSupportMeasure μ N a) i
  set m : S → ℝ := fun v ↦
    ∫ σ, f σ ∂condFiniteSupportMeasure μ (insert i N) (Function.update a i v)
  have hne : (Finset.univ.filter fun v ↦ ρ {v} ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have hf : ∀ᵐ _v ∂ρ, False := ae_iff_of_countable.2 fun v hv ↦ h (Finset.mem_univ v) hv
    exact hf.exists.elim fun _ h ↦ h
  obtain ⟨v₀, hv₀, hmin⟩ := Finset.exists_min_image _ m hne
  have hμ (v : S) (hv : ρ {v} ≠ 0) :
      μ (multiFiber (insert i N) (Function.update a i v)) ≠ 0 := by
    intro h0
    apply hv
    rw [marginal_cond_singleton μ N i hi, h0, mul_zero]
  refine ⟨m v₀, ae_iff_of_countable.2 fun v hv ↦ ⟨hmin v (by simpa using hv), ?_⟩⟩
  have h := hr N i hi (Function.update a i v) (Function.update a i v₀)
    (fun j hj ↦ by rw [Function.update_of_ne hj, Function.update_of_ne hj]) (hμ v hv)
    (hμ v₀ (Finset.mem_filter.1 hv₀).2)
  have h' := (abs_le.1 h).2
  change m v ≤ m v₀ + r i
  change m v - m v₀ ≤ r i at h'
  linarith

omit [Fintype S] in
/-- Once every spin is revealed the observable is constant. -/
lemma ae_eq_condMean_univ (μ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ]
    (f : SpinConfig I S → ℝ) (a : I → S) (hpos : μ (multiFiber Finset.univ a) ≠ 0) :
    ∀ᵐ σ ∂condFiniteSupportMeasure μ Finset.univ a,
      f σ - ∫ τ, f τ ∂condFiniteSupportMeasure μ Finset.univ a = 0 := by
  have := isProbabilityMeasure_condFiniteSupportMeasure μ Finset.univ a hpos (measure_ne_top _ _)
  have h : ∀ᵐ σ ∂condFiniteSupportMeasure μ Finset.univ a, f σ = f a := by
    filter_upwards [ae_mem_multiFiber_condFiniteSupport μ Finset.univ a] with σ hσ
    exact congrArg f (funext fun w ↦ hσ w (Finset.mem_univ w))
  have hm : ∫ τ, f τ ∂condFiniteSupportMeasure μ Finset.univ a = f a := by
    rw [integral_congr_ae h]; simp
  filter_upwards [h] with σ hσ
  rw [hσ, hm, sub_self]

/-- Exponential moments with the sites in `N` revealed and those in `U` still random. -/
lemma reveal_exp_moment_le (μ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ]
    (f : SpinConfig I S → ℝ) (r : I → ℝ) (hr : ConditionalRangeBound μ f r) (s : ℝ)
    (U : Finset I) : ∀ N : Finset I, Disjoint N U → N ∪ U = Finset.univ → ∀ a : I → S,
      μ (multiFiber N a) ≠ 0 →
      ∫ σ, Real.exp (s * (f σ - ∫ τ, f τ ∂condFiniteSupportMeasure μ N a))
        ∂condFiniteSupportMeasure μ N a ≤ Real.exp (s ^ 2 * (∑ i ∈ U, r i ^ 2) / 8) := by
  induction U using Finset.induction_on with
  | empty =>
    intro N _ hN a hpos
    rw [Finset.union_empty] at hN
    subst hN
    have := isProbabilityMeasure_condFiniteSupportMeasure μ _ a hpos (measure_ne_top _ _)
    have h : ∀ᵐ σ ∂condFiniteSupportMeasure μ Finset.univ a,
        Real.exp (s * (f σ - ∫ τ, f τ ∂condFiniteSupportMeasure μ Finset.univ a)) = 1 := by
      filter_upwards [ae_eq_condMean_univ μ f a hpos] with σ hσ
      rw [hσ, mul_zero, Real.exp_zero]
    rw [integral_congr_ae h]; simp
  | insert i U hiU ih =>
    intro N hdisj hN a hpos
    rw [Finset.disjoint_insert_right] at hdisj
    obtain ⟨hi, hNU⟩ := hdisj
    have := isProbabilityMeasure_condFiniteSupportMeasure μ N a hpos (measure_ne_top _ _)
    obtain ⟨lo, hlo⟩ := exists_reveal_interval μ f r hr N i hi a hpos
    have hmean := integral_cond_eq_integral_reveal μ N i hi a hpos f
    rw [integral_cond_eq_integral_reveal μ N i hi a hpos]
    set ρ := marginalAtSite (condFiniteSupportMeasure μ N a) i with hρ
    set m : S → ℝ := fun v ↦
      ∫ σ, f σ ∂condFiniteSupportMeasure μ (insert i N) (Function.update a i v) with hm
    rw [hmean]
    set M := ∫ v, m v ∂ρ
    set K := Real.exp (s ^ 2 * (∑ j ∈ U, r j ^ 2) / 8)
    have hstep : ∀ᵐ v ∂ρ,
        ∫ σ, Real.exp (s * (f σ - M))
          ∂condFiniteSupportMeasure μ (insert i N) (Function.update a i v) ≤
          Real.exp (s * (m v - M)) * K := by
      refine ae_iff_of_countable.2 fun v hv ↦ ?_
      have hv' : μ (multiFiber (insert i N) (Function.update a i v)) ≠ 0 := by
        intro h0
        apply hv
        rw [hρ, marginal_cond_singleton μ N i hi, h0, mul_zero]
      have hI := ih (insert i N) (Finset.disjoint_insert_left.2 ⟨hiU, hNU⟩)
        (by rw [← hN]; ext j; simp only [Finset.mem_union, Finset.mem_insert]; tauto)
        (Function.update a i v) hv'
      have hsplit (σ : SpinConfig I S) : Real.exp (s * (f σ - M)) =
          Real.exp (s * (m v - M)) * Real.exp (s * (f σ - m v)) := by
        rw [← Real.exp_add]; congr 1; ring
      simp_rw [hsplit]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le
    have hoeff := (hasSubgaussianMGF_of_mem_Icc (μ := ρ) (X := m)
      (measurable_of_finite m).aemeasurable hlo).mgf_le s
    have hoeff' : ∫ v, Real.exp (s * (m v - M)) ∂ρ ≤ Real.exp (s ^ 2 * r i ^ 2 / 8) := by
      refine hoeff.trans (le_of_eq ?_)
      congr 1
      push_cast
      rw [add_sub_cancel_left, div_pow, Real.norm_eq_abs, sq_abs]
      ring
    refine (integral_mono_ae Integrable.of_finite Integrable.of_finite hstep).trans ?_
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right hoeff' (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add, Finset.sum_insert hiU]
    congr 1; ring

/-- Second moments with the sites in `N` revealed and those in `U` still random. -/
lemma reveal_second_moment_le (μ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ]
    (f : SpinConfig I S → ℝ) (r : I → ℝ) (hr : ConditionalRangeBound μ f r)
    (U : Finset I) : ∀ N : Finset I, Disjoint N U → N ∪ U = Finset.univ → ∀ a : I → S,
      μ (multiFiber N a) ≠ 0 →
      ∫ σ, (f σ - ∫ τ, f τ ∂condFiniteSupportMeasure μ N a) ^ 2
        ∂condFiniteSupportMeasure μ N a ≤ (∑ i ∈ U, r i ^ 2) / 4 := by
  induction U using Finset.induction_on with
  | empty =>
    intro N _ hN a hpos
    rw [Finset.union_empty] at hN
    subst hN
    have h : ∀ᵐ σ ∂condFiniteSupportMeasure μ Finset.univ a,
        (f σ - ∫ τ, f τ ∂condFiniteSupportMeasure μ Finset.univ a) ^ 2 = 0 := by
      filter_upwards [ae_eq_condMean_univ μ f a hpos] with σ hσ
      rw [hσ]; norm_num
    rw [integral_congr_ae h]; simp
  | insert i U hiU ih =>
    intro N hdisj hN a hpos
    rw [Finset.disjoint_insert_right] at hdisj
    obtain ⟨hi, hNU⟩ := hdisj
    have := isProbabilityMeasure_condFiniteSupportMeasure μ N a hpos (measure_ne_top _ _)
    obtain ⟨lo, hlo⟩ := exists_reveal_interval μ f r hr N i hi a hpos
    have hmean := integral_cond_eq_integral_reveal μ N i hi a hpos f
    rw [integral_cond_eq_integral_reveal μ N i hi a hpos]
    set ρ := marginalAtSite (condFiniteSupportMeasure μ N a) i with hρ
    set m : S → ℝ := fun v ↦
      ∫ σ, f σ ∂condFiniteSupportMeasure μ (insert i N) (Function.update a i v) with hm
    rw [hmean]
    set M := ∫ v, m v ∂ρ with hM
    have hstep : ∀ᵐ v ∂ρ,
        ∫ σ, (f σ - M) ^ 2
          ∂condFiniteSupportMeasure μ (insert i N) (Function.update a i v) ≤
          (∑ j ∈ U, r j ^ 2) / 4 + (m v - M) ^ 2 := by
      refine ae_iff_of_countable.2 fun v hv ↦ ?_
      have hv' : μ (multiFiber (insert i N) (Function.update a i v)) ≠ 0 := by
        intro h0
        apply hv
        rw [hρ, marginal_cond_singleton μ N i hi, h0, mul_zero]
      have := isProbabilityMeasure_condFiniteSupportMeasure μ (insert i N)
        (Function.update a i v) hv' (measure_ne_top _ _)
      have hI := ih (insert i N) (Finset.disjoint_insert_left.2 ⟨hiU, hNU⟩)
        (by rw [← hN]; ext j; simp only [Finset.mem_union, Finset.mem_insert]; tauto)
        (Function.update a i v) hv'
      have hsplit (σ : SpinConfig I S) : (f σ - M) ^ 2 =
          (f σ - m v) ^ 2 + (2 * (m v - M) * (f σ - m v) + (m v - M) ^ 2) := by ring
      simp_rw [hsplit]
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
        integral_sub Integrable.of_finite Integrable.of_finite]
      simp only [integral_const, probReal_univ, one_smul]
      change _ + (2 * (m v - M) * (m v - m v) + _) ≤ _
      rw [sub_self, mul_zero, zero_add]
      exact add_le_add hI le_rfl
    have hpop := variance_le_sq_of_bounded (μ := ρ) (X := m) hlo
      (measurable_of_finite m).aemeasurable
    rw [variance_eq_integral (measurable_of_finite m).aemeasurable, ← hM] at hpop
    refine (integral_mono_ae Integrable.of_finite Integrable.of_finite hstep).trans ?_
    rw [integral_add Integrable.of_finite Integrable.of_finite, Finset.sum_insert hiU]
    simp only [integral_const, probReal_univ, one_smul]
    have : ((lo + r i - lo) / 2) ^ 2 = r i ^ 2 / 4 := by ring
    linarith

omit [Fintype I] [Fintype S] [MeasurableSingletonClass S] in
lemma condFiniteSupportMeasure_empty (μ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ]
    (a : I → S) : condFiniteSupportMeasure μ ∅ a = μ := by
  have : multiFiber (∅ : Finset I) a = Set.univ := by ext σ; simp [mem_multiFiber]
  simp [condFiniteSupportMeasure, this]

/-- Exponential moment bound for the sequential revealing of coordinates, with the constant `1/8`
of the centred range form of Hoeffding's lemma. -/
theorem exp_moment_le_of_conditionalRangeBound (μ : Measure (SpinConfig I S))
    [IsProbabilityMeasure μ] (f : SpinConfig I S → ℝ) (r : I → ℝ)
    (hr : ConditionalRangeBound μ f r) (s : ℝ) :
    ∫ σ, Real.exp (s * (f σ - ∫ τ, f τ ∂μ)) ∂μ ≤ Real.exp (s ^ 2 * (∑ i, r i ^ 2) / 8) := by
  obtain ⟨a⟩ : Nonempty (I → S) := nonempty_of_isProbabilityMeasure μ
  have h := reveal_exp_moment_le μ f r hr s Finset.univ ∅ (by simp) (by simp) a
    (by simp [multiFiber])
  rwa [condFiniteSupportMeasure_empty] at h

/-- Variance bound for the sequential revealing of coordinates. -/
theorem variance_le_of_conditionalRangeBound (μ : Measure (SpinConfig I S))
    [IsProbabilityMeasure μ] (f : SpinConfig I S → ℝ) (r : I → ℝ)
    (hr : ConditionalRangeBound μ f r) :
    variance f μ ≤ (∑ i, r i ^ 2) / 4 := by
  obtain ⟨a⟩ : Nonempty (I → S) := nonempty_of_isProbabilityMeasure μ
  have h := reveal_second_moment_le μ f r hr Finset.univ ∅ (by simp) (by simp) a
    (by simp [multiFiber])
  rw [condFiniteSupportMeasure_empty] at h
  rwa [variance_eq_integral (measurable_of_finite f).aemeasurable]

omit [DecidableEq I] in
/-- An exponential moment bound `exp(s² V / 8)` gives the two-sided tail `2 exp(-2 t² / V)`. If
`V` vanishes, division by zero makes the right side `2` and the statement carries no
information. -/
lemma two_sided_tail_of_exp_moment (μ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ]
    (X : SpinConfig I S → ℝ) (V : ℝ) (hV : 0 ≤ V)
    (h : ∀ s, ∫ σ, Real.exp (s * X σ) ∂μ ≤ Real.exp (s ^ 2 * V / 8)) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {σ | t ≤ |X σ|} ≤ 2 * Real.exp (-2 * t ^ 2 / V) := by
  have hs : HasSubgaussianMGF X ⟨V / 4, by positivity⟩ μ :=
    { integrable_exp_mul := fun _ ↦ Integrable.of_finite
      mgf_le := fun s ↦ (h s).trans (le_of_eq (by
        congr 1
        change s ^ 2 * V / 8 = V / 4 * s ^ 2 / 2
        ring)) }
  have he : -t ^ 2 / (2 * (V / 4)) = -2 * t ^ 2 / V := by
    rcases hV.eq_or_lt with h0 | h0
    · simp [← h0]
    · field_simp; ring
  have h₁ : μ.real {σ | t ≤ X σ} ≤ Real.exp (-t ^ 2 / (2 * (V / 4))) := hs.measure_ge_le ht
  have h₂ : μ.real {σ | t ≤ (-X) σ} ≤ Real.exp (-t ^ 2 / (2 * (V / 4))) :=
    hs.neg.measure_ge_le ht
  rw [he] at h₁ h₂
  calc
    _ ≤ μ.real ({σ | t ≤ X σ} ∪ {σ | t ≤ (-X) σ}) := by
      refine measureReal_mono ?_
      intro σ hσ
      exact le_abs.1 (show t ≤ |X σ| from hσ)
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith)

/-- Two-sided tail for the sequential revealing of coordinates. If every `r i` vanishes, division
by zero makes the right side `2` and the statement carries no information. -/
theorem tail_le_of_conditionalRangeBound (μ : Measure (SpinConfig I S))
    [IsProbabilityMeasure μ] (f : SpinConfig I S → ℝ) (r : I → ℝ)
    (hr : ConditionalRangeBound μ f r) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {σ | t ≤ |f σ - ∫ τ, f τ ∂μ|} ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ i, r i ^ 2) :=
  two_sided_tail_of_exp_moment μ (fun σ ↦ f σ - ∫ τ, f τ ∂μ) _
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (exp_moment_le_of_conditionalRangeBound μ f r hr) t ht

end Reveal

/-! ## The Gibbs step -/

section Gibbs

variable {I S : Type*} [DecidableEq I] [Fintype I]

/-- `f` moves by at most `δ i` when only the spin at `i` changes. -/
def SiteOscillationBound (f : SpinConfig I S → ℝ) (δ : I → ℝ) : Prop :=
  ∀ (i : I) (σ τ : SpinConfig I S), (∀ j, j ≠ i → σ j = τ j) → |f σ - f τ| ≤ δ i

omit [DecidableEq I] [Fintype I] in
/-- Oscillation bounds are nonnegative as soon as a configuration exists. -/
lemma SiteOscillationBound.nonneg [Nonempty (SpinConfig I S)] {f : SpinConfig I S → ℝ}
    {δ : I → ℝ} (hf : SiteOscillationBound f δ) (i : I) : 0 ≤ δ i := by
  obtain ⟨σ⟩ := ‹Nonempty (SpinConfig I S)›
  exact (abs_nonneg _).trans (hf i σ σ fun _ _ ↦ rfl)

/-- Two configurations are joined by changing the disagreeing sites one at a time. -/
lemma SiteOscillationBound.abs_sub_le {f : SpinConfig I S → ℝ} {δ : I → ℝ}
    (hf : SiteOscillationBound f δ) (σ τ : SpinConfig I S) :
    |f σ - f τ| ≤ ∑ j, {p : SpinConfig I S × SpinConfig I S | p.1 j ≠ p.2 j}.indicator
      (fun _ ↦ δ j) (σ, τ) := by
  classical
  suffices H : ∀ (D : Finset I) (σ τ : SpinConfig I S), (∀ j, j ∉ D → σ j = τ j) →
      |f σ - f τ| ≤ ∑ j ∈ D, if σ j ≠ τ j then δ j else 0 by
    refine (H Finset.univ σ τ fun j hj ↦ absurd (Finset.mem_univ j) hj).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Set.indicator_apply]
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro σ τ h
    have : σ = τ := funext fun j ↦ h j (Finset.notMem_empty j)
    simp [this]
  | insert i D hi ih =>
    intro σ τ h
    set ρ := Function.update σ i (τ i) with hρ
    have h₁ : |f σ - f ρ| ≤ if σ i ≠ τ i then δ i else 0 := by
      split_ifs with hne
      · exact hf i σ ρ fun j hj ↦ (Function.update_of_ne hj _ _).symm
      · have : ρ = σ := by rw [hρ, ← not_not.1 hne, Function.update_eq_self]
        simp [this]
    have h₂ := ih ρ τ fun j hj ↦ by
      by_cases hji : j = i
      · subst hji; exact Function.update_self _ _ _
      · rw [hρ, Function.update_of_ne hji]
        exact h j (by simp [hji, hj])
    have h₃ : (∑ j ∈ D, if ρ j ≠ τ j then δ j else 0) =
        ∑ j ∈ D, if σ j ≠ τ j then δ j else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hρ, Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [Finset.sum_insert hi, ← h₃]
    exact (_root_.abs_sub_le _ (f ρ) _).trans (add_le_add h₁ h₂)

variable [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- A coupling bounds the difference of two means by the disagreement probabilities. -/
lemma SiteOscillationBound.abs_integral_sub_le {f : SpinConfig I S → ℝ} {δ : I → ℝ}
    (hf : SiteOscillationBound f δ) (ν ν' : Measure (SpinConfig I S))
    (P : Measure (SpinConfig I S × SpinConfig I S)) (hP : IsCoupling P ν ν') :
    |∫ σ, f σ ∂ν - ∫ σ, f σ ∂ν'| ≤ ∑ j, δ j * (P {p | p.1 j ≠ p.2 j}).toReal := by
  have := hP.isProb
  have hfm := measurable_of_finite f
  have hint (g : SpinConfig I S × SpinConfig I S → ℝ) : Integrable g P := Integrable.of_finite
  have hset (j : I) : MeasurableSet {p : SpinConfig I S × SpinConfig I S | p.1 j ≠ p.2 j} :=
    (Set.toFinite _).measurableSet
  have h₁ : ∫ σ, f σ ∂ν = ∫ p, f p.1 ∂P := by
    rw [← hP.fst_marginal]
    exact integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable
  have h₂ : ∫ σ, f σ ∂ν' = ∫ p, f p.2 ∂P := by
    rw [← hP.snd_marginal]
    exact integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable
  have h₃ (j : I) : ∫ p, {p : SpinConfig I S × SpinConfig I S | p.1 j ≠ p.2 j}.indicator
      (fun _ ↦ δ j) p ∂P = δ j * (P {p | p.1 j ≠ p.2 j}).toReal := by
    rw [integral_indicator_const _ (hset j), smul_eq_mul, mul_comm, Measure.real]
  rw [h₁, h₂, ← integral_sub (hint _) (hint _)]
  calc
    _ ≤ ∫ p, |f p.1 - f p.2| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ p, ∑ j, {p : SpinConfig I S × SpinConfig I S | p.1 j ≠ p.2 j}.indicator
        (fun _ ↦ δ j) p ∂P :=
      integral_mono (hint _) (hint _) fun p ↦ hf.abs_sub_le p.1 p.2
    _ = _ := by
      rw [integral_finsetSum _ fun _ _ ↦ hint _]
      exact Finset.sum_congr rfl fun j _ ↦ h₃ j

omit [Fintype S] [MeasurableSingletonClass S] in
/-- The singleton law at `z` depends only on the sites that influence `z`. -/
lemma condDist_cylinder_eq_of_agree (γ : GibbsSpec I S) (z : I) (B : Set S)
    (hB : MeasurableSet B) (σ τ : SpinConfig I S)
    (h : ∀ w, influenceCoeff γ z w ≠ 0 → σ w = τ w) :
    (γ.condDist {z} σ ((fun x ↦ x z) ⁻¹' B)).toReal =
      (γ.condDist {z} τ ((fun x ↦ x z) ⁻¹' B)).toReal := by
  classical
  have htv := tvDist_marginal_le_influenceCoeff_sum γ z σ τ
  have h0 : ∑ w, influenceCoeff γ z w * (if σ w = τ w then (0 : ℝ) else 1) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : influenceCoeff γ z w = 0
    · rw [hw, zero_mul]
    · simp [h w hw]
  rw [h0] at htv
  have := (abs_toReal_sub_le_tvDist (marginalAtSite (γ.condDist {z} σ) z)
    (marginalAtSite (γ.condDist {z} τ) z) B hB).trans htv
  rw [marginalAtSite_apply _ _ hB, marginalAtSite_apply _ _ hB] at this
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))

variable (γ : GibbsSpec I S) (c : ℝ) (hc : 0 ≤ c) (hc₁ : c < 1)
  (hrow : ∀ x, ∑ y, influenceCoeff γ x y ≤ c)

include hc hc₁ hrow

/-- One coupling of the two conditional laws disagrees at `j` with probability at most `D j i`,
the resolvent entry for the influence of `i` on `j`. Only the row bound is used. -/
theorem revealed_coupling (μ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ]
    (hμ : IsGibbsMeasure γ μ) (N : Finset I) (i : I) (a a' : I → S)
    (haa' : ∀ j, j ≠ i → a j = a' j) (hpos : μ (multiFiber (insert i N) a) ≠ 0)
    (hpos' : μ (multiFiber (insert i N) a') ≠ 0) :
    ∃ P : Measure (SpinConfig I S × SpinConfig I S),
      IsCoupling P (condFiniteSupportMeasure μ (insert i N) a)
        (condFiniteSupportMeasure μ (insert i N) a') ∧
      ∀ j, (P {p | p.1 j ≠ p.2 j}).toReal ≤ neumannSeriesCoeff γ j i := by
  have := isProbabilityMeasure_condFiniteSupportMeasure μ _ a hpos (measure_ne_top _ _)
  have := isProbabilityMeasure_condFiniteSupportMeasure μ _ a' hpos' (measure_ne_top _ _)
  have hfs : ∀ z, (Function.support fun x ↦ influenceCoeff γ z x).Finite := fun z ↦ Set.toFinite _
  obtain ⟨P, hP, hstep⟩ := dobrushin_iterated_coupling_exists γ
    (condFiniteSupportMeasure μ (insert i N) a) (condFiniteSupportMeasure μ (insert i N) a')
    {z | z ∉ insert i N}
    (fun z hz A hA ↦ condFiniteSupportMeasure_dlr_at_site γ μ hμ _ a hpos z hz A hA)
    (fun z hz A hA ↦ condFiniteSupportMeasure_dlr_at_site γ μ hμ _ a' hpos' z hz A hA)
    hfs (fun z B hB σ τ h ↦ condDist_cylinder_eq_of_agree γ z B hB σ τ fun w hw ↦
      h w ((hfs z).mem_toFinset.2 hw))
  have hPp := hP.isProb
  have hle (j : I) : (P {p | p.1 j ≠ p.2 j}).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  refine ⟨P, hP, fun j ↦ ?_⟩
  have h := comparison_neumann γ c hc hrow hc₁ (fun x ↦ if x = i then 1 else 0)
    (fun j ↦ (P {p | p.1 j ≠ p.2 j}).toReal) ?_ hle j
  · simpa using h
  intro z
  have hnn : 0 ≤ ∑ w, influenceCoeff γ z w * (P {p | p.1 w ≠ p.2 w}).toReal :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (influenceCoeff_nonneg γ z w) ENNReal.toReal_nonneg
  by_cases hzi : z = i
  · simp only [ite_eq_left hzi]
    linarith [hle z]
  by_cases hzN : z ∈ insert i N
  · have h₁ : ∀ᵐ p ∂P, p.1 ∈ multiFiber (insert i N) a :=
      ae_of_ae_map measurable_fst.aemeasurable
        (hP.fst_marginal.symm ▸ ae_mem_multiFiber_condFiniteSupport μ (insert i N) a)
    have h₂ : ∀ᵐ p ∂P, p.2 ∈ multiFiber (insert i N) a' :=
      ae_of_ae_map measurable_snd.aemeasurable
        (hP.snd_marginal.symm ▸ ae_mem_multiFiber_condFiniteSupport μ (insert i N) a')
    have h₃ : ∀ᵐ p ∂P, ¬ p.1 z ≠ p.2 z := by
      filter_upwards [h₁, h₂] with p hp hp'
      exact not_not.2 ((hp z hzN).trans ((haa' z hzi).trans (hp' z hzN).symm))
    have h₄ : P {p | p.1 z ≠ p.2 z} = 0 := by simpa [ae_iff] using h₃
    simp only [ite_eq_right hzi, h₄, ENNReal.toReal_zero]
    linarith
  · have h := hstep z hzN
    rw [tsum_fintype] at h
    simpa only [ite_eq_right hzi, zero_add] using h

/-- Changing the value just revealed at `i` moves the conditional mean of `f` by at most
`∑ j, δ j * D j i`. Only the row bound is used. -/
theorem gibbs_conditionalRangeBound (μ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ]
    (hμ : IsGibbsMeasure γ μ) (f : SpinConfig I S → ℝ) (δ : I → ℝ)
    (hf : SiteOscillationBound f δ) :
    ConditionalRangeBound μ f fun i ↦ ∑ j, δ j * neumannSeriesCoeff γ j i := by
  have : Nonempty (SpinConfig I S) := nonempty_of_isProbabilityMeasure μ
  intro N i _ a a' haa' hpos hpos'
  obtain ⟨P, hP, hd⟩ := revealed_coupling γ c hc hc₁ hrow μ hμ N i a a' haa' hpos hpos'
  exact (hf.abs_integral_sub_le _ _ P hP).trans
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hd j) (hf.nonneg j))

omit [Fintype S] [MeasurableSingletonClass S] in
/-- The resolvent satisfies `D = 1 + D C`. -/
lemma neumannSeriesCoeff_right_step (j i : I) :
    neumannSeriesCoeff γ j i =
      (if j = i then 1 else 0) + ∑ k, neumannSeriesCoeff γ j k * influenceCoeff γ k i := by
  have hs := comparison_coefficient_summable γ c hc hrow hc₁ j
  unfold neumannSeriesCoeff
  rw [(hs i).tsum_eq_zero_add]
  simp only [iterateInfluence, tsum_fintype]
  rw [Summable.tsum_finsetSum fun k _ ↦ (hs k).mul_right _]
  simp_rw [tsum_mul_right]

omit [Fintype S] [MeasurableSingletonClass S] in
/-- The deterministic estimate applied to the influence matrix. -/
theorem sum_sq_resolvent_le (hcol : ∀ y, ∑ x, influenceCoeff γ x y ≤ c) (δ : I → ℝ)
    (hδ : ∀ i, 0 ≤ δ i) :
    ∑ i, (∑ j, δ j * neumannSeriesCoeff γ j i) ^ 2 ≤ (∑ i, δ i ^ 2) / (1 - c) ^ 2 := by
  refine sum_sq_le_of_row_col (influenceCoeff γ) c (influenceCoeff_nonneg γ) hc hc₁ hrow hcol δ _
    (fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hδ j) (neumannSeriesCoeff_nonneg γ j i))
    fun i ↦ le_of_eq ?_
  calc
    _ = ∑ j, (δ j * (if j = i then 1 else 0) +
        ∑ k, δ j * (neumannSeriesCoeff γ j k * influenceCoeff γ k i)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neumannSeriesCoeff_right_step γ c hc hc₁ hrow j i, mul_add, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ## Concentration for Gibbs measures -/

variable (hcol : ∀ y, ∑ x, influenceCoeff γ x y ≤ c)
  (μ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure γ μ)
  (f : SpinConfig I S → ℝ) (δ : I → ℝ) (hf : SiteOscillationBound f δ)

include hcol hμ hf

/-- Exponential moments of an observable under Dobrushin's condition. -/
theorem dobrushin_exp_moment_le (s : ℝ) :
    ∫ σ, Real.exp (s * (f σ - ∫ τ, f τ ∂μ)) ∂μ ≤
      Real.exp (s ^ 2 * ((∑ i, δ i ^ 2) / (1 - c) ^ 2) / 8) := by
  have : Nonempty (SpinConfig I S) := nonempty_of_isProbabilityMeasure μ
  refine (exp_moment_le_of_conditionalRangeBound μ f _
    (gibbs_conditionalRangeBound γ c hc hc₁ hrow μ hμ f δ hf) s).trans ?_
  have := sum_sq_resolvent_le γ c hc hc₁ hrow hcol δ hf.nonneg
  gcongr

/-- **Error bar with a proof.** Under Dobrushin's condition with row and column sums at most `c`,
`P(|f - E f| ≥ t) ≤ 2 exp(-2 t² (1 - c)² / ∑ δ i ^ 2)`. If every `δ i` vanishes, division by zero
makes the right side `2` and the statement carries no information. -/
theorem dobrushin_concentration (t : ℝ) (ht : 0 ≤ t) :
    μ.real {σ | t ≤ |f σ - ∫ τ, f τ ∂μ|} ≤
      2 * Real.exp (-2 * t ^ 2 * (1 - c) ^ 2 / ∑ i, δ i ^ 2) := by
  have h := two_sided_tail_of_exp_moment μ (fun σ ↦ f σ - ∫ τ, f τ ∂μ) _
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
    (dobrushin_exp_moment_le γ c hc hc₁ hrow hcol μ hμ f δ hf) t ht
  rwa [div_div_eq_mul_div] at h

/-- Variance of an observable under Dobrushin's condition. -/
theorem dobrushin_variance_le :
    variance f μ ≤ (∑ i, δ i ^ 2) / (4 * (1 - c) ^ 2) := by
  have : Nonempty (SpinConfig I S) := nonempty_of_isProbabilityMeasure μ
  have h := variance_le_of_conditionalRangeBound μ f _
    (gibbs_conditionalRangeBound γ c hc hc₁ hrow μ hμ f δ hf)
  have h' := sum_sq_resolvent_le γ c hc hc₁ hrow hcol δ hf.nonneg
  calc
    _ ≤ (∑ i, δ i ^ 2) / (1 - c) ^ 2 / 4 := h.trans (by gcongr)
    _ = _ := by rw [div_div, mul_comm]

end Gibbs

/-! ## Independent spins -/

section Product

variable {I S : Type*} [DecidableEq I] [Fintype I] [Fintype S] [MeasurableSpace S]
  [MeasurableSingletonClass S] (ν : I → Measure S) [∀ i, IsProbabilityMeasure (ν i)]

/-- For independent spins, conditioning on the sites in `M` overwrites those spins. -/
lemma cond_pi_eq_map (M : Finset I) (a : I → S) (hpos : Measure.pi ν (multiFiber M a) ≠ 0) :
    condFiniteSupportMeasure (Measure.pi ν) M a =
      (Measure.pi ν).map fun τ j ↦ if j ∈ M then a j else τ j := by
  have hind : iIndepFun (fun i (ω : I → S) ↦ ω i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hMM := hind.indepFun_finset M Mᶜ disjoint_compl_right measurable_pi_apply
  ext A hA
  rw [Measure.map_apply (measurable_of_finite _) hA, condFiniteSupportMeasure,
    smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  set G : Set (I → S) := (fun τ j ↦ if j ∈ M then a j else τ j) ⁻¹' A with hG
  have hAG : A ∩ multiFiber M a = multiFiber M a ∩ G := by
    ext σ
    rw [Set.inter_comm]
    refine and_congr_right fun hσ ↦ ?_
    have : (fun j ↦ if j ∈ M then a j else σ j) = σ := by
      funext j; split_ifs with hj
      · exact (hσ j hj).symm
      · rfl
    rw [hG, Set.mem_preimage, this]
  have hF' : multiFiber M a = (fun (σ : I → S) (j : M) ↦ σ j) ⁻¹'
      ({fun j : M ↦ a j} : Set (M → S)) := by
    ext σ; simp [mem_multiFiber, funext_iff]
  have hG' : G = (fun (σ : I → S) (j : (Mᶜ : Finset I)) ↦ σ j) ⁻¹'
      {g | (fun j ↦ if h : j ∈ M then a j else g ⟨j, Finset.mem_compl.2 h⟩) ∈ A} := by
    ext σ; simp [hG]
  have hmul : Measure.pi ν (multiFiber M a ∩ G) =
      Measure.pi ν (multiFiber M a) * Measure.pi ν G := by
    rw [hF', hG']
    exact hMM.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
      (Set.toFinite _).measurableSet
  rw [hAG, hmul, ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]

/-- For independent spins the revealed value at `i` moves the conditional mean by at most
`δ i`. -/
lemma pi_conditionalRangeBound (f : SpinConfig I S → ℝ) (δ : I → ℝ)
    (hf : SiteOscillationBound f δ) : ConditionalRangeBound (Measure.pi ν) f δ := by
  intro N i _ a a' haa' hpos hpos'
  rw [cond_pi_eq_map ν _ a hpos, cond_pi_eq_map ν _ a' hpos',
    integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable,
    integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (g := fun _ ↦ δ i) Integrable.of_finite Integrable.of_finite
    fun τ ↦ ?_).trans (le_of_eq (by simp))
  refine hf i _ _ fun j hj ↦ ?_
  simp only [haa' j hj]

/-- **McDiarmid's inequality** for independent spins in a finite space. The bound is the one in
`dobrushin_concentration` at `c = 0`. It is proved here directly from the revealing step, with no
Gibbs specification for the product measure. If every `δ i` vanishes, division by zero makes the
right side `2` and the statement carries no information. -/
theorem mcdiarmid_finite (f : SpinConfig I S → ℝ) (δ : I → ℝ) (hf : SiteOscillationBound f δ)
    (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi ν).real {σ | t ≤ |f σ - ∫ τ, f τ ∂Measure.pi ν|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i, δ i ^ 2) :=
  tail_le_of_conditionalRangeBound _ f δ (pi_conditionalRangeBound ν f δ hf) t ht

end Product

end

end SKEFTHawking.MarkovSemigroups
