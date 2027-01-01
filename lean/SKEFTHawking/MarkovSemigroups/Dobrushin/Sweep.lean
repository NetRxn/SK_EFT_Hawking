/-
# Finite volume uniqueness and the finite Dobrushin sweep

## What is proved

1. `gibbs_unique_of_fintype`: on a finite site set a Gibbs specification has at
   most one Gibbs measure. No Dobrushin condition is used. The conditional
   distribution on the whole volume does not depend on the boundary condition,
   so the DLR equation identifies every Gibbs measure with it.

2. The algebra of Dobrushin's sweep on nonnegative majorants `c : I → ℝ` of
   finite support, for an arbitrary (possibly infinite) site type `I`. Updating
   site `x` removes `c x` and adds `C x y * c x` at each `y ≠ x`. Throughout, `C`
   is nonnegative with finitely supported rows, and the sweep bounds assume `α ≤ 1`.
   * `tsum_sweepStep_le`: if row `x` of `C` sums to at most `α`, one update
     lowers the total by at least `(1 - α) * c x`.
   * `tsum_sweep_le`: a sweep along a finite list containing the support of the
     original `c` multiplies the total by at most `α`.
   * `tsum_iterate_fullSweep_le`: `n` sweeps, each over the support current at
     that time, multiply the total by at most `α ^ n`.
   * `exists_majorant_le_pow` and `exists_majorant_lt`: any property preserved
     by single site updates holds for some majorant of total at most
     `α ^ n * ∑' y, c y`, and for `α < 1` for one of arbitrarily small total.

3. Two controls. `column_bound_control` has column sums at most `3/5`, a row sum
   `6/5`, and an update that increases the total, so the one step bound needs the
   row bound. `sweep_factor_attained` shows that for `0 ≤ α ≤ 1` the factor `α`
   for one sweep cannot be improved.

The proof of the sweep bound sums the one step losses. A site not yet processed
never decreases, so the amount present when `x` is processed is at least the
original `c x`, and the total loss is at least `(1 - α)` times the original total.

## What is not proved

This file does not prove Dobrushin's uniqueness theorem for infinite `I`. It does
not connect the majorants to oscillations of observables or to `influenceCoeff`.
It gives no existence of Gibbs measures, no decay of correlations and no mass gap.
The arguments are standard and no novelty is claimed.

## References

- Dobrushin, "The description of a random field by means of conditional
  probabilities and conditions of its regularity," Theor. Prob. Appl. 13
  (1968), 197-224
- Georgii, *Gibbs Measures and Phase Transitions*, de Gruyter, 2011, Ch 8
-/

import Mathlib
import SKEFTHawking.MarkovSemigroups.Dobrushin.Specification

namespace SKEFTHawking.MarkovSemigroups

open MeasureTheory

noncomputable section

/-! ## Uniqueness in finite volume -/

/-- On a finite site set, a Gibbs measure is the conditional distribution on the
whole volume, for any boundary condition `σ₀`. -/
theorem IsGibbsMeasure.eq_condDist_univ {I : Type*} [Fintype I] [DecidableEq I]
    {S : Type*} [MeasurableSpace S] {γ : GibbsSpec I S}
    {μ : Measure (SpinConfig I S)} [IsProbabilityMeasure μ]
    (h : IsGibbsMeasure γ μ) (σ₀ : SpinConfig I S) :
    μ = γ.condDist Finset.univ σ₀ := by
  ext A hA
  have hconst : ∀ σ, γ.condDist Finset.univ σ = γ.condDist Finset.univ σ₀ := fun σ =>
    γ.consistent Finset.univ σ σ₀ fun x hx => absurd (Finset.mem_univ x) hx
  have hdlr := h.dlr Finset.univ A hA
  simp only [hconst, integral_const, probReal_univ, one_smul] at hdlr
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hdlr

/-- **Uniqueness in finite volume.** On a finite site set a Gibbs specification
has at most one Gibbs measure. No Dobrushin condition is needed. -/
theorem gibbs_unique_of_fintype {I : Type*} [Fintype I] [DecidableEq I]
    {S : Type*} [MeasurableSpace S] (γ : GibbsSpec I S)
    (μ₁ μ₂ : Measure (SpinConfig I S))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsGibbsMeasure γ μ₁) (h₂ : IsGibbsMeasure γ μ₂) : μ₁ = μ₂ := by
  obtain ⟨σ₀⟩ := nonempty_of_isProbabilityMeasure μ₁
  exact (h₁.eq_condDist_univ σ₀).trans (h₂.eq_condDist_univ σ₀).symm

/-! ## One update -/

variable {I : Type*} [DecidableEq I]

/-- The update of a majorant `c` at site `x`: the amount `c x` is removed and
`C x y * c x` is added at every other site `y`. -/
def sweepStep (C : I → I → ℝ) (x : I) (c : I → ℝ) : I → ℝ :=
  fun y => if y = x then 0 else c y + C x y * c x

@[simp] lemma sweepStep_self (C : I → I → ℝ) (x : I) (c : I → ℝ) :
    sweepStep C x c x = 0 := by simp [sweepStep]

lemma sweepStep_of_ne (C : I → I → ℝ) {x y : I} (h : y ≠ x) (c : I → ℝ) :
    sweepStep C x c y = c y + C x y * c x := by simp [sweepStep, h]

/-- One update preserves nonnegativity. -/
lemma sweepStep_nonneg {C : I → I → ℝ} (hC : ∀ x y, 0 ≤ C x y) (x : I)
    {c : I → ℝ} (hc : ∀ y, 0 ≤ c y) (y : I) : 0 ≤ sweepStep C x c y := by
  unfold sweepStep
  split_ifs
  · exact le_rfl
  · exact add_nonneg (hc y) (mul_nonneg (hC x y) (hc x))

/-- An update at `x` does not decrease any other site. -/
lemma le_sweepStep {C : I → I → ℝ} (hC : ∀ x y, 0 ≤ C x y) {x y : I} (h : y ≠ x)
    {c : I → ℝ} (hc : ∀ y, 0 ≤ c y) : c y ≤ sweepStep C x c y := by
  rw [sweepStep_of_ne C h]
  exact le_add_of_nonneg_right (mul_nonneg (hC x y) (hc x))

/-- An update at `x` enlarges the support by at most the support of row `x`. -/
lemma support_sweepStep_subset (C : I → I → ℝ) (x : I) (c : I → ℝ) :
    Function.support (sweepStep C x c) ⊆
      Function.support c ∪ Function.support (C x) := by
  intro y hy
  by_contra hn
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
  exact hy (by simp [sweepStep, hn.1, hn.2])

/-- One update preserves finite support. -/
lemma sweepStep_support_finite {C : I → I → ℝ}
    (hfin : ∀ x, (Function.support (C x)).Finite) (x : I) {c : I → ℝ}
    (hcf : (Function.support c).Finite) :
    (Function.support (sweepStep C x c)).Finite :=
  (hcf.union (hfin x)).subset (support_sweepStep_subset C x c)

/-- **One step loss.** If row `x` of `C` sums to at most `α`, the update at `x`
lowers the total by at least `(1 - α) * c x`. -/
theorem tsum_sweepStep_le {C : I → I → ℝ} (hC : ∀ x y, 0 ≤ C x y)
    (hfin : ∀ x, (Function.support (C x)).Finite) {α : ℝ}
    (hrow : ∀ x, ∑' y, C x y ≤ α) (x : I) {c : I → ℝ} (hc : ∀ y, 0 ≤ c y)
    (hcf : (Function.support c).Finite) :
    ∑' y, sweepStep C x c y ≤ ∑' y, c y - (1 - α) * c x := by
  have hs1 : Summable c := summable_of_hasFiniteSupport hcf
  have hs2 : Summable fun y => C x y * c x :=
    (summable_of_hasFiniteSupport (hfin x)).mul_right _
  have hs3 : Summable fun y => if y = x then c x else 0 :=
    (hasSum_ite_eq x (c x)).summable
  have hs0 : Summable (sweepStep C x c) :=
    summable_of_hasFiniteSupport (sweepStep_support_finite hfin x hcf)
  have hle : ∀ y, sweepStep C x c y ≤ c y + C x y * c x - if y = x then c x else 0 := by
    intro y
    by_cases h : y = x
    · subst h
      simpa using mul_nonneg (hC y y) (hc y)
    · simp [sweepStep, h]
  calc ∑' y, sweepStep C x c y
      ≤ ∑' y, (c y + C x y * c x - if y = x then c x else 0) :=
        hs0.tsum_le_tsum hle ((hs1.add hs2).sub hs3)
    _ = ∑' y, c y + (∑' y, C x y) * c x - c x := by
        rw [(hs1.add hs2).tsum_sub hs3, hs1.tsum_add hs2, tsum_mul_right, tsum_ite_eq]
    _ ≤ ∑' y, c y - (1 - α) * c x := by
        nlinarith [mul_le_mul_of_nonneg_right (hrow x) (hc x)]

/-! ## A sweep along a list -/

/-- Update the sites of `l` one after the other, from the head on. -/
def sweep (C : I → I → ℝ) (l : List I) (c : I → ℝ) : I → ℝ :=
  l.foldl (fun c x => sweepStep C x c) c

@[simp] lemma sweep_nil (C : I → I → ℝ) (c : I → ℝ) : sweep C [] c = c := rfl

@[simp] lemma sweep_cons (C : I → I → ℝ) (x : I) (l : List I) (c : I → ℝ) :
    sweep C (x :: l) c = sweep C l (sweepStep C x c) := rfl

/-- A property preserved by single updates of nonnegative majorants of finite
support is preserved by a sweep, together with nonnegativity and finite support. -/
theorem sweep_induction {C : I → I → ℝ} (hC : ∀ x y, 0 ≤ C x y)
    (hfin : ∀ x, (Function.support (C x)).Finite) {P : (I → ℝ) → Prop}
    (hP : ∀ x c, (∀ y, 0 ≤ c y) → (Function.support c).Finite → P c →
      P (sweepStep C x c))
    (l : List I) {c : I → ℝ} (hc : ∀ y, 0 ≤ c y)
    (hcf : (Function.support c).Finite) (h : P c) :
    (∀ y, 0 ≤ sweep C l c y) ∧ (Function.support (sweep C l c)).Finite ∧
      P (sweep C l c) := by
  induction l generalizing c with
  | nil => exact ⟨hc, hcf, h⟩
  | cons x l ih =>
    exact ih (sweepStep_nonneg hC x hc) (sweepStep_support_finite hfin x hcf)
      (hP x c hc hcf h)

/-- A site that is not in the list never decreases during the sweep. -/
theorem le_sweep_of_notMem {C : I → I → ℝ} (hC : ∀ x y, 0 ≤ C x y) {l : List I}
    {y : I} (hy : y ∉ l) {c : I → ℝ} (hc : ∀ y, 0 ≤ c y) : c y ≤ sweep C l c y := by
  induction l generalizing c with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at hy
    exact (le_sweepStep hC hy.1 hc).trans (ih hy.2 (sweepStep_nonneg hC x hc))

/-- **Loss along a sweep.** The sweep along `l` lowers the total by at least
`(1 - α)` times the ORIGINAL amount on the sites of `l`. The list may contain
repetitions; each site is counted once. -/
theorem tsum_sweep_le_sub {C : I → I → ℝ} (hC : ∀ x y, 0 ≤ C x y)
    (hfin : ∀ x, (Function.support (C x)).Finite) {α : ℝ} (hα : α ≤ 1)
    (hrow : ∀ x, ∑' y, C x y ≤ α) (l : List I) {c : I → ℝ} (hc : ∀ y, 0 ≤ c y)
    (hcf : (Function.support c).Finite) :
    ∑' y, sweep C l c y ≤ ∑' y, c y - (1 - α) * ∑ x ∈ l.toFinset, c x := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    have hc' := sweepStep_nonneg hC x hc
    have h1 := ih hc' (sweepStep_support_finite hfin x hcf)
    have h2 := tsum_sweepStep_le hC hfin hrow x hc hcf
    have h3 : ∑ y ∈ (x :: l).toFinset, c y ≤
        c x + ∑ y ∈ l.toFinset, sweepStep C x c y := by
      rw [List.toFinset_cons, ← Finset.add_sum_erase _ c (Finset.mem_insert_self x _),
        Finset.erase_insert_eq_erase]
      gcongr
      exact (Finset.sum_le_sum fun y hy =>
          le_sweepStep hC (Finset.ne_of_mem_erase hy) hc).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun y _ _ => hc' y)
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hα)
    rw [sweep_cons]
    linarith

/-- **Sweep contraction.** If the list contains the support of the original
majorant and `α ≤ 1`, the sweep multiplies the total by at most `α`. The new support may be
larger than the list; `sweep_induction` shows that it is again finite, so the
statement applies again. -/
theorem tsum_sweep_le {C : I → I → ℝ} (hC : ∀ x y, 0 ≤ C x y)
    (hfin : ∀ x, (Function.support (C x)).Finite) {α : ℝ} (hα : α ≤ 1)
    (hrow : ∀ x, ∑' y, C x y ≤ α) {l : List I} {c : I → ℝ} (hc : ∀ y, 0 ≤ c y)
    (hl : ∀ y, c y ≠ 0 → y ∈ l) :
    ∑' y, sweep C l c y ≤ α * ∑' y, c y := by
  have hcf : (Function.support c).Finite :=
    l.toFinset.finite_toSet.subset fun y hy => by simpa using hl y hy
  have h := tsum_sweep_le_sub hC hfin hα hrow l hc hcf
  have ht : ∑' y, c y = ∑ y ∈ l.toFinset, c y :=
    tsum_eq_sum fun y hy => by
      by_contra hne
      exact hy (by simpa using hl y hne)
  rw [← ht] at h
  linarith

/-! ## Iterated sweeps over the current support -/

open Classical in
/-- A sweep over the current support of `c`, listed without repetition in an
arbitrary order. If the support is infinite, `c` is left unchanged. -/
def fullSweep (C : I → I → ℝ) (c : I → ℝ) : I → ℝ :=
  if h : (Function.support c).Finite then sweep C h.toFinset.toList c else c

lemma fullSweep_of_finite (C : I → I → ℝ) {c : I → ℝ}
    (h : (Function.support c).Finite) :
    fullSweep C c = sweep C h.toFinset.toList c := by
  simp [fullSweep, h]

/-- For `α ≤ 1`, a sweep over the current support multiplies the total by at most `α`. -/
theorem tsum_fullSweep_le {C : I → I → ℝ} (hC : ∀ x y, 0 ≤ C x y)
    (hfin : ∀ x, (Function.support (C x)).Finite) {α : ℝ} (hα : α ≤ 1)
    (hrow : ∀ x, ∑' y, C x y ≤ α) {c : I → ℝ} (hc : ∀ y, 0 ≤ c y)
    (hcf : (Function.support c).Finite) :
    ∑' y, fullSweep C c y ≤ α * ∑' y, c y := by
  rw [fullSweep_of_finite C hcf]
  exact tsum_sweep_le hC hfin hα hrow hc fun y hy => by simpa using hy

/-- A property preserved by single updates is preserved by iterated full sweeps,
together with nonnegativity and finite support. -/
theorem iterate_fullSweep_induction {C : I → I → ℝ} (hC : ∀ x y, 0 ≤ C x y)
    (hfin : ∀ x, (Function.support (C x)).Finite) {P : (I → ℝ) → Prop}
    (hP : ∀ x c, (∀ y, 0 ≤ c y) → (Function.support c).Finite → P c →
      P (sweepStep C x c))
    {c : I → ℝ} (hc : ∀ y, 0 ≤ c y) (hcf : (Function.support c).Finite) (h : P c)
    (n : ℕ) :
    (∀ y, 0 ≤ (fullSweep C)^[n] c y) ∧
      (Function.support ((fullSweep C)^[n] c)).Finite ∧ P ((fullSweep C)^[n] c) := by
  induction n with
  | zero => exact ⟨hc, hcf, h⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply', fullSweep_of_finite C h2]
    exact sweep_induction hC hfin hP _ h1 h2 h3

/-- **Iterated contraction.** For `0 ≤ α ≤ 1`, after `n` sweeps, each over the support current at
that time, the total is at most `α ^ n` times the original total. -/
theorem tsum_iterate_fullSweep_le {C : I → I → ℝ} (hC : ∀ x y, 0 ≤ C x y)
    (hfin : ∀ x, (Function.support (C x)).Finite) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1)
    (hrow : ∀ x, ∑' y, C x y ≤ α) {c : I → ℝ} (hc : ∀ y, 0 ≤ c y)
    (hcf : (Function.support c).Finite) (n : ℕ) :
    ∑' y, (fullSweep C)^[n] c y ≤ α ^ n * ∑' y, c y := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, -⟩ := iterate_fullSweep_induction hC hfin (P := fun _ => True)
      (fun _ _ _ _ _ => trivial) hc hcf trivial n
    rw [Function.iterate_succ_apply', pow_succ']
    calc _ ≤ α * ∑' y, (fullSweep C)^[n] c y := tsum_fullSweep_le hC hfin hα hrow h1 h2
      _ ≤ α * (α ^ n * ∑' y, c y) := mul_le_mul_of_nonneg_left ih hα0
      _ = _ := by ring

/-- For every `n`, a property `P` of majorants that is preserved by single site
updates holds for some majorant of finite support and total at most
`α ^ n * ∑' y, c y`. -/
theorem exists_majorant_le_pow {C : I → I → ℝ} (hC : ∀ x y, 0 ≤ C x y)
    (hfin : ∀ x, (Function.support (C x)).Finite) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1)
    (hrow : ∀ x, ∑' y, C x y ≤ α) {P : (I → ℝ) → Prop}
    (hP : ∀ x c, (∀ y, 0 ≤ c y) → (Function.support c).Finite → P c →
      P (sweepStep C x c))
    {c : I → ℝ} (hc : ∀ y, 0 ≤ c y) (hcf : (Function.support c).Finite) (h : P c)
    (n : ℕ) :
    ∃ c' : I → ℝ, (∀ y, 0 ≤ c' y) ∧ (Function.support c').Finite ∧ P c' ∧
      ∑' y, c' y ≤ α ^ n * ∑' y, c y := by
  obtain ⟨h1, h2, h3⟩ := iterate_fullSweep_induction hC hfin hP hc hcf h n
  exact ⟨_, h1, h2, h3, tsum_iterate_fullSweep_le hC hfin hα0 hα hrow hc hcf n⟩

/-- If `α < 1`, a property of majorants that is preserved by single site updates
holds for a majorant of finite support and arbitrarily small total. -/
theorem exists_majorant_lt {C : I → I → ℝ} (hC : ∀ x y, 0 ≤ C x y)
    (hfin : ∀ x, (Function.support (C x)).Finite) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1)
    (hrow : ∀ x, ∑' y, C x y ≤ α) {P : (I → ℝ) → Prop}
    (hP : ∀ x c, (∀ y, 0 ≤ c y) → (Function.support c).Finite → P c →
      P (sweepStep C x c))
    {c : I → ℝ} (hc : ∀ y, 0 ≤ c y) (hcf : (Function.support c).Finite) (h : P c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : I → ℝ, (∀ y, 0 ≤ c' y) ∧ (Function.support c').Finite ∧ P c' ∧
      ∑' y, c' y < ε := by
  have hlim : Filter.Tendsto (fun n : ℕ => α ^ n * ∑' y, c y) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα).mul_const (∑' y, c y)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨c', h1, h2, h3, h4⟩ :=
    exists_majorant_le_pow hC hfin hα0 hα.le hrow hP hc hcf h n
  exact ⟨c', h1, h2, h3, h4.trans_lt hn⟩

/-! ## Controls -/

/-- Three sites; site `0` sends `3/5` to each of the sites `1` and `2`. -/
def columnControl : Fin 3 → Fin 3 → ℝ := ![![0, 3/5, 3/5], ![0, 0, 0], ![0, 0, 0]]

/-- **Column sums do not suffice for one update.** All column sums of `columnControl` are at most
`3/5`, row `0` sums to `6/5`, and updating site `0` raises the total from `1` to
`6/5`. So `tsum_sweepStep_le` needs its bound on the rows. This does not show that
iterated sweeps fail under a column bound. -/
theorem column_bound_control :
    (∀ x y, 0 ≤ columnControl x y) ∧ (∀ y, ∑' x, columnControl x y ≤ 3/5) ∧
      ∑' y, columnControl 0 y = 6/5 ∧
      ∑' y, (![1, 0, 0] : Fin 3 → ℝ) y = 1 ∧
      ∑' y, sweepStep columnControl 0 ![1, 0, 0] y = 6/5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [columnControl]
  · intro y
    fin_cases y <;> norm_num [columnControl, tsum_fintype, Fin.sum_univ_three]
  all_goals norm_num [columnControl, sweepStep, tsum_fintype, Fin.sum_univ_three]

/-- Two sites, each sending `α` to the other. -/
def swapControl (α : ℝ) : Fin 2 → Fin 2 → ℝ := ![![0, α], ![α, 0]]

/-- **The factor `α` is attained.** This is a case of `tsum_sweep_le` for
`0 ≤ α ≤ 1`, where the matrix is nonnegative. The rows of `swapControl α` sum to `α`, the
list `[0]` contains the support of `![1, 0]`, and the sweep along it takes the
total from `1` to exactly `α`. -/
theorem sweep_factor_attained (α : ℝ) :
    (∀ x, ∑' y, swapControl α x y = α) ∧
      (∀ y, (![1, 0] : Fin 2 → ℝ) y ≠ 0 → y ∈ [(0 : Fin 2)]) ∧
      ∑' y, (![1, 0] : Fin 2 → ℝ) y = 1 ∧
      ∑' y, sweep (swapControl α) [0] ![1, 0] y = α := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    fin_cases x <;> simp [swapControl, tsum_fintype, Fin.sum_univ_two]
  · intro y
    fin_cases y <;> simp
  all_goals simp [swapControl, sweepStep, tsum_fintype, Fin.sum_univ_two]

end

end SKEFTHawking.MarkovSemigroups
