import SKEFTHawking.ClassicalIsingDecay
import SKEFTHawking.BeliefPropagationCertified

/-!
# Influence coefficients of the Ising model

The model is the zero-field Ising model on a finite graph with coupling `K ≥ 0`, in which each edge
carries the weight `exp (K s s')`. Given the other spins, the spin at `x` is up with probability
`(1 + tanh (K h)) / 2`, where `h` is the sum of the neighbouring spins (`ising_site_prob`). Turning
one neighbour over changes `h` by two, and the change of the probability is largest when the other
neighbours cancel as far as their number allows. This gives Dobrushin's influence coefficient
exactly (`ising_influence_eq`). For adjacent `x` and `y` it is

* `tanh K` if the degree of `x` is odd,
* `tanh (2 K) / 2` if the degree of `x` is even.

It vanishes for all other pairs. In every case it is at most `tanh K`, so on a graph with degrees at
most `Δ` the row and column sums of the influence matrix are at most `Δ tanh K`. The window
`Δ tanh K < 1` contains the window `Δ (1 - exp (-4 K)) < 1` of `ClassicalIsingDecay`
(`mul_tanh_le_isingAlpha`), and the inclusion is strict (`ising_window_four`).

The results are standard; see Georgii, *Gibbs Measures and Phase Transitions*, Chapter 8, for
Dobrushin's condition. No novelty is claimed.
-/

namespace SKEFTHawking.ClassicalIsing

open MarkovSemigroups TensorGibbs MeasureTheory
open BeliefPropagation.Ising (tanh_nonneg tanh_sub_tanh abs_tanh_sub_tanh_le)

noncomputable section

/-! ## The hyperbolic tangent -/

/-- `tanh x < x` for positive `x`. -/
theorem tanh_lt_self {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  have hs : 0 < Real.sinh (x / 2) := Real.sinh_pos_iff.2 (half_pos hx)
  have hc := Real.cosh_pos (x / 2)
  have h := (le_abs_self _).trans (abs_tanh_sub_tanh_le (x / 2) 0)
  rw [Real.tanh_zero, sub_zero, sub_zero, abs_of_pos (half_pos hx), Real.tanh_eq_sinh_div_cosh,
    div_le_iff₀ hc] at h
  rw [Real.tanh_eq_sinh_div_cosh, show x = 2 * (x / 2) by ring, Real.sinh_two_mul,
    Real.cosh_two_mul, div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h hc.le, mul_pos hx (pow_pos hs 2)]

/-- `tanh K` is at most the influence bound `1 - exp (-4 K)`. -/
theorem tanh_le_one_sub_exp {K : ℝ} (hK : 0 ≤ K) : Real.tanh K ≤ 1 - Real.exp (-4 * K) := by
  have ha := Real.exp_pos K
  have hb := Real.exp_pos (-K)
  have hb1 : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hab : Real.exp K * Real.exp (-K) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : Real.exp (-4 * K) = Real.exp (-K) ^ 4 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [Real.tanh_eq, h4, div_le_iff₀ (by positivity)]
  set b := Real.exp (-K)
  have h3 : b ^ 3 ≤ b := pow_le_of_le_one hb.le hb1 (by norm_num)
  have h5 : b ^ 5 ≤ b := pow_le_of_le_one hb.le hb1 (by norm_num)
  linear_combination h3 + h5 + b ^ 3 * hab

/-- The window `Δ tanh K < 1` contains the window `isingAlpha Δ K < 1`. -/
theorem mul_tanh_le_isingAlpha (Δ : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    Δ * Real.tanh K ≤ isingAlpha Δ K :=
  mul_le_mul_of_nonneg_left (tanh_le_one_sub_exp hK) (Nat.cast_nonneg _)

/-- At `Δ = 4` and `K = 1/10` the constant `Δ tanh K` is below `2/5`, while `isingAlpha` exceeds
one. So the window `Δ tanh K < 1` is strictly larger. -/
theorem ising_window_four : 4 * Real.tanh (1 / 10) < 2 / 5 ∧ 1 < isingAlpha 4 (1 / 10) := by
  refine ⟨by linarith [tanh_lt_self (x := 1 / 10) (by norm_num)], ?_⟩
  have h : 7 / 5 ≤ Real.exp (2 / 5) := by linarith [Real.add_one_le_exp (2 / 5 : ℝ)]
  have h' : Real.exp (-4 * (1 / 10)) ≤ 5 / 7 := by
    rw [show (-4 * (1 / 10) : ℝ) = -(2 / 5) by norm_num, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h).trans (by norm_num)
  rw [isingAlpha]
  push_cast
  linarith

/-- The change of `tanh (K h) / 2` when one of the spins in `h` turns over and the others add up
to `m`. -/
private theorem tanh_gap {K : ℝ} (hK : 0 ≤ K) (m : ℝ) :
    |Real.tanh (K * (1 + m)) - Real.tanh (K * (-1 + m))| / 2 =
      Real.sinh (2 * K) / (Real.cosh (2 * K * m) + Real.cosh (2 * K)) := by
  have h₁ := Real.cosh_pos (K * (1 + m))
  have h₂ := Real.cosh_pos (K * (-1 + m))
  have hs : 0 ≤ Real.sinh (2 * K) := Real.sinh_nonneg_iff.2 (by linarith)
  have hc : Real.cosh (2 * K * m) + Real.cosh (2 * K) =
      2 * (Real.cosh (K * (1 + m)) * Real.cosh (K * (-1 + m))) := by
    rw [show 2 * K * m = K * (1 + m) + K * (-1 + m) by ring,
      show 2 * K = K * (1 + m) - K * (-1 + m) by ring, Real.cosh_add, Real.cosh_sub]
    ring
  rw [tanh_sub_tanh, show K * (1 + m) - K * (-1 + m) = 2 * K by ring, hc,
    abs_of_nonneg (by positivity), div_div, mul_comm _ (2 : ℝ)]

private theorem tanh_eq_gap (K : ℝ) :
    Real.tanh K = Real.sinh (2 * K) / (1 + Real.cosh (2 * K)) := by
  have hc := Real.cosh_pos K
  have h : 1 + Real.cosh (2 * K) = 2 * Real.cosh K ^ 2 := by
    rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq K]
  rw [h, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
  field_simp

private theorem half_tanh_eq_gap (K : ℝ) : Real.tanh (2 * K) / 2 =
    Real.sinh (2 * K) / (Real.cosh (2 * K) + Real.cosh (2 * K)) := by
  rw [Real.tanh_eq_sinh_div_cosh, div_div, mul_two]

/-- `tanh (2 K) / 2 ≤ tanh K` for `K ≥ 0`. -/
theorem half_tanh_two_mul_le {K : ℝ} (hK : 0 ≤ K) : Real.tanh (2 * K) / 2 ≤ Real.tanh K := by
  rw [half_tanh_eq_gap, tanh_eq_gap]
  have := Real.one_le_cosh (2 * K)
  exact div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.2 (by linarith)) (by linarith)
    (by linarith)

/-! ## The law of one spin given the others -/

/-- On a two-point space the total variation distance is the difference of the probabilities of one
of the points. -/
theorem tvDist_bool (μ ν : Measure Bool) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MarkovSemigroups.tvDist μ ν = |(μ {true}).toReal - (ν {true}).toReal| := by
  refine le_antisymm (csSup_le (tvDist_set_nonempty μ ν) ?_)
    (abs_toReal_sub_le_tvDist μ ν {true} (measurableSet_singleton _))
  rintro c ⟨A, -, rfl⟩
  change |μ.real A - ν.real A| ≤ |μ.real {true} - ν.real {true}|
  have hf : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
  by_cases ht : true ∈ A <;> by_cases hn : false ∈ A
  · rw [show A = Set.univ by ext b; cases b <;> simp [ht, hn], probReal_univ, probReal_univ,
      sub_self, abs_zero]
    exact abs_nonneg _
  · rw [show A = {true} by ext b; cases b <;> simp [ht, hn]]
  · rw [show A = {false} by ext b; cases b <;> simp [ht, hn], hf,
      probReal_compl_eq_one_sub (measurableSet_singleton _),
      probReal_compl_eq_one_sub (measurableSet_singleton _), sub_sub_sub_cancel_left, abs_sub_comm]
  · rw [show A = ∅ by ext b; cases b <;> simp [ht, hn]]
    simp

variable {I : Type*} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

/-- The sum of the spins next to `x`. -/
def localField (σ : I → Bool) (x : I) : ℝ := ∑ y ∈ G.neighborFinset x, spin (σ y)

/-- The weight of the edges at `x` is `exp (K s h)`, with `s` the spin at `x` and `h` the sum of the
neighbouring spins. -/
theorem isingWeight_condWeight_singleton (K : ℝ) (σ : I → Bool) (x : I) :
    condWeight G.Adj (isingWeight K) {x} σ =
      Real.exp (K * (spin (σ x) * localField G σ x)) := by
  have hp : adjPairsTouching G.Adj {x} = (G.neighborFinset x).image (fun y ↦ (x, y)) ∪
      (G.neighborFinset x).image fun y ↦ (y, x) := by
    ext ⟨a, b⟩
    simp only [adjPairsTouching, adjPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_image, SimpleGraph.mem_neighborFinset,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl | rfl⟩
      exacts [Or.inl ⟨b, h, rfl, rfl⟩, Or.inr ⟨a, h.symm, rfl, rfl⟩]
    · rintro (⟨y, h, rfl, rfl⟩ | ⟨y, h, rfl, rfl⟩)
      exacts [⟨h, Or.inl rfl⟩, ⟨h.symm, Or.inr rfl⟩]
  have hd : Disjoint ((G.neighborFinset x).image fun y ↦ (x, y))
      ((G.neighborFinset x).image fun y ↦ (y, x)) := by
    simp only [Finset.disjoint_left, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    rintro _ ⟨y, h, rfl⟩ ⟨z, h', he⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    exact G.loopless.irrefl _ h'
  unfold condWeight
  simp only [isingWeight]
  rw [← Real.exp_sum, hp, Finset.sum_union hd, Finset.sum_image (by simp),
    Finset.sum_image (by simp), localField, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact congrArg Real.exp (Finset.sum_congr rfl fun y _ ↦ by ring)

/-- **Law of one spin.** Given the other spins, the spin at `x` is up with probability
`(1 + tanh (K h)) / 2`, where `h` is the sum of the neighbouring spins. -/
theorem ising_site_prob (K : ℝ) (σ : I → Bool) (x : I) :
    ((tensorGibbsSpec G.Adj (isingWeight K)).condDist {x} σ
      ((fun τ : I → Bool ↦ τ x) ⁻¹' {true})).toReal =
        (1 + Real.tanh (K * localField G σ x)) / 2 := by
  have hag : agreeing {x} σ = {Function.update σ x true, Function.update σ x false} := by
    ext τ
    rw [mem_agreeing, Finset.mem_insert, Finset.mem_singleton, Function.eq_update_iff,
      Function.eq_update_iff]
    simp only [Finset.mem_singleton]
    constructor
    · intro h
      cases hx : τ x
      exacts [Or.inr ⟨rfl, h⟩, Or.inl ⟨rfl, h⟩]
    · rintro (h | h)
      exacts [h.2, h.2]
  have hne : Function.update σ x true ≠ Function.update σ x false := fun h ↦ by
    simpa using congrFun h x
  have hl (b : Bool) : localField G (Function.update σ x b) x = localField G σ x := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Function.update_of_ne ((G.mem_neighborFinset x y).1 hy).ne']
  change (condMeasure _ _ _ _ _).toReal = _
  rw [condMeasure_toReal _ _ _ _ _ (Set.toFinite _).measurableSet, condZ, hag,
    Finset.sum_pair hne, Finset.sum_pair hne]
  simp only [isingWeight_condWeight_singleton, hl, Function.update_self]
  rw [Real.tanh_eq]
  have h₁ := Real.exp_pos (K * localField G σ x)
  have h₂ := Real.exp_pos (-(K * localField G σ x))
  simp [spin]
  field_simp
  ring

private theorem tvDist_site (K : ℝ) (σ τ : I → Bool) (x : I) :
    MarkovSemigroups.tvDist
      (marginalAtSite ((tensorGibbsSpec G.Adj (isingWeight K)).condDist {x} σ) x)
      (marginalAtSite ((tensorGibbsSpec G.Adj (isingWeight K)).condDist {x} τ) x) =
        |Real.tanh (K * localField G σ x) - Real.tanh (K * localField G τ x)| / 2 := by
  rw [tvDist_bool, marginalAtSite_apply _ _ (measurableSet_singleton _),
    marginalAtSite_apply _ _ (measurableSet_singleton _), ising_site_prob, ising_site_prob,
    ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_two]

/-! ## The influence coefficients -/

private theorem spin_true : spin true = 1 := rfl

private theorem spin_false : spin false = -1 := rfl

omit [Fintype I] [DecidableEq I] in
/-- A sum of spins is twice the number of up spins minus the number of spins. -/
private theorem sum_spin (s : Finset I) (σ : I → Bool) :
    ∑ z ∈ s, spin (σ z) = 2 * (s.filter fun z ↦ σ z = true).card - s.card := by
  have h (z : I) : spin (σ z) = 2 * (if σ z = true then 1 else 0) - 1 := by
    cases σ z <;> norm_num [spin]
  simp only [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-- **Influence of a neighbour.** For adjacent `x` and `y` and `K ≥ 0` the influence of the spin at
`y` on the law at `x` is `tanh K` if the degree of `x` is odd, and `tanh (2 K) / 2` if it is even.
In the odd case the other neighbours can cancel; in the even case their sum is at least one in
absolute value. -/
theorem ising_influence_eq {K : ℝ} (hK : 0 ≤ K) {x y : I} (hxy : G.Adj x y) :
    influenceCoeff (tensorGibbsSpec G.Adj (isingWeight K)) x y =
      if Odd (G.degree x) then Real.tanh K else Real.tanh (2 * K) / 2 := by
  set s := (G.neighborFinset x).erase y with hs
  have hy : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).2 hxy
  have hcard : s.card + 1 = G.degree x := by
    rw [hs, Finset.card_erase_add_one hy, G.card_neighborFinset_eq_degree]
  have hfield (σ : I → Bool) : localField G σ x = spin (σ y) + ∑ z ∈ s, spin (σ z) :=
    (Finset.add_sum_erase _ _ hy).symm
  have hsinh : 0 ≤ Real.sinh (2 * K) := Real.sinh_nonneg_iff.2 (by linarith)
  have hcosh := Real.one_le_cosh (2 * K)
  refine le_antisymm (csSup_le ⟨_, fun _ ↦ true, fun _ ↦ true, fun _ _ ↦ rfl, rfl⟩ ?_) ?_
  · rintro c ⟨σ, τ, h, rfl⟩
    have hm : ∑ z ∈ s, spin (τ z) = ∑ z ∈ s, spin (σ z) :=
      Finset.sum_congr rfl fun z hz ↦ by rw [h z (Finset.ne_of_mem_erase hz)]
    have hb : Real.sinh (2 * K) / (Real.cosh (2 * K * ∑ z ∈ s, spin (σ z)) + Real.cosh (2 * K)) ≤
        if Odd (G.degree x) then Real.tanh K else Real.tanh (2 * K) / 2 := by
      split_ifs with hd
      · rw [tanh_eq_gap]
        exact div_le_div_of_nonneg_left hsinh (by linarith)
          (by linarith [Real.one_le_cosh (2 * K * ∑ z ∈ s, spin (σ z))])
      · rw [half_tanh_eq_gap]
        refine div_le_div_of_nonneg_left hsinh (by linarith) (add_le_add_left ?_ _)
        have h1 : 1 ≤ |∑ z ∈ s, spin (σ z)| := by
          have h0 : 2 * ((s.filter fun z ↦ σ z = true).card : ℤ) - s.card ≠ 0 := fun h0 ↦
            hd ⟨(s.filter fun z ↦ σ z = true).card, by omega⟩
          rw [sum_spin]
          exact_mod_cast Int.one_le_abs h0
        rw [Real.cosh_le_cosh, abs_mul (2 * K)]
        exact le_mul_of_one_le_right (abs_nonneg _) h1
    have h0 : 0 ≤ if Odd (G.degree x) then Real.tanh K else Real.tanh (2 * K) / 2 :=
      (div_nonneg hsinh (by positivity)).trans hb
    rw [tvDist_site, hfield, hfield, hm]
    have hg := tanh_gap hK (∑ z ∈ s, spin (σ z))
    cases σ y <;> cases τ y <;> simp only [spin_true, spin_false]
    · simpa using h0
    · rw [abs_sub_comm, hg]; exact hb
    · rw [hg]; exact hb
    · simpa using h0
  · obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (Nat.div_le_self s.card 2)
    have hyA : y ∉ A := fun h ↦ Finset.notMem_erase y _ (hA h)
    set σ : I → Bool := Function.update (fun z ↦ decide (z ∈ A)) y true with hσ
    have hm : ∑ z ∈ s, spin (σ z) = 2 * ((s.card / 2 : ℕ) : ℝ) - s.card := by
      rw [sum_spin, ← hAc]
      congr 4
      ext z
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hz, h⟩
        rw [hσ, Function.update_of_ne (Finset.ne_of_mem_erase hz)] at h
        simpa using h
      · refine fun hz ↦ ⟨hA hz, ?_⟩
        rw [hσ, Function.update_of_ne (ne_of_mem_of_not_mem hz hyA)]
        simpa using hz
    have hm' : ∑ z ∈ s, spin (Function.update σ y false z) = ∑ z ∈ s, spin (σ z) :=
      Finset.sum_congr rfl fun z hz ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
    refine le_trans (le_of_eq ?_) (le_csSup ⟨1, ?_⟩ ⟨σ, Function.update σ y false,
      fun z hz ↦ (Function.update_of_ne hz _ _).symm, rfl⟩)
    · rw [tvDist_site, hfield, hfield, hm', Function.update_self,
        show σ y = true from Function.update_self _ _ _, spin_true, spin_false, tanh_gap hK, hm]
      split_ifs with hd
      · have h0 : 2 * ((s.card / 2 : ℕ) : ℝ) - s.card = 0 := by
          have : 2 * (s.card / 2) = s.card := by obtain ⟨k, hk⟩ := hd; omega
          rw [sub_eq_zero]
          exact_mod_cast this
        rw [h0, mul_zero, Real.cosh_zero, tanh_eq_gap]
      · have h0 : 2 * ((s.card / 2 : ℕ) : ℝ) - s.card = -1 := by
          have : 2 * (s.card / 2) + 1 = s.card := by
            obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 hd; omega
          have h := congrArg (Nat.cast : ℕ → ℝ) this
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
          linarith
        rw [h0, mul_neg_one, Real.cosh_neg, half_tanh_eq_gap]
    · rintro c ⟨σ', τ', -, rfl⟩
      exact tvDist_le_one _ _

/-- Sites that are not adjacent do not influence each other directly. -/
theorem ising_influence_eq_zero (K : ℝ) {x y : I} (hxy : ¬ G.Adj x y) :
    influenceCoeff (tensorGibbsSpec G.Adj (isingWeight K)) x y = 0 := by
  refine le_antisymm ((influenceCoeff_le_indicator G.Adj (isingWeight K) x y).trans (le_of_eq ?_))
    (influenceCoeff_nonneg _ x y)
  exact ite_eq_right fun h ↦ h.elim hxy fun h ↦ hxy h.symm

/-- The influence is at most `tanh K` for adjacent sites, whatever the degree, and zero
otherwise. -/
theorem ising_influence_le {K : ℝ} (hK : 0 ≤ K) (x y : I) :
    influenceCoeff (tensorGibbsSpec G.Adj (isingWeight K)) x y ≤
      if G.Adj x y then Real.tanh K else 0 := by
  by_cases h : G.Adj x y
  · rw [ising_influence_eq G hK h, ite_eq_left h]
    split_ifs
    exacts [le_rfl, half_tanh_two_mul_le hK]
  · rw [ising_influence_eq_zero G K h, ite_eq_right h]

/-- Row sums of the influence matrix are at most `Δ tanh K` if the degrees are at most `Δ`. -/
theorem ising_influence_row {Δ : ℕ} (hΔ : ∀ x, G.degree x ≤ Δ) {K : ℝ} (hK : 0 ≤ K) (x : I) :
    ∑ y, influenceCoeff (tensorGibbsSpec G.Adj (isingWeight K)) x y ≤ Δ * Real.tanh K := by
  refine (Finset.sum_le_sum fun y _ ↦ ising_influence_le G hK x y).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← G.neighborFinset_eq_filter,
    G.card_neighborFinset_eq_degree]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hΔ x)) (tanh_nonneg hK)

/-- Column sums of the influence matrix are at most `Δ tanh K` if the degrees are at most `Δ`. -/
theorem ising_influence_col {Δ : ℕ} (hΔ : ∀ x, G.degree x ≤ Δ) {K : ℝ} (hK : 0 ≤ K) (y : I) :
    ∑ x, influenceCoeff (tensorGibbsSpec G.Adj (isingWeight K)) x y ≤ Δ * Real.tanh K := by
  refine (Finset.sum_le_sum fun x _ ↦ ising_influence_le G hK x y).trans ?_
  simp only [G.adj_comm _ y]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← G.neighborFinset_eq_filter,
    G.card_neighborFinset_eq_degree]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hΔ y)) (tanh_nonneg hK)

end

end SKEFTHawking.ClassicalIsing
