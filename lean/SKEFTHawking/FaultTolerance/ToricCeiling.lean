/-
A proved floor and a proved ceiling for the noise rate of the toric code.

Model. Each of the `2 L²` edges of the `L × L` torus suffers an `X` flip with probability `p`,
independently between edges, and a `Z` flip with probability `p`, independently between edges.
All syndromes are measured once and without error. Two decoders, one per type, each see the
syndrome of their own type. Failure (`CSSCode.LogicalFailure`) means that after the corrections
an operator that is not a stabilizer is left, of either type. The joint law of the `X` part and
the `Z` part of the error is not restricted: independence of the two parts is one case
(`exists_independent_flips`), pure `Y` noise is another.

Results.
* `numLogical_code`: the toric code has two logical qubits, for every `L ≥ 1`.
* `toric_flips_failure_le`: for `p < 1/36` minimum-weight decoding of each type fails with
  probability at most `(4/3) L (6 √p)^L / (1 - 6 √p)`.
* `toric_flips_lt_failure`: if `(1 - 2 pX)² + (1 - 2 pZ)² ≤ 1` on every edge, every pair of
  decoders fails with probability larger than `9/50`, for every `L`.
* `toric_floor_and_ceiling`: both sides for one family and one error model. For `p < 1/36` the
  failure probability of minimum-weight decoding tends to zero as `L` grows. For
  `1/2 - 1/(2√2) ≤ p ≤ 1/2 + 1/(2√2)` no family of pairs of decoders that each see one
  syndrome has this property. The ceiling starts at about `0.1464` (`ceiling_rate_bounds`).

The floor is the rate `rowThreshold 4 = 1/36` of `RowWeightThreshold`, which exceeds the rate
`clusterThreshold 5` of `ToricCodeThreshold` by a factor of more than 20
(`ToricCode.rowThreshold_four`). There the rate `p` bounds the probability of an `X` or a `Z`
error on an edge. Here the bound for one check matrix is used once per type, so `p` is the rate
of each type.

Scope. Nothing is proved for `1/36 ≤ p < 1/2 - 1/(2√2)` or `p > 1/2 + 1/(2√2)`. The
ceiling does not apply to a decoder that uses both syndromes together. Faulty syndrome
measurement is not covered. The ingredients are known and no novelty is claimed.
-/

import SKEFTHawking.FaultTolerance.CSSNoiseCeiling
import SKEFTHawking.FaultTolerance.RowWeightThreshold

namespace SKEFTHawking.FaultTolerance

open Finset Matrix Module MeasureTheory
open scoped ENNReal NNReal

section Flips

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent flips hit all positions of `R` with probability `∏ i ∈ R, p i`. -/
theorem sum_flipProb_of_forall_ne (p : ι → ℝ) (R : Finset ι) :
    ∑ v : ι → ZMod 2, (if ∃ i ∈ R, v i = 0 then 0 else flipProb p 0 v) = ∏ i ∈ R, p i := by
  have h := prod_univ_sum (fun _ : ι => (univ : Finset (ZMod 2)))
    fun i b => if i ∈ R ∧ b = 0 then 0 else if 0 = b then 1 - p i else p i
  rw [Fintype.piFinset_univ] at h
  have h1 : ∀ i, ∑ b : ZMod 2, (if i ∈ R ∧ b = 0 then 0 else if 0 = b then 1 - p i else p i) =
      if i ∈ R then p i else 1 := by
    intro i
    rw [show (univ : Finset (ZMod 2)) = {0, 1} from rfl, sum_pair (by decide)]
    by_cases hi : i ∈ R <;> simp [hi]
  rw [prod_congr rfl fun i _ => h1 i, prod_ite_mem, univ_inter] at h
  rw [h]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · obtain ⟨i, hi, hv⟩ := hv
    exact (prod_eq_zero (mem_univ i) (by simp [hi, hv])).symm
  · refine prod_congr rfl fun i _ => ?_
    have : ¬ (i ∈ R ∧ v i = 0) := fun h => hv ⟨i, h⟩
    rw [ite_eq_right this]
    rfl

/-- Independent flips at rates `p i ≤ q` are local stochastic noise at rate `q`. -/
theorem localStoch_of_flips {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ι → ℝ} {q : ℝ≥0} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) q)
    {e : Ω → ι → ZMod 2} (he : ∀ v, μ.real {ω | e ω = v} = flipProb p 0 v) :
    LocalStoch μ (fun i => {ω | e ω i ≠ 0}) q := by
  classical
  intro R
  have h1 := measureReal_notMem_eq_sum he (sum_flipProb p 0) {v | ∃ i ∈ R, v i = 0}
  have h2 : (⋂ i ∈ R, {ω | e ω i ≠ 0}) = {ω | e ω ∉ {v : ι → ZMod 2 | ∃ i ∈ R, v i = 0}} := by
    ext ω; simp
  have h3 : μ.real {ω | e ω ∉ {v : ι → ZMod 2 | ∃ i ∈ R, v i = 0}} ≤ (q : ℝ) ^ R.card := by
    rw [h1]
    refine (sum_flipProb_of_forall_ne p R).trans_le ?_
    rw [← prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => (hp i).1) fun i _ => (hp i).2
  rw [h2, ← ofReal_measureReal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow q.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h3

/-- Two laws with point probabilities `P` and `Q` have an independent coupling. -/
theorem exists_prod_law {V W : Type*} [MeasurableSpace V] [MeasurableSpace W] {μ : Measure V}
    {ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {P : V → ℝ} {Q : W → ℝ}
    (h1 : ∀ v, μ.real {e | e = v} = P v) (h2 : ∀ w, ν.real {e | e = w} = Q w) :
    ∃ (_ : MeasurableSpace (V × W)) (ρ : Measure (V × W)), IsProbabilityMeasure ρ ∧
      (∀ v, ρ.real {ω | ω.1 = v} = P v) ∧ (∀ w, ρ.real {ω | ω.2 = w} = Q w) ∧
      ∀ v w, ρ.real {ω | ω.1 = v ∧ ω.2 = w} = P v * Q w := by
  refine ⟨inferInstance, μ.prod ν, inferInstance, fun v => ?_, fun w => ?_, fun v w => ?_⟩
  · have : {ω : V × W | ω.1 = v} = {e | e = v} ×ˢ Set.univ := by ext ω; simp
    rw [this, measureReal_prod_prod, h1, probReal_univ, mul_one]
  · have : {ω : V × W | ω.2 = w} = Set.univ ×ˢ {e | e = w} := by ext ω; simp
    rw [this, measureReal_prod_prod, h2, probReal_univ, one_mul]
  · have : {ω : V × W | ω.1 = v ∧ ω.2 = w} = {e | e = v} ×ˢ {e | e = w} := rfl
    rw [this, measureReal_prod_prod, h1, h2]

/-- **The error model is realized** with independent `X` and `Z` flips: there is a probability
measure on pairs of words whose two parts have the laws of independent flips at rates `pX` and
`pZ`, and which gives every pair the product of the two probabilities. -/
theorem exists_independent_flips {pX pZ : ι → ℝ} (hX : ∀ i, pX i ∈ Set.Icc (0 : ℝ) 1)
    (hZ : ∀ i, pZ i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (_ : MeasurableSpace ((ι → ZMod 2) × (ι → ZMod 2)))
      (μ : Measure ((ι → ZMod 2) × (ι → ZMod 2))), IsProbabilityMeasure μ ∧
      (∀ v, μ.real {ω | ω.1 = v} = flipProb pX 0 v) ∧
      (∀ v, μ.real {ω | ω.2 = v} = flipProb pZ 0 v) ∧
      ∀ v w, μ.real {ω | ω.1 = v ∧ ω.2 = w} = flipProb pX 0 v * flipProb pZ 0 w := by
  obtain ⟨mX, μX, hμX, h1⟩ := exists_measure_flipProb hX
  obtain ⟨mZ, μZ, hμZ, h2⟩ := exists_measure_flipProb hZ
  exact @exists_prod_law _ _ mX mZ μX μZ hμX hμZ _ _ h1 h2

end Flips

/-- Equal rates between `1/2 - 1/(2√2)` and `1/2 + 1/(2√2)` satisfy the condition of the
ceiling. -/
theorem sq_add_sq_le_one_of_rate {p : ℝ} (h1 : 1 / 2 - 1 / (2 * √2) ≤ p)
    (h2 : p ≤ 1 / 2 + 1 / (2 * √2)) : (1 - 2 * p) ^ 2 + (1 - 2 * p) ^ 2 ≤ 1 := by
  have hs : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hr : 1 / (2 * √2) = 1 / √2 / 2 := by rw [div_div, mul_comm]
  rw [hr] at h1 h2
  have h3 : (1 - 2 * p) ^ 2 ≤ (1 / √2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  linarith

/-- The ceiling starts between `0.1464` and `0.1465`. -/
theorem ceiling_rate_bounds :
    0.1464 < 1 / 2 - 1 / (2 * √2) ∧ 1 / 2 - 1 / (2 * √2) < 0.1465 := by
  have h0 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hr : 1 / (2 * √2) = √2 / 4 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linarith
  have h1 : √2 < 1.4144 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h2 : 1.414 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [hr]
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

namespace ToricCode

variable {L : ℕ}

/-- If only the constant combinations of the rows vanish, the row space has dimension
`L² - 1`. -/
theorem finrank_rowSpace_add_one [NeZero L] {H : Matrix (Site L) (Edge L) (ZMod 2)}
    (h : ∀ f : Site L → ZMod 2, ∑ s, f s • (H s : Edge L → ZMod 2) = 0 ↔ ∃ c, f = fun _ => c) :
    finrank (ZMod 2) (CSSCode.rowSpace H) + 1 = L * L := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (Fintype.linearCombination (ZMod 2) (fun s => (H s : Edge L → ZMod 2)))
  have h2 : LinearMap.ker (Fintype.linearCombination (ZMod 2)
      (fun s => (H s : Edge L → ZMod 2))) = Submodule.span (ZMod 2) {fun _ => 1} := by
    ext f
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, h, Submodule.mem_span_singleton]
    refine exists_congr fun c => ?_
    rw [eq_comm]
    have : (c • fun _ : Site L => (1 : ZMod 2)) = fun _ => c := by funext s; simp
    rw [this]
  rw [h2, Fintype.range_linearCombination, finrank_fintype_fun_eq_card, Fintype.card_prod,
    ZMod.card, finrank_span_singleton fun h0 => one_ne_zero (congrFun h0 (0, 0))] at h1
  exact h1

/-- The only relation between the faces is that all of them add up to zero. -/
theorem sum_smul_faceMatrix_eq_zero_iff [NeZero L] (f : Site L → ZMod 2) :
    ∑ s, f s • (faceMatrix s : Edge L → ZMod 2) = 0 ↔ ∃ c, f = fun _ => c := by
  constructor
  · intro h
    have hy : ∀ x y, f (x, y) = f (x, 0) := fun x y =>
      const_of_diff_zero (a := fun y => f (x, y))
        (fun y => ((sum_smul_faceMatrix f (x, y)).1.symm.trans (congrFun h _))) y 0
    have hx : ∀ x, f (x, 0) = f (0, 0) := fun x =>
      const_of_diff_zero (a := fun x => f (x, 0))
        (fun x => ((sum_smul_faceMatrix f (x, 0)).2.symm.trans (congrFun h _))) x 0
    exact ⟨f (0, 0), funext fun s => (hy s.1 s.2).trans (hx s.1)⟩
  · rintro ⟨c, rfl⟩
    funext ⟨a, b⟩
    cases b
    · exact (sum_smul_faceMatrix _ a).1.trans (CharTwo.add_self_eq_zero c)
    · exact (sum_smul_faceMatrix _ a).2.trans (CharTwo.add_self_eq_zero c)

/-- The only relation between the stars is that all of them add up to zero. -/
theorem sum_smul_starMatrix_eq_zero_iff [NeZero L] (f : Site L → ZMod 2) :
    ∑ s, f s • (starMatrix s : Edge L → ZMod 2) = 0 ↔ ∃ c, f = fun _ => c := by
  have h1 : ∑ s, f s • (starMatrix s : Edge L → ZMod 2) =
      (∑ s, f (-s) • (faceMatrix s : Edge L → ZMod 2)) ∘ dual := by
    funext e
    rw [Function.comp_apply, Finset.sum_apply, Finset.sum_apply]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun s => ?_
    simp [faceMatrix_dual]
  have h2 : (∑ s, f (-s) • (faceMatrix s : Edge L → ZMod 2)) ∘ dual = 0 ↔
      ∑ s, f (-s) • (faceMatrix s : Edge L → ZMod 2) = 0 :=
    ⟨fun h => funext fun e => by simpa using congrFun h (dual.symm e), fun h => by rw [h]; rfl⟩
  rw [h1, h2, sum_smul_faceMatrix_eq_zero_iff fun s => f (-s)]
  exact exists_congr fun c => ⟨fun h => funext fun s => by simpa using congrFun h (-s),
    fun h => by rw [h]⟩

/-- **The toric code has two logical qubits,** for every `L ≥ 1`. -/
theorem numLogical_code (L : ℕ) [NeZero L] : (code L).numLogical = 2 := by
  have h1 : finrank (ZMod 2) (CSSCode.rowSpace (code L).HX) + 1 = L * L :=
    finrank_rowSpace_add_one sum_smul_starMatrix_eq_zero_iff
  have h2 : finrank (ZMod 2) (CSSCode.rowSpace (code L).HZ) + 1 = L * L :=
    finrank_rowSpace_add_one sum_smul_faceMatrix_eq_zero_iff
  have h3 := (code L).numLogical_add
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool] at h3
  omega

section Noise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {eX eZ : Ω → Edge L → ZMod 2}

/-- **The floor, with a bound.** If the `X` and the `Z` flips have rates at most `p < 1/36` on
every edge, minimum-weight decoding of each type fails with probability at most
`(4/3) L (6 √p)^L / (1 - 6 √p)`. -/
theorem toric_flips_failure_le [NeZero L] {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 36)
    {pX pZ : Edge L → ℝ} (hpX : ∀ i, pX i ∈ Set.Icc 0 p) (hpZ : ∀ i, pZ i ∈ Set.Icc 0 p)
    (hX : ∀ v, μ.real {ω | eX ω = v} = flipProb pX 0 v)
    (hZ : ∀ v, μ.real {ω | eZ ω = v} = flipProb pZ 0 v)
    {DX DZ : (Site L → ZMod 2) → Edge L → ZMod 2}
    (hDX : IsMinWeightDecoder (code L).HZ DX) (hDZ : IsMinWeightDecoder (code L).HX DZ) :
    μ.real {ω | (code L).LogicalFailure DX DZ (eX ω) (eZ ω)} ≤
      4 / 3 * L * ((6 * √p) ^ L / (1 - 6 * √p)) := by
  lift p to ℝ≥0 using hp0
  have hs : √(p : ℝ) < 1 / 6 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num; linarith)
  have h6 : 2 * (((4 : ℕ) : ℝ) - 1) * √(p : ℝ) = 6 * √p := by push_cast; ring
  have hlt : 2 * (((4 : ℕ) : ℝ) - 1) * √(p : ℝ) < 1 := by rw [h6]; linarith
  have h1 := measure_decodingFailure_le_of_sqrt_div (w := 4) (by norm_num) faceMatrix_row_card
    NeZero.one_le (distanceAtLeast L).1 hDX (localStoch_of_flips hpX hX) hlt (e := eX)
    fun _ _ h => h
  have h2 := measure_decodingFailure_le_of_sqrt_div (w := 4) (by norm_num) starMatrix_row_card
    NeZero.one_le (distanceAtLeast L).2 hDZ (localStoch_of_flips hpZ hZ) hlt (e := eZ)
    fun _ _ h => h
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hpre : (Fintype.card (Edge L) : ℝ) / (L * (((4 : ℕ) : ℝ) - 1)) = 2 / 3 * L := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast; field_simp; norm_num
  rw [hpre, h6] at h1 h2
  have hnn : 0 ≤ 2 / 3 * (L : ℝ) * ((6 * √(p : ℝ)) ^ L / (1 - 6 * √p)) :=
    mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
  refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← ENNReal.ofReal_add hnn hnn]
  congr 1; ring

/-- **The ceiling.** If `(1 - 2 pX)² + (1 - 2 pZ)² ≤ 1` on every edge, every pair of decoders
that each see one syndrome fails with probability larger than `9/50`, for every `L`. -/
theorem toric_flips_lt_failure [NeZero L] {pX pZ : Edge L → ℝ}
    (h : ∀ i, (1 - 2 * pX i) ^ 2 + (1 - 2 * pZ i) ^ 2 ≤ 1)
    (hX : ∀ v, μ.real {ω | eX ω = v} = flipProb pX 0 v)
    (hZ : ∀ v, μ.real {ω | eZ ω = v} = flipProb pZ 0 v)
    (DX DZ : (Site L → ZMod 2) → Edge L → ZMod 2) :
    9 / 50 < μ.real {ω | (code L).LogicalFailure DX DZ (eX ω) (eZ ω)} := by
  refine ((code L).lt_max_failure h (by norm_num) ?_ DX DZ).trans_le
    ((code L).max_failure_le_measureReal hX hZ DX DZ)
  rw [numLogical_code, show ((2 : ℝ) ^ 2 - 1) = 3 by norm_num]
  have := binEntropy_nine_div_add_lt
  push_cast
  linarith

end Noise

/-- **Floor and ceiling for the toric code.** Every edge suffers an `X` flip with probability
`p` and a `Z` flip with probability `p`, flips of one type on different edges are independent,
and the syndromes are perfect.

For `p < 1/36` the failure probability of minimum-weight decoding of each type is arbitrarily
small for large `L`. For `1/2 - 1/(2√2) ≤ p ≤ 1/2 + 1/(2√2)` it is larger than `9/50` for every
`L` and every pair of decoders that each see one syndrome, so no family of such decoders
succeeds as `L` grows. The ceiling starts at about `0.1464` (`ceiling_rate_bounds`). Between the two
rates nothing is claimed. -/
theorem toric_floor_and_ceiling (p : ℝ) :
    (0 ≤ p → p < 1 / 36 → ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {eX eZ : Ω → Edge L → ZMod 2},
        (∀ v, μ.real {ω | eX ω = v} = flipProb (fun _ => p) 0 v) →
        (∀ v, μ.real {ω | eZ ω = v} = flipProb (fun _ => p) 0 v) →
        ∀ DX DZ, IsMinWeightDecoder (code L).HZ DX → IsMinWeightDecoder (code L).HX DZ →
          μ.real {ω | (code L).LogicalFailure DX DZ (eX ω) (eZ ω)} ≤ ε) ∧
    (1 / 2 - 1 / (2 * √2) ≤ p → p ≤ 1 / 2 + 1 / (2 * √2) → ∀ (L : ℕ) [NeZero L],
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {eX eZ : Ω → Edge L → ZMod 2},
        (∀ v, μ.real {ω | eX ω = v} = flipProb (fun _ => p) 0 v) →
        (∀ v, μ.real {ω | eZ ω = v} = flipProb (fun _ => p) 0 v) →
        ∀ DX DZ, 9 / 50 < μ.real {ω | (code L).LogicalFailure DX DZ (eX ω) (eZ ω)}) := by
  refine ⟨fun hp0 hp ε hε => ?_, fun h1 h2 L _ Ω _ μ _ eX eZ hX hZ DX DZ =>
    toric_flips_lt_failure (fun _ => sq_add_sq_le_one_of_rate h1 h2) hX hZ DX DZ⟩
  have hs : √p < 1 / 6 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num; linarith)
  have hx0 : 0 ≤ 6 * √p := by positivity
  have hx1 : 6 * √p < 1 := by linarith
  have hlim : Filter.Tendsto (fun L : ℕ => 4 / 3 * L * ((6 * √p) ^ L / (1 - 6 * √p)))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hx0 hx1).const_mul
      (4 / 3 / (1 - 6 * √p))
    rw [mul_zero] at h
    refine h.congr fun L => ?_
    ring
  obtain ⟨L₀, hL₀⟩ := (hlim.eventually_le_const hε).exists_forall_of_atTop
  exact ⟨L₀, fun L _ hL Ω _ μ _ eX eZ hX hZ DX DZ hDX hDZ =>
    (toric_flips_failure_le hp0 hp (fun _ => ⟨hp0, le_rfl⟩) (fun _ => ⟨hp0, le_rfl⟩) hX hZ
      hDX hDZ).trans (hL₀ L hL)⟩

/-- A concrete case of both sides, with independent `X` and `Z` flips. At rate `1/100` on the
`20 × 20` torus every pair of minimum-weight decoders fails with probability less than `1/100`, and
such decoders exist (`exists_isMinWeightDecoder`). At rate `1/5` every pair of decoders that each
see one syndrome fails with probability larger than `9/50`. -/
theorem exists_independent_flips_twenty :
    (∃ (_ : MeasurableSpace ((Edge 20 → ZMod 2) × (Edge 20 → ZMod 2)))
      (μ : Measure ((Edge 20 → ZMod 2) × (Edge 20 → ZMod 2))),
      IsProbabilityMeasure μ ∧ (∀ v w, μ.real {ω | ω.1 = v ∧ ω.2 = w} =
        flipProb (fun _ => 1 / 100) 0 v * flipProb (fun _ => 1 / 100) 0 w) ∧
      ∀ DX DZ, IsMinWeightDecoder (code 20).HZ DX → IsMinWeightDecoder (code 20).HX DZ →
        μ.real {ω | (code 20).LogicalFailure DX DZ ω.1 ω.2} < 1 / 100) ∧
    ∃ (_ : MeasurableSpace ((Edge 20 → ZMod 2) × (Edge 20 → ZMod 2)))
      (μ : Measure ((Edge 20 → ZMod 2) × (Edge 20 → ZMod 2))),
      IsProbabilityMeasure μ ∧ (∀ v w, μ.real {ω | ω.1 = v ∧ ω.2 = w} =
        flipProb (fun _ => 1 / 5) 0 v * flipProb (fun _ => 1 / 5) 0 w) ∧
      ∀ DX DZ, 9 / 50 < μ.real {ω | (code 20).LogicalFailure DX DZ ω.1 ω.2} := by
  constructor
  · obtain ⟨m, μ, hμ, h1, h2, h3⟩ := exists_independent_flips
      (pX := fun _ : Edge 20 => (1 / 100 : ℝ)) (pZ := fun _ => 1 / 100)
      (fun _ => by norm_num) fun _ => by norm_num
    refine ⟨m, μ, hμ, h3, fun DX DZ hDX hDZ =>
      (toric_flips_failure_le (p := 1 / 100) (by norm_num) (by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) h1 h2 hDX hDZ).trans_lt ?_⟩
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · obtain ⟨m, μ, hμ, h1, h2, h3⟩ := exists_independent_flips
      (pX := fun _ : Edge 20 => (1 / 5 : ℝ)) (pZ := fun _ => 1 / 5)
      (fun _ => by norm_num) fun _ => by norm_num
    exact ⟨m, μ, hμ, h3, toric_flips_lt_failure (fun _ => by norm_num) h1 h2⟩

end ToricCode

end SKEFTHawking.FaultTolerance
