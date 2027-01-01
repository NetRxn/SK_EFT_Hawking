/-
A worked instance of the toric code bound of `RowWeightThreshold`.

The `3 × 3` torus, 18 edges, checks of weight four, one perfect measurement,
rate `p = 1/3600`. This is `1/100` of `rowThreshold 4 = 1/36`, and the bound of
`toric_measure_failure_le_rowWeight_div` equals `1/225` (`bound_eq`).

Two noise laws satisfy the hypotheses of that theorem, for every pair of
minimum-weight decoders:

* `independent_example`: each edge fails independently with probability
  `1/3600`, and a failed edge carries both an `X` and a `Z` flip.
* `allOrNothing_example`: with probability `(1/3600)^18` all events occur
  together and the `Z` error is a given nontrivial logical operator. Otherwise
  there is no error.

In both cases the failure probability is positive and at most `1/225`, and in the
second it is exactly `(1/3600)^18`. So the hypotheses can be met together, the
bound is below one, and the event it bounds does not have probability zero.

Not claimed: that `1/225` is close to the failure probability. It is an upper
bound for all local stochastic noise at this rate.
-/

import SKEFTHawking.FaultTolerance.RowWeightThreshold

namespace SKEFTHawking.FaultTolerance.ToricCode.RowWeightExample

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

/-! ### The rate and the bound -/

/-- The noise rate `1/3600`. -/
noncomputable def rate : ℝ≥0 := 1 / 3600

/-- The rate as a real number. -/
theorem coe_rate : (rate : ℝ) = 1 / 3600 := by simp [rate]

/-- The rate is at most one. -/
theorem rate_le_one : (rate : ℝ≥0∞) ≤ 1 := by
  rw [← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_rate]
  norm_num

/-- The rate is positive. -/
theorem rate_pos : (0 : ℝ≥0∞) < rate := by
  rw [← ENNReal.coe_zero, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_rate]
  norm_num

/-- The rate is below the threshold `1/36`. -/
theorem rate_lt_rowThreshold : (rate : ℝ) < rowThreshold 4 := by
  rw [coe_rate, rowThreshold_four.1]; norm_num

/-- The bound of `toric_measure_failure_le_rowWeight_div` at `L = 3`, `p = 1/3600`. -/
theorem bound_eq :
    4 / 3 * ((3 : ℕ) : ℝ) * (((rate : ℝ) / rowThreshold 4) ^ (((3 : ℕ) : ℝ) / 2) /
      (1 - √(rate / rowThreshold 4))) = 1 / 225 := by
  have h : √((rate : ℝ) / rowThreshold 4) = 1 / 10 := by
    rw [coe_rate, rowThreshold_four.1, show (1 / 3600 / (1 / 36) : ℝ) = (1 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [← sqrt_div_rowThreshold_pow_eq_rpow (by norm_num), h]
  norm_num

/-! ### Failure of the decoders -/

/-- A minimum-weight decoder returns no correction for the zero syndrome. -/
theorem decoder_zero {ι ρ : Type*} [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {D : (ρ → ZMod 2) → ι → ZMod 2} (hD : IsMinWeightDecoder H D) : D 0 = 0 := by
  have h := (hD 0).2
  rw [mulVec_zero] at h
  have h0 : (binSupp (0 : ι → ZMod 2)).card = 0 := by simp [binSupp]
  have h1 : binSupp (D 0) = ∅ := card_eq_zero.1 (by omega)
  funext i
  by_contra hi
  exact notMem_empty i (h1 ▸ mem_binSupp.2 hi)

/-- A `Z` error that is a nontrivial logical operator is never corrected. -/
theorem logicalFailure_of_logical {DX DZ : (Site 3 → ZMod 2) → Edge 3 → ZMod 2}
    (hDZ : IsMinWeightDecoder (code 3).HX DZ) (eX : Edge 3 → ZMod 2) {c : Edge 3 → ZMod 2}
    (hc : (code 3).HX *ᵥ c = 0) (hW : c ∉ CSSCode.rowSpace (code 3).HZ) :
    (code 3).LogicalFailure DX DZ eX c :=
  Or.inr (by rwa [hc, decoder_zero hDZ, add_zero])

/-! ### Independent noise -/

instance : IsProbabilityMeasure (allOrNothing (rate : ℝ≥0∞)) := ⟨allOrNothing_univ rate_le_one⟩

/-- Each of the 18 edges fails (`true`) independently with probability `1/3600`. -/
noncomputable def edgeLaw : Measure (Edge 3 → Bool) :=
  Measure.pi fun _ => allOrNothing (rate : ℝ≥0∞)

instance : IsProbabilityMeasure edgeLaw := by unfold edgeLaw; infer_instance

/-- The failure event of an edge. -/
def edgeFail (i : Edge 3) : Set (Edge 3 → Bool) := {ω | ω i = true}

/-- The error of an outcome: one on the failed edges. -/
def edgeError (ω : Edge 3 → Bool) : Edge 3 → ZMod 2 := fun i => if ω i then 1 else 0

/-- Errors are supported on failed edges. -/
theorem mem_edgeFail_of_ne_zero (ω : Edge 3 → Bool) (i : Edge 3) (h : edgeError ω i ≠ 0) :
    ω ∈ edgeFail i := by
  by_contra hω
  exact h (ite_eq_right hω)

/-- The edges of `R` all fail with probability `(1/3600) ^ R.card`. -/
theorem edgeLaw_biInter (R : Finset (Edge 3)) :
    edgeLaw (⋂ i ∈ R, edgeFail i) = (rate : ℝ≥0∞) ^ R.card := by
  classical
  have h : (⋂ i ∈ R, edgeFail i) =
      Set.univ.pi fun i => if i ∈ R then ({true} : Set Bool) else Set.univ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_univ_pi, edgeFail, Set.mem_ofPred_eq]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ R <;> simp [hi]
  rw [h, edgeLaw, Measure.pi_pi]
  have h2 : ∀ i, allOrNothing (rate : ℝ≥0∞) (if i ∈ R then ({true} : Set Bool) else Set.univ) =
      if i ∈ R then (rate : ℝ≥0∞) else 1 := fun i => by
    by_cases hi : i ∈ R
    · simp [hi, allOrNothing_true]
    · rw [ite_eq_right hi, ite_eq_right hi, allOrNothing_univ rate_le_one]
  rw [prod_congr rfl fun i _ => h2 i, prod_ite_mem, univ_inter, prod_const]

/-- Every edge fails with probability exactly `1/3600`. -/
theorem edgeLaw_edgeFail (i : Edge 3) : edgeLaw (edgeFail i) = rate := by
  simpa using edgeLaw_biInter {i}

/-- The failure events are independent. -/
theorem iIndepSet_edgeFail : ProbabilityTheory.iIndepSet edgeFail edgeLaw := by
  rw [ProbabilityTheory.iIndepSet_iff_meas_biInter fun i => (Set.toFinite _).measurableSet]
  intro R
  rw [edgeLaw_biInter, prod_congr rfl fun i _ => edgeLaw_edgeFail i, prod_const]

/-- Independent failures are local stochastic noise at rate `1/3600`. -/
theorem edgeLaw_localStoch : LocalStoch edgeLaw edgeFail rate :=
  localStoch_of_iIndepSet iIndepSet_edgeFail fun i => (edgeLaw_edgeFail i).le

/-- **Independent noise on the `3 × 3` torus.** Each edge fails independently
with probability `1/3600` and then carries an `X` and a `Z` flip. For all
minimum-weight decoders the hypotheses of `toric_measure_failure_le_rowWeight_div`
hold, and the failure probability is positive and at most `1/225`. -/
theorem independent_example {DX DZ : (Site 3 → ZMod 2) → Edge 3 → ZMod 2}
    (hDX : IsMinWeightDecoder (code 3).HZ DX) (hDZ : IsMinWeightDecoder (code 3).HX DZ) :
    LocalStoch edgeLaw edgeFail rate ∧
      0 < edgeLaw {ω | (code 3).LogicalFailure DX DZ (edgeError ω) (edgeError ω)} ∧
      edgeLaw {ω | (code 3).LogicalFailure DX DZ (edgeError ω) (edgeError ω)} ≤
        ENNReal.ofReal (1 / 225) := by
  classical
  refine ⟨edgeLaw_localStoch, ?_, ?_⟩
  · obtain ⟨c, hc, hW, -⟩ := exists_logical_card_eq 3
    have hce : edgeError (fun i => decide (c i ≠ 0)) = c := by
      funext i
      simp only [edgeError, decide_eq_true_eq]
      generalize c i = x
      revert x; decide
    have hsub : {fun i => decide (c i ≠ 0)} ⊆
        {ω | (code 3).LogicalFailure DX DZ (edgeError ω) (edgeError ω)} := by
      rintro _ rfl
      change (code 3).LogicalFailure DX DZ _ (edgeError fun i => decide (c i ≠ 0))
      rw [hce]
      exact logicalFailure_of_logical hDZ _ hc hW
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [edgeLaw, Measure.pi_singleton]
    refine pos_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => ?_)
    cases decide (c i ≠ 0)
    · have h1 : (rate : ℝ≥0∞) < 1 := by
        rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_rate]
        norm_num
      simpa [allOrNothing] using (tsub_pos_of_lt h1).ne'
    · rw [allOrNothing_true]; exact rate_pos.ne'
  · have h := toric_measure_failure_le_rowWeight_div 3 hDX hDZ edgeLaw_localStoch
      rate_lt_rowThreshold mem_edgeFail_of_ne_zero mem_edgeFail_of_ne_zero
    rwa [bound_eq] at h

/-! ### Correlated noise -/

/-- **All-or-nothing noise on the `3 × 3` torus.** With probability
`(1/3600)^18` every failure event occurs and the `Z` error is the nontrivial
logical operator `c`; otherwise there is no error. This is local stochastic noise
at rate `1/3600`, and for all minimum-weight decoders the failure probability is
exactly `(1/3600)^18`, which is positive and at most `1/225`. -/
theorem allOrNothing_example {DX DZ : (Site 3 → ZMod 2) → Edge 3 → ZMod 2}
    (hDX : IsMinWeightDecoder (code 3).HZ DX) (hDZ : IsMinWeightDecoder (code 3).HX DZ)
    {c : Edge 3 → ZMod 2} (hc : (code 3).HX *ᵥ c = 0)
    (hW : c ∉ CSSCode.rowSpace (code 3).HZ) :
    LocalStoch (allOrNothing ((rate : ℝ≥0∞) ^ 18)) (fun _ : Edge 3 => {true}) rate ∧
      allOrNothing ((rate : ℝ≥0∞) ^ 18)
        {ω | (code 3).LogicalFailure DX DZ 0 (if ω then c else 0)} = (rate : ℝ≥0∞) ^ 18 ∧
      0 < (rate : ℝ≥0∞) ^ 18 ∧ (rate : ℝ≥0∞) ^ 18 ≤ ENNReal.ofReal (1 / 225) := by
  have hloc : LocalStoch (allOrNothing ((rate : ℝ≥0∞) ^ 18)) (fun _ : Edge 3 => {true}) rate :=
    (allOrNothing_localStoch 18 rate_le_one).comp_injective
      (Fintype.equivFinOfCardEq (by simp : Fintype.card (Edge 3) = 18)).injective
  have hset : {ω : Bool | (code 3).LogicalFailure DX DZ 0 (if ω then c else 0)} = {true} := by
    ext ω
    cases ω
    · simp [CSSCode.LogicalFailure, decoder_zero hDX, decoder_zero hDZ]
    · simpa using logicalFailure_of_logical (DX := DX) hDZ 0 hc hW
  have hval : allOrNothing ((rate : ℝ≥0∞) ^ 18)
      {ω | (code 3).LogicalFailure DX DZ 0 (if ω then c else 0)} = (rate : ℝ≥0∞) ^ 18 := by
    rw [hset, allOrNothing_true]
  refine ⟨hloc, hval, ENNReal.pow_pos rate_pos _, ?_⟩
  have h := toric_measure_failure_le_rowWeight_div 3 hDX hDZ hloc rate_lt_rowThreshold
    (eX := fun _ => 0) (eZ := fun ω => if ω then c else 0) (fun ω i h => absurd rfl h)
    (fun ω i h => by cases ω <;> simp_all)
  rw [bound_eq] at h
  exact hval ▸ h

/-- Decoders, a logical operator and hence both examples exist: there are
minimum-weight decoders for which both laws are local stochastic at rate `1/3600`
and give a positive failure probability of at most `1/225`. The remaining
hypotheses are `rate_lt_rowThreshold` and `mem_edgeFail_of_ne_zero`. -/
theorem exists_examples :
    ∃ (DX DZ : (Site 3 → ZMod 2) → Edge 3 → ZMod 2) (c : Edge 3 → ZMod 2),
      IsMinWeightDecoder (code 3).HZ DX ∧ IsMinWeightDecoder (code 3).HX DZ ∧
      (LocalStoch edgeLaw edgeFail rate ∧
        0 < edgeLaw {ω | (code 3).LogicalFailure DX DZ (edgeError ω) (edgeError ω)} ∧
        edgeLaw {ω | (code 3).LogicalFailure DX DZ (edgeError ω) (edgeError ω)} ≤
          ENNReal.ofReal (1 / 225)) ∧
      LocalStoch (allOrNothing ((rate : ℝ≥0∞) ^ 18)) (fun _ : Edge 3 => {true}) rate ∧
      0 < allOrNothing ((rate : ℝ≥0∞) ^ 18)
        {ω | (code 3).LogicalFailure DX DZ 0 (if ω then c else 0)} ∧
      allOrNothing ((rate : ℝ≥0∞) ^ 18)
        {ω | (code 3).LogicalFailure DX DZ 0 (if ω then c else 0)} ≤
          ENNReal.ofReal (1 / 225) := by
  obtain ⟨DX, hDX⟩ := exists_isMinWeightDecoder (code 3).HZ
  obtain ⟨DZ, hDZ⟩ := exists_isMinWeightDecoder (code 3).HX
  obtain ⟨c, hc, hW, -⟩ := exists_logical_card_eq 3
  obtain ⟨hloc, hval, hpos, hle⟩ := allOrNothing_example hDX hDZ hc hW
  exact ⟨DX, DZ, c, hDX, hDZ, independent_example hDX hDZ, hloc, hpos.trans_eq hval.symm,
    hval.trans_le hle⟩

end SKEFTHawking.FaultTolerance.ToricCode.RowWeightExample
