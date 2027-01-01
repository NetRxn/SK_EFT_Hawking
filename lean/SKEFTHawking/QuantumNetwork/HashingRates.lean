/-
The two rate functions of depolarizing noise.

Setting. A qubit suffers `X`, `Y` or `Z` with probability `p/3` each and no error with probability
`1 - p`, so `p` is the total error probability. This law is `SteaneStorage.depolarizing`. Entropies
and rates are in bits; `H₂` is the binary entropy.

Results.

* `errorEntropy_depolarizing`: the entropy of the error is `H₂(p) + p log₂ 3`: whether an error
  happened, plus which one.
* `hashing p`, one minus this entropy, is `1 - H₂(p) - p log₂ 3` (`hashing_eq`).
  `ceiling p = 1 - H₂(p)` is larger for every `p > 0` (`hashing_lt_ceiling`).
* `ceiling` is one minus the entropy of the error when only one of the three errors occurs
  (`ceiling_eq_one_sub_errorEntropy`), as for pure dephasing. For depolarizing noise it is not the
  hashing rate.
* `ceiling` decreases strictly on `[0, 1/2]` and vanishes at `1/2` only. `hashing` decreases
  strictly on `[0, 3/4]` and has one zero in `[0, 1]`, which lies in `(0.189, 0.190)`
  (`exists_hashing_zero`).
* `exists_crossings_at_rate`: the noise levels at which the two functions equal `580/1152`.

What the functions bound. Neither of the following two statements is proved in this file.

* Random stabilizer codes reach every rate below `hashing p`: C. Bennett, D. DiVincenzo, J. Smolin
  and W. Wootters, Phys. Rev. A 54, 3824 (1996); D. Gottesman, quant-ph/9705052. `hashing p` is not
  an upper bound: degenerate codes exceed it for some noise (D. DiVincenzo, P. Shor and J. Smolin,
  Phys. Rev. A 57, 830 (1998)).
* No code and no protocol with free classical communication in both directions exceeds `ceiling p`
  for `p ≤ 1/2`: the bound by the relative entropy of entanglement, V. Vedral and M. Plenio,
  Phys. Rev. A 57, 1619 (1998); S. Pirandola, R. Laurenza, C. Ottaviani and L. Banchi, Nat. Commun.
  8, 15043 (2017). `EntanglementEntropyCeiling.lean` proves this for the generation of entanglement:
  an adaptive protocol whose fidelity tends to one has a rate of at most `ceiling p`
  (`depolarizing_rate_le_ceiling`). For codes one more step is needed: a family of codes with
  entanglement fidelity tending to one, used on halves of maximally entangled states, generates
  entanglement at the rate of the family, so the ceiling covers it. This step is not formalized.
  The bounds of `FaultTolerance/CSSNoiseCeiling.lean` are proved, but they hold for CSS codes whose
  two error types are decoded separately, and they are weaker.

The references are cited from memory.
-/

import SKEFTHawking.FaultTolerance.SteaneStorageChannel
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

namespace SKEFTHawking.QuantumNetwork.HashingRates

open Real Set SKEFTHawking.FaultTolerance.SteaneStorage

/-- The Shannon entropy `-Σ P log₂ P` of a law `P` on a finite set, in bits. -/
noncomputable def errorEntropy {α : Type*} [Fintype α] (P : α → ℝ) : ℝ :=
  (∑ u, negMulLog (P u)) / log 2

/-- One minus the binary entropy, `1 - H₂(p)`, in bits. -/
noncomputable def ceiling (p : ℝ) : ℝ := 1 - binEntropy p / log 2

/-- The hashing rate of depolarizing noise with the total error probability `p`: one minus the
entropy of the error. `hashing_eq` gives the formula. -/
noncomputable def hashing (p : ℝ) : ℝ := 1 - errorEntropy (depolarizing p)

/-- The law of a single type of error: `Z` with probability `p` and no error otherwise. In the
labels of `SteaneStorage` the first bit marks `X` and the second `Z`. -/
def dephasing (p : ℝ) : Bool × Bool → ℝ
  | (false, false) => 1 - p
  | (false, true) => p
  | _ => 0

private theorem log_two_pos : 0 < log 2 := log_pos one_lt_two

private theorem sum_negMulLog_depolarizing (p : ℝ) :
    ∑ u, negMulLog (depolarizing p u) = binEntropy p + p * log 3 := by
  have h : 3 * negMulLog (p / 3) = negMulLog p + p * log 3 := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · rw [negMulLog, negMulLog, log_div hp (by norm_num)]
      ring
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [depolarizing, Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq,
    Bool.true_eq_false, and_false, false_and, ite_false, and_self, ite_true]
  linarith

/-- **The entropy of the depolarizing error** is `H₂(p) + p log₂ 3` bits. -/
theorem errorEntropy_depolarizing (p : ℝ) :
    errorEntropy (depolarizing p) = binEntropy p / log 2 + p * logb 2 3 := by
  rw [errorEntropy, sum_negMulLog_depolarizing, logb]
  ring

/-- **The hashing rate of depolarizing noise** is `1 - H₂(p) - p log₂ 3`. -/
theorem hashing_eq (p : ℝ) : hashing p = 1 - binEntropy p / log 2 - p * logb 2 3 := by
  rw [hashing, errorEntropy_depolarizing]
  ring

/-- For a single type of error, `1 - H₂(p)` is one minus the entropy of the error. -/
theorem ceiling_eq_one_sub_errorEntropy (p : ℝ) :
    ceiling p = 1 - errorEntropy (dephasing p) := by
  rw [ceiling, errorEntropy, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [dephasing, Fintype.sum_prod_type]

/-- **The two functions differ for every noise:** the hashing rate of depolarizing noise lies below
`1 - H₂(p)` by `p log₂ 3`. -/
theorem hashing_lt_ceiling {p : ℝ} (hp : 0 < p) : hashing p < ceiling p := by
  have h : 0 < logb 2 3 := logb_pos one_lt_two (by norm_num)
  rw [hashing_eq, ceiling]
  linarith [mul_pos hp h]

/-- `hashing p` and `ceiling p` in natural logarithms. -/
private theorem hashing_mul (p : ℝ) :
    hashing p * log 2 = log 2 - (binEntropy p + p * log 3) := by
  rw [hashing, errorEntropy, sum_negMulLog_depolarizing, sub_mul, one_mul,
    div_mul_cancel₀ _ log_two_pos.ne']

private theorem ceiling_mul (p : ℝ) : ceiling p * log 2 = log 2 - binEntropy p := by
  rw [ceiling, sub_mul, one_mul, div_mul_cancel₀ _ log_two_pos.ne']

private theorem qary_eq (p : ℝ) : qaryEntropy 4 p = binEntropy p + p * log 3 := by
  rw [qaryEntropy, add_comm]
  norm_num

/-! ### Monotonicity -/

/-- `1 - H₂(p)` is continuous. -/
theorem continuous_ceiling : Continuous ceiling :=
  continuous_const.sub (binEntropy_continuous.div_const _)

/-- The hashing rate is continuous. -/
theorem continuous_hashing : Continuous hashing := by
  rw [funext hashing_eq]
  exact (continuous_const.sub (binEntropy_continuous.div_const _)).sub
    (continuous_id.mul continuous_const)

/-- `1 - H₂(p)` decreases strictly on `[0, 1/2]`. -/
theorem strictAntiOn_ceiling : StrictAntiOn ceiling (Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  rw [one_div] at ha hb
  have h := binEntropy_strictMonoOn ha hb hab
  refine lt_of_mul_lt_mul_right ?_ log_two_pos.le
  rw [ceiling_mul, ceiling_mul]
  linarith

/-- The hashing rate decreases strictly on `[0, 3/4]`. At `3/4` all four cases are equally
likely. -/
theorem strictAntiOn_hashing : StrictAntiOn hashing (Icc 0 (3 / 4)) := by
  intro a ha b hb hab
  have e : (3 / 4 : ℝ) = 1 - 1 / (4 : ℕ) := by norm_num
  rw [e] at ha hb
  have h := qaryEntropy_strictMonoOn (q := 4) (by norm_num) ha hb hab
  rw [qary_eq, qary_eq] at h
  refine lt_of_mul_lt_mul_right ?_ log_two_pos.le
  rw [hashing_mul, hashing_mul]
  linarith

/-- On `[3/4, 1]` the hashing rate is negative. -/
theorem hashing_neg {p : ℝ} (h1 : 3 / 4 ≤ p) (h2 : p ≤ 1) : hashing p < 0 := by
  have e : (3 / 4 : ℝ) = 1 - 1 / (4 : ℕ) := by norm_num
  have h := (qaryEntropy_strictAntiOn (q := 4) (by norm_num)).antitoneOn
    (a := p) (b := 1) ⟨e ▸ h1, h2⟩ ⟨by norm_num, le_rfl⟩ h2
  rw [qary_eq, qary_eq, binEntropy_one] at h
  have h3 : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
  refine neg_of_mul_neg_left ?_ log_two_pos.le
  rw [hashing_mul]
  linarith

/-- `1 - H₂(p)` vanishes at `p = 1/2` and nowhere else. -/
theorem ceiling_eq_zero_iff {p : ℝ} : ceiling p = 0 ↔ p = 1 / 2 := by
  rw [ceiling, sub_eq_zero, eq_comm, div_eq_one_iff_eq log_two_pos.ne', binEntropy_eq_log_two,
    one_div]

/-- A continuous, strictly decreasing function on `[l, u]` that is above `R` at `a` and below `R`
at `b` crosses `R` once, between `a` and `b`. -/
theorem exists_crossing {f : ℝ → ℝ} {l u a b R : ℝ} (hc : Continuous f)
    (hf : StrictAntiOn f (Icc l u)) (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ u) (h1 : R < f a)
    (h2 : f b < R) : ∃ c ∈ Ioo a b, f c = R ∧ ∀ p ∈ Icc l u, R ≤ f p ↔ p ≤ c := by
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo' hab hc.continuousOn ⟨h2, h1⟩
  have hcm : c ∈ Icc l u := ⟨ha.trans hc1.1.le, hc1.2.le.trans hb⟩
  refine ⟨c, hc1, hc2, fun p hp => ?_⟩
  rw [← hc2]
  exact hf.le_iff_ge hcm hp

/-! ### Rational enclosures

How the numbers in the `norm_num` comparisons below arise. For `p = a/b`,
`b H(p) = b ln b - a ln a - (b - a) ln (b - a)` with the natural entropy `H` (`mul_binEntropy_div`).

* Sign of the hashing rate. Multiplying `ln 2 - H(p) - p ln 3 > 0` by `b` and exponentiating gives
  `b^b 3^a < 2^b a^a (b - a)^(b - a)`. This is used for `189/1000`, and with the opposite sign for
  `19/100`.
* Comparison with the rate `145/288`. Here `ceiling p > 145/288` means `H(p) < (143/288) ln 2`.
  Multiplying by `m b` with a whole number `m` gives `b^(m b) < 2^e a^(m a) (b - a)^(m (b - a))`
  with `e = 143 m b/288`, rounded to a whole number in the direction that makes the claim stronger.
  The values are `m = 8`, `e = 2482` for `68/625 = 0.1088` and `m = 2`, `e = 9931` for `0.1089`. For
  the hashing rate there is the further factor `3^(m a)` next to `b^(m b)`, and `m = 1` with
  `e = 4965` for `0.0737` and `e = 4966` for `0.0738`.

The multiplier `m` is chosen large enough that the rounding of `e` does not spoil the comparison.
Powers with large exponents are written as products and iterated powers, for example
`811^811 = (811^200)^4 * 811^11`, because `norm_num` does not evaluate a power whose exponent is
above a fixed limit. -/

private theorem mul_binEntropy_div {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    b * binEntropy (a / b) = b * log b - a * log a - (b - a) * log (b - a) := by
  have hb : 0 < b := ha.trans hab
  have hd : 0 < b - a := sub_pos.2 hab
  rw [binEntropy, one_sub_div hb.ne', log_inv, log_inv, log_div ha.ne' hb.ne',
    log_div hd.ne' hb.ne']
  field_simp
  ring

/-- At `p = 0.189` the hashing rate is positive. -/
private theorem hashing_189 : 0 < hashing (189 / 1000) := by
  have h : log (((1000 : ℝ) ^ 100) ^ 10 * 3 ^ 189) <
      log (((2 : ℝ) ^ 100) ^ 10 * 189 ^ 189 * ((811 ^ 200) ^ 4 * 811 ^ 11)) :=
    log_lt_log (by positivity) (by norm_num)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast at h
  have h2 := mul_binEntropy_div (a := 189) (b := 1000) (by norm_num) (by norm_num)
  norm_num at h2
  refine pos_of_mul_pos_left ?_ log_two_pos.le
  rw [hashing_mul]
  linarith

/-- At `p = 0.190` the hashing rate is negative. -/
private theorem hashing_190 : hashing (19 / 100) < 0 := by
  have h : log ((2 : ℝ) ^ 100 * 19 ^ 19 * 81 ^ 81) < log ((100 : ℝ) ^ 100 * 3 ^ 19) :=
    log_lt_log (by positivity) (by norm_num)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast at h
  have h2 := mul_binEntropy_div (a := 19) (b := 100) (by norm_num) (by norm_num)
  norm_num at h2
  refine neg_of_mul_neg_left ?_ log_two_pos.le
  rw [hashing_mul]
  linarith

/-- **The zero of the hashing rate.** In `[0, 1]` the function `1 - H₂(p) - p log₂ 3` has exactly
one zero, which lies between `0.189` and `0.190`. It is positive below and negative above. The
function `1 - H₂(p)` vanishes only at `1/2` (`ceiling_eq_zero_iff`). -/
theorem exists_hashing_zero : ∃ p₀ ∈ Ioo (189 / 1000 : ℝ) (190 / 1000), ∀ p ∈ Icc (0 : ℝ) 1,
    (hashing p = 0 ↔ p = p₀) ∧ (0 < hashing p ↔ p < p₀) := by
  have h190 : hashing (190 / 1000) < 0 := by
    rw [show (190 / 1000 : ℝ) = 19 / 100 by norm_num]
    exact hashing_190
  obtain ⟨c, hc, hc0, -⟩ := exists_crossing continuous_hashing strictAntiOn_hashing
    (a := 189 / 1000) (b := 190 / 1000) (by norm_num) (by norm_num) (by norm_num) hashing_189 h190
  have hcm : c ∈ Icc (0 : ℝ) (3 / 4) := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  refine ⟨c, hc, fun p hp => ?_⟩
  rcases le_total p (3 / 4) with h | h
  · have hpm : p ∈ Icc (0 : ℝ) (3 / 4) := ⟨hp.1, h⟩
    rw [← hc0]
    exact ⟨strictAntiOn_hashing.injOn.eq_iff hpm hcm, strictAntiOn_hashing.lt_iff_gt hcm hpm⟩
  · have h1 := hashing_neg h hp.2
    have h2 : c < p := by linarith [hc.2]
    exact ⟨iff_of_false h1.ne h2.ne', iff_of_false h1.le.not_gt h2.le.not_gt⟩

/-- At `p = 0.10` the hashing rate lies between `0.3725` and `0.3726`, and `1 - H₂(p)` between
`0.5310` and `0.5311`. -/
theorem rates_at_one_tenth : hashing (1 / 10) ∈ Ioo (3725 / 10000 : ℝ) (3726 / 10000) ∧
    ceiling (1 / 10) ∈ Ioo (5310 / 10000 : ℝ) (5311 / 10000) := by
  have h := mul_binEntropy_div (a := 1) (b := 10) (by norm_num) (by norm_num)
  have h10 : log 10 = log 2 + log 5 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have h9 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; norm_num
  norm_num [h10, h9] at h
  have e1 := hashing_mul (1 / 10)
  have e2 := ceiling_mul (1 / 10)
  have a1 := log_two_gt_d9
  have a2 := log_two_lt_d9
  have b1 := log_three_gt_d9
  have b2 := log_three_lt_d9
  have c1 := log_five_gt_d9
  have c2 := log_five_lt_d9
  norm_num at e1 e2 a1 a2 b1 b2 c1 c2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> refine lt_of_mul_lt_mul_right ?_ log_two_pos.le <;>
    norm_num [e1, e2] <;> linarith

/-- **Noise levels at the rate `145/288 = 580/1152`.** `1 - H₂(p)` falls to this rate at one point
`p_c` between `0.1088` and `0.1089`, the hashing rate at one point `p_h` between `0.0737` and
`0.0738`. -/
theorem exists_crossings_at_rate :
    (∃ c ∈ Ioo (1088 / 10000 : ℝ) (1089 / 10000), ceiling c = 145 / 288 ∧
      ∀ p ∈ Icc (0 : ℝ) (1 / 2), 145 / 288 ≤ ceiling p ↔ p ≤ c) ∧
    ∃ c ∈ Ioo (737 / 10000 : ℝ) (738 / 10000), hashing c = 145 / 288 ∧
      ∀ p ∈ Icc (0 : ℝ) 1, 145 / 288 ≤ hashing p ↔ p ≤ c := by
  have hl := log_two_pos
  constructor
  · refine exists_crossing continuous_ceiling strictAntiOn_ceiling (by norm_num) (by norm_num)
      (by norm_num) ?_ ?_
    · have h : log (((625 : ℝ) ^ 250) ^ 20) <
          log (((2 : ℝ) ^ 146) ^ 17 * (68 ^ 136) ^ 4 * ((557 ^ 220) ^ 20 * 557 ^ 56)) :=
        log_lt_log (by positivity) (by norm_num)
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity)] at h
      simp only [log_pow] at h
      push_cast at h
      have h2 := mul_binEntropy_div (a := 68) (b := 625) (by norm_num) (by norm_num)
      norm_num at h2
      refine lt_of_mul_lt_mul_right ?_ hl.le
      rw [ceiling_mul, show (1088 / 10000 : ℝ) = 68 / 625 by norm_num]
      linarith
    · have h : log (((2 : ℝ) ^ 250) ^ 39 * 2 ^ 181 * (1089 ^ 242) ^ 9 *
          ((8911 ^ 250) ^ 71 * 8911 ^ 72)) < log (((10000 : ℝ) ^ 250) ^ 80) :=
        log_lt_log (by positivity) (by norm_num)
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
      simp only [log_pow] at h
      push_cast at h
      have h2 := mul_binEntropy_div (a := 1089) (b := 10000) (by norm_num) (by norm_num)
      norm_num at h2
      refine lt_of_mul_lt_mul_right ?_ hl.le
      rw [ceiling_mul]
      linarith
  · have h1 : 145 / 288 < hashing (737 / 10000) := by
      have h : log (((10000 : ℝ) ^ 250) ^ 40 * (3 ^ 67) ^ 11) <
          log (((2 : ℝ) ^ 165) ^ 30 * 2 ^ 15 * (737 ^ 67) ^ 11 * (9263 ^ 157) ^ 59) :=
        log_lt_log (by positivity) (by norm_num)
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
      simp only [log_pow] at h
      push_cast at h
      have h2 := mul_binEntropy_div (a := 737) (b := 10000) (by norm_num) (by norm_num)
      norm_num at h2
      refine lt_of_mul_lt_mul_right ?_ hl.le
      rw [hashing_mul]
      linarith
    have h2 : hashing (738 / 10000) < 145 / 288 := by
      have h : log (((2 : ℝ) ^ 191) ^ 26 * (738 ^ 123) ^ 6 * ((9262 ^ 250) ^ 37 * 9262 ^ 12)) <
          log (((10000 : ℝ) ^ 250) ^ 40 * (3 ^ 123) ^ 6) :=
        log_lt_log (by positivity) (by norm_num)
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
      simp only [log_pow] at h
      push_cast at h
      have h2 := mul_binEntropy_div (a := 738) (b := 10000) (by norm_num) (by norm_num)
      norm_num at h2
      refine lt_of_mul_lt_mul_right ?_ hl.le
      rw [hashing_mul, show (738 / 10000 : ℝ) = 369 / 5000 by norm_num]
      linarith
    obtain ⟨c, hc, hcR, hiff⟩ := exists_crossing continuous_hashing strictAntiOn_hashing
      (by norm_num) (by norm_num) (by norm_num) h1 h2
    refine ⟨c, hc, hcR, fun p hp => ?_⟩
    rcases le_total p (3 / 4) with h | h
    · exact hiff p ⟨hp.1, h⟩
    · have h3 := hashing_neg h hp.2
      exact iff_of_false (by linarith) (by linarith [hc.2])

end SKEFTHawking.QuantumNetwork.HashingRates
