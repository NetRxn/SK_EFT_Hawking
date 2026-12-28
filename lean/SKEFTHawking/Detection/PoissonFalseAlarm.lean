import SKEFTHawking.Detection.PoissonDiscrimination
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Photon counting with a false-alarm constraint

Lower bounds on the miss probability of a count rule that keep its false-alarm probability `α`. The
background is `Poisson N_b` and the signal is `Poisson N_a`; rules may be randomized.

* `poisson_miss_ge`: for `N_b ≤ N_a`, `miss ≥ (1 - α) exp (-(N_a - N_b))`. The unit-threshold
  counter attains it for every `N_b` (`poisson_miss_unit_eq`), so `exp (-(N_a - N_b))` becomes a
  correct bound once the factor `1 - α` is present. No better factor depending only on `α` exists:
  `N_b = -log (1 - α)` gives equality at each `α < 1`.
* `poisson_miss_ge_relEntropy`: `miss ≥ exp (-(D + h(α)) / (1 - α))`, with `D` the relative entropy of
  the background from the signal and `h` the binary entropy. This is the data-processing bound of
  Stein's lemma (for example Wang and Renner, arXiv:1007.5456, Eq. (2)).
* `ratio_le_relEntropy_iff`: for `α < 1` the second bound is at least as strong as the first exactly
  when `α (N_a - N_b + log (1 / α)) ≤ N_b log (N_a / N_b)`. For fixed `0 < N_b < N_a` this holds for all
  small enough `α`.

Neither is new mathematics: the first is the minimum of the likelihood ratio, the second is textbook.
-/

namespace SKEFTHawking.Detection
open scoped NNReal Nat
open ProbabilityTheory

/-- The likelihood ratio of two Poisson laws. -/
theorem poisson_ratio {Nb Na : ℝ≥0} (hb : 0 < Nb) (n : ℕ) :
    (poissonMeasure Na).real {n} =
      (poissonMeasure Nb).real {n} * (Real.exp (-((Na : ℝ) - Nb)) * ((Na : ℝ) / Nb) ^ n) := by
  have hb' : (Nb : ℝ) ≠ 0 := (NNReal.coe_pos.2 hb).ne'
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, div_pow,
    show -((Na : ℝ) - Nb) = -Na + Nb by ring, Real.exp_add]
  have : Real.exp (-(Nb : ℝ)) * Real.exp Nb = 1 := by rw [← Real.exp_add]; simp
  field_simp
  linear_combination (-((Na : ℝ) ^ n)) * this

/-- The complement of the false-alarm probability as a sum. -/
theorem hasSum_correctReject {r : ℝ≥0} {δ : ℕ → ℝ} (hδ : IsCountRule δ) :
    HasSum (fun n => (poissonMeasure r).real {n} * (1 - δ n)) (1 - falseAlarm r δ) := by
  have h := (hasSum_poissonMeasureReal r).sub (hasSum_falseAlarm (r := r) hδ)
  convert h using 1; funext n; ring

/-- **Miss bound with the false-alarm probability kept.** For `N_b ≤ N_a`, every count rule misses
with probability at least `(1 - α) exp (-(N_a - N_b))`, where `α` is its false-alarm probability. -/
theorem poisson_miss_ge {Nb Na : ℝ≥0} (hle : Nb ≤ Na) {δ : ℕ → ℝ} (hδ : IsCountRule δ) :
    (1 - falseAlarm Nb δ) * Real.exp (-((Na : ℝ) - Nb)) ≤ missProb Na δ := by
  refine hasSum_le (fun n => ?_) ((hasSum_correctReject hδ).mul_right _) (hasSum_missProb hδ)
  have h1 : (0 : ℝ) ≤ 1 - δ n := by linarith [(hδ n).2]
  have hle' : (Nb : ℝ) ≤ Na := NNReal.coe_le_coe.2 hle
  suffices h : (poissonMeasure Nb).real {n} * Real.exp (-((Na : ℝ) - Nb)) ≤
      (poissonMeasure Na).real {n} by nlinarith
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton,
    show -((Na : ℝ) - Nb) = -Na + Nb by ring, Real.exp_add]
  have he : Real.exp (-(Nb : ℝ)) * Real.exp Nb = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-(Nb : ℝ)) * (Nb : ℝ) ^ n / n ! * (Real.exp (-(Na : ℝ)) * Real.exp Nb)
      = (Real.exp (-(Nb : ℝ)) * Real.exp Nb) * (Real.exp (-(Na : ℝ)) * (Nb : ℝ) ^ n / n !) := by ring
    _ = Real.exp (-(Na : ℝ)) * (Nb : ℝ) ^ n / n ! := by rw [he, one_mul]
    _ ≤ _ := by gcongr

/-- False-alarm probability of the unit-threshold counter. -/
theorem falseAlarm_unit (Nb : ℝ≥0) :
    falseAlarm Nb (thresholdRule 1) = 1 - Real.exp (-(Nb : ℝ)) := by
  have h := (hasSum_correctReject (r := Nb) (isCountRule_thresholdRule 1)).tsum_eq
  have h2 := (poisson_darkBaseline_miss_optimum Nb).2
  unfold missProb at h2
  linarith [h.symm.trans h2]

/-- **The bound is attained** by the unit-threshold counter, for every background and signal. -/
theorem poisson_miss_unit_eq (Nb Na : ℝ≥0) :
    missProb Na (thresholdRule 1) =
      (1 - falseAlarm Nb (thresholdRule 1)) * Real.exp (-((Na : ℝ) - Nb)) := by
  rw [(poisson_darkBaseline_miss_optimum Na).2, falseAlarm_unit, sub_sub_cancel, ← Real.exp_add]
  congr 1; ring

/-- The mean of a Poisson law, as a sum. -/
theorem hasSum_poisson_mean (r : ℝ≥0) :
    HasSum (fun n : ℕ => (poissonMeasure r).real {n} * n) r := by
  rw [← hasSum_nat_add_iff' 1]
  have h := (hasSum_poissonMeasureReal r).mul_right (r : ℝ)
  simp only [one_mul] at h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  convert h using 2 with n
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **Relative-entropy miss bound.** A count rule with false-alarm probability `α < 1` misses with
probability at least `exp (-(D + h(α)) / (1 - α))`, where `D = N_a - N_b - N_b log (N_a / N_b)` is the
relative entropy of `Poisson N_b` from `Poisson N_a` and `h` is the binary entropy in nats. -/
theorem poisson_miss_ge_relEntropy {Nb Na : ℝ≥0} (hb : 0 < Nb) (ha : 0 < Na) {δ : ℕ → ℝ}
    (hδ : IsCountRule δ) (hα : falseAlarm Nb δ < 1) :
    Real.exp (-(((Na : ℝ) - Nb - Nb * Real.log (Na / Nb)) + Real.binEntropy (falseAlarm Nb δ)) /
      (1 - falseAlarm Nb δ)) ≤ missProb Na δ := by
  have hb' : (0 : ℝ) < Nb := NNReal.coe_pos.2 hb
  have ha' : (0 : ℝ) < Na := NNReal.coe_pos.2 ha
  set α := falseAlarm Nb δ with hαdef
  set r := Real.log ((Na : ℝ) / Nb) with hr
  set L : ℕ → ℝ := fun n => -((Na : ℝ) - Nb) + n * r with hL
  set p : ℕ → ℝ := fun n => (poissonMeasure Nb).real {n} with hp
  have hp0 : ∀ n, 0 ≤ p n := fun n => MeasureTheory.measureReal_nonneg
  have hα0 : 0 ≤ α := hasSum_le (fun n => mul_nonneg (hp0 n) (hδ n).1) hasSum_zero (hasSum_falseAlarm hδ)
  have hrat : ∀ n, (poissonMeasure Na).real {n} = p n * Real.exp (L n) := fun n => by
    rw [poisson_ratio hb, hL, Real.exp_add, mul_comm (n : ℝ) r, Real.exp_mul, hr,
      Real.exp_log (by positivity), Real.rpow_natCast]
  -- the log-likelihood under the background
  have hpL : HasSum (fun n => p n * L n) (-((Na : ℝ) - Nb - Nb * r)) := by
    have h := ((hasSum_poissonMeasureReal Nb).mul_right (-((Na : ℝ) - Nb))).add
      ((hasSum_poisson_mean Nb).mul_right r)
    convert h using 1
    · funext n; simp only [hp, hL]; ring
    · ring
  have hsabs : Summable fun n => |p n * L n| := hpL.summable.abs
  obtain ⟨A, hA⟩ : ∃ A, HasSum (fun n => p n * δ n * L n) A :=
    (Summable.of_abs (hsabs.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => by
      rw [show p n * δ n * L n = δ n * (p n * L n) by ring, abs_mul, abs_of_nonneg (hδ n).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hδ n).2)).imp fun _ h => h
  have hB : HasSum (fun n => p n * (1 - δ n) * L n) (-((Na : ℝ) - Nb - Nb * r) - A) := by
    convert hpL.sub hA using 1; funext n; ring
  -- tangent line of `exp` at `c`
  have htan : ∀ c x : ℝ, Real.exp c * (1 + x - c) ≤ Real.exp x := fun c x => by
    have h := Real.add_one_le_exp (x - c)
    calc _ = Real.exp c * (x - c + 1) := by ring
      _ ≤ Real.exp c * Real.exp (x - c) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hAle : A ≤ -(α * Real.log α) := by
    rcases hα0.eq_or_lt with h0 | hpos
    · have hz : ∀ n, p n * δ n = 0 := by
        have h := hasSum_falseAlarm (r := Nb) hδ
        rw [← hαdef, ← h0] at h
        exact fun n => congrFun ((hasSum_zero_iff_of_nonneg fun n => mul_nonneg (hp0 n) (hδ n).1).1 h) n
      have : A = 0 := by
        refine hA.unique ?_
        simp only [hz, zero_mul]; exact hasSum_zero
      rw [this, ← h0]; simp
    · have h1 : HasSum (fun n => p n * δ n * (α⁻¹ * (1 + L n - Real.log α⁻¹)))
          (α⁻¹ * (α * (1 - Real.log α⁻¹) + A)) := by
        convert (((hasSum_falseAlarm (r := Nb) hδ).mul_right (1 - Real.log α⁻¹)).add hA).mul_left α⁻¹
          using 1
        funext n; simp only [hp]; ring
      have h2 := hasSum_le (fun n => ?_) h1 (hasSum_poissonMeasureReal Na)
      · rw [Real.log_inv] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at h3
        linarith
      · rw [hrat]
        have h3 := htan (Real.log α⁻¹) (L n)
        rw [Real.exp_log (by positivity)] at h3
        calc _ ≤ p n * δ n * Real.exp (L n) :=
              mul_le_mul_of_nonneg_left h3 (mul_nonneg (hp0 n) (hδ n).1)
          _ ≤ _ := by
              have := mul_nonneg (hp0 n) (Real.exp_pos (L n)).le
              nlinarith [(hδ n).2]
  set W := 1 - α with hW
  have hWpos : 0 < W := by linarith
  set B := -((Na : ℝ) - Nb - Nb * r) - A with hBdef
  have hmain : W * Real.exp (B / W) ≤ missProb Na δ := by
    have h1 : HasSum (fun n => p n * (1 - δ n) * (Real.exp (B / W) * (1 + L n - B / W)))
        (Real.exp (B / W) * (W * (1 - B / W) + B)) := by
      convert (((hasSum_correctReject (r := Nb) hδ).mul_right (1 - B / W)).add hB).mul_left
        (Real.exp (B / W)) using 1
      funext n; simp only [hp]; ring
    have h2 := hasSum_le (fun n => ?_) h1 (hasSum_missProb (r := Na) hδ)
    · have : W * (1 - B / W) + B = W := by field_simp; ring
      rw [this] at h2; linarith
    · rw [hrat, mul_right_comm (p n) (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (htan _ _) (mul_nonneg (hp0 n) (by linarith [(hδ n).2]))
  refine le_trans ?_ hmain
  rw [show W * Real.exp (B / W) = Real.exp (Real.log W + B / W) by
    rw [Real.exp_add, Real.exp_log hWpos]]
  refine Real.exp_le_exp.2 ?_
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, ← hW,
    div_le_iff₀ hWpos, add_mul, div_mul_cancel₀ _ hWpos.ne']
  rw [hBdef]; linarith

/-- **Which of the two bounds is stronger**, as a condition on the two rates and `α`. -/
theorem ratio_le_relEntropy_iff (Nb Na : ℝ) {α : ℝ} (h1 : α < 1) :
    (1 - α) * Real.exp (-(Na - Nb)) ≤
        Real.exp (-((Na - Nb - Nb * Real.log (Na / Nb)) + Real.binEntropy α) / (1 - α)) ↔
      α * (Na - Nb + Real.log (1 / α)) ≤ Nb * Real.log (Na / Nb) := by
  have hW : 0 < 1 - α := by linarith
  rw [show (1 - α) * Real.exp (-(Na - Nb)) = Real.exp (Real.log (1 - α) + -(Na - Nb)) by
    rw [Real.exp_add, Real.exp_log hW], Real.exp_le_exp, le_div_iff₀ hW,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, one_div,
    Real.log_inv]
  constructor <;> intro h <;> linarith

end SKEFTHawking.Detection
