import Mathlib
import SKEFTHawking.SU2kSineSMatrix

/-!
# The horizon count at a fixed level has no logarithm

`levelCount k j p m` is the multiplicity of the object `m` in the `p`-fold fusion product of the
object `j` of SU(2)_k. For `j = 1` (spin 1/2) and `m = 0` it is the number of states of `p` spin-1/2
punctures on a sphere at level `k`, the count that Kaul and Majumdar (gr-qc/0002040) use for the
leading terms. The results on it hold for `k ≥ 1`. Sums over punctures of all spins are not treated.

- `levelCount_eq_sum`: the Verlinde form `∑ l, S 0 l * S m l * (S j l / S 0 l) ^ p`, proved from the
  recursion.
- `levelCount_bounds`: `S₀₀² d ^ (2n) ≤ levelCount k 1 (2n) 0 ≤ d ^ (2n)` with `d = 2 cos (π/(k+2))`.
- `log_levelCount_coefficients`: if `log (levelCount k 1 (2n) 0) - (a n + b log n)` is bounded for
  large `n`, then `a = 2 log d` and `b = 0`.

So at a fixed level the logarithm of the count is linear in the number of punctures up to a bounded
term. Kaul and Majumdar take `k` and the number of punctures `p` to infinity together, and obtain
`-(3/2) log p`. After their Eq. (16) they say that the coefficient appears to be unaffected when `k` is
away from its asymptotic value. For fixed `k` and `p → ∞` it is affected: it is 0.

An estimate, not proved here: `p log d` differs from `p log 2` by about `p π²/(2k²)`, so the count without a
level is a good approximation when `k` grows faster than `√p`. The count without a level is the Catalan
number, with the rate in `LaplaceMethodAsymptotic.log_singletCount_sub_rate`.
-/

open Finset Filter Asymptotics
open scoped Real

namespace SKEFTHawking.HorizonFixedLevelCount

open SKEFTHawking.SU2kSine

/-- Multiplicity of `m` in the `p`-fold fusion product of `j` at level `k`. -/
def levelCount (k : ℕ) (j : Fin (k + 1)) : ℕ → Fin (k + 1) → ℕ
  | 0, m => if m = 0 then 1 else 0
  | p + 1, m => ∑ i, levelCount k j p i * su2kFusion k i j m

/-- The rows of the S-matrix are eigenvectors of fusion with `j`. -/
theorem sum_sineS_mul_fusion (k : ℕ) (j m l : Fin (k + 1)) :
    ∑ i, sineS k i l * (su2kFusion k i j m : ℝ) = sineS k j l / sineS k 0 l * sineS k m l := by
  have horth : ∀ n, ∑ i, sineS k i l * sineS k i n = if l = n then 1 else 0 := by
    intro n
    rw [← sineS_orthogonal k l n]
    exact sum_congr rfl fun i _ => by
      rw [← sineS_transpose k, Matrix.transpose_apply, Matrix.transpose_apply, sineS_transpose k]
  simp_rw [← sineS_verlinde k _ j m, mul_sum]
  rw [sum_comm]
  have : ∀ n, ∑ i, sineS k i l * (sineS k i n * sineS k j n * sineS k m n / sineS k 0 n) =
      (if l = n then 1 else 0) * (sineS k j n * sineS k m n / sineS k 0 n) := by
    intro n
    rw [← horth n, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [this]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  ring

/-- **Verlinde form of the count.** -/
theorem levelCount_eq_sum (k : ℕ) (j : Fin (k + 1)) (p : ℕ) (m : Fin (k + 1)) :
    (levelCount k j p m : ℝ) =
      ∑ l, sineS k 0 l * sineS k m l * (sineS k j l / sineS k 0 l) ^ p := by
  induction p generalizing m with
  | zero =>
    simp only [levelCount, pow_zero, mul_one]
    rw [sineS_orthogonal k 0 m]
    push_cast
    simp only [eq_comm]
  | succ p ih =>
    simp only [levelCount]
    push_cast
    simp_rw [ih, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    have h := sum_sineS_mul_fusion k j m l
    calc ∑ i, sineS k 0 l * sineS k i l * (sineS k j l / sineS k 0 l) ^ p * (su2kFusion k i j m : ℝ)
        = sineS k 0 l * (sineS k j l / sineS k 0 l) ^ p *
            ∑ i, sineS k i l * (su2kFusion k i j m : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [h]; ring

/-- The dimension `2 cos (π/(k+2))` of the spin-1/2 object. -/
noncomputable def spinHalfDim (k : ℕ) : ℝ := 2 * Real.cos (π / ((k : ℝ) + 2))

/-- Eigenvalues of fusion with the spin-1/2 object. -/
theorem spinHalf_eigenvalue {k : ℕ} (hk : 1 ≤ k) (l : Fin (k + 1)) :
    sineS k ⟨1, by omega⟩ l / sineS k 0 l = 2 * Real.cos (((l : ℕ) + 1 : ℝ) * (π / ((k : ℝ) + 2))) := by
  rw [div_eq_iff (sineS_vacuum_pos k l).ne', sineS_apply, sineS_apply]
  have e1 : (((⟨1, by omega⟩ : Fin (k + 1)) : ℕ) + 1 : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2) =
      2 * (((l : ℕ) + 1 : ℝ) * (π / ((k : ℝ) + 2))) := by
    simp only [Nat.cast_one]; ring
  have e2 : (((0 : Fin (k + 1)) : ℕ) + 1 : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2) =
      ((l : ℕ) + 1 : ℝ) * (π / ((k : ℝ) + 2)) := by
    simp only [Fin.val_zero, Nat.cast_zero]; ring
  rw [e1, e2, Real.sin_two_mul]
  ring

/-- No eigenvalue exceeds the dimension in absolute value. -/
theorem abs_eigenvalue_le {k : ℕ} (l : Fin (k + 1)) :
    |2 * Real.cos (((l : ℕ) + 1 : ℝ) * (π / ((k : ℝ) + 2)))| ≤ spinHalfDim k := by
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  set x := π / ((k : ℝ) + 2)
  have hx : 0 < x := by positivity
  have hxπ : ((k : ℝ) + 2) * x = π := by simp only [x]; field_simp
  have hl : ((l : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 l.2
  have hl0 : (0 : ℝ) ≤ (l : ℕ) := by positivity
  have h1 : x ≤ ((l : ℕ) + 1 : ℝ) * x := by nlinarith
  have h2 : ((l : ℕ) + 1 : ℝ) * x ≤ π - x := by nlinarith
  rw [abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) two_pos.le
  · rw [← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hx.le (by linarith) h1

theorem one_le_spinHalfDim {k : ℕ} (hk : 1 ≤ k) : 1 ≤ spinHalfDim k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h : π / ((k : ℝ) + 2) ≤ π / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π / ((k : ℝ) + 2))
    (by linarith [Real.pi_pos]) h
  rw [Real.cos_pi_div_three] at this
  unfold spinHalfDim
  linarith

/-- **Two-sided bound on the count of `2n` spin-1/2 punctures at level `k`.** -/
theorem levelCount_bounds {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    sineS k 0 0 ^ 2 * spinHalfDim k ^ (2 * n) ≤ (levelCount k ⟨1, by omega⟩ (2 * n) 0 : ℝ) ∧
      (levelCount k ⟨1, by omega⟩ (2 * n) 0 : ℝ) ≤ spinHalfDim k ^ (2 * n) := by
  have hN : (levelCount k ⟨1, by omega⟩ (2 * n) 0 : ℝ) = ∑ l : Fin (k + 1), sineS k 0 l ^ 2 *
      (2 * Real.cos (((l : ℕ) + 1 : ℝ) * (π / ((k : ℝ) + 2)))) ^ (2 * n) := by
    rw [levelCount_eq_sum]
    exact sum_congr rfl fun l _ => by rw [spinHalf_eigenvalue hk, ← pow_two]
  rw [hN]
  constructor
  · have h0 : sineS k 0 0 ^ 2 * spinHalfDim k ^ (2 * n) = sineS k 0 0 ^ 2 *
        (2 * Real.cos ((((0 : Fin (k + 1)) : ℕ) + 1 : ℝ) * (π / ((k : ℝ) + 2)))) ^ (2 * n) := by
      simp [spinHalfDim]
    rw [h0]
    exact single_le_sum (f := fun l : Fin (k + 1) => sineS k 0 l ^ 2 *
      (2 * Real.cos (((l : ℕ) + 1 : ℝ) * (π / ((k : ℝ) + 2)))) ^ (2 * n))
      (fun l _ => mul_nonneg (sq_nonneg _) ((even_two_mul n).pow_nonneg _)) (mem_univ 0)
  · have hsum : ∑ l, sineS k 0 l ^ 2 = 1 := by
      have := sineS_orthogonal k 0 0
      simpa [pow_two] using this
    calc _ ≤ ∑ l, sineS k 0 l ^ 2 * spinHalfDim k ^ (2 * n) := by
          refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← (even_two_mul n).pow_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_eigenvalue_le l) _
      _ = _ := by rw [← sum_mul, hsum, one_mul]

/-- The logarithm of the count is `2n log d` up to a term bounded by `-log S₀₀²`. -/
theorem abs_log_levelCount_sub_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    |Real.log (levelCount k ⟨1, by omega⟩ (2 * n) 0) - 2 * n * Real.log (spinHalfDim k)| ≤
      -Real.log (sineS k 0 0 ^ 2) := by
  obtain ⟨h1, h2⟩ := levelCount_bounds hk n
  have hd : 0 < spinHalfDim k := one_pos.trans_le (one_le_spinHalfDim hk)
  have hs : 0 < sineS k 0 0 ^ 2 := pow_pos (sineS_vacuum_pos k 0) 2
  have hlow : 0 < sineS k 0 0 ^ 2 * spinHalfDim k ^ (2 * n) := by positivity
  have e : Real.log (spinHalfDim k ^ (2 * n)) = 2 * n * Real.log (spinHalfDim k) := by
    rw [Real.log_pow]; push_cast; ring
  have l1 := Real.log_le_log hlow h1
  have l2 := Real.log_le_log (hlow.trans_le h1) h2
  rw [Real.log_mul hs.ne' (by positivity), e] at l1
  rw [e] at l2
  rw [abs_le]
  constructor <;> linarith

/-- **At a fixed level the count has no logarithmic term.** If `log N(2n)` equals `a n + b log n` up to
a bounded term, then `a = 2 log d` and `b = 0`. -/
theorem log_levelCount_coefficients {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (h : (fun n : ℕ => Real.log (levelCount k ⟨1, by omega⟩ (2 * n) 0) - (a * n + b * Real.log n))
      =O[atTop] fun _ => (1 : ℝ)) :
    a = 2 * Real.log (spinHalfDim k) ∧ b = 0 := by
  have h1 : (fun n : ℕ => Real.log (levelCount k ⟨1, by omega⟩ (2 * n) 0) -
      2 * n * Real.log (spinHalfDim k)) =O[atTop] fun _ => (1 : ℝ) :=
    IsBigO.of_bound (-Real.log (sineS k 0 0 ^ 2)) (Eventually.of_forall fun n => by
      simpa using abs_log_levelCount_sub_le hk n)
  set c := a - 2 * Real.log (spinHalfDim k) with hc
  have h2 : (fun n : ℕ => c * n + b * Real.log n) =O[atTop] fun _ => (1 : ℝ) :=
    (h1.sub h).congr_left fun n => by rw [hc]; ring
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : (fun n : ℕ => Real.log n) =o[atTop] fun n : ℕ => (n : ℝ) :=
    Real.isLittleO_log_id_atTop.comp_tendsto hnat
  have hone : (fun _ : ℕ => (1 : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) :=
    (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto hnat
  have hc0 : c = 0 := by
    have h3 : (fun n : ℕ => c * (n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) :=
      ((h2.trans_isLittleO hone).sub (hlog.const_mul_left b)).congr_left fun n => by ring
    have h4 := h3.tendsto_div_nhds_zero
    have h5 : Tendsto (fun n : ℕ => c * (n : ℝ) / n) atTop (nhds c) :=
      tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn =>
        (mul_div_cancel_right₀ c (Nat.cast_ne_zero.2 hn)).symm)
    exact tendsto_nhds_unique h5 h4
  refine ⟨by linarith, ?_⟩
  have hinf : (fun _ : ℕ => (1 : ℝ)) =o[atTop] fun n : ℕ => Real.log n :=
    (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))).comp_tendsto
      hnat
  have h6 : (fun n : ℕ => b * Real.log n) =o[atTop] fun n : ℕ => Real.log n :=
    (h2.congr_left fun n => by rw [hc0]; ring).trans_isLittleO hinf
  have h7 := h6.tendsto_div_nhds_zero
  have h8 : Tendsto (fun n : ℕ => b * Real.log n / Real.log n) atTop (nhds b) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 1).mono fun n hn =>
      (mul_div_cancel_right₀ b (Real.log_pos (by exact_mod_cast hn)).ne').symm)
  exact tendsto_nhds_unique h8 h7

end SKEFTHawking.HorizonFixedLevelCount
