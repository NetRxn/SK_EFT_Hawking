import Mathlib
import SKEFTHawking.HorizonFixedLevelCount

/-!
# How fast the level must grow for the horizon logarithm

`spinHalfCount k n` is the number of states of `2n` spin-1/2 punctures on a sphere at level `k`, the
count that Kaul and Majumdar (gr-qc/0002040) use for the leading terms of the horizon entropy. They
take the level and the number of punctures to infinity together and do not state a rate.

- `log_spinHalfCount_iff`: for levels `k n ≥ 1`, the logarithm of the count is
  `2n log 2 - (3/2) log n` up to a bounded term if and only if `√n = O(k n)`.

When all punctures have spin 1/2, their number is proportional to the horizon area at a fixed Immirzi
parameter (their Eq. (9)). So the remainder is bounded if and only if the level grows at least like the
square root of the area. A level proportional to the area is enough.

The bounds behind it, for `k ≥ 1` and `n ≥ 1`:

- `spinHalfCount_le`: the count is at most `8 · 4ⁿ / n^(3/2)` at every level.
- `le_spinHalfCount`: for each `B > 0` it is at least `c · 4ⁿ / n^(3/2)` when `B √n ≤ k + 2`, with `c > 0`
  depending only on `B`.
- `spinHalfCount_le_exp`: it is at most `64 · 4ⁿ / n^(3/2) · exp (-2n/(k+2)²)`.

The equivalence is about a bounded remainder. With a larger remainder `o(log n)` allowed, a level
slightly below `√n` keeps the coefficient, for example `√(n / log log n)`. This is an estimate, not
proved here. The value of the constant term is not treated. It depends on how the level grows. The count
covers spin-1/2 punctures only.
-/

open Finset Filter Asymptotics
open scoped Real

namespace SKEFTHawking.HorizonLevelGrowth

open SKEFTHawking.SU2kSine SKEFTHawking.HorizonFixedLevelCount

/-- Number of states of `2n` spin-1/2 punctures on a sphere at level `k`. At `k = 0` there is no spin-1/2
object and the value is set to 0. -/
def spinHalfCount (k n : ℕ) : ℕ := if hk : 1 ≤ k then levelCount k ⟨1, by omega⟩ (2 * n) 0 else 0

/-- The angle `j π/(k+2)`. -/
noncomputable def angle (k j : ℕ) : ℝ := (j : ℝ) * (π / ((k : ℝ) + 2))

theorem spinHalfCount_eq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (spinHalfCount k n : ℝ) = 2 / ((k : ℝ) + 2) * 4 ^ n *
      ∑ l ∈ range (k + 1), Real.sin (angle k (l + 1)) ^ 2 * (Real.cos (angle k (l + 1)) ^ 2) ^ n := by
  rw [spinHalfCount, dite_eq_left hk, levelCount_eq_sum, mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun l => 2 / ((k : ℝ) + 2) * 4 ^ n *
      (Real.sin (angle k (l + 1)) ^ 2 * (Real.cos (angle k (l + 1)) ^ 2) ^ n))]
  refine sum_congr rfl fun l _ => ?_
  rw [spinHalf_eigenvalue hk, sineS_apply]
  have hK : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have e : (((0 : Fin (k + 1)) : ℕ) + 1 : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2) =
      angle k ((l : ℕ) + 1) := by
    simp only [Fin.val_zero, Nat.cast_zero, angle]; push_cast; ring
  have e' : ((l : ℕ) + 1 : ℝ) * (π / ((k : ℝ) + 2)) = angle k ((l : ℕ) + 1) := by
    simp only [angle]; push_cast; ring
  rw [e, e', pow_mul, mul_pow 2 (Real.cos _) 2]
  have hs : √(2 / ((k : ℝ) + 2)) * √(2 / ((k : ℝ) + 2)) = 2 / ((k : ℝ) + 2) :=
    Real.mul_self_sqrt (by positivity)
  rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  linear_combination (Real.sin (angle k (l + 1)) ^ 2 * 4 ^ n *
    (Real.cos (angle k (l + 1)) ^ 2) ^ n) * hs

/-- `s (1 - s)^n ≤ 2 / (n (1 + n s))`. -/
theorem mul_one_sub_pow_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    s * (1 - s) ^ n ≤ 2 / n * (1 / (1 + n * s)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 ≤ n * s := by positivity
  have hexp : (1 - s) ^ n ≤ Real.exp (-(n * s)) := by
    calc (1 - s) ^ n ≤ Real.exp (-s) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-s)]) n
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have hq := Real.quadratic_le_exp_of_nonneg hy
  have hE : Real.exp (-(n * s)) * Real.exp (n * s) = 1 := by rw [← Real.exp_add]; simp
  have hEp := Real.exp_pos (-(n * s))
  have key : n * s * (1 + n * s) * Real.exp (-(n * s)) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hq hEp.le]
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  have hp : 0 ≤ s * (n * (1 + n * s)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hexp hp]

/-- `∑_{j=1}^{m} 1/(1 + c² j²) ≤ 2/c`. -/
theorem sum_one_div_le {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∑ l ∈ range m, 1 / (1 + c ^ 2 * ((l : ℝ) + 1) ^ 2) ≤ 2 / c := by
  have h : ∀ m : ℕ, ∑ l ∈ range m, 1 / (1 + c ^ 2 * ((l : ℝ) + 1) ^ 2) ≤
      2 / c * (1 - 1 / (1 + c * m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      refine (add_le_add_left ih _).trans ?_
      have hm : (0 : ℝ) ≤ m := by positivity
      have hA : 0 < 1 + c * (m : ℝ) := by positivity
      have hB : 0 < 1 + c * ((m : ℝ) + 1) := by positivity
      have hstep : 1 / (1 + c ^ 2 * ((m : ℝ) + 1) ^ 2) ≤
          2 / ((1 + c * (m : ℝ)) * (1 + c * ((m : ℝ) + 1))) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (c * ((m : ℝ) + 1) - 1), mul_pos hc hB]
      have hid : 2 / c * (1 - 1 / (1 + c * ((m : ℝ) + 1))) - 2 / c * (1 - 1 / (1 + c * m)) =
          2 / ((1 + c * (m : ℝ)) * (1 + c * ((m : ℝ) + 1))) := by
        field_simp; ring
      push_cast
      linarith
  refine (h m).trans ?_
  have : 0 ≤ 1 / (1 + c * (m : ℝ)) := by positivity
  have h2 : 0 < 2 / c := by positivity
  nlinarith

/-- On the first half of the angles, `sin² ≥ 4 j²/(k+2)²`. -/
theorem sin_sq_angle_ge {k j : ℕ} (hj : 2 * j ≤ k + 2) :
    (2 * (j : ℝ) / ((k : ℝ) + 2)) ^ 2 ≤ Real.sin (angle k j) ^ 2 := by
  have hK : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hj' : 2 * (j : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hj
  have h0 : 0 ≤ angle k j := by unfold angle; positivity
  have h1 : angle k j ≤ π / 2 := by
    unfold angle
    rw [mul_div_assoc', div_le_div_iff₀ hK two_pos]
    nlinarith [Real.pi_pos]
  have h := Real.mul_le_sin h0 h1
  have e : 2 / π * angle k j = 2 * (j : ℝ) / ((k : ℝ) + 2) := by
    unfold angle; field_simp
  rw [e] at h
  exact pow_le_pow_left₀ (by positivity) h 2

theorem term_le {k n j : ℕ} (hn : 1 ≤ n) (hj : 2 * j ≤ k + 2) :
    Real.sin (angle k j) ^ 2 * (Real.cos (angle k j) ^ 2) ^ n ≤
      2 / n * (1 / (1 + (2 * √n / ((k : ℝ) + 2)) ^ 2 * (j : ℝ) ^ 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.cos_sq']
  refine (mul_one_sub_pow_le (sq_nonneg _) (Real.sin_sq_le_one _) hn).trans ?_
  have hs := sin_sq_angle_ge hj
  have e : (2 * √n / ((k : ℝ) + 2)) ^ 2 * (j : ℝ) ^ 2 = n * (2 * (j : ℝ) / ((k : ℝ) + 2)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hn'.le, div_pow]; ring
  rw [e]
  gcongr

theorem angle_reflect {k j : ℕ} (hj : j ≤ k + 2) : angle k (k + 2 - j) = π - angle k j := by
  unfold angle
  rw [Nat.cast_sub hj]; push_cast; field_simp

/-- **Upper bound at every level.** -/
theorem spinHalfCount_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (spinHalfCount k n : ℝ) ≤ 8 * 4 ^ n / (n * √n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  set c := 2 * √n / ((k : ℝ) + 2) with hc
  have hc0 : 0 < c := by positivity
  set g : ℕ → ℝ := fun l => 2 / n * (1 / (1 + c ^ 2 * ((l : ℝ) + 1) ^ 2)) with hg
  have hg0 : ∀ l, 0 ≤ g l := fun l => by simp only [hg]; positivity
  have hterm : ∀ l ∈ range (k + 1), Real.sin (angle k (l + 1)) ^ 2 *
      (Real.cos (angle k (l + 1)) ^ 2) ^ n ≤ g l + g (k + 1 - 1 - l) := by
    intro l hl
    have hl' : l ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hl)
    rcases le_total (2 * (l + 1)) (k + 2) with h | h
    · have := term_le hn h
      push_cast at this
      exact this.trans (le_add_of_nonneg_right (hg0 _))
    · have h2 : 2 * (k + 2 - (l + 1)) ≤ k + 2 := by omega
      have := term_le hn h2
      rw [angle_reflect (by omega), Real.sin_pi_sub, Real.cos_pi_sub, neg_sq] at this
      have e : k + 2 - (l + 1) = (k + 1 - 1 - l) + 1 := by omega
      rw [e] at this
      push_cast at this
      refine this.trans ?_
      exact le_add_of_nonneg_left (hg0 l)
  have hG : ∑ l ∈ range (k + 1), g l ≤ 2 / n * (2 / c) := by
    simp only [hg, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_one_div_le hc0 _) (by positivity)
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_range_reflect g (k + 1)] at hsum
  rw [spinHalfCount_eq hk]
  calc _ ≤ 2 / ((k : ℝ) + 2) * 4 ^ n * (2 / n * (2 / c) + 2 / n * (2 / c)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = _ := by rw [hc]; field_simp; ring

/-- On angles up to `π/3`, `cos² ≥ exp (-4 x²)`. -/
theorem exp_le_cos_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 3) :
    Real.exp (-(4 * x ^ 2)) ≤ Real.cos x ^ 2 := by
  have hc : 1 / 2 ≤ Real.cos x := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hs : Real.sin x ≤ x := Real.sin_le h0
  have hx : 1 ≤ Real.cos x ^ 2 * (1 + 4 * x ^ 2) := by
    nlinarith [Real.sin_sq_add_cos_sq x, mul_le_mul hs hs hs0 h0,
      mul_nonneg (sq_nonneg x) (by nlinarith : (0 : ℝ) ≤ 4 * Real.cos x ^ 2 - 1)]
  have he : 1 + 4 * x ^ 2 ≤ Real.exp (4 * x ^ 2) := by
    linarith [Real.add_one_le_exp (4 * x ^ 2)]
  have hE : Real.exp (-(4 * x ^ 2)) * Real.exp (4 * x ^ 2) = 1 := by rw [← Real.exp_add]; simp
  have hEp := Real.exp_pos (-(4 * x ^ 2))
  calc Real.exp (-(4 * x ^ 2)) ≤ Real.exp (-(4 * x ^ 2)) * (Real.cos x ^ 2 * (1 + 4 * x ^ 2)) :=
        le_mul_of_one_le_right hEp.le hx
    _ ≤ Real.exp (-(4 * x ^ 2)) * (Real.cos x ^ 2 * Real.exp (4 * x ^ 2)) := by gcongr
    _ = _ := by linear_combination Real.cos x ^ 2 * hE

theorem cube_div_three_le (L : ℕ) : (L : ℝ) ^ 3 / 3 ≤ ∑ l ∈ range L, ((l : ℝ) + 1) ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]; push_cast
    have : (0 : ℝ) ≤ L := by positivity
    nlinarith

/-- Lower bound from the first `L` terms of the Verlinde sum. -/
theorem le_spinHalfCount_of_terms {k n L : ℕ} (hk : 1 ≤ k) (hL : 3 * L ≤ k + 2) :
    8 / 3 * ((L : ℝ) / ((k : ℝ) + 2)) ^ 3 * 4 ^ n *
      Real.exp (-(4 * π ^ 2 * (n * ((L : ℝ) / ((k : ℝ) + 2)) ^ 2))) ≤ spinHalfCount k n := by
  have hK : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hL' : 3 * (L : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hL
  set E := Real.exp (-(4 * π ^ 2 * (n * ((L : ℝ) / ((k : ℝ) + 2)) ^ 2))) with hE
  have hterm : ∀ l ∈ range L, (2 / ((k : ℝ) + 2)) ^ 2 * ((l : ℝ) + 1) ^ 2 * E ≤
      Real.sin (angle k (l + 1)) ^ 2 * (Real.cos (angle k (l + 1)) ^ 2) ^ n := by
    intro l hl
    have hl' : l + 1 ≤ L := mem_range.1 hl
    have hlr : ((l + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hl'
    have ha0 : 0 ≤ angle k (l + 1) := by unfold angle; positivity
    have haL : angle k (l + 1) ≤ L / ((k : ℝ) + 2) * π := by
      unfold angle
      rw [div_mul_eq_mul_div, mul_div_assoc]
      gcongr
    have ha3 : angle k (l + 1) ≤ π / 3 := by
      refine haL.trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hK three_pos]
      nlinarith [Real.pi_pos]
    have h1 := sin_sq_angle_ge (k := k) (j := l + 1) (by omega)
    have h2 : E ≤ (Real.cos (angle k (l + 1)) ^ 2) ^ n := by
      refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_cos_sq ha0 ha3) n)
      rw [← Real.exp_nat_mul, hE]
      refine Real.exp_le_exp.2 ?_
      have := pow_le_pow_left₀ ha0 haL 2
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hn0]
    calc _ = (2 * ((l + 1 : ℕ) : ℝ) / ((k : ℝ) + 2)) ^ 2 * E := by push_cast; ring
      _ ≤ _ := mul_le_mul h1 h2 (Real.exp_pos _).le (sq_nonneg _)
  have hsub : ∑ l ∈ range L, Real.sin (angle k (l + 1)) ^ 2 * (Real.cos (angle k (l + 1)) ^ 2) ^ n ≤
      ∑ l ∈ range (k + 1), Real.sin (angle k (l + 1)) ^ 2 * (Real.cos (angle k (l + 1)) ^ 2) ^ n :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
  have hsum := (sum_le_sum hterm).trans hsub
  rw [← sum_mul, ← mul_sum] at hsum
  have hcube := cube_div_three_le L
  have hEp : 0 < E := Real.exp_pos _
  rw [spinHalfCount_eq hk]
  calc _ = 2 / ((k : ℝ) + 2) * 4 ^ n * ((2 / ((k : ℝ) + 2)) ^ 2 * ((L : ℝ) ^ 3 / 3) * E) := by
        rw [div_pow]; field_simp; ring
    _ ≤ 2 / ((k : ℝ) + 2) * 4 ^ n *
          ((2 / ((k : ℝ) + 2)) ^ 2 * (∑ l ∈ range L, ((l : ℝ) + 1) ^ 2) * E) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **Lower bound when the level grows at least like `√n`.** -/
theorem le_spinHalfCount {B : ℝ} (hB : 0 < B) :
    ∃ c > 0, ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → B * √n ≤ (k : ℝ) + 2 →
      c * 4 ^ n / (n * √n) ≤ (spinHalfCount k n : ℝ) := by
  set M := 1 / 6 + 1 / B with hM
  refine ⟨8 / 3 * (1 / 12) ^ 3 * Real.exp (-(4 * π ^ 2 * M ^ 2)), by positivity, ?_⟩
  intro k n hk hn hkn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn'
  have hs0 : 0 < √(n : ℝ) := by linarith
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by linarith)
  set y := ((k : ℝ) + 2) / (6 * √n) with hy
  have hy0 : 0 ≤ y := by positivity
  set L := max 1 ⌊y⌋₊ with hL
  have hyk : y ≤ ((k : ℝ) + 2) / 6 := by
    rw [hy]; exact div_le_div_of_nonneg_left hK.le (by norm_num) (by linarith)
  have hL3 : 3 * L ≤ k + 2 := by
    have : (⌊y⌋₊ : ℝ) ≤ ((k : ℝ) + 2) / 6 := (Nat.floor_le hy0).trans hyk
    have h6 : 6 * ⌊y⌋₊ ≤ k + 2 := by
      have : (6 * ⌊y⌋₊ : ℝ) ≤ (k : ℝ) + 2 := by linarith
      exact_mod_cast this
    omega
  have hLlow : y / 2 ≤ L := by
    have h1 := Nat.lt_floor_add_one y
    have h2 : (⌊y⌋₊ : ℝ) ≤ L := by exact_mod_cast le_max_right _ _
    have h3 : (1 : ℝ) ≤ L := by exact_mod_cast le_max_left _ _
    linarith
  have hLup : (L : ℝ) ≤ y + ((k : ℝ) + 2) / (B * √n) := by
    have h1 : (1 : ℝ) ≤ ((k : ℝ) + 2) / (B * √n) := (one_le_div (by positivity)).2 hkn
    have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
    rw [hL]; push_cast
    exact max_le (by linarith) (by linarith)
  have hr1 : 1 / (12 * √n) ≤ (L : ℝ) / ((k : ℝ) + 2) := by
    rw [le_div_iff₀ hK]
    refine le_trans (le_of_eq ?_) hLlow
    rw [hy]; field_simp; norm_num
  have hr2 : (L : ℝ) / ((k : ℝ) + 2) ≤ M / √n := by
    rw [div_le_iff₀ hK]
    refine hLup.trans (le_of_eq ?_)
    rw [hy, hM]; field_simp
  have hr0 : 0 ≤ (L : ℝ) / ((k : ℝ) + 2) := by positivity
  refine le_trans ?_ (le_spinHalfCount_of_terms (n := n) hk hL3)
  have hexp : Real.exp (-(4 * π ^ 2 * M ^ 2)) ≤
      Real.exp (-(4 * π ^ 2 * (n * ((L : ℝ) / ((k : ℝ) + 2)) ^ 2))) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    calc (n : ℝ) * ((L : ℝ) / ((k : ℝ) + 2)) ^ 2 ≤ n * (M / √n) ^ 2 := by gcongr
      _ = M ^ 2 := by rw [div_pow, hsq]; field_simp
  calc _ = 8 / 3 * (1 / (12 * √n)) ^ 3 * 4 ^ n * Real.exp (-(4 * π ^ 2 * M ^ 2)) := by
        have : (n : ℝ) * √n = √n ^ 3 := by rw [pow_succ, hsq]
        rw [this]; field_simp
    _ ≤ _ := by gcongr

/-- **Upper bound that sees a slowly growing level.** -/
theorem spinHalfCount_le_exp {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (spinHalfCount k n : ℝ) ≤
      64 * 4 ^ n / (n * √n) * Real.exp (-(2 * (n / ((k : ℝ) + 2) ^ 2))) := by
  have hK : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨m, r, hm, hr, hmr⟩ : ∃ m r : ℕ, 1 ≤ m ∧ n = m + r ∧ (r ≤ m ∧ m ≤ r + 1) :=
    ⟨(n + 1) / 2, n / 2, by omega, by omega, by omega, by omega⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnr : (n : ℝ) = m + r := by exact_mod_cast hr
  have h1 : (r : ℝ) ≤ m := by exact_mod_cast hmr.1
  have h2 : (m : ℝ) ≤ r + 1 := by exact_mod_cast hmr.2
  set q := Real.cos (angle k 1) ^ 2 with hq
  have hstep : (spinHalfCount k n : ℝ) ≤ 4 ^ r * q ^ r * spinHalfCount k m := by
    rw [spinHalfCount_eq hk, spinHalfCount_eq hk, hr, pow_add 4 m r]
    have : ∀ l ∈ range (k + 1), Real.sin (angle k (l + 1)) ^ 2 *
        (Real.cos (angle k (l + 1)) ^ 2) ^ (m + r) ≤
        q ^ r * (Real.sin (angle k (l + 1)) ^ 2 * (Real.cos (angle k (l + 1)) ^ 2) ^ m) := by
      intro l hl
      have habs := abs_eigenvalue_le (k := k) ⟨l, mem_range.1 hl⟩
      have hle : Real.cos (angle k (l + 1)) ^ 2 ≤ q := by
        rw [abs_mul, abs_two, spinHalfDim] at habs
        have h3 : |Real.cos (angle k (l + 1))| ≤ Real.cos (angle k 1) := by
          have := le_of_mul_le_mul_left habs two_pos
          simpa [angle] using this
        rw [hq, ← sq_abs (Real.cos (angle k (l + 1)))]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [pow_add]
      have := pow_le_pow_left₀ (sq_nonneg _) hle r
      calc _ = (Real.cos (angle k (l + 1)) ^ 2) ^ r * (Real.sin (angle k (l + 1)) ^ 2 *
            (Real.cos (angle k (l + 1)) ^ 2) ^ m) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ 2 / ((k : ℝ) + 2) * (4 ^ m * 4 ^ r) * ∑ l ∈ range (k + 1), q ^ r *
          (Real.sin (angle k (l + 1)) ^ 2 * (Real.cos (angle k (l + 1)) ^ 2) ^ m) :=
          mul_le_mul_of_nonneg_left (sum_le_sum this) (by positivity)
      _ = _ := by rw [← mul_sum]; ring
  have hqexp : q ≤ Real.exp (-(4 / ((k : ℝ) + 2) ^ 2)) := by
    have hs := sin_sq_angle_ge (k := k) (j := 1) (by omega)
    have e : (2 * ((1 : ℕ) : ℝ) / ((k : ℝ) + 2)) ^ 2 = 4 / ((k : ℝ) + 2) ^ 2 := by
      push_cast; rw [div_pow]; norm_num
    rw [e] at hs
    rw [hq, Real.cos_sq']
    linarith [Real.add_one_le_exp (-(4 / ((k : ℝ) + 2) ^ 2))]
  have hqr : q ^ r ≤ 2 * Real.exp (-(2 * (n / ((k : ℝ) + 2) ^ 2))) := by
    calc q ^ r ≤ Real.exp (-(4 / ((k : ℝ) + 2) ^ 2)) ^ r :=
          pow_le_pow_left₀ (sq_nonneg _) hqexp r
      _ = Real.exp (r * -(4 / ((k : ℝ) + 2) ^ 2)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log 2 + -(2 * (n / ((k : ℝ) + 2) ^ 2))) := by
          refine Real.exp_le_exp.2 ?_
          have h9 : 1 / ((k : ℝ) + 2) ^ 2 ≤ 1 / 9 :=
            div_le_div_of_nonneg_left one_pos.le (by norm_num) (by nlinarith)
          have h0 : 0 ≤ 1 / ((k : ℝ) + 2) ^ 2 := by positivity
          have hl2 := Real.log_two_gt_d9
          have e1 : (r : ℝ) * -(4 / ((k : ℝ) + 2) ^ 2) = -(4 * r) * (1 / ((k : ℝ) + 2) ^ 2) := by ring
          have e2 : -(2 * ((n : ℝ) / ((k : ℝ) + 2) ^ 2)) = -(2 * n) * (1 / ((k : ℝ) + 2) ^ 2) := by
            ring
          rw [e1, e2, hnr]
          nlinarith [mul_le_mul_of_nonneg_right h2 h0]
      _ = _ := by rw [Real.exp_add, Real.exp_log two_pos]
  have hm4 : (n : ℝ) * √n ≤ 4 * (m * √m) := by
    have hnm : (n : ℝ) ≤ 2 * m := by linarith
    have hs : √(n : ℝ) ≤ 2 * √m := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc (n : ℝ) * √n ≤ (2 * m) * (2 * √m) := by gcongr
      _ = _ := by ring
  have hms : 0 < (m : ℝ) * √m := by positivity
  have hns : 0 < (n : ℝ) * √n := by positivity
  have hup : (spinHalfCount k m : ℝ) ≤ 32 * 4 ^ m / (n * √n) := by
    refine (spinHalfCount_le hk hm).trans ?_
    rw [div_le_div_iff₀ hms hns]
    have : (0 : ℝ) < 4 ^ m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hm4 this.le]
  calc _ ≤ 4 ^ r * q ^ r * spinHalfCount k m := hstep
    _ ≤ 4 ^ r * (2 * Real.exp (-(2 * (n / ((k : ℝ) + 2) ^ 2)))) * (32 * 4 ^ m / (n * √n)) := by
        gcongr
    _ = _ := by
        have : (4 : ℝ) ^ n = 4 ^ m * 4 ^ r := by rw [hr, pow_add]
        rw [this]; ring

theorem log_ref {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (c * 4 ^ n / (n * √n)) =
      Real.log c + (2 * Real.log 2 * n - 3 / 2 * Real.log n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hc.ne' (by positivity),
    Real.log_mul hn'.ne' hs.ne', Real.log_pow, Real.log_sqrt hn'.le,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

/-- **The count is `4ⁿ n^(-3/2)` up to bounded factors exactly when the level grows at least like `√n`.** For levels `k n ≥ 1`, the
logarithm of the count of `2n` spin-1/2 punctures at level `k n` is `2n log 2 - (3/2) log n` up to a
bounded term if and only if `√n = O(k n)`. -/
theorem log_spinHalfCount_iff {k : ℕ → ℕ} (hk : ∀ n, 1 ≤ k n) :
    ((fun n : ℕ => Real.log (spinHalfCount (k n) n) - (2 * Real.log 2 * n - 3 / 2 * Real.log n))
      =O[atTop] fun _ => (1 : ℝ)) ↔ (fun n : ℕ => √(n : ℝ)) =O[atTop] fun n => (k n : ℝ) := by
  have hpos : ∀ n, 0 < (spinHalfCount (k n) n : ℝ) := by
    intro n
    have h := (levelCount_bounds (hk n) n).1
    rw [spinHalfCount, dite_eq_left (hk n)]
    exact lt_of_lt_of_le (mul_pos (pow_pos (sineS_vacuum_pos _ 0) 2)
      (pow_pos (one_pos.trans_le (one_le_spinHalfDim (hk n))) _)) h
  constructor
  · intro h
    obtain ⟨C, hC⟩ := h.bound
    refine IsBigO.of_bound (3 * √(|C| + Real.log 64)) ?_
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have hk' : (1 : ℝ) ≤ k n := by exact_mod_cast hk n
    have hK : (0 : ℝ) < (k n : ℝ) + 2 := by positivity
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    have hup := Real.log_le_log (hpos n) (spinHalfCount_le_exp (hk n) hn1)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, log_ref (by norm_num) hn1]
      at hup
    simp only [Real.norm_eq_abs, abs_one, mul_one] at hn
    have hlow := (abs_le.1 (hn.trans (le_abs_self C))).1
    have hl64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
    set A := |C| + Real.log 64 with hA
    have hA0 : 0 ≤ A := by positivity
    have hle : (n : ℝ) / ((k n : ℝ) + 2) ^ 2 ≤ A := by
      have : 0 ≤ (n : ℝ) / ((k n : ℝ) + 2) ^ 2 := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at hle
    simp only [Real.norm_eq_abs, abs_of_pos hs, Nat.abs_cast]
    calc √(n : ℝ) ≤ √(A * ((k n : ℝ) + 2) ^ 2) := Real.sqrt_le_sqrt hle
      _ = √A * ((k n : ℝ) + 2) := by rw [Real.sqrt_mul hA0, Real.sqrt_sq hK.le]
      _ ≤ √A * (3 * k n) := by gcongr; linarith
      _ = _ := by ring
  · intro h
    obtain ⟨C, hC0, hC⟩ := h.exists_pos
    obtain ⟨c, hc, hlow⟩ := le_spinHalfCount (B := 1 / C) (by positivity)
    refine IsBigO.of_bound (|Real.log c| + Real.log 8) ?_
    filter_upwards [hC.bound, eventually_ge_atTop 1] with n hn hn1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    simp only [Real.norm_eq_abs, abs_of_pos hs, Nat.abs_cast] at hn
    have hB : 1 / C * √n ≤ (k n : ℝ) + 2 := by
      rw [one_div, inv_mul_le_iff₀ hC0]; nlinarith
    have l1 := Real.log_le_log (by positivity) (hlow (k n) n (hk n) hn1 hB)
    have l2 := Real.log_le_log (hpos n) (spinHalfCount_le (hk n) hn1)
    rw [log_ref hc hn1] at l1
    rw [log_ref (by norm_num) hn1] at l2
    have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
    simp only [Real.norm_eq_abs, abs_one, mul_one]
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log c)]

end SKEFTHawking.HorizonLevelGrowth
