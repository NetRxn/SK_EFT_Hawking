import Mathlib
import SKEFTHawking.SU2kFusion
import SKEFTHawking.QuadraticGaussSumEven

/-!
# The SU(2)_k sine S-matrix at every level

`S_ij = √(2/(k+2)) sin((i+1)(j+1)π/(k+2))`. For every `k` this matrix is symmetric,
orthogonal, has nonzero vacuum row, reproduces `su2kFusion k` through the Verlinde
formula, and satisfies the modular relation with the twists
`θ_j = exp(2πi j(j+2)/(4(k+2)))` and central charge `3k/(k+2)`.
-/

open Finset
open scoped Real

namespace SKEFTHawking.SU2kSine

/-- The SU(2)_k S-matrix, entry by entry. -/
noncomputable def sineS (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    √(2 / ((k : ℝ) + 2)) * Real.sin (((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2))

theorem sineS_apply (k : ℕ) (i j : Fin (k + 1)) :
    sineS k i j =
      √(2 / ((k : ℝ) + 2)) * Real.sin (((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) :=
  rfl

theorem sineS_symm (k : ℕ) (i j : Fin (k + 1)) : sineS k i j = sineS k j i := by
  rw [sineS_apply, sineS_apply]; congr 3; ring

theorem sineS_transpose (k : ℕ) : (sineS k).transpose = sineS k := by
  ext i j; exact sineS_symm k j i

theorem sineS_vacuum_pos (k : ℕ) (l : Fin (k + 1)) : 0 < sineS k 0 l := by
  rw [sineS_apply]
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  refine mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
  · have := Real.pi_pos
    positivity
  · have hl : ((l : ℕ) : ℝ) + 1 ≤ k + 1 := by exact_mod_cast l.2
    rw [div_lt_iff₀ hk]
    have := Real.pi_pos
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
    nlinarith

/-! ## Finite Fourier sums over a full period -/

/-- Folding a sum over `0..2N-1` (`N = k+2`) onto `1..N-1`. -/
theorem sum_fold (k : ℕ) (g : ℕ → ℂ) (h0 : g 0 = 0) (hN : g (k + 2) = 0)
    (hs : ∀ n ≤ k, g (2 * (k + 2) - (n + 1)) = g (n + 1)) :
    ∑ r ∈ range (2 * (k + 2)), g r = 2 * ∑ j : Fin (k + 1), g ((j : ℕ) + 1) := by
  rw [two_mul (k + 2), sum_range_add, Fin.sum_univ_eq_sum_range (fun j => g (j + 1)),
    sum_range_succ' g (k + 1), h0, sum_range_succ' (fun x => g (k + 2 + x)) (k + 1),
    add_zero, hN, ← sum_range_reflect (fun x => g (k + 2 + (x + 1))) (k + 1), two_mul]
  rw [add_right_inj, add_zero]
  apply Finset.sum_congr rfl
  intro n hn
  have hn := mem_range.mp hn
  rw [← hs n (by omega)]
  congr 1; omega

/-- The additive character `r ↦ exp(πi m r / N)`. -/
noncomputable def ch (N : ℕ) (m : ℤ) (r : ℕ) : ℂ := Complex.exp (π * Complex.I * m * r / N)

theorem two_sum (k a b : ℕ) (W : ℕ → ℂ)
    (hW : ∀ n ≤ k, W (2 * (k + 2) - (n + 1)) = W (n + 1)) :
    2 * ∑ j : Fin (k + 1), W ((j : ℕ) + 1) *
        ((Real.sin ((a : ℝ) * ((j : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) *
          Real.sin ((b : ℝ) * ((j : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) : ℝ) : ℂ) =
      (1 / 4) * ∑ r ∈ range (2 * (k + 2)), W r *
        (ch (k + 2) (a - b) r + ch (k + 2) (b - a) r
          - ch (k + 2) (a + b) r - ch (k + 2) (-(a + b)) r) := by
  have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
  let g : ℕ → ℂ := fun r => W r *
    ((Real.sin ((a : ℝ) * (r : ℝ) * π / ((k : ℝ) + 2)) *
      Real.sin ((b : ℝ) * (r : ℝ) * π / ((k : ℝ) + 2)) : ℝ) : ℂ)
  have h := sum_fold k g (by simp [g]) (by
    have : Real.sin ((a : ℝ) * ((k + 2 : ℕ) : ℝ) * π / ((k : ℝ) + 2)) = 0 := by
      rw [show (a : ℝ) * ((k + 2 : ℕ) : ℝ) * π / ((k : ℝ) + 2) = a * π by
        push_cast; field_simp]
      exact Real.sin_nat_mul_pi a
    simp only [g, this]; simp) (by
    intro n hn
    have hc : ((2 * (k + 2) - (n + 1) : ℕ) : ℝ) = 2 * (k + 2) - (n + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsn : ∀ c : ℕ, Real.sin ((c : ℝ) * ((2 * (k + 2) - (n + 1) : ℕ) : ℝ) * π / ((k : ℝ) + 2))
        = -Real.sin ((c : ℝ) * ((n + 1 : ℕ) : ℝ) * π / ((k : ℝ) + 2)) := by
      intro c
      rw [hc, ← Real.sin_nat_mul_two_pi_sub _ c]
      congr 1; push_cast; field_simp
    simp only [g, hsn, hW n hn, neg_mul_neg])
  have h' : ∑ r ∈ range (2 * (k + 2)), g r = (1 / 4) * ∑ r ∈ range (2 * (k + 2)), W r *
        (ch (k + 2) (a - b) r + ch (k + 2) (b - a) r
          - ch (k + 2) (a + b) r - ch (k + 2) (-(a + b)) r) := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    have e : ∀ c : ℕ, (a : ℝ) = a → ((Real.sin ((c : ℝ) * (r : ℝ) * π / ((k : ℝ) + 2)) : ℝ) : ℂ) =
        (ch (k + 2) (-c) r - ch (k + 2) c r) * Complex.I / 2 := by
      intro c _
      rw [Complex.ofReal_sin, Complex.sin, ch, ch]
      congr 4 <;> · push_cast; ring_nf
    have m : ∀ x y : ℤ, ch (k + 2) x r * ch (k + 2) y r = ch (k + 2) (x + y) r := by
      intro x y
      rw [ch, ch, ch, ← Complex.exp_add]; congr 1; push_cast; ring
    have m1 := m a b
    have m2 := m (-a) b
    have m3 := m a (-b)
    have m4 := m (-a) (-b)
    rw [show (-(a : ℤ) + b) = b - a by ring] at m2
    rw [show ((a : ℤ) + -b) = a - b by ring] at m3
    rw [show (-(a : ℤ) + -b) = -(a + b) by ring] at m4
    simp only [g]
    rw [Complex.ofReal_mul, e a rfl, e b rfl, ← m1, ← m2, ← m3, ← m4]
    linear_combination (W r * (ch (k + 2) (-a) r - ch (k + 2) a r) *
      (ch (k + 2) (-b) r - ch (k + 2) b r) / 4) * Complex.I_sq
  rw [← h', h]
  simp only [g]
  push_cast
  rfl

theorem two_sum' (k a b : ℕ) (W : ℕ → ℂ)
    (hW : ∀ n ≤ k, W (2 * (k + 2) - (n + 1)) = W (n + 1)) :
    2 * ∑ j : Fin (k + 1), W ((j : ℕ) + 1) *
        ((Real.sin ((a : ℝ) * ((j : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) *
          Real.sin ((b : ℝ) * ((j : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) : ℝ) : ℂ) =
      (1 / 4) * (∑ r ∈ range (2 * (k + 2)), W r * ch (k + 2) (a - b) r
        + ∑ r ∈ range (2 * (k + 2)), W r * ch (k + 2) (b - a) r
        - ∑ r ∈ range (2 * (k + 2)), W r * ch (k + 2) (a + b) r
        - ∑ r ∈ range (2 * (k + 2)), W r * ch (k + 2) (-(a + b)) r) := by
  rw [two_sum k a b W hW, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun r _ => by ring

theorem sum_ch (N : ℕ) (hN : 0 < N) (m : ℤ) :
    ∑ r ∈ range (2 * N), ch N m r = if (2 * N : ℤ) ∣ m then (2 * N : ℂ) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (π : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  set z : ℂ := Complex.exp (π * Complex.I * m / N) with hz
  have hp : ∀ r : ℕ, ch N m r = z ^ r := by
    intro r; rw [hz, ← Complex.exp_nat_mul, ch]; congr 1; ring
  have h1 : z ^ (2 * N) = 1 := by
    rw [hz, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨m, by push_cast; field_simp⟩
  have h2 : z = 1 ↔ (2 * N : ℤ) ∣ m := by
    rw [hz, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have : (m : ℂ) = 2 * N * n := by
        field_simp at hn
        have h3 : (π * Complex.I) * (m : ℂ) = (π * Complex.I) * (2 * N * n) := by
          linear_combination (π * Complex.I) * hn
        exact mul_left_cancel₀ hpi h3
      exact_mod_cast this
    · rintro ⟨n, rfl⟩
      exact ⟨n, by push_cast; field_simp⟩
  simp_rw [hp]
  split_ifs with h
  · rw [h2.mpr h]; simp
  · have h3 : z ≠ 1 := fun e => h (h2.mp e)
    have := mul_neg_geom_sum z (2 * N)
    rw [h1, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h3.symm)

/-- Discrete orthogonality of the sines. -/
theorem sum_sin_sin (k : ℕ) (i j : Fin (k + 1)) :
    ∑ l : Fin (k + 1), Real.sin (((i : ℕ) + 1 : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) *
      Real.sin (((j : ℕ) + 1 : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) =
      if i = j then ((k : ℝ) + 2) / 2 else 0 := by
  have h := two_sum k (i + 1) (j + 1) (fun _ => 1) (fun _ _ => rfl)
  have hi := i.2
  have hj := j.2
  simp only [one_mul, sum_add_distrib, sum_sub_distrib, sum_ch (k + 2) (by omega)] at h
  have d1 : ¬ ((2 * (k + 2 : ℕ) : ℤ) ∣ ((i + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ)) := by
    intro hd
    have := Int.le_of_dvd (by positivity) hd
    push_cast at this; omega
  have d2 : ¬ ((2 * (k + 2 : ℕ) : ℤ) ∣ -(((i + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) := by
    rwa [Int.dvd_neg]
  have d3 : (2 * (k + 2 : ℕ) : ℤ) ∣ ((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) ↔ i = j := by
    constructor
    · intro hd
      have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; push_cast; omega)
      ext; push_cast at this; omega
    · rintro rfl; simp
  have d4 : (2 * (k + 2 : ℕ) : ℤ) ∣ ((j + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) ↔ i = j := by
    rw [← d3, ← Int.dvd_neg, neg_sub]
  simp only [d1, d2, d3, d4, ite_false] at h
  have h' : (2 : ℂ) * ((∑ l : Fin (k + 1),
      Real.sin (((i : ℕ) + 1 : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) *
      Real.sin (((j : ℕ) + 1 : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) : ℝ) : ℂ) =
      ((2 * (if i = j then ((k : ℝ) + 2) / 2 else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    push_cast at h ⊢
    rw [h]
    split_ifs
    · push_cast; ring
    · simp
  have h'' := mul_left_cancel₀ (two_ne_zero' ℂ) (h'.trans (by push_cast; rfl))
  exact_mod_cast h''

/-- **Orthogonality of the SU(2)_k S-matrix for every k.** -/
theorem sineS_orthogonal (k : ℕ) (i j : Fin (k + 1)) :
    ∑ l, sineS k i l * sineS k j l = if i = j then 1 else 0 := by
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hs : √(2 / ((k : ℝ) + 2)) * √(2 / ((k : ℝ) + 2)) = 2 / ((k : ℝ) + 2) :=
    Real.mul_self_sqrt (by positivity)
  have : ∀ l, sineS k i l * sineS k j l = 2 / ((k : ℝ) + 2) *
      (Real.sin (((i : ℕ) + 1 : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) *
      Real.sin (((j : ℕ) + 1 : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2))) := by
    intro l; rw [sineS_apply, sineS_apply]; linear_combination (Real.sin (((i : ℕ) + 1 : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) *
      Real.sin (((j : ℕ) + 1 : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2))) * hs
  simp_rw [this]
  rw [← mul_sum, sum_sin_sin]
  split_ifs
  · field_simp
  · simp

theorem sineS_mul_transpose (k : ℕ) : sineS k * (sineS k).transpose = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact sineS_orthogonal k i j

/-! ## Verlinde formula at every level -/

theorem tele (g : ℕ → ℝ) (K lo t : ℕ) (h : lo + 2 * t ≤ K) :
    ∑ m ∈ range (K + 1), (if (m + lo) % 2 = 0 ∧ lo ≤ m ∧ m ≤ lo + 2 * t then
      g m - g (m + 2) else 0) = g lo - g (lo + 2 * t + 2) := by
  rw [← sum_filter]
  have : (range (K + 1)).filter (fun m => (m + lo) % 2 = 0 ∧ lo ≤ m ∧ m ≤ lo + 2 * t) =
      (range (t + 1)).image (fun s => lo + 2 * s) := by
    ext m
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨_, h1, h2, h3⟩
      exact ⟨(m - lo) / 2, by omega, by omega⟩
    · rintro ⟨s, hs, rfl⟩
      omega
  rw [this, sum_image (by intro a _ b _ hab; simpa using hab)]
  exact sum_range_sub' (fun s => g (lo + 2 * s)) (t + 1)

/-- Product of two sines as a fusion sum, on the points `x = lπ/(k+2)`. -/
theorem sin_fusion (k : ℕ) (i j : Fin (k + 1)) (l : ℕ) :
    Real.sin (((i : ℕ) + 1 : ℝ) * (l : ℝ) * π / ((k : ℝ) + 2)) *
      Real.sin (((j : ℕ) + 1 : ℝ) * (l : ℝ) * π / ((k : ℝ) + 2)) =
    Real.sin ((l : ℝ) * π / ((k : ℝ) + 2)) *
      ∑ p : Fin (k + 1), (su2kFusion k i j p : ℝ) *
        Real.sin (((p : ℕ) + 1 : ℝ) * (l : ℝ) * π / ((k : ℝ) + 2)) := by
  have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hi := i.2
  have hj := j.2
  set x : ℝ := (l : ℝ) * π / ((k : ℝ) + 2) with hx
  have hxa : ∀ c : ℝ, c * (l : ℝ) * π / ((k : ℝ) + 2) = c * x := by intro c; rw [hx]; ring
  simp_rw [hxa]
  let g : ℕ → ℝ := fun c => Real.cos (c * x) / 2
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = Int.natAbs ((i : ℕ) - (j : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, lo + 2 * t = min ((i : ℕ) + j) (2 * k - i - j) :=
    ⟨(min ((i : ℕ) + j) (2 * k - i - j) - lo) / 2, by omega⟩
  have hN : ∀ p : Fin (k + 1), su2kFusion k i j p =
      if ((p : ℕ) + lo) % 2 = 0 ∧ lo ≤ p ∧ (p : ℕ) ≤ lo + 2 * t then 1 else 0 := by
    intro p
    unfold su2kFusion
    refine if_congr ?_ rfl rfl
    rw [ht, ← hlo]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, h2, h3⟩
  have hterm : ∀ p : ℕ, Real.sin x * Real.sin (((p : ℝ) + 1) * x) = g p - g (p + 2) := by
    intro p
    simp only [g]
    have e1 : (p : ℝ) * x = ((p : ℝ) + 1) * x - x := by ring
    have e2 : ((p + 2 : ℕ) : ℝ) * x = ((p : ℝ) + 1) * x + x := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
  have hsum : Real.sin x * ∑ p : Fin (k + 1), (su2kFusion k i j p : ℝ) *
      Real.sin (((p : ℕ) + 1 : ℝ) * x) = g lo - g (lo + 2 * t + 2) := by
    rw [← tele g k lo t (by omega), mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun m => if (m + lo) % 2 = 0 ∧ lo ≤ m ∧ m ≤ lo + 2 * t then
        g m - g (m + 2) else 0)]
    refine sum_congr rfl fun p _ => ?_
    rw [hN p, ← hterm p]
    split_ifs <;> simp
  rw [hsum]
  have c1 : g lo = Real.cos (((i : ℕ) - (j : ℕ) : ℝ) * x) / 2 := by
    simp only [g]
    rcases Int.natAbs_eq ((i : ℕ) - (j : ℕ) : ℤ) with h | h
    · have : ((i : ℕ) - (j : ℕ) : ℝ) = lo := by
        rw [← hlo] at h; exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h
      rw [this]
    · have : ((i : ℕ) - (j : ℕ) : ℝ) = -lo := by
        rw [← hlo] at h; exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h
      rw [this, neg_mul, Real.cos_neg]
  have c2 : g (lo + 2 * t + 2) = Real.cos (((i : ℕ) + (j : ℕ) + 2 : ℝ) * x) / 2 := by
    simp only [g]
    rcases le_total ((i : ℕ) + j) (2 * k - i - j) with h | h
    · rw [ht, min_eq_left h]; push_cast; rfl
    · have : ((lo + 2 * t + 2 : ℕ) : ℝ) = 2 * (k + 2) - ((i : ℕ) + (j : ℕ) + 2) := by
        have : lo + 2 * t + 2 + (i + j + 2) = 2 * (k + 2) := by omega
        have h' : ((lo + 2 * t + 2 : ℕ) : ℝ) + ((i : ℕ) + (j : ℕ) + 2) = 2 * (k + 2) := by
          exact_mod_cast this
        linarith
      rw [this, ← Real.cos_nat_mul_two_pi_sub _ l]
      congr 2
      rw [hx]; field_simp; ring
  rw [c1, c2]
  have e1 : ((i : ℕ) - (j : ℕ) : ℝ) * x = ((i : ℕ) + 1 : ℝ) * x - ((j : ℕ) + 1 : ℝ) * x := by ring
  have e2 : ((i : ℕ) + (j : ℕ) + 2 : ℝ) * x = ((i : ℕ) + 1 : ℝ) * x + ((j : ℕ) + 1 : ℝ) * x := by ring
  rw [e1, e2, Real.cos_sub, Real.cos_add]; ring

/-- Each column of `S` divided by its vacuum entry is a character of the fusion ring. -/
theorem sineS_character (k : ℕ) (i j l : Fin (k + 1)) :
    sineS k i l * sineS k j l = sineS k 0 l * ∑ p, (su2kFusion k i j p : ℝ) * sineS k p l := by
  have h := sin_fusion k i j ((l : ℕ) + 1)
  simp only [sineS_apply]
  push_cast at h
  have : ∀ p : Fin (k + 1), (su2kFusion k i j p : ℝ) * (√(2 / ((k : ℝ) + 2)) *
      Real.sin (((p : ℕ) + 1 : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2))) =
      √(2 / ((k : ℝ) + 2)) * ((su2kFusion k i j p : ℝ) *
      Real.sin (((p : ℕ) + 1 : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2))) := by
    intro p; ring
  simp_rw [this]
  rw [← mul_sum]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
  linear_combination (√(2 / ((k : ℝ) + 2)) * √(2 / ((k : ℝ) + 2))) * h

/-- **Verlinde formula for SU(2)_k at every level**, matched to `su2kFusion`. -/
theorem sineS_verlinde (k : ℕ) (i j m : Fin (k + 1)) :
    ∑ l, sineS k i l * sineS k j l * sineS k m l / sineS k 0 l = (su2kFusion k i j m : ℝ) := by
  have h : ∀ l, sineS k i l * sineS k j l * sineS k m l / sineS k 0 l =
      ∑ p, (su2kFusion k i j p : ℝ) * (sineS k p l * sineS k m l) := by
    intro l
    have h0 := (sineS_vacuum_pos k l).ne'
    rw [sineS_character, div_eq_iff h0, mul_assoc, sum_mul, mul_comm]
    congr 1
    exact sum_congr rfl fun p _ => by ring
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← mul_sum, sineS_orthogonal]
  simp

/-- **The truncated Clebsch-Gordan rule is associative at every level.** Both sides count the
multiplicity of `n` in the product of `i`, `j` and `p`, and the Verlinde formula turns each into
`∑ l, S i l * S j l * S p l * S n l / (S 0 l) ^ 2`. -/
theorem su2kFusion_assoc (k : ℕ) (i j p n : Fin (k + 1)) :
    ∑ m, su2kFusion k i j m * su2kFusion k m p n =
      ∑ m, su2kFusion k j p m * su2kFusion k i m n := by
  have key : ∀ a b c : Fin (k + 1), ∑ m, (su2kFusion k a b m : ℝ) * (su2kFusion k m c n : ℝ) =
      ∑ l, sineS k a l * sineS k b l * sineS k c l * sineS k n l / sineS k 0 l ^ 2 := by
    intro a b c
    simp_rw [← sineS_verlinde k _ c n, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    have h0 := (sineS_vacuum_pos k l).ne'
    have e : ∑ m, (su2kFusion k a b m : ℝ) * sineS k m l = sineS k a l * sineS k b l / sineS k 0 l := by
      rw [eq_div_iff h0, sineS_character]
      ring
    calc ∑ m, (su2kFusion k a b m : ℝ) *
          (sineS k m l * sineS k c l * sineS k n l / sineS k 0 l)
        = (∑ m, (su2kFusion k a b m : ℝ) * sineS k m l) *
            (sineS k c l * sineS k n l / sineS k 0 l) := by
          rw [sum_mul]; exact sum_congr rfl fun m _ => by ring
      _ = _ := by rw [e]; field_simp
  have comm : ∀ m, (su2kFusion k i m n : ℝ) = su2kFusion k m i n := fun m => by
    rw [← sineS_verlinde, ← sineS_verlinde]
    exact sum_congr rfl fun l _ => by ring
  have h : (∑ m, (su2kFusion k i j m : ℝ) * (su2kFusion k m p n : ℝ)) =
      ∑ m, (su2kFusion k j p m : ℝ) * (su2kFusion k i m n : ℝ) := by
    simp_rw [comm]
    rw [key, key]
    exact sum_congr rfl fun l _ => by ring
  exact_mod_cast h

/-! ## Twists and the modular relation at every level -/

/-- The SU(2)_k twist `θ_j = exp(2πi h_j)`, `h_j = j(j+2)/(4(k+2))`. -/
noncomputable def su2kTheta (k : ℕ) (j : Fin (k + 1)) : ℂ :=
  Complex.exp (2 * π * Complex.I * (((j : ℕ) : ℂ) * (((j : ℕ) : ℂ) + 2) / (4 * ((k : ℂ) + 2))))

theorem periodic_shift (M : ℕ) (f : ℤ → ℂ) (hf : ∀ n, f (n + M) = f n) (m : ℤ) :
    ∑ r ∈ range M, f (r + m) = ∑ r ∈ range M, f r := by
  have one : ∀ g : ℤ → ℂ, (∀ n, g (n + M) = g n) →
      ∑ r ∈ range M, g (r + 1) = ∑ r ∈ range M, g r := by
    intro g hg
    have h1 := sum_range_succ (fun r : ℕ => g r) M
    have h2 := sum_range_succ' (fun r : ℕ => g r) M
    have h3 : g (M : ℤ) = g 0 := by simpa using hg 0
    push_cast at h2
    rw [h1, h3] at h2
    exact (add_right_cancel h2).symm
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← one (fun x => f (x + n)) (fun x => by rw [← hf (x + n)]; congr 1; ring)]
    exact sum_congr rfl fun r _ => by congr 1; ring
  | pred n ih =>
    rw [← ih, ← one (fun x => f (x + (-n - 1))) (fun x => by rw [← hf (x + (-n - 1))]; congr 1; ring)]
    exact sum_congr rfl fun r _ => by congr 1; ring

/-- Gaussian weight `exp(πi r²/(2N))`. -/
noncomputable def gw (N : ℕ) (r : ℕ) : ℂ := Complex.exp (π * Complex.I * (r : ℂ) ^ 2 / (2 * N))

theorem sum_gw_ch (N : ℕ) (hN : 0 < N) (m : ℤ) :
    ∑ r ∈ range (2 * N), gw N r * ch N m r =
      Complex.exp (-(π * Complex.I * (m : ℂ) ^ 2 / (2 * N))) *
        (Complex.exp (π * Complex.I / 4) * (√(2 * N : ℝ) : ℝ)) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let f : ℤ → ℂ := fun n => Complex.exp (π * Complex.I * (n : ℂ) ^ 2 / (2 * N))
  have hf : ∀ n, f (n + (2 * N : ℕ)) = f n := by
    intro n
    simp only [f]
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n + N, by push_cast; field_simp; ring⟩
  have h1 : ∀ r : ℕ, gw N r * ch N m r =
      Complex.exp (-(π * Complex.I * (m : ℂ) ^ 2 / (2 * N))) * f (r + m) := by
    intro r
    simp only [f, gw, ch]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  simp_rw [h1]
  rw [← mul_sum, periodic_shift (2 * N) f hf m]
  congr 1
  have := GaussSumEven.gaussSum_even (2 * N) (even_two_mul N) (by omega)
  rw [Fin.sum_univ_eq_sum_range
    (fun r => Complex.exp (π * Complex.I * (r : ℂ) ^ 2 / ((2 * N : ℕ) : ℂ)))] at this
  push_cast at this ⊢
  rw [← this]
  exact sum_congr rfl fun r _ => by simp [f]

/-- **Modular relation for SU(2)_k at every level**, entrywise:
`θ_i (∑_l S_il θ_l S_lj) θ_j = exp(2πi c/8) S_ij` with `c = 3k/(k+2)`. -/
theorem sineS_modular (k : ℕ) (i j : Fin (k + 1)) :
    su2kTheta k i * (∑ l, (sineS k i l : ℂ) * su2kTheta k l * (sineS k l j : ℂ)) * su2kTheta k j =
      Complex.exp (2 * π * Complex.I * (3 * k / (k + 2)) / 8) * (sineS k i j : ℂ) := by
  have hk0 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
  have hkR : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  set A : ℝ := √(2 / ((k : ℝ) + 2)) with hA
  have hAA : (A : ℂ) * A = 2 / ((k : ℂ) + 2) := by
    rw [← Complex.ofReal_mul, hA, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  -- fold the sum
  have h := two_sum' k (i + 1) (j + 1) (gw (k + 2)) (by
    intro n hn
    rw [gw, gw, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(k + 2 : ℤ) - (n + 1), ?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast; field_simp; ring)
  rw [sum_gw_ch (k + 2) (by omega), sum_gw_ch (k + 2) (by omega),
    sum_gw_ch (k + 2) (by omega), sum_gw_ch (k + 2) (by omega)] at h
  set G : ℂ := Complex.exp (π * Complex.I / 4) * (√(2 * ((k + 2 : ℕ) : ℝ)) : ℝ) with hG
  set P : ℂ := Complex.exp (-(π * Complex.I / (2 * ((k : ℂ) + 2)))) with hP
  have hθ : ∀ l : Fin (k + 1), su2kTheta k l = P * gw (k + 2) ((l : ℕ) + 1) := by
    intro l
    rw [su2kTheta, hP, gw, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  have hsum : ∑ l, (sineS k i l : ℂ) * su2kTheta k l * (sineS k l j : ℂ) =
      A * A * P * ∑ l : Fin (k + 1), gw (k + 2) ((l : ℕ) + 1) *
        ((Real.sin (((i + 1 : ℕ) : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) *
          Real.sin (((j + 1 : ℕ) : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) : ℝ) : ℂ) := by
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [sineS_symm k l j, sineS_apply, sineS_apply, hθ l]
    push_cast; ring
  -- the four phases
  set Q : ℂ := Complex.exp (-(π * Complex.I * (((i : ℕ) + 1 : ℂ) ^ 2 + ((j : ℕ) + 1 : ℂ) ^ 2)
    / (2 * ((k : ℂ) + 2)))) with hQ
  set U : ℂ := ((i : ℕ) + 1 : ℂ) * ((j : ℕ) + 1 : ℂ) * π / ((k : ℂ) + 2) with hU
  have p1 : Complex.exp (-(π * Complex.I * (((((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) : ℤ)) : ℂ) ^ 2 /
      (2 * ((k + 2 : ℕ) : ℂ)))) = Q * Complex.exp (U * Complex.I) := by
    rw [hQ, hU, ← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  have p2 : Complex.exp (-(π * Complex.I * (((((j + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) : ℤ)) : ℂ) ^ 2 /
      (2 * ((k + 2 : ℕ) : ℂ)))) = Q * Complex.exp (U * Complex.I) := by
    rw [hQ, hU, ← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  have p3 : Complex.exp (-(π * Complex.I * (((((i + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) : ℤ)) : ℂ) ^ 2 /
      (2 * ((k + 2 : ℕ) : ℂ)))) = Q * Complex.exp (-U * Complex.I) := by
    rw [hQ, hU, ← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  have p4 : Complex.exp (-(π * Complex.I * (((-(((i + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ)) : ℤ)) : ℂ) ^ 2 /
      (2 * ((k + 2 : ℕ) : ℂ)))) = Q * Complex.exp (-U * Complex.I) := by
    rw [hQ, hU, ← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  rw [p1, p2, p3, p4] at h
  have hsin : ((Real.sin (((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) : ℝ) : ℂ) =
      (Complex.exp (-U * Complex.I) - Complex.exp (U * Complex.I)) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin, hU]; push_cast; rfl
  have hI : ∀ z : ℂ, z * Complex.I * Complex.I = -z := by
    intro z; rw [mul_assoc, Complex.I_mul_I]; ring
  have hval : ∑ l : Fin (k + 1), gw (k + 2) ((l : ℕ) + 1) *
        ((Real.sin (((i + 1 : ℕ) : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) *
          Real.sin (((j + 1 : ℕ) : ℝ) * ((l : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) : ℝ) : ℂ) =
      Complex.I / 2 * Q * G *
        ((Real.sin (((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2)) : ℝ) : ℂ) := by
    rw [hsin]
    refine mul_left_cancel₀ (two_ne_zero' ℂ) (h.trans ?_)
    linear_combination (-(1 / 2 : ℂ) * Q * G *
      (Complex.exp (-U * Complex.I) - Complex.exp (U * Complex.I))) * Complex.I_sq
  have hphase : su2kTheta k i * su2kTheta k j * P * Q * Complex.exp (π * Complex.I / 4) * Complex.I =
      Complex.exp (2 * π * Complex.I * (3 * k / (k + 2)) / 8) := by
    have hIe : ∀ w : ℂ, Complex.exp w * Complex.I = Complex.exp (w + π * Complex.I / 2) := by
      intro w
      rw [Complex.exp_add, show (π : ℂ) * Complex.I / 2 = π / 2 * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I]
    rw [su2kTheta, su2kTheta, hP, hQ, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, hIe]
    congr 1
    field_simp
    ring
  have hroot : (A : ℂ) * ((√(2 * ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, hA, ← Real.sqrt_mul (by positivity)]
    rw [show (2 / ((k : ℝ) + 2) * (2 * ((k + 2 : ℕ) : ℝ))) = 2 ^ 2 by push_cast; field_simp,
      Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hsum, hval, sineS_apply, ← hphase, hG]
  push_cast at hroot ⊢
  linear_combination (su2kTheta k i * su2kTheta k j * P * Q * Complex.exp (π * Complex.I / 4) *
    Complex.I * A * Complex.sin (((i : ℕ) + 1 : ℂ) * ((j : ℕ) + 1 : ℂ) * π / ((k : ℂ) + 2)) / 2) * hroot

end SKEFTHawking.SU2kSine
