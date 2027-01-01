/-
A flipped bit carries no more information than an erased one.

Setting. A bit `X` depends on a finite random variable `U`. It is flipped with probability
`p`, which gives `Y`. Compare with a bit that is delivered intact with probability
`v ≥ (1 - 2p)²` and lost otherwise, the loss being announced.

Results.
* `convexOn_binEntropy_flipRate`: with `h` the binary entropy and `p ∗ x = p(1-x) + (1-p)x`,
  the function `x ↦ h(p ∗ x) - v h(x)` is convex on `[0, 1]`.
* `information_flip_le`: `I(U; Y) ≤ (1 - 2p)² I(U; X)`. Equality holds at `p = 0`, where
  `Y = X`, and at `p = 1/2`, where both sides vanish.
* `spread_flip_ge`: the same comparison for unnormalized laws on a finite set, in the form
  used for one position of a longer word.

These are known results: the contraction of information by a binary symmetric channel goes
back to Ahlswede and Gács (1976); the comparison with erasures is used by Evans, Kenyon,
Peres and Schulman (2000). Entropies are in nats.
-/

import SKEFTHawking.QuantumNetwork.SharpFannesAudenaert

namespace SKEFTHawking.FaultTolerance

open Finset Real Set

/-- The probability `p ∗ x = p(1-x) + (1-p)x` that a bit equal to one with probability `x`
equals one after a flip of probability `p`. -/
def flipRate (p x : ℝ) : ℝ := p * (1 - x) + (1 - p) * x

/-- A flip moves the variance of a bit towards `1/4`. -/
theorem flipRate_mul_one_sub (p x : ℝ) :
    flipRate p x * (1 - flipRate p x) = x * (1 - x) + p * (1 - p) * (1 - 2 * x) ^ 2 := by
  unfold flipRate; ring

/-- A flipped probability is a probability. -/
theorem flipRate_mem_Icc {p x : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    flipRate p x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hx0, hx1⟩ := hx
  have h1 := mul_nonneg hp0 (sub_nonneg.2 hx1)
  have h2 := mul_nonneg (sub_nonneg.2 hp1) hx0
  have h3 := mul_nonneg hp0 hx0
  have h4 := mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hx1)
  unfold flipRate
  constructor <;> nlinarith

/-- `x ↦ p ∗ x` is affine with slope `1 - 2p`. -/
theorem hasDerivAt_flipRate (p x : ℝ) : HasDerivAt (flipRate p) (1 - 2 * p) x := by
  have h := ((hasDerivAt_id x).const_mul (1 - 2 * p)).const_add p
  rw [mul_one] at h
  refine h.congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp only [flipRate, id]; ring

/-- **The one-bit inequality as convexity.** For `v ≥ (1 - 2p)²` the function
`x ↦ h(p ∗ x) - v h(x)` is convex on `[0, 1]`, where `h` is the binary entropy. -/
theorem convexOn_binEntropy_flipRate {p v : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hv : (1 - 2 * p) ^ 2 ≤ v) :
    ConvexOn ℝ (Icc 0 1) fun x => binEntropy (flipRate p x) - v * binEntropy x := by
  have hcont : Continuous (flipRate p) := by unfold flipRate; fun_prop
  have key : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < x * (1 - x) ∧
      x * (1 - x) ≤ flipRate p x * (1 - flipRate p x) ∧
      0 < flipRate p x ∧ 0 < 1 - flipRate p x := by
    intro x hx
    have h0 : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
    have h1 : x * (1 - x) ≤ flipRate p x * (1 - flipRate p x) := by
      rw [flipRate_mul_one_sub]
      have := mul_nonneg (mul_nonneg hp.1 (sub_nonneg.2 hp.2)) (sq_nonneg (1 - 2 * x))
      linarith
    have h2 := flipRate_mem_Icc hp ⟨hx.1.le, hx.2.le⟩
    have h3 := h0.trans_le h1
    refine ⟨h0, h1, lt_of_le_of_ne h2.1 fun h => ?_,
      lt_of_le_of_ne (sub_nonneg.2 h2.2) fun h => ?_⟩
    · rw [← h, zero_mul] at h3; exact h3.false
    · rw [← h, mul_zero] at h3; exact h3.false
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun x => (log (1 - flipRate p x) - log (flipRate p x)) * (1 - 2 * p) -
      v * (log (1 - x) - log x))
    (f'' := fun x => (-(1 - 2 * p) / (1 - flipRate p x) - (1 - 2 * p) / flipRate p x) *
      (1 - 2 * p) - v * (-1 / (1 - x) - 1 / x)) (by fun_prop) ?_ ?_ ?_
  · rw [interior_Icc]
    intro x hx
    obtain ⟨-, -, h2, h3⟩ := key x hx
    exact (((hasDerivAt_binEntropy h2.ne' (by linarith)).comp x (hasDerivAt_flipRate p x)).sub
      ((hasDerivAt_binEntropy hx.1.ne' hx.2.ne).const_mul v)).hasDerivWithinAt
  · rw [interior_Icc]
    intro x hx
    obtain ⟨-, -, h2, h3⟩ := key x hx
    have hy := hasDerivAt_flipRate p x
    exact ((((hy.const_sub 1).log h3.ne').sub (hy.log h2.ne')).mul_const (1 - 2 * p)
      |>.sub ((((hasDerivAt_id x).const_sub 1).log (sub_pos.2 hx.2).ne').sub
        ((hasDerivAt_id x).log hx.1.ne') |>.const_mul v)).hasDerivWithinAt
  · rw [interior_Icc]
    intro x hx
    obtain ⟨h0, h1, h2, h3⟩ := key x hx
    have hx1 : 0 < 1 - x := sub_pos.2 hx.2
    have e : (-(1 - 2 * p) / (1 - flipRate p x) - (1 - 2 * p) / flipRate p x) *
        (1 - 2 * p) - v * (-1 / (1 - x) - 1 / x) =
        v / (x * (1 - x)) - (1 - 2 * p) ^ 2 / (flipRate p x * (1 - flipRate p x)) := by
      have := hx.1.ne'
      field_simp
      ring
    rw [e, sub_nonneg]
    exact div_le_div₀ ((sq_nonneg _).trans hv) hv h0 h1

/-- **Flips against losses, one bit.** Let `U` take the value `u` with probability `w u` and let
the bit `X` be one with probability `x u` given `U = u`. If `Y` is `X` flipped with
probability `p`, then `I(U; Y) ≤ (1 - 2p)² I(U; X)`. Both informations are written as the
entropy of the bit minus its entropy given `U`. -/
theorem information_flip_le {U : Type*} (s : Finset U) {w x : U → ℝ} {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hw : ∀ u ∈ s, 0 ≤ w u) (hw1 : ∑ u ∈ s, w u = 1)
    (hx : ∀ u ∈ s, x u ∈ Icc (0 : ℝ) 1) :
    binEntropy (∑ u ∈ s, w u * flipRate p (x u)) -
        ∑ u ∈ s, w u * binEntropy (flipRate p (x u)) ≤
      (1 - 2 * p) ^ 2 *
        (binEntropy (∑ u ∈ s, w u * x u) - ∑ u ∈ s, w u * binEntropy (x u)) := by
  have h := (convexOn_binEntropy_flipRate hp le_rfl).map_sum_le hw hw1 hx
  simp only [smul_eq_mul, mul_sub, sum_sub_distrib] at h
  have e : ∑ u ∈ s, w u * flipRate p (x u) = flipRate p (∑ u ∈ s, w u * x u) := by
    have : ∀ u ∈ s, w u * flipRate p (x u) = p * w u + (1 - 2 * p) * (w u * x u) :=
      fun u _ => by unfold flipRate; ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, hw1]
    unfold flipRate; ring
  have e2 : ∑ u ∈ s, w u * ((1 - 2 * p) ^ 2 * binEntropy (x u)) =
      (1 - 2 * p) ^ 2 * ∑ u ∈ s, w u * binEntropy (x u) := by
    rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
  rw [e2] at h
  rw [e, mul_sub]
  linarith

/-- The case of a fair bit `U = X`: the binary entropy lies above the parabola
`4p(1-p) log 2`. At `p = 1/4` this reads `3/4 log 2 ≤ h(1/4)`, which is `27 ≤ 32`. -/
theorem four_mul_log_two_le_binEntropy {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    4 * p * (1 - p) * log 2 ≤ binEntropy p := by
  have h := information_flip_le (univ : Finset (Fin 2)) (w := fun _ => 1 / 2)
    (x := ![0, 1]) hp (by intro u _; norm_num) (by norm_num)
    (by intro u _; fin_cases u <;> simp)
  have e : (1 / 2 : ℝ) * p + 1 / 2 * (1 - p) = 2⁻¹ := by ring
  simp only [Fin.sum_univ_two, flipRate, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
    mul_one, mul_zero, add_zero, sub_self, zero_add, binEntropy_one_sub, binEntropy_zero,
    binEntropy_one, e] at h
  rw [one_div, binEntropy_two_inv] at h
  linarith

section Spread

variable {U : Type*} [Fintype U]

/-- The entropy of an unnormalized law `a` on a finite set, `∑ η(a u) - η(∑ a u)` with
`η(t) = -t log t`. For a law of total mass `m` it is `m` times the entropy of `a / m`. -/
noncomputable def spread (a : U → ℝ) : ℝ := ∑ u, negMulLog (a u) - negMulLog (∑ u, a u)

/-- `spread` is homogeneous of degree one. -/
theorem spread_const_mul (c : ℝ) (a : U → ℝ) :
    spread (fun u => c * a u) = c * spread a := by
  simp only [spread, ← mul_sum, negMulLog_mul, sum_add_distrib, ← sum_mul]
  ring

/-- If every mass is `0` or `β` and the total is `0` or `γ`, the entropy is that of a uniform
law on `γ / β` points, times the total mass. -/
theorem spread_eq_of_uniform {a : U → ℝ} {β γ : ℝ} (ha : ∀ u, a u = 0 ∨ a u = β)
    (hs : ∑ u, a u = 0 ∨ ∑ u, a u = γ) :
    spread a = (∑ u, a u) * (log γ - log β) := by
  have h1 : ∀ u, negMulLog (a u) = -(a u * log β) := fun u => by
    rcases ha u with h | h <;> simp [h, negMulLog]
  have h2 : negMulLog (∑ u, a u) = -((∑ u, a u) * log γ) := by
    rcases hs with h | h <;> simp [h, negMulLog]
  rw [spread, h2, sum_congr rfl fun u _ => h1 u, sum_neg_distrib, ← sum_mul]
  ring

/-- Jensen's inequality for a convex function on `[0, 1]`, with unnormalized weights. -/
theorem sum_mul_map_div_le {g : ℝ → ℝ} (hg : ConvexOn ℝ (Icc 0 1) g) {m t : U → ℝ}
    (ht : ∀ u, 0 ≤ t u) (htm : ∀ u, t u ≤ m u) :
    (∑ u, m u) * g ((∑ u, t u) / ∑ u, m u) ≤ ∑ u, m u * g (t u / m u) := by
  have hm : ∀ u, 0 ≤ m u := fun u => (ht u).trans (htm u)
  rcases (sum_nonneg fun u _ => hm u : 0 ≤ ∑ u, m u).eq_or_lt with h0 | hpos
  · have h := (sum_eq_zero_iff_of_nonneg fun u _ => hm u).1 h0.symm
    rw [← h0, zero_mul, sum_eq_zero fun u hu => by rw [h u hu, zero_mul]]
  · have h := hg.map_sum_le (t := univ) (w := fun u => m u / ∑ u, m u)
      (p := fun u => t u / m u) (fun u _ => div_nonneg (hm u) hpos.le)
      (by rw [← sum_div, div_self hpos.ne'])
      (fun u _ => ⟨div_nonneg (ht u) (hm u), div_le_one_of_le₀ (htm u) (hm u)⟩)
    have e1 : ∑ u, (m u / ∑ u, m u) • (t u / m u) = (∑ u, t u) / ∑ u, m u := by
      rw [sum_div]
      refine sum_congr rfl fun u _ => ?_
      rcases (hm u).eq_or_lt with h0 | h0
      · have : t u = 0 := le_antisymm (h0 ▸ htm u) (ht u)
        rw [← h0, this]; simp
      · rw [smul_eq_mul]; field_simp
    have e2 : ∑ u, (m u / ∑ u, m u) • g (t u / m u) =
        (∑ u, m u * g (t u / m u)) / ∑ u, m u := by
      rw [sum_div]
      exact sum_congr rfl fun u _ => by rw [smul_eq_mul]; ring
    rw [e1, e2, le_div_iff₀ hpos] at h
    linarith

/-- **Flips against losses, one position of a word.** `a u` and `b u` are the masses of `U = u`
together with the two values of one bit, the rest of the received word being fixed. What is
left unknown about `U` after a flip of probability `p` is at least what is left when the bit
is delivered with probability `v ≥ (1 - 2p)²` and lost otherwise. -/
theorem spread_flip_ge {a b : U → ℝ} (ha : ∀ u, 0 ≤ a u) (hb : ∀ u, 0 ≤ b u) {p v : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hv : (1 - 2 * p) ^ 2 ≤ v) :
    v * (spread a + spread b) + (1 - v) * spread (fun u => a u + b u) ≤
      spread (fun u => (1 - p) * a u + p * b u) +
        spread fun u => p * a u + (1 - p) * b u := by
  have hp1 := sub_nonneg.2 hp.2
  have key : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      (s + t) * (binEntropy (flipRate p (t / (s + t))) - v * binEntropy (t / (s + t))) =
      negMulLog ((1 - p) * s + p * t) + negMulLog (p * s + (1 - p) * t) -
        v * (negMulLog s + negMulLog t) - (1 - v) * negMulLog (s + t) := by
    intro s t hs ht
    have h1 := QuantumNetwork.negMulLog_add_sub_eq_mul_binEntropy hs ht
    have h2 := QuantumNetwork.negMulLog_add_sub_eq_mul_binEntropy
      (add_nonneg (mul_nonneg hp1 hs) (mul_nonneg hp.1 ht))
      (add_nonneg (mul_nonneg hp.1 hs) (mul_nonneg hp1 ht))
    have e : (1 - p) * s + p * t + (p * s + (1 - p) * t) = s + t := by ring
    rw [e] at h2
    rcases (add_nonneg hs ht).eq_or_lt with h0 | h0
    · have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      simp [hs0, ht0]
    · have e2 : (p * s + (1 - p) * t) / (s + t) = flipRate p (t / (s + t)) := by
        unfold flipRate; field_simp; ring
      rw [e2] at h2
      linear_combination v * h1 - h2
  have h := sum_mul_map_div_le (convexOn_binEntropy_flipRate hp hv)
    (m := fun u => a u + b u) (t := b) hb (fun u => le_add_of_nonneg_left (ha u))
  rw [sum_congr rfl fun u _ => key (a u) (b u) (ha u) (hb u), sum_add_distrib,
    key _ _ (sum_nonneg fun u _ => ha u) (sum_nonneg fun u _ => hb u)] at h
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  simp only [spread, sum_add_distrib, ← mul_sum]
  linarith

end Spread

end SKEFTHawking.FaultTolerance
