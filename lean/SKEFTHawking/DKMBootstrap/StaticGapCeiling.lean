import SKEFTHawking.DKMBootstrap.SumRuleThermometer

/-!
# A ceiling on a gap from noise and static response alone

Take excitation strengths `W ≥ 0` at positive excitation energies `Δ` above a ground state, with
total strength `S = ∑ W > 0`, static response `χ = 2 ∑ W/Δ` and first moment `m₁ = ∑ W Δ`. The index
set is arbitrary, and the sums converge.

* `exists_gap_le_static`: some excitation with positive strength has energy at most `2 S / χ`. The
  first moment does not enter and may be infinite.
* `two_mul_sq_le`: if the first moment is finite, then `2 S² ≤ m₁ χ`. `two_mul_sq_lt`: this is
  strict when two different energies carry positive strength.
* `sqrt_sq_eq_mul`: `√(2 m₁ / χ)` is the geometric mean of `2 S / χ` and `m₁ / S`.
* `static_ceiling_chain`, `static_ceiling_strict`: so `2 S / χ ≤ √(2 m₁ / χ) ≤ m₁ / S`, with strict
  inequalities in the strict case. The static ceiling is the smallest of the three, and Feynman's
  `m₁ / S` is the largest. Because the middle one is the geometric mean of the outer two, the two
  inequalities are one statement, each equivalent to `2 S² ≤ m₁ χ`.
* `ceilings_eq_of_single_gap`: when only one energy `Δ₀` carries strength, all three are equal to
  `Δ₀`, so the constant in `exists_gap_le_static` cannot be lowered.

The middle and last ceilings are those of `SumRuleThermometer.ground_state_ceiling`. The three are
the harmonic mean with weight `W`, the root mean square with weight `W/Δ`, and the arithmetic mean
with weight `W`. They bound an excitation energy from above and say nothing about a lower bound on a
gap. The inequality is an instance of the Cauchy-Schwarz inequality, and no novelty is claimed.

For a thermal state `S` also contains `coth(βΔ/2)`, and the order of the three numbers can reverse;
the results here are for the ground state only. For one energy `Δ = 1` at `β = 1` with `χ = 2` and
`m₁ = 1`, for example, `S = coth(1/2) > 2`, so that `2 S / χ > 1 > m₁ / S`.
-/

namespace SKEFTHawking.DKMBootstrap.StaticGapCeiling

open SumRuleThermometer

noncomputable section

variable {ι : Type*} {W Δ : ι → ℝ} {χ m₁ S : ℝ}

/-- Positive total strength at positive energies gives a positive static response. -/
theorem response_pos (hW : ∀ i, 0 ≤ W i) (hΔ : ∀ i, 0 < Δ i) (hS0 : 0 < S) (hS : HasSum W S)
    (hχ : HasSum (fun i ↦ W i / Δ i) (χ / 2)) : 0 < χ := by
  have hw (i : ι) : 0 ≤ W i / Δ i := div_nonneg (hW i) (hΔ i).le
  obtain ⟨i, hi⟩ : ∃ i, 0 < W i := by
    by_contra! h
    obtain rfl : W = 0 := funext fun i ↦ le_antisymm (h i) (hW i)
    exact hS0.ne' (hS.unique hasSum_zero)
  have := (div_pos hi (hΔ i)).trans_le (le_hasSum hχ i fun j _ ↦ hw j)
  linarith

/-- **Static gap ceiling.** Some excitation with positive strength has energy at most `2 S / χ`,
where `S` is the total strength and `χ` the static response. No first moment is assumed. -/
theorem exists_gap_le_static (hW : ∀ i, 0 ≤ W i) (hΔ : ∀ i, 0 < Δ i) (hS0 : 0 < S)
    (hS : HasSum W S) (hχ : HasSum (fun i ↦ W i / Δ i) (χ / 2)) :
    ∃ i, 0 < W i ∧ Δ i ≤ 2 * S / χ := by
  have hχ0 := response_pos hW hΔ hS0 hS hχ
  have hM : HasSum (fun i ↦ W i / Δ i * √(Δ i) ^ 2) S := by
    refine hS.congr_fun fun i ↦ ?_
    rw [Real.sq_sqrt (hΔ i).le, div_mul_cancel₀ _ (hΔ i).ne']
  obtain ⟨i, hi, hle⟩ := exists_gap_le (fun i ↦ div_nonneg (hW i) (hΔ i).le)
    (by positivity) hχ hM
  refine ⟨i, ?_, ?_⟩
  · have := mul_pos hi (hΔ i)
    rwa [div_mul_cancel₀ _ (hΔ i).ne'] at this
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_sqrt_iff (by positivity)] at hle
    exact hle.trans_eq (by field_simp)

/-- The spread of the energies about `2 S / χ`, weighted by `W / Δ`. -/
private theorem hasSum_spread (hΔ : ∀ i, 0 < Δ i) (hχ0 : 0 < χ) (hS : HasSum W S)
    (hm : HasSum (fun i ↦ W i * Δ i) m₁) (hχ : HasSum (fun i ↦ W i / Δ i) (χ / 2)) :
    HasSum (fun i ↦ W i / Δ i * (Δ i - 2 * S / χ) ^ 2) (m₁ - 2 * S ^ 2 / χ) := by
  have h := (hm.sub (hS.mul_left (2 * (2 * S / χ)))).add (hχ.mul_left ((2 * S / χ) ^ 2))
  convert h using 1
  · funext i
    have := (hΔ i).ne'
    field_simp
    ring
  · field_simp
    ring

/-- **The inequality behind the order of the ceilings:** `2 S² ≤ m₁ χ`. -/
theorem two_mul_sq_le (hW : ∀ i, 0 ≤ W i) (hΔ : ∀ i, 0 < Δ i) (hS : HasSum W S)
    (hm : HasSum (fun i ↦ W i * Δ i) m₁) (hχ : HasSum (fun i ↦ W i / Δ i) (χ / 2)) :
    2 * S ^ 2 ≤ m₁ * χ := by
  rcases (hS.nonneg hW).eq_or_lt with hS0 | hS0
  · have h1 := hm.nonneg fun i ↦ mul_nonneg (hW i) (hΔ i).le
    have h2 := hχ.nonneg fun i ↦ div_nonneg (hW i) (hΔ i).le
    rw [← hS0]
    nlinarith
  · have hχ0 := response_pos hW hΔ hS0 hS hχ
    have h := (hasSum_spread hΔ hχ0 hS hm hχ).nonneg fun i ↦
      mul_nonneg (div_nonneg (hW i) (hΔ i).le) (sq_nonneg _)
    exact (div_le_iff₀ hχ0).1 (sub_nonneg.1 h)

/-- The strict inequality `2 S² < m₁ χ` when two different energies carry positive strength. -/
theorem two_mul_sq_lt (hW : ∀ i, 0 ≤ W i) (hΔ : ∀ i, 0 < Δ i)
    (hS : HasSum W S) (hm : HasSum (fun i ↦ W i * Δ i) m₁)
    (hχ : HasSum (fun i ↦ W i / Δ i) (χ / 2)) {i j : ι} (hi : 0 < W i) (hj : 0 < W j)
    (hij : Δ i ≠ Δ j) : 2 * S ^ 2 < m₁ * χ := by
  have hS0 : 0 < S := hi.trans_le (le_hasSum hS i fun k _ ↦ hW k)
  have hχ0 := response_pos hW hΔ hS0 hS hχ
  have hsp := hasSum_spread hΔ hχ0 hS hm hχ
  have hnn (k : ι) : 0 ≤ W k / Δ k * (Δ k - 2 * S / χ) ^ 2 :=
    mul_nonneg (div_nonneg (hW k) (hΔ k).le) (sq_nonneg _)
  have hpos : 0 < m₁ - 2 * S ^ 2 / χ := by
    have hk {k : ι} (hk : 0 < W k) (hne : Δ k ≠ 2 * S / χ) : 0 < m₁ - 2 * S ^ 2 / χ :=
      (mul_pos (div_pos hk (hΔ k)) (sq_pos_of_ne_zero (sub_ne_zero.2 hne))).trans_le
        (le_hasSum hsp k fun l _ ↦ hnn l)
    by_cases h : Δ i = 2 * S / χ
    · exact hk hj fun h' ↦ hij (h.trans h'.symm)
    · exact hk hi h
  exact (div_lt_iff₀ hχ0).1 (sub_pos.1 hpos)

/-- **The middle ceiling is the geometric mean of the outer two.** So `2 S / χ ≤ √(2 m₁ / χ)` and
`√(2 m₁ / χ) ≤ m₁ / S` say the same. -/
theorem sqrt_sq_eq_mul (hm₁ : 0 ≤ m₁) (hχ0 : 0 ≤ χ) (hS0 : S ≠ 0) :
    √(2 * m₁ / χ) ^ 2 = (2 * S / χ) * (m₁ / S) := by
  rw [Real.sq_sqrt (by positivity), div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ hS0]

/-- **Order of the three ceilings:** `2 S / χ ≤ √(2 m₁ / χ) ≤ m₁ / S`. Both inequalities are
`two_mul_sq_le`, because the middle ceiling is the geometric mean of the outer two. -/
theorem static_ceiling_chain (hW : ∀ i, 0 ≤ W i) (hΔ : ∀ i, 0 < Δ i) (hS0 : 0 < S)
    (hS : HasSum W S) (hm : HasSum (fun i ↦ W i * Δ i) m₁)
    (hχ : HasSum (fun i ↦ W i / Δ i) (χ / 2)) :
    2 * S / χ ≤ √(2 * m₁ / χ) ∧ √(2 * m₁ / χ) ≤ m₁ / S := by
  have hχ0 := response_pos hW hΔ hS0 hS hχ
  have hm0 : 0 ≤ m₁ := hm.nonneg fun i ↦ mul_nonneg (hW i) (hΔ i).le
  have h : 2 * S / χ ≤ m₁ / S := by
    rw [div_le_div_iff₀ hχ0 hS0]
    linarith [two_mul_sq_le hW hΔ hS hm hχ]
  have hx : 0 ≤ 2 * S / χ := by positivity
  have hz : 0 ≤ m₁ / S := by positivity
  constructor
  · refine (pow_le_pow_iff_left₀ hx (Real.sqrt_nonneg _) two_ne_zero).1 ?_
    rw [sqrt_sq_eq_mul hm0 hχ0.le hS0.ne', sq]
    exact mul_le_mul_of_nonneg_left h hx
  · refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hz two_ne_zero).1 ?_
    rw [sqrt_sq_eq_mul hm0 hχ0.le hS0.ne', sq]
    exact mul_le_mul_of_nonneg_right h hz

/-- **Strict order** when two different energies carry positive strength. Both inequalities are
`two_mul_sq_lt`. -/
theorem static_ceiling_strict (hW : ∀ i, 0 ≤ W i) (hΔ : ∀ i, 0 < Δ i)
    (hS : HasSum W S) (hm : HasSum (fun i ↦ W i * Δ i) m₁)
    (hχ : HasSum (fun i ↦ W i / Δ i) (χ / 2)) {i j : ι} (hi : 0 < W i) (hj : 0 < W j)
    (hij : Δ i ≠ Δ j) :
    2 * S / χ < √(2 * m₁ / χ) ∧ √(2 * m₁ / χ) < m₁ / S := by
  have hS0 : 0 < S := hi.trans_le (le_hasSum hS i fun k _ ↦ hW k)
  have hχ0 := response_pos hW hΔ hS0 hS hχ
  have hm0 : 0 ≤ m₁ := hm.nonneg fun i ↦ mul_nonneg (hW i) (hΔ i).le
  have h : 2 * S / χ < m₁ / S := by
    rw [div_lt_div_iff₀ hχ0 hS0]
    linarith [two_mul_sq_lt hW hΔ hS hm hχ hi hj hij]
  have hx : 0 < 2 * S / χ := by positivity
  constructor
  · refine (pow_lt_pow_iff_left₀ hx.le (Real.sqrt_nonneg _) two_ne_zero).1 ?_
    rw [sqrt_sq_eq_mul hm0 hχ0.le hS0.ne', sq]
    exact mul_lt_mul_of_pos_left h hx
  · refine (pow_lt_pow_iff_left₀ (Real.sqrt_nonneg _) (hx.trans h).le two_ne_zero).1 ?_
    rw [sqrt_sq_eq_mul hm0 hχ0.le hS0.ne', sq]
    exact mul_lt_mul_of_pos_right h (hx.trans h)

/-- **Equality for a single gap:** if every excitation with positive strength has the same energy
`Δ₀`, all three ceilings are equal to `Δ₀`. -/
theorem ceilings_eq_of_single_gap {Δ₀ : ℝ} (hW : ∀ i, 0 ≤ W i) (hΔ₀ : 0 < Δ₀) (hS0 : 0 < S)
    (h1 : ∀ i, 0 < W i → Δ i = Δ₀) (hS : HasSum W S) (hm : HasSum (fun i ↦ W i * Δ i) m₁)
    (hχ : HasSum (fun i ↦ W i / Δ i) (χ / 2)) :
    2 * S / χ = Δ₀ ∧ √(2 * m₁ / χ) = Δ₀ ∧ m₁ / S = Δ₀ := by
  have he (i : ι) : W i = 0 ∨ Δ i = Δ₀ := (hW i).eq_or_lt.imp Eq.symm (h1 i)
  have hm' : m₁ = S * Δ₀ := hm.unique <| (hS.mul_right Δ₀).congr_fun fun i ↦ by
    rcases he i with h | h <;> simp [h]
  have hχ' : χ = 2 * (S / Δ₀) := by
    have : χ / 2 = S / Δ₀ := hχ.unique <| (hS.div_const Δ₀).congr_fun fun i ↦ by
      rcases he i with h | h <;> simp [h]
    linarith
  subst hm' hχ'
  refine ⟨by field_simp, ?_, by field_simp⟩
  rw [show 2 * (S * Δ₀) / (2 * (S / Δ₀)) = Δ₀ ^ 2 by field_simp, Real.sqrt_sq hΔ₀.le]

/-- Two excitations of unit strength at energies one and two: `S = 2`, `χ = 3`, `m₁ = 3`. The
lower energy is one and the three ceilings are `4 / 3 < √2 < 3 / 2`. -/
example : (∃ i : Fin 2, (0 : ℝ) < ![1, 1] i ∧ (![1, 2] i : ℝ) ≤ 4 / 3) ∧
    (4 / 3 : ℝ) < √2 ∧ √2 < (3 / 2 : ℝ) := by
  have hS : HasSum (![1, 1] : Fin 2 → ℝ) 2 := by
    convert hasSum_fintype (![1, 1] : Fin 2 → ℝ) using 1
    norm_num [Fin.sum_univ_two]
  have hm : HasSum (fun i : Fin 2 ↦ (![1, 1] i : ℝ) * ![1, 2] i) 3 := by
    convert hasSum_fintype (fun i : Fin 2 ↦ (![1, 1] i : ℝ) * ![1, 2] i) using 1
    norm_num [Fin.sum_univ_two]
  have hχ : HasSum (fun i : Fin 2 ↦ (![1, 1] i : ℝ) / ![1, 2] i) (3 / 2) := by
    convert hasSum_fintype (fun i : Fin 2 ↦ (![1, 1] i : ℝ) / ![1, 2] i) using 1
    norm_num [Fin.sum_univ_two]
  have hW (i : Fin 2) : (0 : ℝ) ≤ ![1, 1] i := by fin_cases i <;> norm_num
  have hΔ (i : Fin 2) : (0 : ℝ) < ![1, 2] i := by fin_cases i <;> norm_num
  have h1 := exists_gap_le_static hW hΔ two_pos hS hχ
  have h2 := static_ceiling_strict hW hΔ hS hm hχ (i := 0) (j := 1) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show (2 : ℝ) * 2 / 3 = 4 / 3 by norm_num] at h1 h2
  rw [show (2 : ℝ) * 3 / 3 = 2 by norm_num] at h2
  exact ⟨h1, h2⟩

end

end SKEFTHawking.DKMBootstrap.StaticGapCeiling
