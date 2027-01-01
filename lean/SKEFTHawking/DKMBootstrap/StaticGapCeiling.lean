import SKEFTHawking.DKMBootstrap.SumRuleThermometer

/-!
# A ceiling on a gap from noise and static response alone

Take excitation strengths `W ≥ 0` at positive excitation energies `Δ` above a ground state, with
total strength `S = ∑ W > 0`, static response `χ = 2 ∑ W/Δ` and first moment `m₁ = ∑ W Δ`. The index
set is arbitrary, and the sums converge.

* `exists_gap_le_static`: some excitation with positive strength has energy at most `2 S / χ`. The
  first moment does not enter and may be infinite.
* `static_ceiling_chain`: if the first moment is finite, then
  `2 S / χ ≤ √(2 m₁ / χ) ≤ m₁ / S`. So the static ceiling is the smallest of the three, and
  Feynman's `m₁ / S` is the largest.
* `static_ceiling_strict`: both inequalities are strict when two different energies carry positive
  strength.
* `ceilings_eq_of_single_gap`: when only one energy `Δ₀` carries strength, all three are equal to
  `Δ₀`, so the constant in `exists_gap_le_static` cannot be lowered.

The middle and last ceilings are those of `SumRuleThermometer.ground_state_ceiling`. The three are
the harmonic-type mean, the root mean square and the strength-weighted mean of the energies. They
bound an excitation energy from above and say nothing about a lower bound on a gap. The inequalities
are instances of the Cauchy-Schwarz inequality, and no novelty is claimed.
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

/-- **Order of the three ceilings:** `2 S / χ ≤ √(2 m₁ / χ) ≤ m₁ / S`. -/
theorem static_ceiling_chain (hW : ∀ i, 0 ≤ W i) (hΔ : ∀ i, 0 < Δ i) (hS0 : 0 < S)
    (hS : HasSum W S) (hm : HasSum (fun i ↦ W i * Δ i) m₁)
    (hχ : HasSum (fun i ↦ W i / Δ i) (χ / 2)) :
    2 * S / χ ≤ √(2 * m₁ / χ) ∧ √(2 * m₁ / χ) ≤ m₁ / S := by
  have hχ0 := response_pos hW hΔ hS0 hS hχ
  obtain ⟨-, h2, h3⟩ := ground_state_ceiling hW hΔ hS0 hS hm hχ
  refine ⟨?_, h2⟩
  rw [div_le_iff₀ hχ0]
  linarith

/-- **Strict order** when two different energies carry positive strength. -/
theorem static_ceiling_strict (hW : ∀ i, 0 ≤ W i) (hΔ : ∀ i, 0 < Δ i)
    (hS : HasSum W S) (hm : HasSum (fun i ↦ W i * Δ i) m₁)
    (hχ : HasSum (fun i ↦ W i / Δ i) (χ / 2)) {i j : ι} (hi : 0 < W i) (hj : 0 < W j)
    (hij : Δ i ≠ Δ j) :
    2 * S / χ < √(2 * m₁ / χ) ∧ √(2 * m₁ / χ) < m₁ / S := by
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
  have hlt : 2 * S ^ 2 < m₁ * χ := (div_lt_iff₀ hχ0).1 (sub_pos.1 hpos)
  have hm0 : 0 < m₁ := by nlinarith [sq_nonneg S]
  constructor
  · refine Real.lt_sqrt_of_sq_lt ?_
    rw [div_pow, div_lt_div_iff₀ (by positivity) hχ0]
    nlinarith
  · rw [Real.sqrt_lt' (by positivity), div_pow, div_lt_div_iff₀ hχ0 (by positivity)]
    nlinarith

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
