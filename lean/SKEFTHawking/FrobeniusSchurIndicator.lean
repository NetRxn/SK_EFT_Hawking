import SKEFTHawking.SelfDualModularData

/-!
# The Frobenius-Schur condition on self-dual modular data

`fsIndicator D m = ∑ i j, N_ij^m S_0i S_0j (θ_i / θ_j)²` is Bantay's formula for the second
Frobenius-Schur indicator. In a modular category with self-dual simple objects it takes only the
values `1` and `-1`. `SelfDualModularData` does not include that condition.

For the Ising `S` matrix with middle twist `exp(2πi c/8)` the condition is restrictive: it holds
exactly when `c` is half an odd integer (`isingAny_indicator_iff`). The
indicator of the middle label is `1` at `c = 1/2` (Ising) and `-1` at `c = 3/2` (SU(2)_2). That each
of these twists is realized by a modular category is not proved here; see Drinfeld, Gelaki, Nikshych
and Ostrik, arXiv:0906.0620, Appendix B. The restriction on the twist is known: Rowell, Stong and
Wang, arXiv:0712.1377, Example 2.2.

The family is complete: a term of `SelfDualModularData` with this `S` is `isingAny c` for its own `c`
(`eq_isingAny`). The modular relation fixes the twists (`ising_twists_forced`), and the remaining
fields fix the dimensions and the fusion coefficients.
-/

open Finset
open scoped Real

namespace SKEFTHawking

/-- Bantay's formula for the second Frobenius-Schur indicator of the label `m`, with `S` normalized
by `S Sᵀ = 1`. -/
noncomputable def SelfDualModularData.fsIndicator (D : SelfDualModularData) (m : Fin D.n) : ℂ :=
  ∑ i, ∑ j, (D.N i j m : ℂ) * D.S D.vac i * D.S D.vac j * (D.θ i / D.θ j) ^ 2

/-- **The twists of the Ising family are forced.** For the Ising `S` matrix, the modular relation with phase `ζ`
forces the twists `1, ζ, -1`, given that the first is `1` and the middle one is nonzero. -/
theorem ising_twists_forced (θ : Fin 3 → ℂ) (ζ : ℂ) (h0 : θ 0 = 1) (h1 : θ 1 ≠ 0)
    (h : ∀ i j, θ i * (∑ l, (S_k2 i l : ℂ) * θ l * (S_k2 l j : ℂ)) * θ j = ζ * (S_k2 i j : ℂ)) :
    θ = ![1, ζ, -1] := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have e11 := h 1 1
  have e01 := h 0 1
  simp [Fin.sum_univ_three, S_k2, h0] at e11 e01
  have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by intro h'; rw [h'] at h2; norm_num at h2
  have hy : θ 2 = -1 := by
    field_simp at e11
    have : 1 + θ 2 = 0 := by
      rcases e11 with (h' | h') | h'
      · exact absurd h' h1
      · simpa using h'
      · exact absurd h' h1
    linear_combination this
  have hx : θ 1 = ζ := by
    rw [hy] at e01
    field_simp at e01
    linear_combination (1 / 2 : ℂ) * e01
  ext i; fin_cases i <;> simp [h0, hx, hy]

/-- The same sum for the Ising `S` matrix with an arbitrary nonzero middle twist `x`. -/
theorem ising_family_indicator (x : ℂ) (hx : x ≠ 0) (m : Fin 3) :
    ∑ i, ∑ j, (su2kFusion 2 i j m : ℂ) * (S_k2 0 i : ℂ) * (S_k2 0 j : ℂ) *
      ((![1, x, -1] : Fin 3 → ℂ) i / (![1, x, -1] : Fin 3 → ℂ) j) ^ 2 =
    ![1, (x ^ 2 + (x ^ 2)⁻¹) / (√2 : ℝ), 1] m := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h2; norm_num at h2
  fin_cases m <;> simp [Fin.sum_univ_three, su2kFusion, S_k2] <;> field_simp <;>
    first | (linear_combination (0 : ℂ) * h2) | (rw [h2]; ring)

/-- `(x² + x⁻²)/√2 = ±1` exactly when `x⁸ = -1`. -/
theorem indicator_sq_iff (x : ℂ) (hx : x ≠ 0) :
    ((x ^ 2 + (x ^ 2)⁻¹) / (√2 : ℝ) = 1 ∨ (x ^ 2 + (x ^ 2)⁻¹) / (√2 : ℝ) = -1) ↔ x ^ 8 = -1 := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← mul_self_eq_one_iff, ← pow_two, div_pow, h2]
  field_simp
  constructor <;> intro h <;> linear_combination h

/-- `exp(2πi c/8)⁸ = -1` exactly when `c` is half an odd integer. -/
theorem exp_pow_eight_eq_neg_one_iff (c : ℚ) :
    Complex.exp (2 * π * Complex.I * (c : ℂ) / 8) ^ 8 = -1 ↔ ∃ n : ℤ, c = (2 * n + 1) / 2 := by
  have hpi : (2 * (π : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  have e : ((c : ℂ) = (2 * n + 1) / 2) ↔ c = (2 * n + 1) / 2 := by
    rw [show ((2 * n + 1) / 2 : ℂ) = (((2 * n + 1) / 2 : ℚ) : ℂ) by push_cast; ring]
    exact Rat.cast_inj
  rw [← e]
  constructor
  · intro h
    apply mul_left_cancel₀ hpi
    linear_combination h
  · intro h
    rw [h]; push_cast; ring

/-- Indicators of the Ising family. Only the middle label constrains the twist. -/
theorem isingAny_indicator (c : ℚ) (m : Fin 3) :
    (isingAny c).fsIndicator m =
      ![1, (Complex.exp (2 * π * Complex.I * (c : ℂ) / 8) ^ 2 +
        (Complex.exp (2 * π * Complex.I * (c : ℂ) / 8) ^ 2)⁻¹) / (√2 : ℝ), 1] m :=
  ising_family_indicator _ (Complex.exp_ne_zero _) m

/-- **The Frobenius-Schur condition on the Ising family.** Every indicator of `isingAny c` is `1` or
`-1` exactly when `c` is half an odd integer, which is eight values of `c` modulo 8. -/
theorem isingAny_indicator_iff (c : ℚ) :
    (∀ m : Fin 3, (isingAny c).fsIndicator m = 1 ∨ (isingAny c).fsIndicator m = -1) ↔
      ∃ n : ℤ, c = (2 * n + 1) / 2 := by
  rw [← exp_pow_eight_eq_neg_one_iff, ← indicator_sq_iff _ (Complex.exp_ne_zero _)]
  simp only [isingAny_indicator]
  constructor
  · intro h; exact h 1
  · intro h m; fin_cases m
    · exact Or.inl rfl
    · exact h
    · exact Or.inl rfl

private theorem indicator_exp (t : ℝ) :
    (Complex.exp (t * Complex.I) ^ 2 + (Complex.exp (t * Complex.I) ^ 2)⁻¹) = (2 * Real.cos (2 * t) : ℝ) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

/-- The middle indicator is `1` at the Ising twist, `c = 1/2`. -/
theorem isingAny_half_indicator : (isingAny (1 / 2)).fsIndicator (1 : Fin 3) = 1 := by
  rw [isingAny_indicator]
  have e : 2 * (π : ℂ) * Complex.I * ((1 / 2 : ℚ) : ℂ) / 8 = ((π / 8 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hc : Real.cos (2 * (π / 8)) = √2 / 2 := by rw [show 2 * (π / 8) = π / 4 by ring, Real.cos_pi_div_four]
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, e, indicator_exp, hc]
  push_cast; field_simp

/-- The middle indicator is `-1` at the SU(2)_2 twist, `c = 3/2`. -/
theorem isingAny_three_halves_indicator : (isingAny (3 / 2)).fsIndicator (1 : Fin 3) = -1 := by
  rw [isingAny_indicator]
  have e : 2 * (π : ℂ) * Complex.I * ((3 / 2 : ℚ) : ℂ) / 8 = ((3 * π / 8 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hc : Real.cos (2 * (3 * π / 8)) = -(√2 / 2) := by
    rw [show 2 * (3 * π / 8) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, e, indicator_exp, hc]
  push_cast; field_simp

/-- The matrix relation `(S T)³ = ζ S²` gives the entrywise relation `T S T S T = ζ S` when `S² = 1`.
This is the converse of `SelfDualModularData.rel_of_entries`. -/
theorem entries_of_rel {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℂ) (ζ : ℂ)
    (hS : S * S = 1) (h : (S * Matrix.diagonal θ) ^ 3 = ζ • S ^ 2) (i j : Fin n) :
    θ i * (∑ l, S i l * θ l * S l j) * θ j = ζ * S i j := by
  have h1 : Matrix.diagonal θ * (S * Matrix.diagonal θ * S) * Matrix.diagonal θ = ζ • S := by
    calc Matrix.diagonal θ * (S * Matrix.diagonal θ * S) * Matrix.diagonal θ
        = S * S * (Matrix.diagonal θ * (S * Matrix.diagonal θ * S) * Matrix.diagonal θ) := by
          rw [hS, one_mul]
      _ = S * (S * Matrix.diagonal θ) ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
      _ = ζ • S := by rw [h, Matrix.mul_smul, pow_two, hS, mul_one]
  have h2 := congrFun (congrFun h1 i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul] at h2
  simpa only [Matrix.mul_diagonal] using h2

/-- **The Ising family is complete.** A term of `SelfDualModularData` with the Ising `S` matrix is
`isingAny c`, where `c` is its own central charge. -/
theorem eq_isingAny (D : SelfDualModularData) (hn : D.n = 3)
    (hS : ∀ i j : Fin 3, D.S (Fin.cast hn.symm i) (Fin.cast hn.symm j) = (S_k2 i j : ℂ)) :
    D = isingAny D.c := by
  have hsq := D.S_sq
  obtain ⟨⟨⟨n, hn0, S, d, N⟩, hmod⟩, hsymm, horth, hpos, hne, hver, hd, θ, hθ0, hθ1, c, hrel⟩ := D
  dsimp only at hn hS hsq
  subst hn
  have hS' : S = (isingAny c).S := by ext i j; exact hS i j
  have hS0 : S = (S_k2.map Complex.ofReal) := by ext i j; exact hS i j
  have hθ : θ = (isingAny c).θ := by
    refine ising_twists_forced θ _ hθ0 (fun h0 => ?_) fun i j => ?_
    · have := hθ1 1; rw [h0] at this; simp at this
    · have := entries_of_rel S θ _ hsq hrel i j
      rw [hS0] at this
      exact this
  subst hS'
  have hd' : d = (isingAny c).d := funext fun i => (hd i).trans ((isingAny c).d_eq i).symm
  have hN : N = (isingAny c).N := by
    funext i j m
    exact Nat.cast_injective (R := ℂ) ((hver i j m).trans ((isingAny c).verlinde_eq i j m).symm)
  subst hd' hN hθ
  rfl

end SKEFTHawking
