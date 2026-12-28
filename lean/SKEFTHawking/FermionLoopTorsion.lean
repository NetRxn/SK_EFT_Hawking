import Mathlib

/-!
# The torsion term induced by a Dirac loop

For a Dirac field coupled to totally antisymmetric torsion, the operator is `D = γ^a ∇_a + B` with
`B = (1/8) T_abc γ^a γ^b γ^c`. Its square is a Laplace-type operator with connection term
`ω_a = (1/2)(γ_a B + B γ_a)`, and the torsion enters the endomorphism through `B² - Σ_a ω_a²` up to
derivatives of `B`, which have zero trace.

## Main results

* `trace_torsion_endomorphism`: `tr(B² - Σ_a ω_a²) = (3/4) T²` in four Euclidean dimensions.
* `a2_density`: the `a₂` density is `-(1/3)(R - (9/4) T²)`. The Einstein-Cartan action has
  `R - (1/4) T²`.
* `loop_amplitude_eq`: at the same Newton constant the loop alone gives one ninth of the
  Einstein-Cartan torsion.

The scalar part `-R/4` of the endomorphism (Lichnerowicz), the form of `D²` and the Einstein-Cartan coefficient `1/4`
are inputs. The gamma
matrices are explicit.
-/

@[expose] public section

namespace SKEFTHawking.FermionLoopTorsion

open Matrix Complex

/-- Hermitian Euclidean gamma matrices. -/
def γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
  | 1 => !![0, 0, 0, -I; 0, 0, I, 0; 0, -I, 0, 0; I, 0, 0, 0]
  | 2 => !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]
  | 3 => !![0, 0, -I, 0; 0, 0, 0, -I; I, 0, 0, 0; 0, I, 0, 0]

/-- The Clifford relation `γ^a γ^b + γ^b γ^a = 2 δ^{ab}`. -/
theorem clifford (a b : Fin 4) :
    γ a * γ b + γ b * γ a = if a = b then (2 : ℂ) • 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [γ] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp <;> norm_num

/-- `T a b c` changes sign under each exchange of neighbouring indices. -/
structure IsTotallyAntisymmetric (T : Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop where
  swap_left : ∀ a b c, T b a c = -T a b c
  swap_right : ∀ a b c, T a c b = -T a b c

/-- The torsion term `B = (1/8) T_abc γ^a γ^b γ^c` of the Dirac operator `D = γ^a ∇_a + B`. -/
noncomputable def cubic (T : Fin 4 → Fin 4 → Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 8 : ℂ) • ∑ a, ∑ b, ∑ c, (T a b c : ℂ) • (γ a * γ b * γ c)

/-- The square `T_abc T_abc`. -/
def torsionSq (T : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ := ∑ a, ∑ b, ∑ c, T a b c ^ 2

/-- The connection term `ω_a = (1/2)(γ_a B + B γ_a)` that completes the square in `D²`. -/
noncomputable def connectionForm (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (a : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (γ a * cubic T + cubic T * γ a)

variable {T : Fin 4 → Fin 4 → Fin 4 → ℝ}

namespace IsTotallyAntisymmetric
theorem self_left (h : IsTotallyAntisymmetric T) (a c : Fin 4) : T a a c = 0 := by
  linarith [h.swap_left a a c]
theorem self_right (h : IsTotallyAntisymmetric T) (a c : Fin 4) : T a c c = 0 := by
  linarith [h.swap_right a c c]
theorem self_outer (h : IsTotallyAntisymmetric T) (a c : Fin 4) : T a c a = 0 := by
  rw [h.swap_right a a c, h.self_left, neg_zero]
theorem cycle (h : IsTotallyAntisymmetric T) (a b c : Fin 4) : T b c a = T a b c := by
  rw [h.swap_right b a c, h.swap_left a b c, neg_neg]
theorem cycle' (h : IsTotallyAntisymmetric T) (a b c : Fin 4) : T c a b = T a b c := by
  rw [h.cycle c a b]
theorem swap_outer (h : IsTotallyAntisymmetric T) (a b c : Fin 4) : T c b a = -T a b c := by
  rw [h.swap_left b c a, h.cycle]
end IsTotallyAntisymmetric

/-- `T²` in terms of the four independent components. -/
theorem torsionSq_eq (h : IsTotallyAntisymmetric T) :
    torsionSq T = 6 * (T 0 1 2 ^ 2 + T 0 1 3 ^ 2 + T 0 2 3 ^ 2 + T 1 2 3 ^ 2) := by
  simp only [torsionSq, Fin.sum_univ_four, h.self_left, h.self_right, h.self_outer,
    h.swap_left 0 1 2, h.swap_right 0 1 2, h.cycle 0 1 2, h.cycle' 0 1 2, h.swap_outer 0 1 2,
    h.swap_left 0 1 3, h.swap_right 0 1 3, h.cycle 0 1 3, h.cycle' 0 1 3, h.swap_outer 0 1 3,
    h.swap_left 0 2 3, h.swap_right 0 2 3, h.cycle 0 2 3, h.cycle' 0 2 3, h.swap_outer 0 2 3,
    h.swap_left 1 2 3, h.swap_right 1 2 3, h.cycle 1 2 3, h.cycle' 1 2 3, h.swap_outer 1 2 3]
  ring

theorem gamma_swap {a b : Fin 4} (h : a ≠ b) : γ b * γ a = -(γ a * γ b) := by
  rw [eq_neg_iff_add_eq_zero, clifford, ite_eq_right h.symm]

theorem gamma_swap_left {a b : Fin 4} (h : a ≠ b) (c : Fin 4) :
    γ b * γ a * γ c = -(γ a * γ b * γ c) := by rw [gamma_swap h, neg_mul]

theorem gamma_swap_right (a : Fin 4) {b c : Fin 4} (h : b ≠ c) :
    γ a * γ c * γ b = -(γ a * γ b * γ c) := by
  rw [mul_assoc, gamma_swap h, mul_neg, ← mul_assoc]

/-- The six orderings of three distinct indices contribute equally. -/
theorem sum_orderings (h : IsTotallyAntisymmetric T) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (T a b c : ℂ) • (γ a * γ b * γ c) + (T a c b : ℂ) • (γ a * γ c * γ b)
      + (T b a c : ℂ) • (γ b * γ a * γ c) + (T b c a : ℂ) • (γ b * γ c * γ a)
      + (T c a b : ℂ) • (γ c * γ a * γ b) + (T c b a : ℂ) • (γ c * γ b * γ a)
      = (6 * T a b c : ℂ) • (γ a * γ b * γ c) := by
  rw [h.swap_right a b c, h.swap_left a b c, h.cycle a b c, h.cycle' a b c, h.swap_outer a b c,
    gamma_swap_right a hbc, gamma_swap_left hab c, gamma_swap_right b hac, gamma_swap_left hab c,
    gamma_swap_left hac b, gamma_swap_right a hbc, gamma_swap_left hbc a, gamma_swap_right b hac,
    gamma_swap_left hab c]
  push_cast
  module

/-- `B` as a sum over the four independent products. -/
theorem cubic_eq_products (h : IsTotallyAntisymmetric T) :
    cubic T = (3 / 4 : ℂ) • ((T 0 1 2 : ℂ) • (γ 0 * γ 1 * γ 2) + (T 0 1 3 : ℂ) • (γ 0 * γ 1 * γ 3)
      + (T 0 2 3 : ℂ) • (γ 0 * γ 2 * γ 3) + (T 1 2 3 : ℂ) • (γ 1 * γ 2 * γ 3)) := by
  have h1 := sum_orderings h (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h2 := sum_orderings h (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h3 := sum_orderings h (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h4 := sum_orderings h (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  simp only [cubic, Fin.sum_univ_four, h.self_left, h.self_right, h.self_outer, ofReal_zero,
    zero_smul, zero_add, add_zero]
  linear_combination (norm := module) (1 / 8 : ℂ) • (h1 + h2 + h3 + h4)

/-- `B` as an explicit matrix. -/
theorem cubic_eq (h : IsTotallyAntisymmetric T) :
    cubic T = (3 / 4 : ℂ) • !![0, 0, T 0 1 2 * I + T 0 1 3, T 0 2 3 * I + T 1 2 3;
      0, 0, -(T 0 2 3 * I) + T 1 2 3, T 0 1 2 * I - T 0 1 3;
      T 0 1 2 * I - T 0 1 3, -(T 0 2 3 * I) - T 1 2 3, 0, 0;
      T 0 2 3 * I - T 1 2 3, T 0 1 2 * I + T 0 1 3, 0, 0] := by
  rw [cubic_eq_products h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [γ] <;> ring

/-- `tr B² = -(3/8) T²`. -/
theorem trace_cubic_sq (h : IsTotallyAntisymmetric T) :
    trace (cubic T * cubic T) = ((-(3 / 8) * torsionSq T : ℝ) : ℂ) := by
  rw [cubic_eq h, torsionSq_eq h]
  simp [trace, Fin.sum_univ_four]
  ring_nf
  simp only [I_sq]
  ring

/-- `tr Σ_a ω_a² = -(9/8) T²`. -/
theorem trace_connection_sq (h : IsTotallyAntisymmetric T) :
    trace (∑ a, connectionForm T a * connectionForm T a) = ((-(9 / 8) * torsionSq T : ℝ) : ℂ) := by
  rw [torsionSq_eq h]
  simp only [connectionForm, cubic_eq h]
  simp [trace, Fin.sum_univ_four, γ]
  ring_nf
  simp only [I_sq, show I ^ 4 = 1 from I_pow_four]
  ring

/-- The torsion part of the endomorphism in the heat-kernel expansion has trace `(3/4) T²`. -/
theorem trace_torsion_endomorphism (h : IsTotallyAntisymmetric T) :
    trace (cubic T * cubic T - ∑ a, connectionForm T a * connectionForm T a)
      = ((3 / 4 * torsionSq T : ℝ) : ℂ) := by
  rw [trace_sub, trace_cubic_sq h, trace_connection_sq h]; push_cast; ring

/-- **The `a₂` density with totally antisymmetric torsion.** The torsion-free part `-R/4` of the
endomorphism is the Lichnerowicz formula and is an input. The trace of `E + R/6` is
`-(1/3)(R - (9/4) T²)`. -/
theorem a2_density (h : IsTotallyAntisymmetric T) (R : ℝ) :
    trace (((-R / 4 + R / 6 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
        + (cubic T * cubic T - ∑ a, connectionForm T a * connectionForm T a))
      = ((-(1 / 3) * (R - 9 / 4 * torsionSq T) : ℝ) : ℂ) := by
  rw [trace_add, trace_torsion_endomorphism h, trace_smul, trace_one]
  simp only [Fintype.card_fin, smul_eq_mul]
  push_cast
  ring
/-! ## The torsion amplitude -/

/-- The action `κ c t² - J t` of a torsion amplitude `t` with source `J` is stationary exactly at
`t = J/(2κc)`. -/
theorem stationary_iff {κ c : ℝ} (hκ : κ ≠ 0) (hc : c ≠ 0) (J t : ℝ) :
    deriv (fun t => κ * c * t ^ 2 - J * t) t = 0 ↔ t = J / (2 * κ * c) := by
  have h : HasDerivAt (fun t : ℝ => κ * c * t ^ 2 - J * t) (κ * c * (2 * t) - J) t := by
    have e := ((hasDerivAt_pow 2 t).const_mul (κ * c)).sub ((hasDerivAt_id t).const_mul J)
    refine e.congr_deriv ?_
    simp
  rw [h.deriv, eq_div_iff (by positivity), sub_eq_zero]
  constructor <;> intro e <;> linarith

/-- At the same coefficient `κ` of the curvature and the same source, the torsion set by the fermion
loop, with `R - (9/4) T²`, is one ninth of the Einstein-Cartan torsion, with `R - (1/4) T²`. -/
theorem loop_amplitude_eq (κ J : ℝ) :
    J / (2 * κ * (9 / 4)) = 1 / 9 * (J / (2 * κ * (1 / 4))) := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp
  · field_simp

end SKEFTHawking.FermionLoopTorsion

end
