import Mathlib
import SKEFTHawking.LeptonNumberPairing

/-!
# The scalar mass in a model with a mean-field fermion mass

A four-fermion interaction gives a fermion mass `m` through the gap equation `1/g = c·J(1/D)`, with
`D(k) = k² + m²` and `J` the regularized loop integral. The scalar bound state has the inverse
propagator `1/g - c·J((k·(k+p) - m²)/(D(k) D(k+p)))`.

- `inverseProp_of_gap`: with the gap equation this equals
  `(c/2)(p² + 4m²)·J(1/(D(k) D(k+p)))` plus a remainder that measures how far `J` is from being
  invariant under a shift of the loop momentum. For an invariant `J` the factor `p² + 4m²` corresponds
  to a scalar mass `2m` after analytic continuation (`inverseProp_of_gap_of_shift`), which is the
  relation of Nambu and Jona-Lasinio. The remainder vanishes at `p = 0` for every `J`
  (`inverseProp_zero`).
- `coupling_lt_at_GUT_cutoff`, `coupling_lt_at_TeV_cutoff`: in the sharp-cutoff gap equation, an upper
  bound on the coupling that gives a fermion mass of 62.6 GeV, half the observed Higgs mass. A sharp
  cutoff is not invariant under a shift of the loop momentum, so in that model the scalar mass differs
  from `2m` by the remainder in `inverseProp_of_gap`, which is not computed here. No known fermion has
  this mass. The number is an illustration, not a model of the Higgs boson.

`J` is any linear functional of the integrand, for example an extension of the integral over a ball.
Regulators that change the propagators, such as Pauli–Villars or proper time, are not covered.

`inverseProp` is the quadratic term of the leading-order (large `N`) effective action. For `N`
two-component fermions and a sharp cutoff, `c·J` is `2N ∫ d⁴k/(2π)⁴` over `|k| < Λ` and `g` is `G`. The
gap equation is then the one in `TetradGapEquation`. This identification is not proved here.
-/

open scoped InnerProductSpace

namespace SKEFTHawking.ScalarBubble

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Denominator of the fermion propagator. -/
def den (m : ℝ) (k : E) : ℝ := ‖k‖ ^ 2 + m ^ 2

omit [InnerProductSpace ℝ E] in
theorem den_pos {m : ℝ} (hm : m ≠ 0) (k : E) : 0 < den m k := by
  unfold den; positivity

/-- The trace in the scalar loop in terms of the two denominators. -/
theorem numerator_eq (m : ℝ) (k p : E) :
    2 * (⟪k, k + p⟫_ℝ - m ^ 2) = den m k + den m (k + p) - (‖p‖ ^ 2 + 4 * m ^ 2) := by
  unfold den
  rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq]
  ring

/-- Inverse propagator of the scalar bound state at Euclidean momentum `p`. -/
noncomputable def inverseProp (J : (E → ℝ) →ₗ[ℝ] ℝ) (c g m : ℝ) (p : E) : ℝ :=
  1 / g - c * J fun k => (⟪k, k + p⟫_ℝ - m ^ 2) / (den m k * den m (k + p))

/-- The loop with two propagators. -/
noncomputable def bubble (J : (E → ℝ) →ₗ[ℝ] ℝ) (m : ℝ) (p : E) : ℝ :=
  J fun k => 1 / (den m k * den m (k + p))

/-- The loop with one propagator, at shifted momentum. -/
noncomputable def tadpole (J : (E → ℝ) →ₗ[ℝ] ℝ) (m : ℝ) (p : E) : ℝ :=
  J fun k => 1 / den m (k + p)

/-- **The scalar inverse propagator on a solution of the gap equation**, for every linear `J`. -/
theorem inverseProp_of_gap (J : (E → ℝ) →ₗ[ℝ] ℝ) {c g m : ℝ} (hm : m ≠ 0)
    (hgap : 1 / g = c * tadpole J m 0) (p : E) :
    inverseProp J c g m p =
      c / 2 * (‖p‖ ^ 2 + 4 * m ^ 2) * bubble J m p +
        c / 2 * (tadpole J m 0 - tadpole J m p) := by
  have key : (fun k : E => (⟪k, k + p⟫_ℝ - m ^ 2) / (den m k * den m (k + p))) =
      (1 / 2 : ℝ) • (fun k : E => 1 / den m (k + p)) + (1 / 2 : ℝ) • (fun k : E => 1 / den m (k + 0)) -
        ((‖p‖ ^ 2 + 4 * m ^ 2) / 2) • fun k : E => 1 / (den m k * den m (k + p)) := by
    funext k
    have h1 := (den_pos hm k).ne'
    have h2 := (den_pos hm (k + p)).ne'
    have h := numerator_eq m k p
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero]
    field_simp
    linarith
  unfold inverseProp
  rw [hgap, key, map_sub, map_add, map_smul, map_smul, map_smul]
  unfold bubble tadpole
  simp only [smul_eq_mul]
  ring

/-- **On a solution of the gap equation the inverse propagator is `p² + 4m²` times the bubble**, if the
tadpole does not change under a shift of the loop momentum. Read as a pole at `p² = -4m²`, this is the
relation `scalar mass = 2m`. That reading needs the continuation to negative `p²` and a bubble that
stays finite and nonzero there. Neither is proved. -/
theorem inverseProp_of_gap_of_shift (J : (E → ℝ) →ₗ[ℝ] ℝ) {c g m : ℝ} (hm : m ≠ 0)
    (hgap : 1 / g = c * tadpole J m 0) (p : E) (hshift : tadpole J m p = tadpole J m 0) :
    inverseProp J c g m p = c / 2 * (‖p‖ ^ 2 + 4 * m ^ 2) * bubble J m p := by
  rw [inverseProp_of_gap J hm hgap, hshift]; ring

/-- At zero momentum the relation holds for every linear `J`. -/
theorem inverseProp_zero (J : (E → ℝ) →ₗ[ℝ] ℝ) {c g m : ℝ} (hm : m ≠ 0)
    (hgap : 1 / g = c * tadpole J m 0) :
    inverseProp J c g m 0 = 2 * c * m ^ 2 * bubble J m 0 := by
  rw [inverseProp_of_gap J hm hgap, norm_zero]; ring

open Real in
/-- Bound on the coupling from a bound on the logarithm. -/
theorem coupling_lt_of_log {G Λ N M b : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) (hM : 0 < M)
    (hgap : TetradGapEquation.gapOperator G N Λ M = M)
    (hlog : log (1 / (M / Λ) ^ 2 + 1) < b) (hb : (M / Λ) ^ 2 * b < 1) :
    G < ADWMechanism.critical_coupling Λ N / (1 - (M / Λ) ^ 2 * b) := by
  have hc := ADWMechanism.critical_coupling_pos hΛ hN
  have hu : 0 < (M / Λ) ^ 2 := by positivity
  have hs : ADWEffectivePotential.slope ((M / Λ) ^ 2) < (M / Λ) ^ 2 * b := by
    rw [ADWEffectivePotential.slope]
    exact mul_lt_mul_of_pos_left hlog hu
  rw [(LeptonNumberPairing.gap_iff_coupling hΛ hN hM).1 hgap]
  exact div_lt_div_of_pos_left hc (by linarith) (by linarith)

open Real in
theorem log_lt_nat {x : ℝ} (hx : 0 < x) (n : ℕ) (h : x < 2.718 ^ n) : log x < n := by
  rw [log_lt_iff_lt_exp hx]
  calc x < 2.718 ^ n := h
    _ ≤ exp 1 ^ n := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) n
    _ = exp n := by rw [← exp_nat_mul, mul_one]

/-- With a cutoff of `10¹⁶` GeV and a fermion mass of 62.6 GeV the coupling exceeds its critical value
by less than `2.6 × 10⁻²⁷` of it. It is above the critical value by
`LeptonNumberPairing.critical_lt_of_gap`. -/
theorem coupling_lt_at_GUT_cutoff {G N : ℝ} (hN : 0 < N)
    (hgap : TetradGapEquation.gapOperator G N (10 ^ 16) 62.6 = 62.6) :
    G < (1 + 2.6 / 10 ^ 27) * ADWMechanism.critical_coupling (10 ^ 16) N := by
  have hc := ADWMechanism.critical_coupling_pos (show (0 : ℝ) < 10 ^ 16 by norm_num) hN
  have h := coupling_lt_of_log (by norm_num) hN (by norm_num) hgap
    (log_lt_nat (by norm_num) 66 (by norm_num)) (by norm_num)
  refine h.trans ?_
  rw [div_lt_iff₀ (by norm_num), mul_assoc, mul_comm _ (1 - _), ← mul_assoc]
  exact lt_mul_of_one_lt_left hc (by norm_num)

/-- With a cutoff of 1 TeV and a fermion mass of 62.6 GeV the coupling exceeds its critical value by
less than 2.5 percent. -/
theorem coupling_lt_at_TeV_cutoff {G N : ℝ} (hN : 0 < N)
    (hgap : TetradGapEquation.gapOperator G N 1000 62.6 = 62.6) :
    G < 1.025 * ADWMechanism.critical_coupling 1000 N := by
  have hc := ADWMechanism.critical_coupling_pos (show (0 : ℝ) < 1000 by norm_num) hN
  have h := coupling_lt_of_log (by norm_num) hN (by norm_num) hgap
    (log_lt_nat (by norm_num) 6 (by norm_num)) (by norm_num)
  refine h.trans ?_
  rw [div_lt_iff₀ (by norm_num), mul_assoc, mul_comm _ (1 - _), ← mul_assoc]
  exact lt_mul_of_one_lt_left hc (by norm_num)

end SKEFTHawking.ScalarBubble
