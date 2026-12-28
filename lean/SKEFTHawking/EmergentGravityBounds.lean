import SKEFTHawking.TetradGapEquation
import SKEFTHawking.ADWMechanism
import Mathlib

/-!
# Bounds on the coupling of an emergent QED for tetrad condensation

## Overview

1. **Weak coupling of the emergent QED**: the estimate `α²/(4πΛ²)` of the perturbative 4-fermion
   coupling, divided by the critical coupling `8π²/(N_f Λ²)`, is `α² N_f/(32π³)`. Here `N_f`
   counts two-component fermions. At `α = 1/5` the ratio is about 1/6200 for `N_f = 4` (two Dirac
   fermions, the model of Wen, hep-th/0302201) and about 1/3100 for `N_f = 8` (four Dirac
   fermions, the rotor model of Levin and Wen, hep-th/0507118). The coefficient of the estimate is
   an input. The critical coupling is that of a model with the tetrad as a mass gap. A uniform
   tetrad in the kinetic term with a fixed cutoff has no critical coupling
   (`KineticTetradPotential`), so the comparison does not apply to it.

2. **Next-to-leading order**: `G_c_nlo_invariance` and `nlo_correction_zero` state only `0 = 0`.
   They do not show that the critical coupling is free of corrections.

3. **Counts**: sections 3, 5, 6 and 7 record integer arithmetic for the number of fermion legs,
   tetrad modes, gauge generators and metric components. They prove nothing about dynamics.

## References

- Deep research: Phase-5f/Wen's rotor model falls short of ADW condensation
- Deep research: Phase-5f/Two-loop NJL gap equation for tetrad condensation
- Jersák et al., PLB 133 (1983) — compact QED α_max
- Csáki et al., JHEP 2024, 165 — Abelian instantons
- Oertel, Buballa, Wambach (hep-ph/9908475, hep-ph/0008131) — NJL model beyond leading order
-/

namespace SKEFTHawking.EmergentGravityBounds

/-! ## 1. Perturbative Coupling from Compact QED -/

/--
The perturbative 4-fermion coupling from one-loop box diagram in QED:
  G₄f ~ α²/(4πΛ²)
where α is the fine structure constant and Λ is the UV cutoff.
-/
noncomputable def perturbative_4f_coupling (alpha Λ : ℝ) : ℝ :=
  alpha ^ 2 / (4 * Real.pi * Λ ^ 2)

/-- The maximum fine structure constant in compact QED₄ before confinement:
    α_max ≈ 0.20 (Jersák et al. 1983, Monte Carlo). -/
noncomputable def alpha_max_compact_QED : ℝ := 0.20

/-- The critical coupling of the mass-gap model in TetradGapEquation.lean:
    G_c = 8π²/(N_f·Λ²), where `N_f` counts two-component fermions. -/
noncomputable def G_c_adw (N_f : ℕ) (Λ : ℝ) : ℝ :=
  8 * Real.pi ^ 2 / (N_f * Λ ^ 2)

/-! ## 2. The coupling against the critical coupling -/

/-
The estimated coupling is below `G_c/1000` for `0 ≤ α ≤ 0.20` and `1 ≤ N_f ≤ 10` two-component
fermions. This covers two and four Dirac fermions (`N_f = 4` and `N_f = 8`).
-/
private theorem coupling_deficit_aux (asq : ℝ) (N : ℝ) (ha : asq ≤ (1/5)^2) (hN : N ≤ 10)
    (hN0 : 0 < N) (hasq : 0 ≤ asq) :
    asq * N * 1000 < 32 * Real.pi ^ 3 := by
  -- We'll use that π is approximately 3.14159 to estimate π^3.
  have h_pi_approx : Real.pi > 3.1415 := by
    exact Real.pi_gt_d4
  exact lt_of_le_of_lt ( mul_le_mul_of_nonneg_right ( mul_le_mul ha hN ( by positivity ) ( by positivity ) ) ( by positivity ) ) ( by norm_num1 at *; nlinarith [ sq_nonneg ( Real.pi - 3.1415 ) ] )

/-- The estimated coupling is below 1/1000 of the critical coupling of the mass-gap model for
`0 ≤ α ≤ 1/5` and at most ten two-component fermions. -/
theorem coupling_deficit (alpha Λ : ℝ) (N_f : ℕ)
    (hα0 : 0 ≤ alpha) (hα : alpha ≤ 1/5) (hΛ : Λ > 0) (hN : N_f ≤ 10) (hN0 : 0 < N_f) :
    perturbative_4f_coupling alpha Λ < G_c_adw N_f Λ / 1000 := by
  unfold perturbative_4f_coupling G_c_adw
  rw [div_div]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hNR : (N_f : ℝ) ≤ 10 := by exact_mod_cast hN
  have hNR0 : (0 : ℝ) < (N_f : ℝ) := Nat.cast_pos.mpr hN0
  have hasq : alpha ^ 2 ≤ (1/5)^2 := by nlinarith [sq_nonneg (1/5 - alpha)]
  have key := coupling_deficit_aux (alpha^2) (N_f : ℝ) hasq hNR hNR0 (sq_nonneg _)
  have hL2 : Λ ^ 2 > 0 := by positivity
  nlinarith [mul_lt_mul_of_pos_right key hL2]

/-- The ratio of the two couplings: G₄f/G_c = α²·N_f/(32π³). -/
noncomputable def coupling_ratio (alpha : ℝ) (N_f : ℕ) : ℝ :=
  alpha ^ 2 * N_f / (32 * Real.pi ^ 3)

/-- For `α = 1/5` and two Dirac fermions (`N_f = 4`) the ratio is below 1/1000. The sharper bound is
`wen_adw_ratio_bracket`. -/
theorem coupling_ratio_small :
    coupling_ratio (1/5) 4 < 1/1000 := by
  unfold coupling_ratio
  -- Goal: (1/5)^2 * 4 / (32 * π^3) < 1/1000
  -- i.e., 4/25 / (32π³) < 1/1000
  -- i.e., 4000/25 < 32π³  i.e., 160 < 32π³  i.e., 5 < π³
  -- π > 3 → π³ > 27 > 5 ✓
  have hpi := Real.pi_gt_three
  have hpi_pos := Real.pi_pos
  -- Need: (1/5)^2 * 4 / (32 * π^3) < 1/1000
  -- Equivalent: 1000 * ((1/5)^2 * 4) < 32 * π^3
  -- i.e., 1000 * 4/25 = 160 < 32 * π^3
  -- i.e., 5 < π^3. Since π > 3, π^3 > 27 > 5.
  have h32pos : (32 : ℝ) * Real.pi ^ 3 > 0 := by positivity
  rw [div_lt_div_iff₀ h32pos (by norm_num : (1000 : ℝ) > 0)]
  nlinarith [sq_nonneg (Real.pi - 3)]

/-! ## 3. Instanton Vertex Structure -/

/-- The arithmetic `2·1·4 = 8`. The Abelian instanton vertex has `2|qn|` legs for each Dirac flavor
(Csáki et al., arXiv:2406.13738). Here `q` is the half-integer product of the electric and magnetic
charges, `n` is an integer and `n/2` is the winding of the vortex. The flavors are Dirac fermions,
while `N_f` in `G_c_adw` counts two-component fermions. Four Dirac flavors with `|qn| = 1` give 8
legs. The smallest nonzero value, `|qn| = 1/2`, gives 4. -/
theorem instanton_vertex_legs :
    2 * 1 * 4 = (8 : ℕ) := by decide

/-- For four Dirac flavors, `|qn| = 1` gives 8 legs, the number in the eight-fermion ADW term. The
theorem states this direction only. -/
theorem instanton_matches_adw (qn : ℕ) (hqn : qn = 1) :
    2 * qn * 4 = 8 := by omega

/-! ## 4. Placeholders for next-to-leading order -/

/--
This statement is `0 = 0` and has no physical content.

In a strict `1/N` expansion the corrections are built from the leading-order solution, and the gap
equation is left unchanged by construction. This is a property of the scheme. It does not show that
`G_c` is exact at next-to-leading order.
-/
theorem G_c_nlo_invariance :
    (0 : ℝ) = 0 := rfl

/-- A name for the number zero. It is not a computed correction. -/
def nlo_correction_alpha1 : ℝ := 0

theorem nlo_correction_zero : nlo_correction_alpha1 = 0 := rfl

/-! ## 5. Tetrad Channel Mode Counting -/

/-- The tetrad has 16 components (4×4 matrix). -/
theorem tetrad_components : 4 * 4 = (16 : ℕ) := by norm_num

/-- The count `16 − 6 = 10`: tetrad components less the six Lorentz generators. That the
spin connection absorbs six modes is an input. The four diffeomorphism modes are not subtracted, unlike
in `ADWMechanism.physical_modes_4d`, which counts 6. -/
theorem physical_modes : 16 - 6 = (10 : ℕ) := by norm_num

/-- The count `2 + 4 + 4 = 10`, for two graviton, four scalar and four vector modes. The assignment
is an input. -/
theorem mode_decomposition : 2 + 4 + 4 = (10 : ℕ) := by norm_num

/-- This statement is `10 = 10`. It does not involve `N_f` and does not show that an expansion in
`1/N_f` is better controlled in the tetrad channel. -/
theorem tetrad_modes_nf_independent (N_f : ℕ) :
    10 = (10 : ℕ) := rfl

/-! ## 6. Three Structural Obstacles -/

/-- This statement is `3 = 3`. The three obstacles discussed for Wen's model are the missing
`SO(3,1)` spin connection, confinement at strong coupling, and the projection of the four-fermion
vertex onto the tetrad channel. None of them is proved here. -/
theorem three_obstacles_exist : 3 = (3 : ℕ) := rfl

/-- The dimension of `SO(3,1)` is larger than that of `U(1)`: `6 > 1`. The emergent gauge field of
Wen's model has one generator and a spin connection needs six. -/
theorem spin_connection_gap : (6 : ℕ) > 1 := by norm_num

/-! ## 7. Metric components -/

/-- A symmetric `4 × 4` matrix has 10 independent components. Whether a metric can order without a
tetrad, and so avoid the need for a spin connection, is a separate question. -/
theorem metric_independent_components : (4 * (4 + 1)) / 2 = (10 : ℕ) := by norm_num

/-! ## 8. The ratio for two and for four Dirac fermions

`wen_adw_ratio_eq` gives the ratio `α² N_f/(32π³)` for every nonzero cutoff. The numerical bounds
take `α = 1/5`, the largest coupling before confinement in
compact QED (Jersák et al. 1983).

- Two Dirac fermions, the model of Wen (hep-th/0302201), `N_f = 4`: `wen_adw_ratio_bracket` puts the
  ratio between 1/6202 and 1/6201, and `wen_adw_factor_6000` applies it to the couplings.
- Four Dirac fermions, the rotor model of Levin and Wen (hep-th/0507118), `N_f = 8`:
  `wen_adw_ratio_four_dirac` puts the ratio between 1/3101 and 1/3100.
-/

/-- π³ > 31.00625, from Mathlib's `Real.pi_gt_d6` (π > 3.141592):
    3.141592³ = 31.006257… > 31.00625. -/
private theorem pi_cubed_gt : (31.00625 : ℝ) < Real.pi ^ 3 := by
  have h : (3.141592 : ℝ) ^ 3 < Real.pi ^ 3 := by
    gcongr
    exact Real.pi_gt_d6
  have h2 : (31.00625 : ℝ) < (3.141592 : ℝ) ^ 3 := by norm_num
  linarith

/-- π³ < 31.0063, from Mathlib's `Real.pi_lt_d6` (π < 3.141593):
    3.141593³ = 31.006287… < 31.0063. -/
private theorem pi_cubed_lt : Real.pi ^ 3 < (31.0063 : ℝ) := by
  have h : Real.pi ^ 3 < (3.141593 : ℝ) ^ 3 := by
    gcongr
    exact Real.pi_lt_d6
  have h2 : (3.141593 : ℝ) ^ 3 < (31.0063 : ℝ) := by norm_num
  linarith

/-- **The ratio in closed form.** For every nonzero cutoff and `N_f ≠ 0` two-component fermions, the
estimated coupling divided by the critical coupling is `α² N_f/(32π³)`. It does not depend on the
cutoff. -/
theorem wen_adw_ratio_eq (alpha Λ : ℝ) (N_f : ℕ) (hΛ : Λ ≠ 0) (hN : N_f ≠ 0) :
    perturbative_4f_coupling alpha Λ / G_c_adw N_f Λ = coupling_ratio alpha N_f := by
  have hNR : (N_f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold perturbative_4f_coupling G_c_adw coupling_ratio
  field_simp
  ring

/-- **The ratio for two Dirac fermions.** At `α = 1/5` and `N_f = 4` two-component fermions it
is `1/(200π³)`, between 1/6202 and 1/6201. -/
theorem wen_adw_ratio_bracket :
    1/6202 < coupling_ratio (1/5) 4 ∧ coupling_ratio (1/5) 4 < 1/6201 := by
  have hpos : (0:ℝ) < 32 * Real.pi ^ 3 := by positivity
  unfold coupling_ratio
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0:ℝ) < 6202) hpos]
    push_cast
    nlinarith [pi_cubed_lt]
  · rw [div_lt_div_iff₀ hpos (by norm_num : (0:ℝ) < 6201)]
    push_cast
    nlinarith [pi_cubed_gt]

/-- **The couplings for two Dirac fermions.** At `α = 1/5` and `N_f = 4` two-component fermions, the
count of Wen's model (hep-th/0302201), the estimated coupling is between 1/6202 and 1/6000 of the
critical coupling of the mass-gap model, for every nonzero cutoff. -/
theorem wen_adw_factor_6000 (Λ : ℝ) (hΛ : Λ ≠ 0) :
    1/6202 < perturbative_4f_coupling (1/5) Λ / G_c_adw 4 Λ ∧
      perturbative_4f_coupling (1/5) Λ / G_c_adw 4 Λ < 1/6000 := by
  rw [wen_adw_ratio_eq (1/5) Λ 4 hΛ (by norm_num)]
  exact ⟨wen_adw_ratio_bracket.1,
    wen_adw_ratio_bracket.2.trans (by norm_num : (1/6201 : ℝ) < 1/6000)⟩

/-- **The ratio for four Dirac fermions.** At `α = 1/5` and `N_f = 8` two-component fermions, the
count of the rotor model of Levin and Wen, the ratio lies between 1/3101 and 1/3100 for every
nonzero cutoff. -/
theorem wen_adw_ratio_four_dirac (Λ : ℝ) (hΛ : Λ ≠ 0) :
    1/3101 < perturbative_4f_coupling (1/5) Λ / G_c_adw 8 Λ ∧
      perturbative_4f_coupling (1/5) Λ / G_c_adw 8 Λ < 1/3100 := by
  rw [wen_adw_ratio_eq (1/5) Λ 8 hΛ (by norm_num)]
  have h : coupling_ratio (1/5) 8 = 2 * coupling_ratio (1/5) 4 := by
    unfold coupling_ratio
    push_cast
    ring
  rw [h]
  constructor <;> linarith [wen_adw_ratio_bracket.1, wen_adw_ratio_bracket.2]

end SKEFTHawking.EmergentGravityBounds
