import Mathlib

/-!
# Photon speed induced by a charged loop with a Lorentz-violating dispersion

## Overview

A charged field with spatial dispersion `F(q) = q + q^k / M^(2k−2)`, cut off in
proper time at `s ≥ 1/Λ²`, induces Maxwell coefficients `Z_E` (electric) and
`Z_B` (magnetic). In units of the coefficient of the charge-renormalization
logarithm `L = ln(Λ²/m²)`, and to first order in `x = (Λ/M)^(2k−2)`,

  `Z_E = L + electric k · x`,   `Z_B = L + magnetic k · x`,

so the squared photon speed, in units of the low-energy matter speed, is
`Z_B / Z_E = 1 + (magnetic k − electric k) · x / L` at leading order.

This module proves the algebra that follows from the momentum-moment
expressions of the two coefficients:

- the moment combinations reduce to the closed forms `scalarElectric`,
  `diracElectric` and `magnetic` (`scalarElectric_of_moments`,
  `diracElectric_of_moments`, `magnetic_of_moments`);
- their differences are `scalarPhotonCoeff k` and `diracPhotonCoeff k`;
- `scalarPhotonCoeff k < 0 < diracPhotonCoeff k` for every `k ≥ 2`
  (`scalar_neg_dirac_pos`): a scalar loop makes the photon slower than matter
  and a Dirac loop makes it faster;
- the values at `k = 2, 3, 4`;
- with a magnetic non-minimal coupling entered as a stated shift, the value
  that cancels each coefficient (`diracPhotonCoeff_pauli_eq_zero_iff`,
  `scalarPhotonCoeff_nonminimal_eq_zero_iff`), and the quadratic condition for
  the first-order Dirac operator at `k = 3`
  (`diracPhotonCoeffPauliFn_three_eq_zero_iff`);
- charged field contents whose first-order photon shifts cancel
  (`photon_shift_cancels_two`, `photon_shift_cancels_three`).

## Scope

The reduction of the one-loop effective action to the moment expressions is an
input, not formalized here; so is the equality of the Dirac and scalar magnetic
coefficients in units of their own logarithms. `truncatedPhotonSpeedSq` is
defined from the two coefficients and no theorem derives it from an action.

The scalar operator is `−D_τ² + F(−D_i D_i)`; the Dirac operator is
`γ⁰ D_τ + i D̸₃ g(D̸₃²)` with `q g(q)² = F(q)`. The electric coefficient depends
on the operator `H = D̸₃ g(D̸₃²)` and not only on its square. The values belong
to the sharp proper-time cutoff, to these completions, and to the correction
`+q^k`. A proper-time weight `w` with `∫ s^(−k) w(s) ds` finite multiplies
every coefficient here by `(k−1) ∫ s^(−k) w(s) ds`: the signs are unchanged for
a non-negative weight and reversed together when that moment is negative.

All statements are for `k ≥ 2`. At `k = 1` the definitions divide by zero and
carry no content; the linear rescaling `F = (1+μ) q` is not covered.
-/

namespace SKEFTHawking.InducedPhotonSpeed

open Real

/-- `Γ(k − 1/2) / Γ(1/2)`: the common moment of the photon coefficients. -/
noncomputable def momentP (k : ℕ) : ℝ := Gamma (k - 1 / 2) / Gamma (1 / 2)

/-- First-order magnetic coefficient, the same for scalar and Dirac loops in
    units of their own logarithm. -/
noncomputable def magnetic (k : ℕ) : ℝ := momentP k / (2 * (k - 1))

/-- First-order electric coefficient of a charged scalar loop. -/
noncomputable def scalarElectric (k : ℕ) : ℝ :=
  momentP k * ((2 * k - 3) * (2 * k - 1) * (2 * k + 1)) / (6 * (k - 1))

/-- First-order electric coefficient of a charged Dirac loop. -/
noncomputable def diracElectric (k : ℕ) : ℝ :=
  -(momentP k * (k * (2 * k - 1) * (2 * k + 1)) / (6 * (k - 1)))

/-- Coefficient of `x / L` in `c_γ² − 1` for a scalar loop. -/
noncomputable def scalarPhotonCoeff (k : ℕ) : ℝ :=
  momentP k * (3 - (2 * k - 3) * (2 * k - 1) * (2 * k + 1)) / (6 * (k - 1))

/-- Coefficient of `x / L` in `c_γ² − 1` for a Dirac loop. -/
noncomputable def diracPhotonCoeff (k : ℕ) : ℝ :=
  momentP k * (3 + k * (2 * k - 1) * (2 * k + 1)) / (6 * (k - 1))

private theorem gamma_half_pos : 0 < Gamma (1 / 2) := Gamma_pos_of_pos (by norm_num)

private theorem two_le_cast {k : ℕ} (hk : 2 ≤ k) : (2 : ℝ) ≤ k := by exact_mod_cast hk

/-- `Γ(k + 1/2) = (k − 1/2) Γ(k − 1/2)`. -/
private theorem gamma_up_one {k : ℕ} (hk : 2 ≤ k) :
    Gamma ((k : ℝ) + 1 / 2) = (k - 1 / 2) * Gamma (k - 1 / 2) := by
  have h2 := two_le_cast hk
  have h := Gamma_add_one (s := (k : ℝ) - 1 / 2) (by linarith)
  rw [show (k : ℝ) - 1 / 2 + 1 = k + 1 / 2 by ring] at h
  exact h

private theorem gamma_up_two {k : ℕ} (hk : 2 ≤ k) :
    Gamma ((k : ℝ) + 3 / 2) = (k + 1 / 2) * ((k - 1 / 2) * Gamma (k - 1 / 2)) := by
  have h2 := two_le_cast hk
  have h := Gamma_add_one (s := (k : ℝ) + 1 / 2) (by linarith)
  rw [show (k : ℝ) + 1 / 2 + 1 = k + 3 / 2 by ring] at h
  rw [h, gamma_up_one hk]

private theorem gamma_up_three {k : ℕ} (hk : 2 ≤ k) :
    Gamma ((k : ℝ) + 5 / 2)
      = (k + 3 / 2) * ((k + 1 / 2) * ((k - 1 / 2) * Gamma (k - 1 / 2))) := by
  have h2 := two_le_cast hk
  have h := Gamma_add_one (s := (k : ℝ) + 3 / 2) (by linarith)
  rw [show (k : ℝ) + 3 / 2 + 1 = k + 5 / 2 by ring] at h
  rw [h, gamma_up_two hk]

private theorem gamma_three_halves : Gamma (3 / 2) = 1 / 2 * Gamma (1 / 2) := by
  have h := Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
  exact h

private theorem gamma_five_halves : Gamma (5 / 2) = 3 / 4 * Gamma (1 / 2) := by
  have h := Gamma_add_one (s := (3 / 2 : ℝ)) (by norm_num)
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at h
  rw [h, gamma_three_halves]
  ring

private theorem gamma_seven_halves : Gamma (7 / 2) = 15 / 8 * Gamma (1 / 2) := by
  have h := Gamma_add_one (s := (5 / 2 : ℝ)) (by norm_num)
  rw [show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num] at h
  rw [h, gamma_five_halves]
  ring

theorem momentP_pos {k : ℕ} (hk : 2 ≤ k) : 0 < momentP k := by
  have h2 := two_le_cast hk
  exact div_pos (Gamma_pos_of_pos (by linarith)) gamma_half_pos

/-! ## From the momentum moments to the closed forms

The first-order parts of the momentum integrals are combinations of
`∫ q^(a−1) e^(−sq) dq = Γ(a) s^(−a)`; the proper-time integral supplies the
factor `1/(k−1)`. -/

/-- Scalar electric coefficient: weight `q^(3/2) F′² e^(−sF)`, normalized by
    its Lorentz-invariant value `Γ(5/2)`. -/
theorem scalarElectric_of_moments {k : ℕ} (hk : 2 ≤ k) :
    (2 * k * Gamma (k + 3 / 2) - Gamma (k + 5 / 2)) / Gamma (5 / 2) / (k - 1)
      = scalarElectric k := by
  have h2 := two_le_cast hk
  have hG := gamma_half_pos.ne'
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  unfold scalarElectric momentP
  rw [gamma_up_three hk, gamma_up_two hk, gamma_five_halves]
  field_simp
  ring

/-- Magnetic coefficient: weight `q^(−1/2) F′ e^(−sF)`, normalized by `Γ(1/2)`. -/
theorem magnetic_of_moments {k : ℕ} (hk : 2 ≤ k) :
    (k * Gamma (k - 1 / 2) - Gamma (k + 1 / 2)) / Gamma (1 / 2) / (k - 1)
      = magnetic k := by
  have h2 := two_le_cast hk
  have hG := gamma_half_pos.ne'
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  unfold magnetic momentP
  rw [gamma_up_one hk]
  field_simp
  ring

/-- Dirac electric coefficient: the scalar-type term `−(s³/9) q F′²` plus the
    term `(s²/2)(f² + (4/3) q f f′ + (4/3) q² f′²)` from `−iγ⁰[D_τ, H]`, whose
    last piece is of second order and does not enter, normalized by the
    Lorentz-invariant value `Γ(1/2)/6`. -/
theorem diracElectric_of_moments {k : ℕ} (hk : 2 ≤ k) :
    (-(1 / 9) * (2 * k * Gamma (k + 3 / 2) - Gamma (k + 5 / 2))
        + 1 / 2 * ((2 * k + 1) / 3 * Gamma (k + 1 / 2) - Gamma (k + 3 / 2)))
        / (Gamma (1 / 2) / 6) / (k - 1)
      = diracElectric k := by
  have h2 := two_le_cast hk
  have hG := gamma_half_pos.ne'
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  unfold diracElectric momentP
  rw [gamma_up_three hk, gamma_up_two hk, gamma_up_one hk]
  field_simp
  ring

/-! ## The photon coefficients -/

theorem magnetic_sub_scalarElectric {k : ℕ} (hk : 2 ≤ k) :
    magnetic k - scalarElectric k = scalarPhotonCoeff k := by
  have h2 := two_le_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  unfold magnetic scalarElectric scalarPhotonCoeff
  field_simp
  ring

theorem magnetic_sub_diracElectric {k : ℕ} (hk : 2 ≤ k) :
    magnetic k - diracElectric k = diracPhotonCoeff k := by
  have h2 := two_le_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  unfold magnetic diracElectric diracPhotonCoeff
  field_simp
  ring

/-- Squared photon speed from the two first-order Maxwell coefficients. -/
noncomputable def truncatedPhotonSpeedSq (zE zB L x : ℝ) : ℝ := (L + zB * x) / (L + zE * x)

/-- The squared photon speed differs from one by the coefficient difference
    times `x`, divided by the electric coefficient. -/
theorem truncatedPhotonSpeedSq_sub_one (zE zB L x : ℝ) (hden : L + zE * x ≠ 0) :
    truncatedPhotonSpeedSq zE zB L x - 1 = (zB - zE) * x / (L + zE * x) := by
  unfold truncatedPhotonSpeedSq
  rw [div_sub_one hden]
  congr 1
  ring

theorem scalar_truncatedPhotonSpeedSq_sub_one {k : ℕ} (hk : 2 ≤ k) (L x : ℝ)
    (hden : L + scalarElectric k * x ≠ 0) :
    truncatedPhotonSpeedSq (scalarElectric k) (magnetic k) L x - 1
      = scalarPhotonCoeff k * x / (L + scalarElectric k * x) := by
  rw [truncatedPhotonSpeedSq_sub_one _ _ _ _ hden, magnetic_sub_scalarElectric hk]

theorem dirac_truncatedPhotonSpeedSq_sub_one {k : ℕ} (hk : 2 ≤ k) (L x : ℝ)
    (hden : L + diracElectric k * x ≠ 0) :
    truncatedPhotonSpeedSq (diracElectric k) (magnetic k) L x - 1
      = diracPhotonCoeff k * x / (L + diracElectric k * x) := by
  rw [truncatedPhotonSpeedSq_sub_one _ _ _ _ hden, magnetic_sub_diracElectric hk]

/-! ## Signs -/

/-- The sharp-cutoff first-order scalar coefficient is negative for `k ≥ 2`. -/
theorem scalarPhotonCoeff_neg {k : ℕ} (hk : 2 ≤ k) : scalarPhotonCoeff k < 0 := by
  have h2 := two_le_cast hk
  have hP := momentP_pos hk
  have hnum : 3 - (2 * (k : ℝ) - 3) * (2 * k - 1) * (2 * k + 1) < 0 := by
    have h1 : (1 : ℝ) ≤ 2 * k - 3 := by linarith
    have h3 : (3 : ℝ) ≤ 2 * k - 1 := by linarith
    have h5 : (5 : ℝ) ≤ 2 * k + 1 := by linarith
    have h13 : (3 : ℝ) ≤ (2 * k - 3) * (2 * k - 1) := by nlinarith
    nlinarith
  unfold scalarPhotonCoeff
  apply div_neg_of_neg_of_pos
  · exact mul_neg_of_pos_of_neg hP hnum
  · linarith

/-- The sharp-cutoff first-order Dirac coefficient is positive for `k ≥ 2`. -/
theorem diracPhotonCoeff_pos {k : ℕ} (hk : 2 ≤ k) : 0 < diracPhotonCoeff k := by
  have h2 := two_le_cast hk
  have hP := momentP_pos hk
  have hnum : 0 < 3 + (k : ℝ) * (2 * k - 1) * (2 * k + 1) := by
    have h3 : (0 : ℝ) < 2 * k - 1 := by linarith
    have h5 : (0 : ℝ) < 2 * k + 1 := by linarith
    have hk0 : (0 : ℝ) < k := by linarith
    positivity
  unfold diracPhotonCoeff
  exact div_pos (mul_pos hP hnum) (by linarith)

/-- The two first-order coefficients have opposite signs for `k ≥ 2`. -/
theorem scalar_neg_dirac_pos {k : ℕ} (hk : 2 ≤ k) :
    scalarPhotonCoeff k < 0 ∧ 0 < diracPhotonCoeff k :=
  ⟨scalarPhotonCoeff_neg hk, diracPhotonCoeff_pos hk⟩

/-! ## Values -/

private theorem momentP_two : momentP 2 = 1 / 2 := by
  unfold momentP
  rw [show ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 by norm_num, gamma_three_halves]
  field_simp [gamma_half_pos.ne']

private theorem momentP_three : momentP 3 = 3 / 4 := by
  unfold momentP
  rw [show ((3 : ℕ) : ℝ) - 1 / 2 = 5 / 2 by norm_num, gamma_five_halves]
  field_simp [gamma_half_pos.ne']

private theorem momentP_four : momentP 4 = 15 / 8 := by
  unfold momentP
  rw [show ((4 : ℕ) : ℝ) - 1 / 2 = 7 / 2 by norm_num, gamma_seven_halves]
  field_simp [gamma_half_pos.ne']

theorem scalarPhotonCoeff_two : scalarPhotonCoeff 2 = -1 := by
  unfold scalarPhotonCoeff; rw [momentP_two]; norm_num

theorem scalarPhotonCoeff_three : scalarPhotonCoeff 3 = -(51 / 8) := by
  unfold scalarPhotonCoeff; rw [momentP_three]; norm_num

theorem scalarPhotonCoeff_four : scalarPhotonCoeff 4 = -(65 / 2) := by
  unfold scalarPhotonCoeff; rw [momentP_four]; norm_num

theorem diracPhotonCoeff_two : diracPhotonCoeff 2 = 11 / 4 := by
  unfold diracPhotonCoeff; rw [momentP_two]; norm_num

theorem diracPhotonCoeff_three : diracPhotonCoeff 3 = 27 / 4 := by
  unfold diracPhotonCoeff; rw [momentP_three]; norm_num

theorem diracPhotonCoeff_four : diracPhotonCoeff 4 = 425 / 16 := by
  unfold diracPhotonCoeff; rw [momentP_four]; norm_num

/-! ## Magnetic non-minimal couplings

A Pauli-type term `ζ (k−1) e Σ·B (D̸₃²)^(k−1) / M^(2k−2)` in the squared Dirac
operator shifts the magnetic coefficient by `−3 ζ momentP k`. A term
`c e² B² (−D²)^(k−2) / M^(2k−2)` in the scalar operator shifts it by
`12 c momentP k / (k−1)`. The first-order operator
`½{D̸₃, g(D̸₃² + ζ e Σ·B)}` has in its square the Pauli-type term and a contact
term `(k−1)(k−2)/2 · ζ² e² B² (D̸₃²)^(k−2) / M^(2k−2)`, which together shift the
coefficient by `−3 ζ (1 + (k−2) ζ) momentP k`.

These shifts are inputs: the definitions below contain them, and the theorems
solve the resulting equations. None involves a curvature coupling. -/

/-- Dirac photon coefficient with the Pauli-type coupling `ζ`. -/
noncomputable def diracPhotonCoeffPauli (k : ℕ) (ζ : ℝ) : ℝ :=
  diracPhotonCoeff k - 3 * ζ * momentP k

/-- Scalar photon coefficient with the non-minimal magnetic coupling `c`. -/
noncomputable def scalarPhotonCoeffNonminimal (k : ℕ) (c : ℝ) : ℝ :=
  scalarPhotonCoeff k + 12 * c * momentP k / (k - 1)

/-- Exactly one value of the Pauli-type coupling removes the Dirac shift. -/
theorem diracPhotonCoeff_pauli_eq_zero_iff {k : ℕ} (hk : 2 ≤ k) (ζ : ℝ) :
    diracPhotonCoeffPauli k ζ = 0
      ↔ ζ = (3 + k * (2 * k - 1) * (2 * k + 1)) / (18 * (k - 1)) := by
  have h2 := two_le_cast hk
  have hP := (momentP_pos hk).ne'
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  unfold diracPhotonCoeffPauli diracPhotonCoeff
  rw [eq_div_iff (by positivity)]
  constructor
  · intro h
    have h' : momentP k * (3 + k * (2 * k - 1) * (2 * k + 1) - ζ * (18 * (k - 1))) = 0 := by
      field_simp at h
      linarith
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hP
    · linarith
  · intro h
    field_simp
    linear_combination (-(momentP k)) * h

/-- Exactly one value of the non-minimal coupling removes the scalar shift. -/
theorem scalarPhotonCoeff_nonminimal_eq_zero_iff {k : ℕ} (hk : 2 ≤ k) (c : ℝ) :
    scalarPhotonCoeffNonminimal k c = 0
      ↔ c = ((2 * k - 3) * (2 * k - 1) * (2 * k + 1) - 3) / 72 := by
  have h2 := two_le_cast hk
  have hP := (momentP_pos hk).ne'
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  unfold scalarPhotonCoeffNonminimal scalarPhotonCoeff
  rw [eq_div_iff (by norm_num)]
  constructor
  · intro h
    have h' : momentP k * (3 - (2 * k - 3) * (2 * k - 1) * (2 * k + 1) + c * 72) = 0 := by
      field_simp at h
      linarith
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hP
    · linarith
  · intro h
    field_simp
    linear_combination (momentP k) * h

/-- Dirac photon coefficient for the first-order operator
    `½{D̸₃, g(D̸₃² + ζ e Σ·B)}`. -/
noncomputable def diracPhotonCoeffPauliFn (k : ℕ) (ζ : ℝ) : ℝ :=
  diracPhotonCoeff k - 3 * ζ * (1 + (k - 2) * ζ) * momentP k

/-- At `k = 2` the contact term is absent and the two families coincide. -/
theorem diracPhotonCoeffPauliFn_two (ζ : ℝ) :
    diracPhotonCoeffPauliFn 2 ζ = diracPhotonCoeffPauli 2 ζ := by
  unfold diracPhotonCoeffPauliFn diracPhotonCoeffPauli
  norm_num

/-- At `k = 3` the first-order operator cancels the shift on a quadratic
    condition, not at the linear value `ζ = 3`. -/
theorem diracPhotonCoeffPauliFn_three_eq_zero_iff (ζ : ℝ) :
    diracPhotonCoeffPauliFn 3 ζ = 0 ↔ ζ ^ 2 + ζ - 3 = 0 := by
  unfold diracPhotonCoeffPauliFn
  rw [diracPhotonCoeff_three, momentP_three]
  constructor <;> intro h <;> push_cast at h ⊢ <;> nlinarith

theorem diracPhotonCoeffPauli_two (ζ : ℝ) :
    diracPhotonCoeffPauli 2 ζ = 11 / 4 - 3 / 2 * ζ := by
  unfold diracPhotonCoeffPauli; rw [diracPhotonCoeff_two, momentP_two]; ring

theorem scalarPhotonCoeffNonminimal_two (c : ℝ) :
    scalarPhotonCoeffNonminimal 2 c = -1 + 6 * c := by
  unfold scalarPhotonCoeffNonminimal; rw [scalarPhotonCoeff_two, momentP_two]; norm_num; ring

/-- The value `ζ = 17/9`, at which the curvature coupling of the same form
    cancels the first-order tensor shift at `k = 2`, leaves a photon
    coefficient `−1/12`. -/
theorem diracPhotonCoeffPauli_two_at_tensor_zero :
    diracPhotonCoeffPauli 2 (17 / 9) = -(1 / 12) := by
  rw [diracPhotonCoeffPauli_two]; norm_num

/-! ## Field contents with cancelling photon shifts

With a common `x`, `N_s` complex scalars and `N_D` Dirac fields of unit charge
contribute `N_s · scalarPhotonCoeff k + 4 N_D · diracPhotonCoeff k`. -/

/-- At `k = 2`, eleven charged scalars per Dirac field cancel the shift. -/
theorem photon_shift_cancels_two :
    11 * scalarPhotonCoeff 2 + 4 * 1 * diracPhotonCoeff 2 = 0 := by
  rw [scalarPhotonCoeff_two, diracPhotonCoeff_two]; norm_num

/-- At `k = 3`, seventy-two charged scalars per seventeen Dirac fields cancel
    the shift. -/
theorem photon_shift_cancels_three :
    72 * scalarPhotonCoeff 3 + 4 * 17 * diracPhotonCoeff 3 = 0 := by
  rw [scalarPhotonCoeff_three, diracPhotonCoeff_three]; norm_num

end SKEFTHawking.InducedPhotonSpeed

