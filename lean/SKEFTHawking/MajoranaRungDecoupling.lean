import SKEFTHawking.Basic
import SKEFTHawking.MajoranaRung
import Mathlib

/-!
# Decoupling of a composite right-handed neutrino

A right-handed neutrino that is a bound state with scale `Λ` should look fundamental at energies
`E ≪ Λ`. In an effective theory one expects

  `|A_composite(E) - A_fundamental(E)| ≤ C (E/Λ)^k`,

with `k = 1` if lepton number is broken, because an operator of dimension five is then allowed, and
`k = 2` if it is conserved. This file states the two bounds as hypotheses on a function `amp_diff`:
`H_DecouplingBoundDim5_LNV` and `H_DecouplingBoundDim6`. No theorem here derives them for a
substrate. The theorem of Appelquist and Carazzone proves such a suppression for heavy fields in
renormalizable theories, which is a different setting.

The coefficient `C` is not computed either. `naturalC` is the loop factor `N_f/(16π²)`.

The file proves how the bounds are related. The bound for `k = 2` is the stronger statement. With
broken lepton number it implies the one for `k = 1` (`H_DecouplingBoundDim5_LNV_of_dim6`).

Energies and scales are in GeV.

## References

- Appelquist, Carazzone, Phys. Rev. D 11, 2856 (1975).
- Weinberg, Phys. Rev. Lett. 43, 1566 (1979).
- Giudice, Grojean, Pomarol, Rattazzi, JHEP 06 (2007) 045.
-/

noncomputable section

open Real

namespace SKEFTHawking.MajoranaRungDecoupling

/-! ## 1. The range of energies -/

/-- The energies for which the two bounds are stated, in GeV: positive, and below a tenth of
`Λ_ADW`. The last three conditions restrict the range further. They are choices, not derived limits
of decoupling. -/
structure DecouplingRegime (E Λ_ADW : ℝ) : Prop where
  /-- Energy is positive. -/
  posE : 0 < E
  /-- Substrate scale is positive. -/
  posΛ : 0 < Λ_ADW
  /-- The energy is below a tenth of the substrate scale. -/
  hierarchy : 10 * E < Λ_ADW
  /-- The energy is above `0.2` GeV, the scale of QCD. -/
  above_qcd : (0.2 : ℝ) < E
  /-- The energy is above the present Hubble scale. This follows from `above_qcd`. -/
  above_hubble : (1.4e-42 : ℝ) < E
  /-- The substrate scale is below `10¹⁹` GeV, near the Planck mass. -/
  below_planck : Λ_ADW < (1e19 : ℝ)

/-! ## 2. The estimate of the coefficient -/

/-- The scales and the number of fermions of the substrate. `naturalC` uses only `N_f`. -/
structure SubstrateData where
  /-- Substrate scale (lower of the two). -/
  Λ_ADW : ℝ
  /-- UV cutoff (above the substrate scale, may be the same in practice). -/
  Λ_UV : ℝ
  /-- Number of substrate fermion flavors (≥ 1). -/
  N_f : ℕ
  /-- Substrate scale positive. -/
  hΛ_ADW : 0 < Λ_ADW
  /-- UV cutoff is at or above the substrate scale. -/
  hΛ_UV_ge : Λ_ADW ≤ Λ_UV
  /-- At least one substrate flavor. -/
  hN_f : 1 ≤ N_f

/-- The loop factor `N_f/(16π²)`, used as an estimate of the coefficient. It is about `0.1` for
`N_f = 16`. The coefficient for the substrate has not been computed. -/
def naturalC (s : SubstrateData) : ℝ :=
  (s.N_f : ℝ) / (16 * Real.pi ^ 2)

theorem naturalC_pos (s : SubstrateData) : 0 < naturalC s := by
  unfold naturalC
  have h_Nf : (0 : ℝ) < s.N_f := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one s.hN_f
  have h_pi_sq : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  positivity

/-- The estimate is at most `4π` for `N_f ≤ 64π³ ≈ 1984`. -/
theorem naturalC_le_4pi (s : SubstrateData) (h_N_f : (s.N_f : ℝ) ≤ 64 * Real.pi ^ 3) :
    naturalC s ≤ 4 * Real.pi := by
  unfold naturalC
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_denom_pos : 0 < 16 * Real.pi ^ 2 := by positivity
  rw [div_le_iff₀ h_denom_pos]
  -- Goal: (s.N_f : ℝ) ≤ 4 * π * (16 * π²) = 64 * π³
  nlinarith [h_N_f, h_pi_pos]

/-! ## 3. The two bounds -/

/-- **Hypothesis, `k = 2`.** The amplitudes of a composite and a fundamental `ν_R` differ by at most
`naturalC s * (E/Λ)²`. This is the expectation for operators of dimension six, which lead if lepton
number is conserved. -/
def H_DecouplingBoundDim6
    (amp_diff : ℝ → ℝ) (s : SubstrateData) : Prop :=
  ∀ E : ℝ, DecouplingRegime E s.Λ_ADW →
    |amp_diff E| ≤ naturalC s * (E / s.Λ_ADW) ^ 2

/-- **Hypothesis, `k = 1`.** Lepton number is violated, with coefficient `G_LV ≠ 0`, and the
amplitudes differ by at most `naturalC s * (E/Λ)`. This is the expectation for the operator of
dimension five. -/
def H_DecouplingBoundDim5_LNV
    (amp_diff : ℝ → ℝ) (s : SubstrateData) (G_LV : ℝ) : Prop :=
  SKEFTHawking.MajoranaRung.H_LeptonNumberViolated G_LV ∧
  ∀ E : ℝ, DecouplingRegime E s.Λ_ADW →
    |amp_diff E| ≤ naturalC s * (E / s.Λ_ADW)

/-! ## 4. Examples and the relation of the two bounds -/

/-- The energy 80 GeV, near the mass of the W boson, is in the range for `Λ = 10¹⁴` GeV. -/
theorem decouplingRegime_at_electroweak_scale :
    DecouplingRegime 80 (10 ^ 14) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- The hypothesis can be satisfied: equal amplitudes meet the bound. -/
theorem H_DecouplingBoundDim6_consistent (s : SubstrateData) :
    H_DecouplingBoundDim6 (fun _ => 0) s := by
  intro E h_regime
  simp
  have h_C := naturalC_pos s
  have h_E : 0 < E := h_regime.posE
  have h_Λ : 0 < s.Λ_ADW := s.hΛ_ADW
  positivity

/-- In the range `(E/Λ)² ≤ E/Λ`, so the bound for `k = 2` is the tighter one. -/
theorem dim6_tighter_than_dim5_in_decoupling_regime
    (s : SubstrateData) {E : ℝ} (h_regime : DecouplingRegime E s.Λ_ADW) :
    (E / s.Λ_ADW) ^ 2 ≤ E / s.Λ_ADW := by
  have h_E_pos : 0 < E := h_regime.posE
  have h_Λ_pos : 0 < s.Λ_ADW := s.hΛ_ADW
  have h_ratio_le : E / s.Λ_ADW ≤ 1 := by
    rw [div_le_one h_Λ_pos]
    linarith [h_regime.hierarchy]
  have h_ratio_pos : 0 < E / s.Λ_ADW := div_pos h_E_pos h_Λ_pos
  rw [sq]
  nlinarith [h_ratio_pos, h_ratio_le]

/-- **The bound for `k = 2` implies the one for `k = 1`**, if lepton number is violated. -/
theorem H_DecouplingBoundDim5_LNV_of_dim6 {amp_diff : ℝ → ℝ} {s : SubstrateData} {G_LV : ℝ}
    (hG : SKEFTHawking.MajoranaRung.H_LeptonNumberViolated G_LV)
    (h : H_DecouplingBoundDim6 amp_diff s) : H_DecouplingBoundDim5_LNV amp_diff s G_LV :=
  ⟨hG, fun E hE => (h E hE).trans
    (mul_le_mul_of_nonneg_left (dim6_tighter_than_dim5_in_decoupling_regime s hE)
      (naturalC_pos s).le)⟩

/-! ## 5. The bound in Mathlib's notation -/

/-- The hypothesis for `k = 2` as `Asymptotics.IsBigOWith`, uniformly on the range of energies. -/
theorem H_DecouplingBoundDim6_isBigOWith
    (amp_diff : ℝ → ℝ) (s : SubstrateData)
    (h : H_DecouplingBoundDim6 amp_diff s) :
    Asymptotics.IsBigOWith (naturalC s)
      (Filter.principal {E : ℝ | DecouplingRegime E s.Λ_ADW})
      amp_diff (fun E => (E / s.Λ_ADW) ^ 2) := by
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_principal]
  intro E h_regime
  have h_E_pos : 0 < E := h_regime.posE
  have h_Λ_pos : 0 < s.Λ_ADW := s.hΛ_ADW
  have h_ratio_pos : 0 < E / s.Λ_ADW := div_pos h_E_pos h_Λ_pos
  have h_sq_pos : 0 < (E / s.Λ_ADW) ^ 2 := pow_pos h_ratio_pos 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h_sq_pos]
  exact h E h_regime

end SKEFTHawking.MajoranaRungDecoupling
