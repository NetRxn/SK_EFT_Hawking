import SKEFTHawking.Basic
import SKEFTHawking.Z16AnomalyComputation
import SKEFTHawking.HiddenSectorClassification
import SKEFTHawking.SMFermionData
import SKEFTHawking.LeptonNumberPairing
import Mathlib

/-!
# Heavy Majorana masses and the seesaw

Three right-handed neutrinos `ν_R`, one for each generation, have heavy Majorana masses `M_R`. The
light masses are `m_ν = y² v² / M_R`.

1. **Input.** `MajoranaRungData` is a set of three positive masses. The file does not compute them.
2. **Pairing.** `H_MR_FromPairingGap` says that the masses solve a gap equation. Each mass
   determines its coupling (`MR_pairing_iff`), and every set of masses has couplings that produce it
   (`exists_pairing_couplings`). So the hypothesis predicts no mass until the couplings are known.
   The conditions from lepton number are in `LeptonNumberPairing`.
3. **Seesaw.** The light mass is positive for nonzero `y` and `v`, vanishes if one of them vanishes,
   and falls as `M_R` grows.
4. **Anomaly.** The Standard Model without `ν_R` has 45 Weyl fermions, and `45 + 3 = 48` is
   divisible by 16. Three right-handed neutrinos of unit charge cancel the `ℤ₁₆` anomaly.
5. **Comparison with data.** `IsObservedSeesawMatch` compares a light mass with a measured one.

The mixing matrix is in `NeutrinoMixing`. The hypotheses for a composite `ν_R` are in
`MajoranaRungDecoupling`.

## References

- Minkowski, Phys. Lett. B 67, 421 (1977).
- García-Etxebarria, Montero, JHEP 08 (2019) 003, arXiv:1808.00009.
- Esteban et al. (NuFit-6.0), JHEP 12 (2024) 216, arXiv:2410.05380.
-/

noncomputable section

open Real

namespace SKEFTHawking.MajoranaRung

/-! ## 1. Sterile-neutrino structure -/

/-- A right-handed neutrino, labelled by its generation. -/
structure SterileNeutrino where
  /-- Generation index (1, 2, or 3). -/
  generation : Fin 3
deriving DecidableEq

/-- The `ℤ₁₆` charge of a right-handed neutrino. Each Weyl fermion with an odd `ℤ₄` charge counts
one unit, in the convention that gives 45 for the other fermions of the Standard Model. -/
def z16Charge (_ : SterileNeutrino) : ZMod 16 := 1

@[simp] theorem z16Charge_eq_one (ν : SterileNeutrino) :
    z16Charge ν = 1 := rfl

/-! ## 2. Heavy Majorana masses -/

/-- A positive heavy Majorana mass for each generation. The values are inputs;
`H_MR_FromPairingGap` states what pairing would require of them. The bilinear `½ M_R ν_R^T C ν_R`
has `ℤ₄` charge 2, so a nonzero mass breaks `ℤ₄` to fermion parity. -/
structure MajoranaRungData where
  M_R : Fin 3 → ℝ
  M_R_pos : ∀ i, 0 < M_R i

/-- Every heavy mass is positive, by the definition of `MajoranaRungData`. -/
theorem majoranaBilinear_nontrivial (m : MajoranaRungData) (i : Fin 3) :
    0 < m.M_R i := m.M_R_pos i

/-! ## 3. Lepton number and the pairing hypothesis for `M_R`

The bilinear `½ ν_R^T C ν_R` changes lepton number by two. `LeptonNumberPairing` proves what
follows. An explicit mass term is forbidden if lepton number is conserved. The pairing interaction
is not forbidden. Its condensate breaks lepton number spontaneously, and a state that keeps lepton
number, or only its `ℤ₄` subgroup, has no Majorana mass.
-/

/-- Lepton number is violated in the low-energy theory. `G_LV` is the size of a `ΔL = 2` coefficient
    there. It can come from an explicit term or from a condensate that breaks the symmetry. -/
def H_LeptonNumberViolated (G_LV : ℝ) : Prop := G_LV ≠ 0

/-- **The heavy masses solve the pairing gap equation.** `G i` is the coupling of generation `i`,
    `N` the number of two-component fermions in the loop, and `Λ` the cutoff. The couplings are
    inputs. They are not computed from the substrate. -/
def H_MR_FromPairingGap (m : MajoranaRungData) (Λ N : ℝ) (G : Fin 3 → ℝ) : Prop :=
  ∀ i, TetradGapEquation.gapOperator (G i) N Λ (m.M_R i) = m.M_R i

/-- **What the hypothesis says.** Each mass determines its coupling. A coupling determines at most
    one mass (`TetradGapEquation.positive_fixed_unique`). -/
theorem MR_pairing_iff {m : MajoranaRungData} {Λ N : ℝ} {G : Fin 3 → ℝ} (hΛ : 0 < Λ) (hN : 0 < N) :
    H_MR_FromPairingGap m Λ N G ↔ ∀ i, G i =
      ADWMechanism.critical_coupling Λ N /
        (1 - ADWEffectivePotential.slope ((m.M_R i / Λ) ^ 2)) :=
  forall_congr' fun i => LeptonNumberPairing.gap_iff_coupling hΛ hN (m.M_R_pos i)

/-- Every coupling is above the critical one. At or below it the gap equation has no positive mass.
-/
theorem critical_lt_of_pairing {m : MajoranaRungData} {Λ N : ℝ} {G : Fin 3 → ℝ} (hΛ : 0 < Λ)
    (hN : 0 < N) (h : H_MR_FromPairingGap m Λ N G) (i : Fin 3) :
    ADWMechanism.critical_coupling Λ N < G i :=
  LeptonNumberPairing.critical_lt_of_gap hΛ hN (m.M_R_pos i) (h i)

/-- **Without the couplings the hypothesis predicts nothing.** Every set of three masses has
    couplings that produce it. -/
theorem exists_pairing_couplings (m : MajoranaRungData) {Λ N : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) :
    ∃ G : Fin 3 → ℝ, (∀ i, ADWMechanism.critical_coupling Λ N < G i) ∧
      H_MR_FromPairingGap m Λ N G := by
  have h : H_MR_FromPairingGap m Λ N _ := (MR_pairing_iff hΛ hN).2 fun _ => rfl
  exact ⟨_, critical_lt_of_pairing hΛ hN h, h⟩

/-- A mass is below the cutoff exactly when its coupling is below `G_c/(1 − log 2)`. -/
theorem M_R_lt_cutoff_iff {m : MajoranaRungData} {Λ N : ℝ} {G : Fin 3 → ℝ} (hΛ : 0 < Λ)
    (hN : 0 < N) (h : H_MR_FromPairingGap m Λ N G) (i : Fin 3) :
    m.M_R i < Λ ↔ G i < ADWMechanism.critical_coupling Λ N / (1 - Real.log 2) :=
  LeptonNumberPairing.lt_cutoff_iff hΛ hN (m.M_R_pos i) (h i)

/-- The exponential `Λ·exp(−1/(2(G/G_c − 1)))` is smaller than the mass, so it does not solve the
    gap equation. -/
theorem exponential_lt_M_R {m : MajoranaRungData} {Λ N : ℝ} {G : Fin 3 → ℝ} (hΛ : 0 < Λ)
    (hN : 0 < N) (h : H_MR_FromPairingGap m Λ N G) (i : Fin 3) :
    Λ * Real.exp (-1 / (2 * (G i / ADWMechanism.critical_coupling Λ N - 1))) < m.M_R i :=
  LeptonNumberPairing.exponential_lt_gap hΛ hN (m.M_R_pos i) (h i)

/-! ## 4. Type-I seesaw mass formula -/

/-- The light mass `m_ν = y² v² / M_R` of the seesaw, for a diagonal Yukawa matrix with entry `y`.
The Yukawa coupling is an input. -/
def seesawNeutrinoMass (m : MajoranaRungData) (y v : ℝ) (i : Fin 3) : ℝ :=
  y ^ 2 * v ^ 2 / m.M_R i

@[simp] theorem seesawNeutrinoMass_def
    (m : MajoranaRungData) (y v : ℝ) (i : Fin 3) :
    seesawNeutrinoMass m y v i = y ^ 2 * v ^ 2 / m.M_R i := rfl

/-- Seesaw mass is non-negative for any real `y, v` and any positive `M_R`. -/
theorem seesawNeutrinoMass_nonneg
    (m : MajoranaRungData) (y v : ℝ) (i : Fin 3) :
    0 ≤ seesawNeutrinoMass m y v i := by
  unfold seesawNeutrinoMass
  have h_num : 0 ≤ y ^ 2 * v ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h_den : 0 < m.M_R i := m.M_R_pos i
  exact div_nonneg h_num h_den.le

/-- Seesaw mass is strictly positive when both Yukawa and VEV are nonzero. -/
theorem seesawNeutrinoMass_pos_of_nonzero
    (m : MajoranaRungData) {y v : ℝ} {i : Fin 3}
    (hy : y ≠ 0) (hv : v ≠ 0) :
    0 < seesawNeutrinoMass m y v i := by
  unfold seesawNeutrinoMass
  have h_num : 0 < y ^ 2 * v ^ 2 := by positivity
  have h_den : 0 < m.M_R i := m.M_R_pos i
  exact div_pos h_num h_den

/-- The light mass vanishes exactly when `y` or `v` vanishes. A light mass needs both to be nonzero.
-/
theorem seesawNeutrinoMass_zero_iff
    (m : MajoranaRungData) (y v : ℝ) (i : Fin 3) :
    seesawNeutrinoMass m y v i = 0 ↔ y = 0 ∨ v = 0 := by
  unfold seesawNeutrinoMass
  have h_den : (m.M_R i) ≠ 0 := ne_of_gt (m.M_R_pos i)
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · -- y² v² = 0 ⇒ y = 0 ∨ v = 0
      have : y * y * (v * v) = 0 := by ring_nf; ring_nf at h; linarith
      rcases mul_eq_zero.mp this with hxy | hv
      · rcases mul_eq_zero.mp hxy with hy | hy
        · exact Or.inl hy
        · exact Or.inl hy
      · rcases mul_eq_zero.mp hv with hv1 | hv1
        · exact Or.inr hv1
        · exact Or.inr hv1
    · exact absurd h h_den
  · rintro (hy | hv)
    · left
      rw [hy]; ring
    · left
      rw [hv]; ring

/-- A larger `M_R` gives a smaller light mass, for fixed nonzero `y` and `v`. -/
theorem seesawNeutrinoMass_strictMono_inv_M_R
    (m₁ m₂ : MajoranaRungData) {y v : ℝ} {i : Fin 3}
    (hy : y ≠ 0) (hv : v ≠ 0)
    (h_M_R : m₁.M_R i < m₂.M_R i) :
    seesawNeutrinoMass m₂ y v i < seesawNeutrinoMass m₁ y v i := by
  unfold seesawNeutrinoMass
  have h_num : 0 < y ^ 2 * v ^ 2 := by positivity
  exact div_lt_div_of_pos_left h_num (m₁.M_R_pos i) h_M_R

/-! ## 5. The `ℤ₁₆` anomaly -/

/-- Three right-handed neutrinos of unit charge have total charge 3. -/
theorem three_nu_R_z16_sum :
    (∑ _ : Fin 3, (1 : ZMod 16)) = 3 := by
  decide

/-- The 45 Weyl fermions of the Standard Model and three right-handed neutrinos have total charge
zero in `ℤ/16`. -/
theorem majorana_rung_saturates_hidden_sector :
    ((45 + 3 : ℕ) : ZMod 16) = 0 := by
  -- 45 + 3 = 48 ≡ 0 mod 16
  decide

/-- Three units of charge are what `HiddenSectorClassification.hidden_sector_anomaly_value` requires
of a hidden sector, and with them the total vanishes. Three right-handed neutrinos have this charge.
Other sectors with charge 3 also cancel the anomaly. -/
theorem majorana_rung_compatible_with_hidden_singlet :
    ((3 : ℕ) : ZMod 16) = 3 ∧ ((45 + 3 : ℕ) : ZMod 16) = 0 :=
  ⟨SKEFTHawking.three_singlets_satisfy_hidden_sector,
   majorana_rung_saturates_hidden_sector⟩

/-! ## 6. Comparison with a measured mass -/

/-- The seesaw mass agrees with the measured mass `m_nu_obs` within the fraction `tol`. -/
def IsObservedSeesawMatch
    (m : MajoranaRungData) (y v : ℝ) (i : Fin 3)
    (m_nu_obs tol : ℝ) : Prop :=
  |seesawNeutrinoMass m y v i - m_nu_obs| < tol * m_nu_obs

/-- If the seesaw mass is at most `(1 - tol)` times the measured one, for example because `M_R` is
too large, there is no agreement. -/
theorem not_isObservedSeesawMatch_of_M_R_too_large
    (m : MajoranaRungData) (y v : ℝ) (i : Fin 3)
    (m_nu_obs tol : ℝ)
    (_h_obs : 0 < m_nu_obs) (_h_tol : 0 < tol)
    (h_too_large : seesawNeutrinoMass m y v i ≤ (1 - tol) * m_nu_obs)
    (_h_tol_lt : tol < 1) :
    ¬ IsObservedSeesawMatch m y v i m_nu_obs tol := by
  unfold IsObservedSeesawMatch
  intro h_match
  rw [abs_lt] at h_match
  obtain ⟨hlo, _⟩ := h_match
  -- m_ν - m_nu_obs > -tol · m_nu_obs (lower bound from |·| < tol·m_nu_obs)
  -- but m_ν ≤ (1-tol)·m_nu_obs, so m_ν - m_nu_obs ≤ -tol·m_nu_obs
  have h1 : seesawNeutrinoMass m y v i - m_nu_obs ≤ -(tol * m_nu_obs) := by
    have : (1 - tol) * m_nu_obs - m_nu_obs = -(tol * m_nu_obs) := by ring
    linarith
  linarith

end SKEFTHawking.MajoranaRung
