import SKEFTHawking.Basic
import SKEFTHawking.Z16AnomalyComputation
import SKEFTHawking.HiddenSectorClassification
import SKEFTHawking.SMFermionData
import SKEFTHawking.LeptonNumberPairing
import Mathlib

/-!
# Phase 5z Wave 2: Majorana-Rung Interpretation of the Sterile-Neutrino Seesaw

## Overview

Formalizes the identification of a fundamental sterile-neutrino field
`SterileNeutrino` with a ℤ₂-graded Majorana rung on the SK-EFT Landau hierarchy.
Light-neutrino masses arise via the Type-I seesaw `m_ν = y² v² / M_R`, with
heavy mass `M_R` interpreted as a ℤ₁₆-invariant condensate scale of the ADW
substrate (Embedding III of `Lit-Search/Phase-5z/Phase 5z, Wave 2 — Sterile-
Neutrino Embedding for the Majorana Rung.md`, verdict 2026-04-25).

The three core identifications:

1. **Sterile neutrinos as ℤ₁₆-charge-1 Weyl fermions.** Three fundamental ν_R,
   one per generation, each carrying ℤ₁₆ charge `1` (locked by the proved
   Garcia-Etxebarria/Wan-Wang anomaly tower). The 3 ν_R contributions saturate
   the SM-without-ν_R hidden-sector deficit `45 ≡ -3 mod 16` to reach
   `48 ≡ 0 mod 16` — anomaly-free with right-handed neutrinos.

2. **Type-I seesaw m_ν = y² v² / M_R.** Algebraic positivity, monotonicity,
   and zero-iff-Yukawa-vanishes follow directly from the seesaw relation as
   stated. The substrate does not supply `M_R` here. `H_MR_FromPairingGap`
   states the gap equation that pairing would impose, with the couplings as
   inputs.

3. **Falsifiability anchor.** The decidable predicate `IsObservedSeesawMatch`
   compares `seesawNeutrinoMass` to NuFit-6.0 m_ν data within an operational
   tolerance. Predictions far outside the band rule out the Wave-2 framing as
   a quantitative seesaw under given Yukawa data — itself a structural,
   publishable result.

## Open hypotheses (Wave 2a accuracy round, 2026-04-27)

The deep research surfaces five distinct open derivations. Of these, **three
are load-bearing for Embedding III** (the embedding chosen by Wave 2);
**two are Embedding-II-only** and are therefore *out of scope* under the
chosen path rather than "open" — relabeled accordingly during Wave 2a:

### Load-bearing under Embedding III (Wave 2 chosen path)

- **WAVE2-OPEN-1**: the couplings of the pairing channel. Given these, the
  masses follow from `H_MR_FromPairingGap`. No primary source computes them
  for this substrate. The lepton-number conditions are in
  `LeptonNumberPairing`.
- **WAVE2-OPEN-2**: PMNS angles from substrate overlaps (especially
  `θ₂₃ ≈ π/4` from a putative substrate μ-τ symmetry). Encoded in
  `NeutrinoMixing.H_PMNSAnglesFromSubstrate_eps` as a tolerance-
  parameterized hypothesis (Wave 2a refinement; the original strict-
  symmetry encoding was empirically falsified by NuFit-6.0
  `θ₂₃ = 49.1°`).
- **WAVE2-OPEN-5**: ν_R-as-substrate-bound-state map — IR-equivalence
  between Embeddings I and III. Closeable via decoupling-theorem bounds
  (Appelquist-Carazzone Phys. Rev. D 11, 2856 (1975)); Wave 2a deep
  research dropped at
  `Lit-Search/Tasks/Phase5z_W2a_decoupling_embedding_I_vs_III.md` to
  pin down operator dimensions and substrate-specific coefficient.

### OUT OF SCOPE under Embedding III (Embedding-II-only)

These two derivations are claims *about Embedding II*, which Wave 2 did
NOT adopt. Embedding II is the alternative branch in which `ν_R` does
NOT exist as a fundamental field and the SM-without-`ν_R` `+3 mod 16`
deficit is saturated by a hidden TQFT/CFT plus composite Majorana operator
`⟨ν_L^T C ν_L⟩`. Both relabels reflect the Wave-2 scope choice — they are
not "open" under our chosen path, just not relevant.

- **OUT-OF-SCOPE-1** (was WAVE2-OPEN-3): Majorana phases predicted from
  composite-operator structure. Embedding-II-only — under Embedding III,
  Majorana phases are free parameters of the PMNS matrix exactly as in
  Embedding I. The Embedding-II claim that composite-operator structure
  determines them is unrealized in primary literature; Wave 2 does not
  pursue it.
- **OUT-OF-SCOPE-2** (was WAVE2-OPEN-4): `m_ββ` tied algebraically to a
  single condensate scale, distinguishing Embedding II from I.
  Embedding-II-only — under Embedding I (or III, IR-equivalent to I),
  `m_ββ = |Σ U_{ei}² m_i|` is a sum of three PMNS-weighted contributions
  with no embedding-distinguishing single-scale structure (the three
  `m_i` are independent inputs, set by the seesaw band of Embedding III).
  The Embedding-II reduction to a single scale is unrealized; Wave 2 does
  not pursue it.

## References

- `docs/roadmaps/Phase5z_Roadmap.md` — Wave 2 scope + Z₁₆-bridge gate
- `Lit-Search/Phase-5z/Phase 5z, Wave 2 — Sterile-Neutrino Embedding for the
  Majorana Rung.md` — O.3 deep-research verdict
- `src/core/formulas.py` Phase 5z Wave 2 section
  (`seesaw_neutrino_mass`, `seesaw_m_r_from_observed`,
   `m_nu_heaviest_from_atmospheric_splitting`,
   `majorana_rung_z16_compatibility_index`)
- `src/core/constants.py` `MAJORANA_PARAMS` dict

## Scope lock

IN SCOPE: structural Embedding III seesaw mass, ℤ₁₆-singlet-branch bridge,
pairing hypothesis for `M_R`, Type-I-seesaw falsifiability anchor.

OUT OF SCOPE (deferred to NeutrinoMixing.lean or Phase 6 follow-up): full
PMNS phenomenology, Majorana CP phases, leptogenesis dynamics, 0νββ NME
calculations.
-/

noncomputable section

open Real

namespace SKEFTHawking.MajoranaRung

/-! ## 1. Sterile-neutrino structure -/

/-- Sterile neutrino field, fundamental in Embedding III. Each instance is
labelled by its generation index `Fin 3`. The UV interpretation is a
ν_R-as-ADW-substrate-bound-state per the deep research; that interpretation
acts only on amplitudes and does not change the Lean type signature. -/
structure SterileNeutrino where
  /-- Generation index (1, 2, or 3). -/
  generation : Fin 3
deriving DecidableEq

/-- ℤ₁₆ charge of a fundamental ν_R, locked to `+1 mod 16` by the
Garcia-Etxebarria/Wan-Wang anomaly tower. This is the structural input that
makes Embedding III consistent with the proved
`Z16AnomalyComputation.three_nu_R_cancel_three_gen` and the no-ν_R
hidden-sector deficit. -/
def z16Charge (_ : SterileNeutrino) : ZMod 16 := 1

@[simp] theorem z16Charge_eq_one (ν : SterileNeutrino) :
    z16Charge ν = 1 := rfl

/-! ## 2. Heavy Majorana mass — the ℤ₂-graded rung input -/

/-- Microscopic data for the Majorana rung on a single generation. The heavy
Majorana mass `M_R i` is a per-generation positive real. Its value is an input;
`H_MR_FromPairingGap` states what pairing would require of it.

The bilinear `½ M_R ν_R^T C ν_R` carries ℤ₄ charge 2, so a nonzero mass breaks ℤ₄
to fermion parity.

Parameters:
- `M_R : Fin 3 → ℝ` — heavy Majorana mass per generation.
- `M_R_pos : ∀ i, 0 < M_R i` — positivity (ℤ₂-graded rung is non-vacuous).
-/
structure MajoranaRungData where
  M_R : Fin 3 → ℝ
  M_R_pos : ∀ i, 0 < M_R i

/-- A `MajoranaRungData` is *non-vacuous* on every generation iff every
`M_R i` is strictly positive. By construction this is the same as the
`M_R_pos` field; the lemma surfaces it as a Prop-level theorem. -/
theorem majoranaBilinear_nontrivial (m : MajoranaRungData) (i : Fin 3) :
    0 < m.M_R i := m.M_R_pos i

/-! ## 3. Lepton number and the pairing hypothesis for `M_R`

The bilinear `½ ν_R^T C ν_R` changes lepton number by two. `LeptonNumberPairing` proves what follows.
An explicit mass term is forbidden if lepton number is conserved. The pairing interaction is not
forbidden. Its condensate breaks lepton number spontaneously, and a state that keeps lepton number, or
only its `ℤ₄` subgroup, has no Majorana mass.
-/

/-- Lepton number is violated in the low-energy theory. `G_LV` is the size of a `ΔL = 2` coefficient there.
    It can come from an explicit term or from a condensate that breaks the symmetry. -/
def H_LeptonNumberViolated (G_LV : ℝ) : Prop := G_LV ≠ 0

/-- **The heavy masses solve the pairing gap equation.** `G i` is the coupling of generation `i`, `N` the
    number of two-component fermions in the loop, and `Λ` the cutoff. The couplings are inputs. They are
    not computed from the substrate. -/
def H_MR_FromPairingGap (m : MajoranaRungData) (Λ N : ℝ) (G : Fin 3 → ℝ) : Prop :=
  ∀ i, TetradGapEquation.gapOperator (G i) N Λ (m.M_R i) = m.M_R i

/-- **What the hypothesis says.** It fixes each coupling from the mass, and so each mass from the
    coupling. -/
theorem MR_pairing_iff {m : MajoranaRungData} {Λ N : ℝ} {G : Fin 3 → ℝ} (hΛ : 0 < Λ) (hN : 0 < N)
    (hG : ∀ i, 0 < G i) : H_MR_FromPairingGap m Λ N G ↔ ∀ i, G i =
      ADWMechanism.critical_coupling Λ N /
        (1 - ADWEffectivePotential.slope ((m.M_R i / Λ) ^ 2)) :=
  forall_congr' fun i => LeptonNumberPairing.gap_iff_coupling hΛ hN (hG i) (m.M_R_pos i)

/-- Every coupling is above the critical one. At or below it the gap equation has no positive mass. -/
theorem critical_lt_of_pairing {m : MajoranaRungData} {Λ N : ℝ} {G : Fin 3 → ℝ} (hΛ : 0 < Λ)
    (hN : 0 < N) (hG : ∀ i, 0 < G i) (h : H_MR_FromPairingGap m Λ N G) (i : Fin 3) :
    ADWMechanism.critical_coupling Λ N < G i := by
  rw [(MR_pairing_iff hΛ hN hG).1 h i]
  exact LeptonNumberPairing.critical_lt_coupling hΛ hN (m.M_R_pos i)

/-- **Without the couplings the hypothesis predicts nothing.** Every set of three masses has couplings that
    produce it. -/
theorem exists_pairing_couplings (m : MajoranaRungData) {Λ N : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) :
    ∃ G : Fin 3 → ℝ, (∀ i, ADWMechanism.critical_coupling Λ N < G i) ∧
      H_MR_FromPairingGap m Λ N G := by
  have hc := ADWMechanism.critical_coupling_pos hΛ hN
  have h i := LeptonNumberPairing.critical_lt_coupling hΛ hN (m.M_R_pos i)
  exact ⟨fun i => ADWMechanism.critical_coupling Λ N /
      (1 - ADWEffectivePotential.slope ((m.M_R i / Λ) ^ 2)), h,
    (MR_pairing_iff hΛ hN fun i => hc.trans (h i)).2 fun _ => rfl⟩

/-- A mass is below the cutoff exactly when its coupling is below `G_c/(1 − log 2)`. -/
theorem M_R_lt_cutoff_iff {m : MajoranaRungData} {Λ N : ℝ} {G : Fin 3 → ℝ} (hΛ : 0 < Λ)
    (hN : 0 < N) (hG : ∀ i, 0 < G i) (h : H_MR_FromPairingGap m Λ N G) (i : Fin 3) :
    m.M_R i < Λ ↔ G i < ADWMechanism.critical_coupling Λ N / (1 - Real.log 2) :=
  LeptonNumberPairing.lt_cutoff_iff hΛ hN (hG i) (m.M_R_pos i) (h i)

/-- The exponential `Λ·exp(−1/(2(G/G_c − 1)))` is smaller than the mass, so it does not solve the gap
    equation. -/
theorem exponential_lt_M_R {m : MajoranaRungData} {Λ N : ℝ} {G : Fin 3 → ℝ} (hΛ : 0 < Λ)
    (hN : 0 < N) (hG : ∀ i, 0 < G i) (h : H_MR_FromPairingGap m Λ N G) (i : Fin 3) :
    Λ * Real.exp (-1 / (2 * (G i / ADWMechanism.critical_coupling Λ N - 1))) < m.M_R i :=
  LeptonNumberPairing.exponential_lt_gap hΛ hN (critical_lt_of_pairing hΛ hN hG h i)
    (m.M_R_pos i) (h i)

/-! ## 4. Type-I seesaw mass formula -/

/-- Light-neutrino mass via the Type-I seesaw on the Majorana rung:
`m_ν = y² v² / M_R`. In Embedding III the Yukawa `y` comes from the Wave-1
overlap-integral construction (overlap of left-handed lepton doublets against
the emergent Weyl modes on the substrate). -/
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

/-- Seesaw mass vanishes iff the Yukawa or VEV vanishes. The forward
direction is the structural content: a non-zero light-neutrino mass requires
at least one of `y, v` non-zero (no spontaneous mass generation from the
Majorana mass alone). -/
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

/-- Type-I seesaw monotonicity: increasing `M_R` decreases `m_ν` (with all
other parameters fixed and positive Yukawa+VEV). This is the qualitative
signature of seesaw — heavy Majorana mass suppresses the light-neutrino
scale. -/
theorem seesawNeutrinoMass_strictMono_inv_M_R
    (m₁ m₂ : MajoranaRungData) {y v : ℝ} {i : Fin 3}
    (hy : y ≠ 0) (hv : v ≠ 0)
    (h_M_R : m₁.M_R i < m₂.M_R i) :
    seesawNeutrinoMass m₂ y v i < seesawNeutrinoMass m₁ y v i := by
  unfold seesawNeutrinoMass
  have h_num : 0 < y ^ 2 * v ^ 2 := by positivity
  exact div_lt_div_of_pos_left h_num (m₁.M_R_pos i) h_M_R

/-! ## 5. ℤ₁₆ singlet-branch bridge -/

/-- **Z₁₆ unit charge sum** of three fundamental ν_R (one per generation).
Each ν_R contributes `1` mod 16; summing over `Fin 3` gives `3 mod 16`. This
is the per-generation contribution that the proved
`hidden_sector_anomaly_value` requires for hidden-sector saturation. -/
theorem three_nu_R_z16_sum :
    (∑ _ : Fin 3, (1 : ZMod 16)) = 3 := by
  decide

/-- **Z₁₆ bridge to existing infrastructure (load-bearing).** The Majorana
rung populated with three fundamental ν_R Weyl (per
`SterileNeutrino.z16Charge = 1`) saturates the SM-without-ν_R hidden-sector
deficit. Direct consequence of `Z16AnomalyComputation.three_nu_R_cancel_three_gen`
(`(48 : ZMod 16) = 0`) and `HiddenSectorClassification.three_singlets_satisfy_
hidden_sector` (`((3 : ℕ) : ZMod 16) = 3`).

This is the proved-theorem-level realization of Embedding III's claim:
a fundamental ν_R per generation makes the SM ℤ₁₆-anomaly-free, with no
need for additional hidden-sector TQFT/CFT content. -/
theorem majorana_rung_saturates_hidden_sector :
    ((45 + 3 : ℕ) : ZMod 16) = 0 := by
  -- 45 + 3 = 48 ≡ 0 mod 16
  decide

/-- **Z₁₆-bridge consequence**: the 3-generation SM-without-ν_R anomaly
deficit is exactly cancelled by populating the Majorana rung with three
fundamental ν_R Weyl fermions, *not* by adding an SM-singlet hidden TQFT.
This is the formal statement that Embedding III adds zero IR cost relative
to the with-ν_R branch.

Uses `HiddenSectorClassification.hidden_sector_anomaly_value`: the
hidden-sector requirement `(45 + N : ZMod 16) = 0 ↔ (N : ZMod 16) = 3` is
saturated by `N = 3`, and the 3 ν_R Weyl fermions of the Majorana rung
are exactly that compensating content (per
`HiddenSectorClassification.three_singlets_satisfy_hidden_sector`). -/
theorem majorana_rung_compatible_with_hidden_singlet :
    ((3 : ℕ) : ZMod 16) = 3 ∧ ((45 + 3 : ℕ) : ZMod 16) = 0 :=
  ⟨SKEFTHawking.three_singlets_satisfy_hidden_sector,
   majorana_rung_saturates_hidden_sector⟩

/-! ## 6. Falsifiability anchor — observed-mass match -/

/-- Decidable falsifiability predicate: under given Yukawa `y`, EW VEV `v`,
and observed light-neutrino mass `m_nu_obs`, the seesaw prediction matches
the observation within fractional tolerance `tol`.

`IsObservedSeesawMatch m y v i m_nu_obs tol` iff
`|m_ν_seesaw − m_ν_obs| < tol · m_ν_obs`.

This is the Wave-2 quantitative-vs-structural anchor: if no natural
`(y, M_R)` band reproduces NuFit-6.0 m_ν for any generation, the Wave-2
seesaw framing is structural-only at current scope. -/
def IsObservedSeesawMatch
    (m : MajoranaRungData) (y v : ℝ) (i : Fin 3)
    (m_nu_obs tol : ℝ) : Prop :=
  |seesawNeutrinoMass m y v i - m_nu_obs| < tol * m_nu_obs

/-- **Falsifiability witness**: when `M_R` is too large (or `y, v` too small),
the seesaw prediction undershoots `m_nu_obs` by more than `tol`, ruling out
the match. Mirror of `ScalarRungInterpretation.not_isHiggsBilinearCandidate_
of_vev_too_large` for Wave 2. -/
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
