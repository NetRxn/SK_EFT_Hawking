import SKEFTHawking.Basic
import SKEFTHawking.MajoranaRung
import SKEFTHawking.MajoranaRungDecoupling
import SKEFTHawking.Z16AnomalyComputation
import SKEFTHawking.HiddenSectorClassification
import Mathlib

/-!
# Symmetric mass generation and the right-handed neutrinos

## Overview

Symmetric mass generation (SMG) gaps fermions by interactions while the symmetry stays unbroken and no
fermion bilinear condenses. **An SMG gap is therefore not a Majorana mass.** The Majorana bilinear carries
lepton number of magnitude two and is odd under the generator of `ℤ₄`, so its expectation value is zero in
every state that keeps one of these symmetries (`LeptonNumberPairing.expectation_eq_zero`,
`LeptonNumberPairing.expectation_eq_zero_of_odd`). The light-neutrino operator `(LH)²` also has lepton
number two and is odd under `ℤ₄`, whose charge `5(B−L) − 4Y` is `−10` for it. This last statement is not
proved in Lean. The seesaw formula `m_ν = y²v²/M_R` does not apply with `M_R` replaced by an SMG gap. Light
Majorana neutrinos need a breaking of the symmetry from another source.

**The three right-handed neutrinos cannot have such a gap alone.** Their `ℤ₁₆` class is `3`, and a gapped
phase that keeps `ℤ₄` must carry the same class. It is odd (`three_right_handed_class_odd`), and a
symmetric topological field theory has an even class (Cordova and Ohmori, arXiv:1912.13069). If the phase
keeps `U(1)` of `B−L`, the cubic anomaly of the three neutrinos also excludes a gap. Such a gap therefore
needs further fermions.

This module bounds the scale of such a gap. It does not derive a neutrino mass.

Lattice anchor: Hasenfratz–Witzel SU(3) N_f = 8 lattice studies
(arXiv:2412.10322 + arXiv:2511.22678 EPS-HEP2025) demonstrate a
strong-coupling SMG fixed point in the continuum limit. Razamat–Tong
(PRX 11 011063, 2021) describe strong dynamics that would gap chiral
fermions without breaking the symmetry. Catterall (SciPost Phys. 16 108, 2024)
reaches Pati–Salam structure from Kähler–Dirac on lattice via SMG
mirror decoupling — the lattice manifestation of the same ℤ₁₆
classification used in Embedding III.

The hypotheses are:

  - `H_SubstrateNearSMGFixedPoint s Λ_SMG`: the ratio `Λ_SMG/Λ_UV` lies between `10⁻¹⁰` and `10⁻⁴`.
  - `H_GapFromSMG gap Λ_SMG`: the gap of each generation is positive and at most `Λ_SMG`.

## Open hypotheses (post-deep-research, 2026-04-27)

The Wave 4 deep-research return at
`Lit-Search/Phase-5z/Phase 5z Wave 4 — SMG Substrate Phase Diagram.md`
(verdict 2026-04-27) reports **OPEN-AT-LITERATURE-FRONTIER on all three
sub-questions, with a literature-attested negative tilt** from
Vladimirov–Diakonov's own mean-field (PRD 86 104019, 2012) which finds
chiral-SSB and trivially-gapped phases but no SMG phase in the
published 2-parameter slice. Consequently:

- **OPEN-W4-1**: substrate sits in HW SMG window. Closure needs (i)
  lattice MC of the V&D 8-coupling action, (ii) FRG analysis of the
  full coupling space, (iii) Razamat–Tong-style anomaly compatibility
  for emergent (vs background) Lorentz Spin(4).
- **OPEN-W4-2**: per-generation `c_i` coefficients. Closure needs
  Catterall mirror-decoupling geometry computed for ADW substrate (4D
  decoupling is conjectural; rigorous only in 2D via Fidkowski-Kitaev).
- **OPEN-W4-3**: Catterall–Pati–Salam structure on ADW substrate
  (lattice MC verification).

**Quantitative parameter band correction (deep research §2):** the
dimensionless ratio `c_SMG = Λ_SMG / Λ_UV` is bounded by the
NJL-derived envelope `[10⁻¹², 10⁻³]` (broad) or the seesaw-restricted
band `[10⁻¹⁰, 10⁻⁴]` (requires fine-tuning of (λ_i) of order 10–30%
per deep research §2.3). The Hasenfratz–Witzel lattice ratio
`Λ_D / a⁻¹ ≈ 0.13` is in lattice units, NOT the physical `Λ_SMG / Λ_UV`
ratio for a substrate at Planck-scale UV cutoff. This module uses the
seesaw-restricted band with `Λ_UV = M_Pl ≈ 10¹⁹` GeV.

## References

- Hasenfratz & Witzel, arXiv:2412.10322 (2024);
  arXiv:2511.22678 (2025, EPS-HEP2025) — SU(3) N_f=8 SMG continuum-limit.
- Razamat & Tong, PRX 11 011063 (2021) — strong dynamics that would gap
  chiral fermions without breaking the symmetry.
- Catterall, SciPost Phys. 16 108 (2024) — Kähler–Dirac → Pati–Salam.
- Wan & Wang, arXiv:2512.25038 (2025) — K-gauge TQFT anomaly tables.
- Phase 5z Wave 4 roadmap §"Track B continued — SMG Alternative for the
  Majorana Rung", `docs/roadmaps/Phase5z_Roadmap.md`.
-/

noncomputable section

open Real

namespace SKEFTHawking.MajoranaRungSMG

/-! ## 1. SMG-substrate data carrier

Packs the four substrate parameters needed for the Hasenfratz–Witzel
mapping `Λ_SMG = c_SMG · Λ_UV`. The dimensionless coefficient `c_SMG`
is structurally bounded in `(0, 1]` (a confining gap cannot exceed the
UV cutoff); the HW lattice band tightens this to `[0.1, 1.0]`.
-/

/-- Substrate parameters for the SMG-window mapping.
- `Λ_UV` — substrate UV cutoff [natural units].
- `Λ_UV_pos` — `0 < Λ_UV`.
- `c_SMG` — dimensionless ratio `Λ_SMG / Λ_UV`.
- `c_SMG_pos` — `0 < c_SMG`.
- `c_SMG_le_one` — `c_SMG ≤ 1` (gap cannot exceed UV cutoff). -/
structure SMGSubstrateData where
  Λ_UV : ℝ
  Λ_UV_pos : 0 < Λ_UV
  c_SMG : ℝ
  c_SMG_pos : 0 < c_SMG
  c_SMG_le_one : c_SMG ≤ 1

/-! ## 2. H_SubstrateNearSMGFixedPoint — tracked hypothesis

Substrate sits in the Hasenfratz–Witzel SMG window with a definite gap
scale `Λ_SMG > 0`. Non-vacuous: requires the HW lattice band
`0.1 ≤ c_SMG ≤ 1.0` AND `Λ_SMG = c_SMG · Λ_UV`.
-/

/-- **WAVE4-OPEN-1**: tracked hypothesis that the substrate parameters
sit in the seesaw-restricted SMG window AND `Λ_SMG = c_SMG · Λ_UV`.
The dimensionless ratio `c_SMG = Λ_SMG / Λ_UV` is bounded above and
below by the **NJL-derived seesaw-restricted band**
`c_SMG ∈ [10⁻¹⁰, 10⁻⁴]` per the Wave 4 deep-research return
(`Lit-Search/Phase-5z/Phase 5z Wave 4 — SMG Substrate Phase Diagram.md`
§2.2–2.3, verdict 2026-04-27). The original lattice-units anchor
`c_SMG ≈ 0.13` from Hasenfratz–Witzel is the ratio `Λ_D / a⁻¹` in
lattice units, NOT the physical ratio `Λ_SMG / Λ_UV` for a substrate
with `Λ_UV ≈ M_Pl ≈ 10¹⁹` GeV. After the project-internal
Fierz-translation of HW's `g²_GF ≳ 25` onto the V&D 8-coupling NJL
scaling (deep research §1.3 + §2.2), the physical `c_SMG` band lands
in `[10⁻¹⁰, 10⁻⁴]` for the seesaw-restricted regime
(M_R ∈ [10⁹, 10¹⁵] GeV at Λ_UV ≈ M_Pl), with broader scaling envelope
`[10⁻¹², 10⁻³]` at unrestricted `g_eff − g_c`. The lower band 10⁻¹⁰
corresponds to seesaw-band M_R lower edge; upper 10⁻⁴ to upper edge.

**Status (2026-04-27 deep-research verdict):** OPEN-AT-LITERATURE-FRONTIER.
The hypothesis carries three flagged risk axes (Wave 4 deep research §7):
- (R1) Fierz-rearrangement of HW's g²_GF onto V&D's (g_1, g_2, g_3) is
  project-internal; ±50% on threshold.
- (R4) ADW emergent Lorentz SO(4) vs Razamat–Tong background Spin(4)
  anomaly-matching is unaddressed in literature.
- (R10) Catterall 4D mirror decoupling is conjectural (rigorous only in
  2D via Fidkowski–Kitaev). -/
def H_SubstrateNearSMGFixedPoint (s : SMGSubstrateData) (Λ_SMG : ℝ) : Prop :=
  (1.0e-10 : ℝ) ≤ s.c_SMG ∧ s.c_SMG ≤ (1.0e-4 : ℝ) ∧
    Λ_SMG = s.c_SMG * s.Λ_UV

/-- Non-vacuity witness for `H_SubstrateNearSMGFixedPoint`: the
NJL-band fiducial `c_SMG = 10⁻⁷` (geometric mid-band of
[10⁻¹⁰, 10⁻⁴]) admits the canonical assignment.
Concretely: `c_SMG = 1.0e-7`, `Λ_UV = 1`, `Λ_SMG = 1.0e-7`. -/
theorem H_SubstrateNearSMGFixedPoint_consistent :
    ∃ (s : SMGSubstrateData) (Λ_SMG : ℝ),
      H_SubstrateNearSMGFixedPoint s Λ_SMG := by
  refine ⟨⟨1, one_pos, 1.0e-7, by norm_num, by norm_num⟩, 1.0e-7, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num

/-! ## 3. The gap of each generation -/

/-- Each generation of right-handed neutrinos has a symmetric gap, a fraction of the SMG scale. The gaps are
    not Majorana masses. Three right-handed neutrinos have `ℤ₁₆` class `3`, so a phase that gaps only them
    and keeps `ℤ₄` would need a symmetric topological sector of odd class, which is excluded
    (arXiv:1912.13069). The hypothesis therefore needs further fermions or a broken symmetry. -/
def H_GapFromSMG (gap : Fin 3 → ℝ) (Λ_SMG : ℝ) : Prop :=
  ∀ i : Fin 3, ∃ c_i : ℝ, 0 < c_i ∧ c_i ≤ 1 ∧ gap i = c_i * Λ_SMG

/-- The `ℤ₁₆` class of three right-handed neutrinos is odd. -/
theorem three_right_handed_class_odd : ¬ Even (3 : ZMod 16) := by
  unfold Even
  decide

/-! ## 6. Quantitative anchor — Λ_SMG in the seesaw band

Under the **NJL-derived seesaw-restricted band**
`c_SMG ∈ [10⁻¹⁰, 10⁻⁴]` AND substrate UV cutoff at the **Planck scale**
`Λ_UV = M_Pl ≈ 10¹⁹` GeV, the predicted `Λ_SMG` lies in the Type-I
seesaw band `[10⁹, 10¹⁵]` GeV. This is the deep-research-corrected
formulation per `Lit-Search/Phase-5z/Phase 5z Wave 4 — SMG Substrate
Phase Diagram.md` §2.3 (verdict 2026-04-27): the most natural substrate
UV cutoff is `M_Pl`, and the dimensionless `c_SMG` band is the
NJL-scaling-derived envelope, not the lattice-units `Λ_D / a⁻¹`
ratio reported by Hasenfratz–Witzel directly.
-/

/-- **Quantitative anchor (norm_num-backed)**: under the NJL-derived
seesaw-restricted band `c_SMG ∈ [10⁻¹⁰, 10⁻⁴]` AND `Λ_UV = M_Pl`
(10¹⁹ GeV, the natural substrate UV cutoff), `Λ_SMG` lands in the
Type-I seesaw band `[10⁹, 10¹⁵]` GeV exactly. Per Wave 4 deep research
§2.3. -/
theorem smg_window_predicts_Λ_SMG_in_seesaw_band
    (s : SMGSubstrateData) (Λ_SMG : ℝ)
    (h_smg : H_SubstrateNearSMGFixedPoint s Λ_SMG)
    (h_uv_planck : s.Λ_UV = (1.0e19 : ℝ)) :
    (1.0e9 : ℝ) ≤ Λ_SMG ∧ Λ_SMG ≤ 1.0e15 := by
  obtain ⟨h_lower, h_upper, h_eq⟩ := h_smg
  rw [h_eq, h_uv_planck]
  refine ⟨?_, ?_⟩
  · -- 1e-10 · 1e19 = 1e9 ≤ c_SMG · 1e19 since c_SMG ≥ 1e-10
    have h1 : (1.0e-10 : ℝ) * (1.0e19 : ℝ) ≤ s.c_SMG * (1.0e19 : ℝ) :=
      mul_le_mul_of_nonneg_right h_lower (by norm_num)
    linarith [h1]
  · -- c_SMG · 1e19 ≤ 1e-4 · 1e19 = 1e15 since c_SMG ≤ 1e-4
    have h2 : s.c_SMG * (1.0e19 : ℝ) ≤ (1.0e-4 : ℝ) * (1.0e19 : ℝ) :=
      mul_le_mul_of_nonneg_right h_upper (by norm_num)
    linarith [h2]

/-- **Out-of-band falsifier**: at `Λ_UV = M_Pl`, a `Λ_SMG` strictly
below the seesaw lower edge `10⁹` GeV — under the NJL-band `c_SMG ≥
10⁻¹⁰` — is impossible. Hence any substrate with `Λ_SMG < 10⁹` GeV at
Planck-scale UV cutoff must violate the band hypothesis (i.e., the
substrate is **not** in the seesaw-restricted SMG window). -/
theorem Λ_SMG_below_seesaw_at_Planck_UV_falsifies_NJL_band
    (s : SMGSubstrateData) (Λ_SMG : ℝ)
    (h_smg : H_SubstrateNearSMGFixedPoint s Λ_SMG)
    (h_uv_planck : s.Λ_UV = (1.0e19 : ℝ))
    (h_low : Λ_SMG < 1.0e9) :
    False := by
  have ⟨h_band_low, _⟩ := smg_window_predicts_Λ_SMG_in_seesaw_band s Λ_SMG h_smg h_uv_planck
  linarith

/-! ## 7. What the gap hypothesis says -/

/-- **The hypothesis is a bound.** For a positive scale it says that each gap is positive and at most the
    scale. -/
theorem gapFromSMG_iff {gap : Fin 3 → ℝ} {Λ_SMG : ℝ} (hΛ : 0 < Λ_SMG) :
    H_GapFromSMG gap Λ_SMG ↔ ∀ i, 0 < gap i ∧ gap i ≤ Λ_SMG := by
  refine forall_congr' fun i => ⟨?_, fun h => ?_⟩
  · rintro ⟨c, hc, hc1, h⟩
    rw [h]
    exact ⟨mul_pos hc hΛ, mul_le_of_le_one_left hΛ.le hc1⟩
  · exact ⟨gap i / Λ_SMG, div_pos h.1 hΛ, (div_le_one hΛ).2 h.2, by field_simp⟩

/-- With a Planck-scale cutoff and the assumed band, every gap is at most `10¹⁵` GeV. -/
theorem smg_gap_le_under_full_hypothesis
    (s : SMGSubstrateData) (gap : Fin 3 → ℝ) (Λ_SMG : ℝ)
    (h_window : H_SubstrateNearSMGFixedPoint s Λ_SMG) (h_smg : H_GapFromSMG gap Λ_SMG)
    (h_uv_planck : s.Λ_UV = (1.0e19 : ℝ)) (i : Fin 3) : gap i ≤ 1.0e15 := by
  obtain ⟨h1, h2⟩ := smg_window_predicts_Λ_SMG_in_seesaw_band s Λ_SMG h_window h_uv_planck
  exact ((gapFromSMG_iff (lt_of_lt_of_le (by norm_num) h1)).1 h_smg i).2.trans h2

/-! ## 8. Which decoupling bound applies -/

/-- By definition, the bound of dimension five includes lepton-number violation, so it fails for `G_LV = 0`.
    The bound of dimension six holds for a zero amplitude difference. -/
theorem smg_regime_selects_dim6_excludes_dim5
    (s : MajoranaRungDecoupling.SubstrateData) :
    MajoranaRungDecoupling.H_DecouplingBoundDim6 (fun _ => 0) s ∧
    (∀ amp_diff : ℝ → ℝ,
      ¬ MajoranaRungDecoupling.H_DecouplingBoundDim5_LNV amp_diff s 0) :=
  ⟨MajoranaRungDecoupling.H_DecouplingBoundDim6_consistent s, fun _ h => h.1 rfl⟩

end SKEFTHawking.MajoranaRungSMG
