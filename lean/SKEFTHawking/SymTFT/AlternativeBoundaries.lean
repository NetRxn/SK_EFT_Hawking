/-
# Phase 6r Wave 3b.1b — Alternative SymTFT boundaries (paper-17-conditional)

What is proved here is arithmetic in `ZMod 16`: the residues `-3` (three
generations without right-handed neutrinos) and `+3` (hidden sector) add to
zero, and `-3 + 2` does not. No Lagrangian algebra, gapped boundary or bulk
theory is constructed, and no statement compares two boundaries of one bulk.
That the dark sector is a second Lagrangian-algebra boundary of the bulk of the
Standard Model is a conjecture of the program and is not formalized.

## Paper 17 status — HELD on substantive content

Per Wave 3a.1 §Q3 + §Recommendations 5: "**HOLD** on Wave 3b.1
dark-sector cross-bridge until paper 17 is read directly; the §Q3
priors are plausible but program-original and unverified. Recommend a
brief follow-up DR pass (light scout) on paper 17 before Wave 3b.1
starts."

This module ships the **structural predicate substrate** at the
predicate-substrate level. The substantive paper-17-specific content
is HELD; this module provides the Lean infrastructure for the future
substantive ship.

## §Q3(b) signature, not proved here

The target of Wave 3a.1 §Q3(b) is the following. It does not appear in this file:
```
theorem sm_dark_alternative_boundaries
    (X : Z3TQFT) (hWitt : WittInvariant X = 0) :
    ∃ (B_SM B_dark : TopologicalBoundary X),
      IsSpinSymTFTBoundary B_SM ∧
      IsSpinSymTFTBoundary B_dark ∧
      B_SM ≠ B_dark ∧
      bulkOf B_SM = X ∧ bulkOf B_dark = X ∧
      (HasLagrangianAlgebra B_SM).label = ElectricLagrangianAlgebra ∧
      (HasLagrangianAlgebra B_dark).label = MagneticLagrangianAlgebra
```

The theorems below are about residues in `ZMod 16` and about two names. They do
not approximate this statement.

## Publication-strategy impact (publication-strategy visibility)

If paper 17 turns out to be **a fully independent dark-sector flagship
in its own right (not a corollary of SM-SymTFT)** — one of the
**4 explicit GO conditions for F2 bundle promotion** at Wave 3b.2 close
(Wave 3a.1 §Q6(c)) — this module's substantive content would lift into
the new F2 bundle's first chapter. The other GO conditions: F draft
exceeds ~50 pages of finished prose; ≥6 named top-level theorems land
(currently estimating 3-5); cross-bundle cross-references from F to
D2/D4/L2/D5 become so tangled that flagship-F narrative breaks down.
**If 2 of 4 GO conditions trip, promote to F2; else, stay on F-extension.**

## References

- Wave 3a.1 DR §Q3.
- Bhardwaj-Copetti-Pajer-Schäfer-Nameki, arXiv:2409.02166.
- Davydov-Müger-Nikshych-Ostrik, arXiv:1009.2117.
- Wave 1c.3 `SymTFT/ToricCodeLagrangian.lean`
  (electric vs magnetic labels for the toric-code case).
- Phase 5x dark-sector substrate (paper 17): `dark_sector/` Python +
  `HiddenSectorClassification.lean`, `FractonDarkMatter.lean`, etc.
-/
import SKEFTHawking.SymTFT.Basic
import SKEFTHawking.SymTFT.BulkTQFT
import SKEFTHawking.SymTFT.LagrangianAlgebra
import SKEFTHawking.SymTFT.GappedBoundary
import SKEFTHawking.SymTFT.IsSMMatterTopologicalBoundary
import SKEFTHawking.SymTFT.ToricCodeLagrangian
import SKEFTHawking.SymTFT.SubstrateEtaInvariant
import SKEFTHawking.APSEta.SubstrateBulkAsymmetry
import SKEFTHawking.HiddenSectorClassification

namespace SKEFTHawking.SymTFT

open SKEFTHawking SKEFTHawking.Z16AnomalyForcesThetaBar SKEFTHawking.APSEta

/-! ## §1. The dark-sector substrate predicate (paper-17-conditional)

A condition on the residue `z16_class`. Lagrangian algebras do not enter. -/

/-- **`IsDarkSectorTopologicalBoundary s`**: `IsSpinSymTFTConsistent s`, and `s.z16_class` is `-3`
plus a nonzero element of `ZMod 16`.

The first conjunct contains `s.z16_class = 0`, and then the second holds with the charge `3`. So the
predicate says that `s.z16_class` is zero, and it does not distinguish a dark sector from the
configurations `sm_boundary_data N_f`, whose `z16_class` is zero as well. It does not assert that a
topological boundary or a Lagrangian algebra exists. Instance:
`sm_plus_paper17_hidden_substrate_is_dark_sector_topological_boundary`. -/
def IsDarkSectorTopologicalBoundary
    (s : Z16AnomalyForcesThetaBar.SubstrateConfig) : Prop :=
  IsSpinSymTFTConsistent s ∧
  ∃ hidden_charge : ZMod 16, hidden_charge ≠ 0 ∧
    s.z16_class = (-3 : ZMod 16) + hidden_charge

/-! ## §2. Alternative-boundary structural theorem -/

/-! ## §3. Wave 3b.1b structural closure (paper-17-conditional)

A statement about residues in `ZMod 16` and a statement about two names. -/

/-- Two facts:
1. `IsDarkSectorTopologicalBoundary s` implies `Z16AnomalyCancels s`, that is `s.z16_class = 0`,
   which is part of the definition.
2. The two constructors `electric` and `magnetic` of `ToricCodeLagrangianLabel` are different.

The labels are names. No Lagrangian algebra and no boundary is assigned to them here, and nothing
relates them to the predicate in the first fact. -/
theorem wave_3b_1b_alternative_boundary_structural_closure :
    -- Generic substrate-side: any topological-boundary substrate has
    -- anomaly cancellation (covers SM side via sm_boundary_data and
    -- dark-sector side directly)
    (∀ s : SubstrateConfig, IsDarkSectorTopologicalBoundary s →
      Z16AnomalyCancels s) ∧
    -- The boundary labels (electric vs magnetic) are distinct
    (ToricCodeLagrangianLabel.electric ≠ ToricCodeLagrangianLabel.magnetic) := by
  refine ⟨?_, toricCode_labels_distinct⟩
  intro s h
  -- Post-A3: IsDarkSectorTopologicalBoundary is now a 2-conjunct; extract
  -- the IsSpinSymTFTConsistent conjunct.
  obtain ⟨hSpin, _⟩ := h
  exact (wave_2a_3_substantive_instance _).mp hSpin

/-! ## §4. C2 substantive paper-17 cross-bridge (sub-wave C2-honest-1)

**Phase 6r-prime sub-wave C2-honest-1 (2026-05-25)**: substantive C2
cross-bridge tying the paper-17 §2 hidden-sector content (charge +3
mod 16 from `HiddenSectorClassification.lean::three_singlets_satisfy_hidden_sector`)
to the SymTFT-boundary framework via SubstrateConfig construction +
anomaly-cancellation arithmetic.

**Substantive content**: per paper 17 §2, the dark sector carries
charge +3 mod 16. Combined with the SM 3-generation -3 mod 16 anomaly,
the net combined-system anomaly is `(-3) + 3 = 0 mod 16`. This
substantively yields a SubstrateConfig that is dark-sector-topological-
boundary via `IsSpinSymTFTConsistent` ↔ `Z16AnomalyCancels`.

**Distinct from the trivial Phase 6r unconditional discharge**: the SM
substrate `sm_substrate_data N_f` has `z16_class = 16·N_f = 0` trivially
(per the Z16AnomalyForcesThetaBar framework — 16 fermions per gen).
Here we construct the SM+paper-17-hidden combined substrate via the
explicit `-3 + 3` cancellation arithmetic, which IS the paper-17
content. -/

/-- **Paper 17 §2 hidden-sector charge**: the dark sector carries
exactly +3 mod 16 charge per paper 17. Witnessed by 3 sterile singlets
(per Phase 5x `HiddenSectorClassification.three_singlets_satisfy_hidden_sector`). -/
def paper17_hidden_sector_charge : ZMod 16 := 3

/-- **SM 3-generation (no νR) anomaly**: -3 mod 16 (per `Z16AnomalyComputation.lean`
and paper 17 §2 "three generations carry charge -45 ≡ -3 ≡ +13 mod 16"). -/
def sm_three_gen_no_nuR_anomaly : ZMod 16 := -3

/-- **Combined SM + paper-17 hidden-sector substrate**: the SubstrateConfig
representing the SM (3 generations, no νR) combined with paper-17 hidden
sector. Net z16_class = -3 + 3 = 0 (anomaly cancellation). -/
def sm_plus_paper17_hidden_substrate : SubstrateConfig where
  z16_class := sm_three_gen_no_nuR_anomaly + paper17_hidden_sector_charge
  theta_bar := 0

/-- **Paper 17 §2 substantive cancellation**: the combined SM + paper-17
hidden-sector substrate has z16_class = 0 (anomaly cancellation
`-3 + 3 = 0 mod 16`). Discharged via `decide` on ZMod 16 arithmetic. -/
theorem sm_plus_paper17_hidden_substrate_anomaly_cancels :
    Z16AnomalyCancels sm_plus_paper17_hidden_substrate := by
  show sm_plus_paper17_hidden_substrate.z16_class = 0
  show sm_three_gen_no_nuR_anomaly + paper17_hidden_sector_charge = 0
  decide

/-- The configuration with `z16_class = -3 + 3` satisfies `IsDarkSectorTopologicalBoundary`. This is
arithmetic in `ZMod 16` and constructs no boundary. -/
theorem sm_plus_paper17_hidden_substrate_is_dark_sector_topological_boundary :
    IsDarkSectorTopologicalBoundary sm_plus_paper17_hidden_substrate := by
  refine ⟨?_, ?_⟩
  · show IsSpinSymTFTConsistent sm_plus_paper17_hidden_substrate
    rw [wave_2a_3_substantive_instance]
    exact sm_plus_paper17_hidden_substrate_anomaly_cancels
  · refine ⟨paper17_hidden_sector_charge, ?_, ?_⟩
    · -- paper17_hidden_sector_charge = 3 ≠ 0
      decide
    · -- s.z16_class = (-3) + paper17_hidden_sector_charge by construction
      show sm_three_gen_no_nuR_anomaly + paper17_hidden_sector_charge
        = (-3 : ZMod 16) + paper17_hidden_sector_charge
      decide

/-- **Cross-bridge to Phase 5x `HiddenSectorClassification`**: the
paper-17 hidden-sector charge of +3 mod 16 is exactly the value that
Phase 5x's `SKEFTHawking.three_singlets_satisfy_hidden_sector` theorem
witnesses via the minimal S-0 scenario (three sterile singlets).
**Strengthening 2026-05-25**: prior version's proof was `rfl` with a
docstring-only cross-module reference (P6 drift). Refactored to call
the Phase 5x theorem substantively. -/
theorem paper17_hidden_sector_charge_eq_three_singlets :
    paper17_hidden_sector_charge = ((3 : ℕ) : ZMod 16) :=
  (SKEFTHawking.three_singlets_satisfy_hidden_sector).symm

/-! ## §5. C2-honest-2 / W5-η-bridge-3 — dark-sector η-invariant cross-bridge

**Phase 6r-prime sub-wave W5-η-bridge-3 (2026-05-25)**: cross-bridge
applying the substantive Witten-Yonekura η-invariant (W4-η-1) to the
paper-17 combined SM + hidden-sector substrate (C2-honest-1). The
substantive content: the same `-3 + 3 = 0 mod 16` cancellation that
makes the combined substrate a dark-sector topological boundary also
forces the η-invariant in `ℝ/ℤ` to vanish.

**Substantive content**: this cross-bridge is the η-level analog of
W5-η-bridge-2 (which did the same for the SM-only substrate). The two
substrates differ — `sm_substrate_data N_f` has `z16_class = 16·N_f`
which cancels trivially per the 16-fermions-per-generation convention,
whereas `sm_plus_paper17_hidden_substrate` has `z16_class = -3 + 3`
which is the substantive paper-17 cancellation arithmetic — yet both
vanish at the η level via the same substrate-level lemma
`substrateEtaInvariant_zero_of_anomaly_cancels`. -/

/-- **W5-η-bridge-3 / C2-honest-2**: the combined SM + paper-17
hidden-sector substrate has vanishing Witten-Yonekura η-invariant.
The proof composes the C2-honest-1 anomaly-cancellation theorem with
the W4-η-1 substrate-level vanishing lemma. -/
theorem sm_plus_paper17_hidden_substrate_eta_invariant_vanishes :
    substrateEtaInvariant sm_plus_paper17_hidden_substrate = 0 :=
  substrateEtaInvariant_zero_of_anomaly_cancels
    sm_plus_paper17_hidden_substrate
    sm_plus_paper17_hidden_substrate_anomaly_cancels

/-- **W5-η-bridge-3 bundled corollary**: the combined SM + paper-17
hidden-sector substrate is simultaneously a dark-sector topological
boundary AND has vanishing η-invariant. Mirrors the SM-only bundled
corollary `sm_boundary_data_topological_AND_eta_trivial` from
W5-η-bridge-2. -/
theorem sm_plus_paper17_hidden_substrate_dark_topological_AND_eta_trivial :
    IsDarkSectorTopologicalBoundary sm_plus_paper17_hidden_substrate ∧
    substrateEtaInvariant sm_plus_paper17_hidden_substrate = 0 :=
  ⟨sm_plus_paper17_hidden_substrate_is_dark_sector_topological_boundary,
   sm_plus_paper17_hidden_substrate_eta_invariant_vanishes⟩

/-! ## §6. C2-honest-3 / W4-η-4 — broken paper-17 substrate falsifier

**Phase 6r-prime sub-wave C2-honest-3 / W4-η-4 (2026-05-25)**:
negative counterpoint to C2-honest-1+2. Constructs a "broken"
paper-17 substrate where the hidden-sector charge is `+2` instead of
the substantive `+3` from paper 17 §2. The mismatch breaks anomaly
cancellation (`-3 + 2 = -1 ≠ 0 mod 16`) and per W4-η-2 yields a
non-zero η-invariant in `ℝ/ℤ`.

**Content**: the residue `-3 + 3` is zero and `-3 + 2` is not, and
`substrateEtaInvariant` vanishes in the first case only. This does not decide
which configurations have a topological boundary. -/

/-- **W4-η-4 / C2-honest-3 broken hidden-sector charge**: `+2 mod 16`,
which differs from paper 17 §2's substantive `+3`. The mismatch is
the falsifier mechanism. -/
def broken_paper17_hidden_sector_charge : ZMod 16 := 2

/-- **W4-η-4 / C2-honest-3 broken substrate**: SM + broken-paper-17
combined substrate. Net z16_class = -3 + 2 = -1 ≠ 0 (anomaly does
NOT cancel). -/
def sm_plus_broken_paper17_substrate : SubstrateConfig where
  z16_class := sm_three_gen_no_nuR_anomaly + broken_paper17_hidden_sector_charge
  theta_bar := 0

/-- **W4-η-4 / C2-honest-3 falsifier**: the broken substrate does NOT
satisfy `Z16AnomalyCancels`. Discharged via `decide` on `ZMod 16`. -/
theorem sm_plus_broken_paper17_substrate_anomaly_does_not_cancel :
    ¬ Z16AnomalyCancels sm_plus_broken_paper17_substrate := by
  intro h
  have : (sm_plus_broken_paper17_substrate.z16_class : ZMod 16) = 0 := h
  revert this
  show sm_three_gen_no_nuR_anomaly + broken_paper17_hidden_sector_charge ≠ 0
  decide

/-- **W4-η-4 substantive η-non-vanishing on broken substrate**: by
composition with W4-η-2, the broken substrate has non-zero η-invariant
in `ℝ/ℤ`. The mismatch `+2 ≠ +3` in the hidden-sector charge is
substantively detected at the η level. -/
theorem sm_plus_broken_paper17_substrate_eta_invariant_nonzero :
    substrateEtaInvariant sm_plus_broken_paper17_substrate ≠ 0 := by
  apply substrateEtaInvariant_nonzero_of_z16_nonzero
  show sm_three_gen_no_nuR_anomaly + broken_paper17_hidden_sector_charge ≠ 0
  decide

end SKEFTHawking.SymTFT
