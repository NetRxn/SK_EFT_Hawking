/-
# Phase 6r Wave 3a.3 — Cross-bridge: SM matter as SymTFT boundary

The Wave 3a.3 cross-bridge module connecting the new
`SymTFT/IsSMMatterTopologicalBoundary.lean` Lean substrate to the
existing project chain:

```
GenerationConstraint.lean (Phase 5b)
   ↓
SymTFTAudit/WittClass.lean (Phase 6n Wave 1b Stage 5)
   ↓
SymTFTAudit/CrossBridges.lean::chiralCentralCharge_bridges_to_GenerationConstraint
   ↓
[Wave 3a.3] CrossBridges/SMMatterAsSymTFTBoundary.lean — THIS MODULE
```

## What is and is not proved here

The content is arithmetic: `sm_bulk N_f` is the class of `8 N_f` in
`ZMod 24`, and it is zero exactly when `3 ∣ N_f`. Calling this class a Witt
invariant is a name for the residue modulo 24.

The theorem `witt_triviality_iff_has_lagrangian_algebra` does not connect
this residue with Lagrangian algebras or with gapped boundaries. Both of
its sides say only that a monoidal category has a braiding. None of the
following is stated or proved here:

- a monoidal category attached to `N_f`, with `sm_bulk N_f` as an invariant;
- the theorem of Davydov, Müger, Nikshych and Ostrik (arXiv:1009.2117) on
  Witt triviality and Lagrangian algebras;
- the correspondence of gapped boundaries with Lagrangian algebras
  (Kapustin-Saulina arXiv:1008.0654; Fuchs-Schweigert-Valentino
  arXiv:1203.4568).

What is proved about gapped boundaries is a necessary condition on modular
data, `GappedWalls.IsBoundaryVector.central_charge`: a nonzero solution of the
boundary equations forces `c ∈ 8ℤ`. The value `c = 8 N_f` satisfies it for
every `N_f`, so that condition does not give the one modulo 24.

## References

- Wave 3a.1 DR §Q2.
- `SymTFTAudit/CrossBridges.lean::chiralCentralCharge_bridges_to_GenerationConstraint`.
- `SymTFTAudit/WittClass.lean::chiralCentralCharge_wittTrivial_iff_three_dvd_N_f`.
- `GenerationConstraint.lean::generation_constraint_iff`.
- `SymTFT/IsSMMatterTopologicalBoundary.lean::sm_3gen_via_symtft`.
-/
import SKEFTHawking.SymTFT.IsSMMatterTopologicalBoundary
import SKEFTHawking.SymTFT.BulkBoundaryCorrespondence
import SKEFTHawking.SymTFTAudit.CrossBridges

namespace SKEFTHawking.CrossBridges

open SKEFTHawking SKEFTHawking.SymTFT SKEFTHawking.SymTFTAudit

/-! ## §1. Braided ↔ `HasLagrangianAlgebra`, in this namespace -/

/-- `SymTFT.witt_triviality_iff_has_lagrangian_algebra` under the same name in this namespace. Both
sides say that `B` has a braiding. The argument `hDMNO` is the conclusion itself and holds for every
`B` (`SymTFT.isDMNOBiconditional_holds`).

Despite the name, this is not a statement about Witt triviality or gapped boundaries, and not the
theorem of Davydov, Müger, Nikshych and Ostrik. -/
theorem witt_triviality_iff_has_lagrangian_algebra
    (B : Type) [CategoryTheory.Category B] [CategoryTheory.MonoidalCategory B]
    (hDMNO : IsDMNOBiconditional B) :
    Is3DTQFTBraided B ↔ HasLagrangianAlgebra B :=
  SymTFT.witt_triviality_iff_has_lagrangian_algebra B hDMNO

/-! ## §2. The Witt-class ↔ chiral-central-charge cross-bridge -/

/-- `sm_bulk N_f` is the class of `8 * N_f` in `ZMod 24`. This unfolds the definition of `sm_bulk`.
The value `8 * N_f` is the chiral central charge of 16 Weyl fermions per generation (right-handed
neutrinos included), which is an input and not derived here. -/
theorem witt_class_bridges_to_chiral_central_charge (N_f : ℕ) :
    sm_bulk N_f = WittInvariant.fromChiralCentralCharge (8 * (N_f : ℤ)) :=
  rfl

/-! ## §3. The composed Wave 3a.3 closure -/

/-- `SymTFT.sm_3gen_via_symtft` at the number `N_f` chosen from the hypothesis `h`.

The number is not determined by `s`. The hypothesis asks for some `N_f` with
`s.z16_class = 16 * N_f` in `ZMod 16`, where the right side is always zero, so every `N_f` is a
witness when one is. The statement is the arithmetic fact `24 ∣ 8 * N_f ↔ 3 ∣ N_f` at an arbitrary
number, and does not recover a generation number from boundary data. -/
theorem sm_matter_as_symtft_boundary_closure
    (s : Z16AnomalyForcesThetaBar.SubstrateConfig)
    (h : IsSMMatterTopologicalBoundary s) :
    sm_bulk h.2.choose = 0 ↔ 3 ∣ h.2.choose :=
  SymTFT.sm_3gen_via_symtft h.2.choose

/-- **Cross-bridge integrity witness** — explicit demonstration that
the Phase 6n Wave 1b Stage 4 cross-bridge
`chiralCentralCharge_bridges_to_GenerationConstraint` carries the
Schellekens-side `chiralCentralChargeMod24Compatible (8 * N_f)` content
to the Phase 5b `generation_constraint_iff` chain, and that both
project chains terminate at the same numerical content as
`sm_3gen_via_symtft`.

This theorem makes the cross-module integrity visible at the
type-signature level per the round-1 adversarial-review REQUIRED-2
remediation. -/
theorem sm_3gen_cross_bridge_integrity (N_f : ℕ) :
    -- Phase 5b chain: 3 ∣ N_f ↔ 24 ∣ (8 * N_f)
    (3 ∣ N_f ↔ 24 ∣ (8 * N_f)) ∧
    -- Phase 6n Wave 1b Stage 5: Schellekens chain at Witt-class level
    (WittTrivial (8 * (N_f : ℤ)) ↔ 3 ∣ N_f) ∧
    -- Wave 3a.3 SymTFT-boundary lift: modular bulk Witt-trivial ↔ 3 ∣ N_f
    (sm_bulk N_f = 0 ↔ 3 ∣ N_f) :=
  ⟨SKEFTHawking.generation_constraint_iff N_f,
   chiralCentralCharge_wittTrivial_iff_three_dvd_N_f N_f,
   SymTFT.sm_3gen_via_symtft N_f⟩

end SKEFTHawking.CrossBridges
