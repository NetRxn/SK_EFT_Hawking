/-
# Phase 6r Wave 1d: predicates around the bulk-boundary correspondence

No bulk-boundary correspondence is proved or assumed in this file. The
statements below carry its vocabulary only.

## Contents

- **Wave 1d.1**, `braided_iff_hasLagrangianAlgebra` (older name
  `witt_triviality_iff_has_lagrangian_algebra`): a monoidal category has
  a braiding iff it satisfies `HasLagrangianAlgebra`. Both sides say only
  that a braiding exists.

- **Wave 1d.2**, `anomaly_classification_via_witt_invariant`: the
  invariant `apsEta_to_wittInvariant` is zero on the three substrates.

- **Wave 1d.3**, `bulk_boundary_eta16_bridge`: the same together with
  the vanishing of `wittenYonekuraToZ16`.

For a necessary condition on gapped boundaries see `GappedWalls.lean`.

## References

These are background. Their theorems are not stated here.

- Davydov-Müger-Nikshych-Ostrik, arXiv:1009.2117 — Witt-trivial ↔
  Lagrangian-algebra-containing.
- Kapustin-Saulina, arXiv:1008.0654 — gapped boundaries ↔ Lagrangian
  subgroups.
- Fuchs-Schweigert-Valentino, arXiv:1203.4568 — same at MTC level.
- Bhardwaj-Copetti-Pajer-Schäfer-Nameki, arXiv:2409.02166 — Boundary
  SymTFT framework.
- Witten-Yonekura, arXiv:1909.08775 — anomaly inflow + η-invariant.
- Wave 1c.2 `SymTFT/LagrangianAlgebra.lean`, `SymTFT/GappedBoundary.lean`.
- Phase 6o `APSEta/SymTFTBridge.lean` (`wave_2a_6_symtft_bridge_closure`).
-/
import SKEFTHawking.SymTFT.Basic
import SKEFTHawking.SymTFT.BulkTQFT
import SKEFTHawking.SymTFT.LagrangianAlgebra
import SKEFTHawking.SymTFT.GappedBoundary
import SKEFTHawking.APSEta.SymTFTBridge

namespace SKEFTHawking.SymTFT

open CategoryTheory

universe v u

/-! ## §1. Wave 1d.1: braided ↔ `HasLagrangianAlgebra` -/

/-- `B` has a braiding if and only if it has a braiding and an algebra satisfying
`IsLagrangianAlgebra`. This holds for every monoidal category `B`: the tensor unit is such an
algebra, because that predicate omits the dimension condition. Nothing about Witt triviality or
gapped boundaries is claimed. -/
theorem braided_iff_hasLagrangianAlgebra
    (B : Type u) [Category.{v} B] [MonoidalCategory B] :
    Is3DTQFTBraided B ↔ HasLagrangianAlgebra B :=
  isDMNOBiconditional_holds B

/-- `braided_iff_hasLagrangianAlgebra` with a superfluous argument, kept under this name for
existing callers. The argument `hDMNO` is the conclusion itself and holds for every `B`
(`isDMNOBiconditional_holds`).

Despite the name, neither side expresses Witt triviality or the existence of a gapped boundary:
both say only that `B` has a braiding. This is not the theorem of Davydov, Müger, Nikshych and
Ostrik (arXiv:1009.2117). A necessary condition for a gapped boundary, `c ∈ 8ℤ`, is proved for
modular data as `SKEFTHawking.GappedWalls.IsBoundaryVector.central_charge` in
`GappedWalls.lean`. -/
theorem witt_triviality_iff_has_lagrangian_algebra
    (B : Type u) [Category.{v} B] [MonoidalCategory B]
    (hDMNO : IsDMNOBiconditional B) :
    Is3DTQFTBraided B ↔ HasLagrangianAlgebra B :=
  hDMNO

/-! ## §2. Wave 1d.2: the invariant of the three substrates -/

/-- For the three Phase 6o substrates (BEC, ADW, ³He-A), at the placeholder value η = 0, the number
`apsEta_to_wittInvariant s` is zero. No statement about a boundary or a Lagrangian algebra is made
or implied. -/
theorem anomaly_classification_via_witt_invariant (s : APSEta.Substrate) :
    APSEta.apsEta_to_wittInvariant s = 0 :=
  APSEta.apsEta_to_wittInvariant_zero s

/-! ## §3. Wave 1d.3 — Witten-Yonekura η/16 cross-bridge -/

/-- For each Phase 6o substrate, at the placeholder value η = 0, both `wittenYonekuraToZ16 s` and
`apsEta_to_wittInvariant s` are zero. No statement about a boundary is made. -/
theorem bulk_boundary_eta16_bridge (s : APSEta.Substrate) :
    APSEta.wittenYonekuraToZ16 s = 0 ∧
    APSEta.apsEta_to_wittInvariant s = 0 :=
  ⟨APSEta.wittenYonekuraToZ16_zero s, APSEta.apsEta_to_wittInvariant_zero s⟩

/-- `bulk_boundary_eta16_bridge` for all substrates. It does not use
`witt_triviality_iff_has_lagrangian_algebra` and is not a bulk-boundary correspondence. -/
theorem wave_1d_bulk_boundary_correspondence_closure :
    -- For each Phase 6o substrate s, the Witten-Yonekura η/16 lift is
    -- trivial AND the Witt invariant is trivial.
    ∀ s : APSEta.Substrate,
      APSEta.wittenYonekuraToZ16 s = 0 ∧
      APSEta.apsEta_to_wittInvariant s = 0 :=
  bulk_boundary_eta16_bridge

end SKEFTHawking.SymTFT
