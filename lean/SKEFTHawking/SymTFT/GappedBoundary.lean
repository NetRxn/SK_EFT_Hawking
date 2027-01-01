/-
# Phase 6r Wave 1c.2 (also Wave 3a.2): the predicate `IsGappedTopologicalBoundary`

This module defines `IsGappedTopologicalBoundary B C` as
`Is3DTQFT B ∧ HasLagrangianAlgebra B` and proves that it holds exactly
when `B` has a braiding (`isGappedTopologicalBoundary_iff`). The category
`C` does not enter the definition.

Background, not proved or used here: the gapped boundaries of a 3D TQFT
given by a modular tensor category `B` correspond to the Lagrangian
algebras in `B` (Kapustin-Saulina arXiv:1008.0654 in the abelian case,
Fuchs-Schweigert-Valentino arXiv:1203.4568). A Lagrangian algebra satisfies
the dimension condition `FPdim(L)² = FPdim(B)`. The predicate
`HasLagrangianAlgebra` omits it, so nothing about gapped boundaries
follows from the predicate of this module.

A necessary condition on gapped boundaries is proved for modular data in
`GappedWalls.lean`: `GappedWalls.IsBoundaryVector.central_charge` says that
a nonzero solution of the boundary equations forces `c ∈ 8ℤ`.

## References

- Kapustin-Saulina, "Topological boundary conditions in abelian
  Chern-Simons theory," Nucl. Phys. B 845 (2011) 393; arXiv:1008.0654.
- Fuchs-Schweigert-Valentino, "Bicategories for boundary conditions
  and for surface defects in 3-d TFT," Commun. Math. Phys. 321 (2013)
  543; arXiv:1203.4568.
- Bhardwaj-Copetti-Pajer-Schäfer-Nameki, "Boundary SymTFT,"
  arXiv:2409.02166, SciPost Phys. 19 (2025) 061.
- `SymTFT/LagrangianAlgebra.lean`: `HasLagrangianAlgebra` and what it says.
-/
import SKEFTHawking.SymTFT.Basic
import SKEFTHawking.SymTFT.BulkTQFT
import SKEFTHawking.SymTFT.LagrangianAlgebra

namespace SKEFTHawking.SymTFT

open CategoryTheory

universe v u v₁ u₁ v₂ u₂

/-! ## §1. No predicate for a gapped spectrum

This module has no predicate for "the boundary theory has a spectral
gap". `HasLagrangianAlgebra` does not replace it. -/

/-! ## §2. The `HasLagrangianAlgebra` predicate

`HasLagrangianAlgebra B` is defined in `SymTFT/LagrangianAlgebra.lean`. It
holds exactly when `B` has a braiding
(`hasLagrangianAlgebra_iff_nonempty_braided`), because the tensor unit is
always a witness. -/

/-! ## §3. The predicate `IsGappedTopologicalBoundary` -/

/-- `Is3DTQFT B ∧ HasLagrangianAlgebra B`. Both conjuncts say that `B` has a braiding, so the
predicate says that and nothing more (`isGappedTopologicalBoundary_iff`). The parameter `_C` is not
used: for a braided `B` the predicate holds with every monoidal category in the place of the
boundary.

Despite the name this does not say that `_C` is a boundary of `B`, or that a gapped boundary of `B`
exists. For a necessary condition on gapped boundaries at the level of modular data see
`SKEFTHawking.GappedWalls.IsBoundaryVector.central_charge` in `GappedWalls.lean`. -/
def IsGappedTopologicalBoundary
    (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B]
    (_C : Type u₂) [Category.{v₂} _C] [MonoidalCategory _C] : Prop :=
  Is3DTQFT B ∧ HasLagrangianAlgebra B

/-- `IsGappedTopologicalBoundary B C` holds exactly when `B` has a braiding, whatever `C` is. So
the predicate expresses no property of a boundary. The right side holds for instance for the
Drinfeld center of any monoidal category, and for no category whose tensor product is not
commutative up to isomorphism. -/
theorem isGappedTopologicalBoundary_iff
    (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B]
    (C : Type u₂) [Category.{v₂} C] [MonoidalCategory C] :
    IsGappedTopologicalBoundary B C ↔ Nonempty (BraidedCategory B) :=
  ⟨fun h => h.1, fun h => ⟨h, (hasLagrangianAlgebra_iff_nonempty_braided B).mpr h⟩⟩

/-- The first conjunct: `B` has a braiding. -/
theorem is3DTQFT_of_isGappedTopologicalBoundary
    {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
    {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
    (h : IsGappedTopologicalBoundary B C) :
    Is3DTQFT B := h.1

/-- The second conjunct: `HasLagrangianAlgebra B`, which again says that `B` has a braiding. -/
theorem hasLagrangianAlgebra_of_isGappedTopologicalBoundary
    {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
    {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
    (h : IsGappedTopologicalBoundary B C) :
    HasLagrangianAlgebra B := h.2

end SKEFTHawking.SymTFT
