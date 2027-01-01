/-
# Phase 6r Wave 1b.2 — Drinfeld center as SymTFT bulk

The Drinfeld center `Z(C) = Center C` of a monoidal category `C` satisfies
`Is3DTQFT`, which says that it has a braiding. The braiding is Mathlib's
`braidedCategoryCenter`, and the theorems of this file restate its
existence.

Background, not proved here (Kaidi-Ohmori-Zheng arXiv:2209.11062): the
SymTFT for a `d`-dim QFT with symmetry category `𝒮` is the `(d+1)`-dim TFT
obtained by gauging `𝒮`; for `d+1 = 3` the topological defects form the
Drinfeld center `𝒵(𝒮)`, and `𝒮` itself gives a gapped boundary.

## References

- Kaidi-Ohmori-Zheng, "Symmetry TFTs for Non-Invertible Defects,"
  arXiv:2209.11062, Commun. Math. Phys. 404 (2023) 1021.
- Mathlib4 `Mathlib.CategoryTheory.Monoidal.Center` —
  `instance braidedCategoryCenter : BraidedCategory (Center C)` (L347).
- `SymTFTAudit/DrinfeldCenter.lean`: equivalence of Drinfeld centers, which is
  not Witt equivalence.
-/
import SKEFTHawking.SymTFT.Basic
import SKEFTHawking.SymTFT.BulkTQFT
import Mathlib.CategoryTheory.Monoidal.Center

namespace SKEFTHawking.SymTFT

open CategoryTheory

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-! ## §1. Substantive: `Center C` realizes `Is3DTQFT` -/

/-- **`drinfeldCenter_is3DTQFT`** — the Drinfeld center `Center C`
realizes the 3D TQFT predicate. This is the KOZ realization at the
predicate-substrate level: `Center C` is a braided monoidal category
via Mathlib's `braidedCategoryCenter` instance, which is exactly the
content of `Is3DTQFTBraided`.

Per Kaidi-Ohmori-Zheng arXiv:2209.11062: "Given any symmetry acting on
a d-dimensional quantum field theory, there is an associated
(d+1)-dimensional topological field theory known as the Symmetry TFT
(SymTFT)." -/
theorem drinfeldCenter_is3DTQFT : Is3DTQFT (Center C) :=
  ⟨inferInstanceAs (BraidedCategory (Center C))⟩

/-- **`drinfeldCenter_is3DTQFTBraided`** — strengthening with the
explicit braided form. -/
theorem drinfeldCenter_is3DTQFTBraided : Is3DTQFTBraided (Center C) :=
  drinfeldCenter_is3DTQFT C

/-! ## §2. The canonical symmetry boundary

Per FMT (arXiv:2209.07471), in the slab/sandwich construction the
symmetry boundary recovers `C` as its boundary fusion category. The
canonical bulk-boundary pair is `(Center C, C)`. -/

/-- `IsSymTFTSlab (Center C) C C`. The predicate does not use its two boundary arguments, so this
says only that `Center C` has a braiding. -/
theorem drinfeldCenter_isSymTFTSlab :
    IsSymTFTSlab (Center C) C C :=
  drinfeldCenter_is3DTQFT C

/-! ## §3. The canonical topological boundary -/

/-- **`drinfeldCenter_topologicalBoundary`** — the symmetry boundary
`C` packaged as a `TopologicalBoundary` of `Center C`. -/
def drinfeldCenter_topologicalBoundary : TopologicalBoundary (Center C) where
  carrier := C
  category := inferInstance
  monoidal := inferInstance
  isBdy := drinfeldCenter_is3DTQFT C

/-! ## §4. Cross-bridge to SymTFTAudit/DrinfeldCenter.lean

`SymTFTAudit/DrinfeldCenter.lean` defines
`CenterEquivalentMTC C D := Nonempty (Center C ≌ Center D)` (old name
`WittEquivalentMTC`): the two centers are equivalent as plain categories.
This is not Witt equivalence, which compares braided categories. No
theorem here or in `SymTFT/BulkBoundaryCorrespondence.lean` combines that
relation with `drinfeldCenter_is3DTQFT`, and no bulk-boundary
correspondence is proved.

That `C` is a gapped boundary of the theory with bulk `Center C` is
background. In this library it is data (`drinfeldCenter_topologicalBoundary`)
together with the statement that the bulk is braided. -/

/-- `Center C` has a braiding. The same statement as `drinfeldCenter_is3DTQFT`; the suffix
`as_bulk` adds nothing. -/
theorem drinfeldCenter_is3DTQFT_as_bulk :
    Is3DTQFT (Center C) :=
  drinfeldCenter_is3DTQFT C

end SKEFTHawking.SymTFT
