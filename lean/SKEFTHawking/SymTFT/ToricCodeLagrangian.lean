/-
# Phase 6r Wave 1c.3 — Toric-code Lagrangian-algebra witness

What is proved here is a statement about sets of anyon labels: exactly two
subsets of the four toric-code labels satisfy `IsLagrangianAnyonSet`. The
correspondence between Lagrangian algebras and gapped boundaries is not
stated or proved in this file.

## Background from the literature

The toric code `Z(Vec_{Z_2})` has exactly **two Lagrangian algebras** up to
equivalence:

- **`lagrangian_electric`** = `𝟙 ⊕ e` — the "electric" Lagrangian
  algebra, condensing the `e` anyon. Its corresponding gapped boundary
  is the rough boundary of the toric code in the usual convention.

- **`lagrangian_magnetic`** = `𝟙 ⊕ m` — the "magnetic" Lagrangian
  algebra, condensing the `m` anyon. Its corresponding gapped boundary
  is the smooth boundary.

In the literature these correspond to the two gapped boundary conditions of
the toric code (Kitaev-Kong arXiv:1104.5047; for the general theorem
Davydov-Müger-Nikshych-Ostrik arXiv:1009.2117). Neither statement is
formalized here, and `SymTFT/LagrangianAlgebra.lean` does not contain one.

## What the definitions say

`IsToricCodeTwoLagrangianAlgebraStructure` is a proposition about finite sets
of labels: two sets, `{1, e}` and `{1, m}`, contain the vacuum, are closed
under fusion, braid trivially and have two elements, and no other set does.
The condition on the number of elements is the dimension condition, because
all quantum dimensions are 1. No algebra object `𝟙 ⊕ e` or `𝟙 ⊕ m` and no
gapped boundary is constructed. The category `toricCodeBulk` enters only
through the statement that it has a braiding. It is the center of the discrete
category on the multiplicative monoid `ZMod 2`, which has identity morphisms
only, and is not the linear category `Z(Vec_{Z_2})`. The relation of the two
sets to the modular data of the toric code, and of the labels to objects of the
center of `ℤ/2`-graded modules, is in `SymTFT/ToricCodeBulk.lean`.

## References

- Kitaev-Kong, "Models for gapped boundaries and domain walls,"
  Commun. Math. Phys. 313 (2012) 351; arXiv:1104.5047.
- Bombin-Martín-Delgado, "Family of non-Abelian Kitaev models on a
  lattice: Topological condensation and confinement," Phys. Rev. B 78
  (2008) 115421; arXiv:0803.5046.
- Kong, "Anyon condensation and tensor categories," Nucl. Phys. B 886
  (2014) 436; arXiv:1307.8244.
- Bhardwaj-Copetti-Pajer-Schäfer-Nameki, "Boundary SymTFT,"
  arXiv:2409.02166, SciPost Phys. 19 (2025) 061.
- Wave 1c.2 `SymTFT/LagrangianAlgebra.lean`, `SymTFT/GappedBoundary.lean`.
- Wave 1b.3 `SymTFT/BulkInstances.lean` (`toricCodeBulk`).
-/
import SKEFTHawking.SymTFT.Basic
import SKEFTHawking.SymTFT.BulkTQFT
import SKEFTHawking.SymTFT.DrinfeldCenterAsBulk
import SKEFTHawking.SymTFT.BulkInstances
import SKEFTHawking.SymTFT.LagrangianAlgebra
import SKEFTHawking.SymTFT.GappedBoundary
import SKEFTHawking.SymTFT.ToricCodeLagrangianAnyons
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.ZMod.Basic

namespace SKEFTHawking.SymTFT

open CategoryTheory

universe v u

/-! ## §1. Two names

`IsToricCodeTwoLagrangianAlgebraStructure` has two conjuncts, and neither of them
uses the type of this section. -/

/-- A type with the two elements `electric` and `magnetic`, names for the two Lagrangian algebras of
the toric code. No algebra, set of anyons or boundary is assigned to the names. -/
inductive ToricCodeLagrangianLabel
  /-- The name for `𝟙 ⊕ e`. -/
  | electric : ToricCodeLagrangianLabel
  /-- The name for `𝟙 ⊕ m`. -/
  | magnetic : ToricCodeLagrangianLabel
  deriving DecidableEq, Repr

/-- The two names are different. This is a statement about the constructors of an inductive type and
not about algebras. -/
theorem toricCode_labels_distinct :
    ToricCodeLagrangianLabel.electric ≠ ToricCodeLagrangianLabel.magnetic := by
  decide

/-! ## §2. The two Lagrangian sets of labels -/

/-- **`IsToricCodeTwoLagrangianAlgebraStructure`**: `toricCodeBulk` has a braiding, and exactly two
sets of toric-code labels satisfy `IsLagrangianAnyonSet`, that is, contain the vacuum, are closed
under fusion, braid trivially and have two elements. They are `{1, e}` and `{1, m}`, see
`toricCodeBulk_isToricCodeTwoLagrangianAlgebraStructure`.

This is a statement about sets of labels. The two conjuncts are independent of each other, no
algebra object is constructed, and the statement is not the classification of Lagrangian algebras
or of gapped boundaries. In the literature the two sets are the supports of the two Lagrangian
algebras `𝟙 ⊕ e` and `𝟙 ⊕ m`, which correspond to the two gapped boundaries (Kitaev-Kong
arXiv:1104.5047, Bombin-Martín-Delgado arXiv:0803.5046). -/
def IsToricCodeTwoLagrangianAlgebraStructure : Prop :=
  Is3DTQFT toricCodeBulk ∧
  ∃ L₁ L₂ : Finset ToricAnyon,
    IsLagrangianAnyonSet L₁ ∧ IsLagrangianAnyonSet L₂ ∧ L₁ ≠ L₂ ∧
    (∀ S : Finset ToricAnyon, IsLagrangianAnyonSet S → S = L₁ ∨ S = L₂)

/-! ## §3. The two conjuncts hold -/

/-- `toricCodeBulk` has a braiding, because it is a Drinfeld center. -/
theorem toricCodeBulk_is3DTQFT_anchor :
    Is3DTQFT toricCodeBulk :=
  toricCodeBulk_is3DTQFT

/-- `IsToricCodeTwoLagrangianAlgebraStructure` holds: the two sets are `lagrangianElectricSet` and
`lagrangianMagneticSet` from `SymTFT/ToricCodeLagrangianAnyons.lean`, and
`isLagrangianAnyonSet_classification` shows that there is no other. -/
theorem toricCodeBulk_isToricCodeTwoLagrangianAlgebraStructure :
    IsToricCodeTwoLagrangianAlgebraStructure :=
  ⟨toricCodeBulk_is3DTQFT_anchor,
   lagrangianElectricSet, lagrangianMagneticSet,
   isLagrangianAnyonSet_electric,
   isLagrangianAnyonSet_magnetic,
   lagrangianElectricSet_ne_magneticSet,
   isLagrangianAnyonSet_classification⟩

end SKEFTHawking.SymTFT
