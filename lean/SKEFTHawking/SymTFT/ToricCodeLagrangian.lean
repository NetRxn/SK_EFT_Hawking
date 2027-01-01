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
  is the rough/smooth electric boundary of the toric code.

- **`lagrangian_magnetic`** = `𝟙 ⊕ m` — the "magnetic" Lagrangian
  algebra, condensing the `m` anyon. Its corresponding gapped boundary
  is the dual magnetic boundary.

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
only, and is not the linear category `Z(Vec_{Z_2})`.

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

/-! ## §1. Toric-code labels for electric vs magnetic Lagrangian algebras

**Phase 6r-prime C1 substantive ship (2026-05-25)**: moved before
`IsToricCodeTwoLagrangianAlgebraStructure` so the strengthened
3-conjunct body can reference `ToricCodeLagrangianLabel`. -/

/-- Label tagging Lagrangian algebras of the toric code as electric or
magnetic. Per Bhardwaj-Copetti-Pajer-Schäfer-Nameki §Q3(b), these
labels are the load-bearing data for the SM-vs-dark-sector alternative
boundary classification in Wave 3b.1. -/
inductive ToricCodeLagrangianLabel
  /-- `𝟙 ⊕ e` — the electric Lagrangian algebra (condenses `e`). -/
  | electric : ToricCodeLagrangianLabel
  /-- `𝟙 ⊕ m` — the magnetic Lagrangian algebra (condenses `m`). -/
  | magnetic : ToricCodeLagrangianLabel
  deriving DecidableEq, Repr

/-- The two labels are distinct (no electric algebra is magnetic and
vice versa). This is a statement about two names, the constructors of an inductive
type. -/
theorem toricCode_labels_distinct :
    ToricCodeLagrangianLabel.electric ≠ ToricCodeLagrangianLabel.magnetic := by
  decide

/-! ## §2. The toric-code two-Lagrangian-algebra tracked Prop -/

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

/-! ## §3. The toric-code bulk is a 3D TQFT

**Phase 6r-prime A2 audit-remediation (2026-05-25)**: replaced
`IsBoundarySymTFTCorrespondence toricCodeBulk` (P5 alias for `Is3DTQFT`
per audit) with `Is3DTQFT toricCodeBulk` directly. -/

/-- The toric-code bulk satisfies `Is3DTQFT` by construction. -/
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
