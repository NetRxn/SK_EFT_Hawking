/-
# Phase 6r Wave 1a.3 — SymTFT predicate-substrate (KOZ + FMT wrapper)

Bosonic-SymTFT predicate scaffolding implementing the Kaidi–Ohmori–Zheng
"Drinfeld center + Lagrangian-algebra boundary" working framework
(arXiv:2209.11062, Commun. Math. Phys. 404 (2023) 1021) wrapped in the
Freed–Moore–Teleman axiomatic functorial predicate layer
(arXiv:2209.07471, Quantum Topology 15 (2024) 779).

This module contains the predicates `Is3DTQFT` and `IsSymTFTSlab`, which
both say that the bulk category has a braiding, and the structure
`TopologicalBoundary`, which is a monoidal category together with such a
braiding. No functor on a bordism category is constructed.
Instances are elsewhere: `SymTFT/BulkTQFT.lean` (Wave 1b.1)
specializes `Is3DTQFT` to the bulk side; `SymTFT/GappedBoundary.lean`
(Wave 1c.2) and `SymTFT/LagrangianAlgebra.lean` (Wave 1c.2) specialize
the boundary side with predicates that again say only that the bulk has a
braiding. `SymTFT/BulkBoundaryCorrespondence.lean` (Wave 1d.1) neither
states nor proves a bulk-boundary correspondence (see §4).

## Decision: predicate-on-typeclass, not structure-wrapping

Per Wave 1a.1 §1.3 + Wave 2a.1 §2.1, the FMT-wrapper predicates take
the data of a monoidal category as a `Type` + typeclass arguments
(rather than wrapping in a separate `SymTFTBulk` structure). This
matches the project's existing `SymTFTAudit/DrinfeldCenter.lean`
predicate style (`CenterEquivalentMTC C D := Nonempty (Center C ≌ Center D)`,
which is not Witt equivalence)
and avoids universe-mismatch issues with Mathlib's `Center C :
Type (max u₁ v₁)` carrier.

## No `axiom` declarations

Per project Invariant #15 and the Phase 6r working-doc §4 tracked-Prop
catalog, this module ships zero `axiom` declarations. Statements that
encode A-class published physics but lack constructive Mathlib substrate
are wrapped as named `def Prop` predicates, surfacing them at the
type-signature level rather than as global axioms.

## References

- Kaidi-Ohmori-Zheng, "Symmetry TFTs for Non-Invertible Defects,"
  arXiv:2209.11062, Commun. Math. Phys. 404 (2023) 1021.
- Freed-Moore-Teleman, "Topological symmetry in quantum field theory,"
  arXiv:2209.07471, Quantum Topology 15 (2024) 779.
- Bhardwaj-Copetti-Pajer-Schäfer-Nameki, "Boundary SymTFT,"
  arXiv:2409.02166, SciPost Phys. 19 (2025) 061.
- Wave 1a.1 DR `Lit-Search/Phase-6r/Phase 6r Wave 1a.1 — SymTFT 2024–2026
  Substrate Deep Research Return.md` §1, §8.
-/
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Equivalence

namespace SKEFTHawking.SymTFT

open CategoryTheory

universe v u v₁ u₁ v₂ u₂

/-! ## §1. The FMT predicates on raw category types

The Kaidi–Ohmori–Zheng SymTFT for a `d`-dim QFT with finite symmetry
category `𝒮` is a `(d+1)`-dim TFT obtained by gauging `𝒮` in one
dimension higher; for `d+1 = 3` the topological defects form the
Drinfeld center `𝒵(𝒮)`. In this file bulk and boundary are monoidal
categories, and no relation between the two is defined.

Per FMT (arXiv:2209.07471), a "topological symmetry" of a relative QFT
is a `(d+1)`-dim TQFT together with a topological boundary condition.
The two predicates of this file, `Is3DTQFT` and `IsSymTFTSlab`, both say
that the bulk category has a braiding. This is a necessary condition for a
category of anyons and is far from sufficient. Neither a functor
`Bord_3 → C` nor a boundary condition in the sense of FMT is defined. -/

/-- **`Is3DTQFT B`**: the monoidal category `B` has a braiding. Nothing else is required.

A 3-dimensional TQFT of Reshetikhin-Turaev type is given by a modular
category: semisimple with finitely many simple objects, rigid, with a twist and
a nondegenerate `S`-matrix. None of these conditions is part of the predicate,
and no functor on a bordism category is constructed. Every braided monoidal
category satisfies it, for example every `Center C`.

Background: Reshetikhin-Turaev, "Ribbon graphs and their invariants derived
from quantum groups," Commun. Math. Phys. 127 (1990) 1-26;
Bhardwaj-Copetti-Pajer-Schäfer-Nameki, arXiv:2409.02166 (boundary
SymTFT framework). -/
def Is3DTQFT (B : Type u) [Category.{v} B] [MonoidalCategory B] : Prop :=
  Nonempty (BraidedCategory.{v, u} B)

/-- **`IsSymTFTSlab B C_sym C_phys`**: by definition `Is3DTQFT B`, that is, `B` has a braiding. The
categories `C_sym` and `C_phys` do not enter: the predicate says nothing about boundaries, about a
relation between `B` and the two categories, or about a slab.

Background on the slab construction: Apruzzi-Bonetti-García-Etxebarria-Hosseini-Schäfer-Nameki
arXiv:2112.02092 §2; Bhardwaj-Copetti-Pajer-Schäfer-Nameki
arXiv:2409.02166 §1. -/
def IsSymTFTSlab
    (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B]
    (_C_sym : Type u₂) [Category.{v₂} _C_sym] [MonoidalCategory _C_sym]
    (_C_phys : Type u₂) [Category.{v₂} _C_phys] [MonoidalCategory _C_phys] : Prop :=
  Is3DTQFT B

/-! ## §2. The structure `TopologicalBoundary`

A term of `TopologicalBoundary B` is a monoidal category together with a proof
that `B` has a braiding. Nothing relates the category to `B`, so the structure
does not describe a topological boundary condition of `B`.

The data `sm_boundary_data N_f` of `SymTFT/IsSMMatterTopologicalBoundary.lean`
is not a term of this structure. It is a `SubstrateConfig`, a residue in
`ZMod 16` and a real number, and `sm_bulk N_f` is a residue in `ZMod 24`. -/

/-- A monoidal category `carrier` together with a proof that `B` has a braiding. The two are not
related to each other, so this is not the type of topological boundary conditions of `B`. -/
structure TopologicalBoundary
    (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B] where
  /-- The type of objects of the monoidal category. -/
  carrier : Type u₂
  [category : Category.{v₂} carrier]
  [monoidal : MonoidalCategory carrier]
  /-- Proof that the bulk satisfies `Is3DTQFT`. -/
  isBdy : Is3DTQFT B

attribute [instance] TopologicalBoundary.category TopologicalBoundary.monoidal

/-! ## §3. Predicate-level properties -/

theorem is3DTQFT_of_isSymTFTSlab
    {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
    {C_sym C_phys : Type u₂} [Category.{v₂} C_sym] [MonoidalCategory C_sym]
    [Category.{v₂} C_phys] [MonoidalCategory C_phys]
    (h : IsSymTFTSlab B C_sym C_phys) : Is3DTQFT B :=
  h

/-! ## §4. What is not stated: the correspondence with Lagrangian algebras

The correspondence between the gapped boundaries of a SymTFT and the
Lagrangian algebras in its Drinfeld center
(Bhardwaj-Copetti-Pajer-Schäfer-Nameki arXiv:2409.02166) is not stated or
proved with the predicates of this file. `IsDMNOBiconditional` and the theorem
`witt_triviality_iff_has_lagrangian_algebra` do not express it. Both of
their sides say only that `B` has a braiding, and `isDMNOBiconditional_holds`
in `SymTFT/LagrangianAlgebra.lean` proves the equivalence for every monoidal
category.

What is proved about gapped boundaries is a necessary condition on modular
data, `GappedWalls.IsBoundaryVector.central_charge` in `GappedWalls.lean`:
a nonzero solution of the boundary equations forces `c ∈ 8ℤ`. -/

end SKEFTHawking.SymTFT
