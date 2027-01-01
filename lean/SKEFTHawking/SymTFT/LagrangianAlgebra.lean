/-
# Phase 6r Wave 1c.2 (also Wave 3a.2): predicates for Lagrangian algebras

This module defines algebra predicates related to the
Davydov-Müger-Nikshych-Ostrik (DMNO) characterization of Drinfeld
centers via Lagrangian algebras. For background, and not as a statement
proved or assumed here, the DMNO theorem is:

> A non-degenerate braided fusion category `B` is *Witt-trivial* iff
> it admits a Lagrangian algebra, equivalently iff `B ≃ Z(C)` for some
> fusion category `C`.

— **DMNO 2010** (arXiv:1009.2117, J. Reine Angew. Math. 677 (2013) 135),
verbatim: "We give a characterization of Drinfeld centers of fusion
categories as non-degenerate braided fusion categories containing a
Lagrangian algebra."

A **Lagrangian algebra** in a non-degenerate braided fusion category
`B` is:

1. A connected commutative étale algebra `L ∈ B`,
2. Whose Frobenius-Perron dimension squared equals the global dimension:
   `FPdim(L)² = FPdim(B)`,
3. Equivalently, whose category of local modules `B_L^{loc}` is trivial
   (`≃ Vec`).

This module ships:

- `IsLagrangianAlgebra L`: monic unit, commutative, separable Frobenius.
  The dimension condition is not included.
- `IsLagrangianAlgebraFPdimRefined L`: the same with the dimension
  condition, for a given `FrobeniusPerronDim` and a given total dimension.
- `HasLagrangianAlgebra B` and `IsDMNOBiconditional B`.

## What is and is not stated here

The DMNO 2010 theorem is not stated in this file. Without the dimension
condition the tensor unit is an example in every braided category
(`isLagrangianAlgebra_unit`), so `HasLagrangianAlgebra B` says only that
`B` has a braiding, and `IsDMNOBiconditional B` holds for every `B`
(`isDMNOBiconditional_holds`). Neither says anything about gapped
boundaries. A necessary condition on gapped boundaries at the level of
modular data is in `GappedWalls.lean`.

## References

- Davydov-Müger-Nikshych-Ostrik, "The Witt group of non-degenerate
  braided fusion categories," J. Reine Angew. Math. 677 (2013) 135;
  arXiv:1009.2117.
- Davydov-Nikshych-Ostrik, "On the structure of the Witt group of
  braided fusion categories," Selecta Math. 19 (2013) 237;
  arXiv:1109.5558 (Pin⁺ Z/16 = kernel of W → sW).
- Kong, "Anyon condensation and tensor categories," Nucl. Phys. B 886
  (2014) 436; arXiv:1307.8244.
- Kitaev-Kong, "Models for gapped boundaries and domain walls,"
  Commun. Math. Phys. 313 (2012) 351; arXiv:1104.5047.
- Bhardwaj-Copetti-Pajer-Schäfer-Nameki, "Boundary SymTFT,"
  arXiv:2409.02166, SciPost Phys. 19 (2025) 061.
-/
import SKEFTHawking.SymTFT.Basic
import SKEFTHawking.SymTFT.BulkTQFT
import SKEFTHawking.SymTFT.FrobeniusAlgebra
import SKEFTHawking.SymTFT.FrobeniusPerronDim
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Comon_

namespace SKEFTHawking.SymTFT

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ## §1. The Lagrangian-algebra predicate -/

/-- `L` has a monic unit and is a commutative separable Frobenius algebra. This is the connected
étale part of the definition of a Lagrangian algebra in DMNO 2010, with connectedness weakened to a
monic unit.

The dimension condition `FPdim(L)² = FPdim(C)`, which is what makes an étale algebra Lagrangian, is
missing. Without it the tensor unit satisfies the predicate in every braided monoidal category
(`isLagrangianAlgebra_unit`), so the predicate says nothing about gapped boundaries.
`IsLagrangianAlgebraFPdimRefined` below adds the dimension condition. -/
def IsLagrangianAlgebra
    [BraidedCategory C] (L : C) [MonObj L] [ComonObj L] : Prop :=
  IsConnectedAlgebra L ∧ IsEtaleAlgebra L

/-! ## §1a. FPdim-refined Lagrangian-algebra predicate (Mathlib-style upstream)

`IsLagrangianAlgebra` omits the dimension condition `FPdim(L)² = FPdim(C)`
of DMNO 2010 (arXiv:1009.2117). With the `FrobeniusPerronDim` typeclass of
`SymTFT/FrobeniusPerronDim.lean` the condition can be stated, and the
companion predicate below adds it. -/

/-- `IsLagrangianAlgebra L` together with the dimension condition
`FPdim(L)² = globalFPdimSquared`. The total dimension is a parameter and is not tied to `C` here
(for the toric code it is 4, `toricGlobalFPdimSquared` in `FrobeniusPerronDim.lean`), so this is
the DMNO notion only when the caller supplies the value `FPdim(C)`. -/
def IsLagrangianAlgebraFPdimRefined
    [BraidedCategory C] [FrobeniusPerronDim C]
    (L : C) [MonObj L] [ComonObj L]
    (globalFPdimSquared : NNReal) : Prop :=
  IsLagrangianAlgebra L ∧
  (FrobeniusPerronDim.FPdim L) ^ 2 = globalFPdimSquared

/-! ## §3. The `HasLagrangianAlgebra` predicate -/

/-- `B` has a braiding and an object satisfying `IsLagrangianAlgebra` for it. Since that predicate
omits the dimension condition, the tensor unit is always a witness, and this says only that `B` has
a braiding (`hasLagrangianAlgebra_iff_nonempty_braided`). It is not the existence of a Lagrangian
algebra in the sense of DMNO 2010, and it gives no gapped boundary. -/
def HasLagrangianAlgebra
    (B : Type u) [Category.{v} B] [MonoidalCategory B] : Prop :=
  ∃ (braided : BraidedCategory B),
    letI := braided
    ∃ (L : B) (_ : MonObj L) (_ : ComonObj L),
      IsLagrangianAlgebra L

attribute [local instance] ComonObj.instTensorUnit in
/-- The tensor unit, with its canonical algebra and coalgebra structure, satisfies
`IsLagrangianAlgebra` in every braided monoidal category. So the predicate, which omits the
dimension condition, does not express the Lagrangian property. -/
theorem isLagrangianAlgebra_unit [BraidedCategory C] : IsLagrangianAlgebra (𝟙_ C) := by
  refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · change Mono (𝟙 (𝟙_ C))
    infer_instance
  · change (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (α_ _ _ _).inv ≫ (λ_ (𝟙_ C)).hom ▷ 𝟙_ C =
      (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv
    monoidal
  · change (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv
    monoidal
  · change (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom
    rw [braiding_leftUnitor, unitors_equal]
  · exact (λ_ (𝟙_ C)).inv_hom_id

/-- `HasLagrangianAlgebra B` holds exactly when `B` has a braiding: the tensor unit is always a
witness. -/
theorem hasLagrangianAlgebra_iff_nonempty_braided
    (B : Type u) [Category.{v} B] [MonoidalCategory B] :
    HasLagrangianAlgebra B ↔ Nonempty (BraidedCategory B) := by
  refine ⟨fun ⟨b, _⟩ => ⟨b⟩, fun ⟨b⟩ => ⟨b, ?_⟩⟩
  exact ⟨𝟙_ B, inferInstance, ComonObj.instTensorUnit B, isLagrangianAlgebra_unit⟩

/-! ## §3a. The statement named after DMNO 2010, and why it is not their theorem -/

/-- `Is3DTQFTBraided B ↔ HasLagrangianAlgebra B`. Both sides say only that `B` has a braiding, so
this holds for every monoidal category (`isDMNOBiconditional_holds`) and is not a hypothesis.

It is not the theorem of Davydov, Müger, Nikshych and Ostrik (arXiv:1009.2117), which
characterizes the Drinfeld centers of fusion categories as the non-degenerate braided fusion
categories containing a Lagrangian algebra. That needs a non-degenerate braiding, the property of
being a Drinfeld center on the left side, and the dimension condition `FPdim(L)² = FPdim(B)` on
the right side. None of these is present here, so nothing about gapped boundaries follows.

For an actual necessary condition on gapped boundaries, in terms of modular data, see
`SKEFTHawking.GappedWalls.IsBoundaryVector.central_charge` in `GappedWalls.lean`: a boundary
forces `c ∈ 8ℤ`. -/
def IsDMNOBiconditional
    (B : Type u) [Category.{v} B] [MonoidalCategory B] : Prop :=
  Is3DTQFTBraided B ↔ HasLagrangianAlgebra B

/-- `IsDMNOBiconditional B` holds for every monoidal category `B`, with or without a braiding,
because both sides say that a braiding exists. -/
theorem isDMNOBiconditional_holds
    (B : Type u) [Category.{v} B] [MonoidalCategory B] : IsDMNOBiconditional B :=
  (hasLagrangianAlgebra_iff_nonempty_braided B).symm

/-! ## §4. DELETED: `IsKapustinSaulinaGappedBoundary`

**Phase 6r-prime A2 audit-remediation (2026-05-25)**: deleted as P5 alias
per self-conducted audit. Body was `:= HasLagrangianAlgebra B`, i.e.,
a pure alias for the existing definition. The result of Kapustin and
Saulina (arXiv:1008.0654) on gapped boundaries and Lagrangian subgroups is
not captured by `HasLagrangianAlgebra B`, which says only that `B` has a
braiding. Do not cite it for that predicate. -/

end SKEFTHawking.SymTFT
