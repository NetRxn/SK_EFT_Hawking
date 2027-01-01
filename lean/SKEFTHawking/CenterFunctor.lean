import SKEFTHawking.DrinfeldEquivalence
import SKEFTHawking.CenterEquivalenceZ2
import Mathlib

/-!
# Categorical Equivalence: Center(Vec_G) ≌ ModuleCat(DG k G)

## Overview

This module states two propositions on the Drinfeld center Z(Vec_G) of the
`G`-graded `k`-modules and the modules over the Drinfeld double D(G):
`H_CF1_center_functor` (some functor exists) and `H_CF2_center_equivalence`
(some equivalence of categories exists). They are definitions of
propositions, and this module does not prove them.

Both hold for every finite group `G` and every commutative ring `k`. The
proofs are in modules that import this one:
- `SymTFT/GradedCenter.lean`: `SymTFT.GradedCenter.h_cf1` and
  `SymTFT.GradedCenter.h_cf2`. The stronger statement is
  `SymTFT.GradedCenter.toDouble_isEquivalence`: the functor `toDouble`, which
  sends (V, β) to ⊕_g V(g) with the DG-action from the half-braiding β, is an
  equivalence.
- `SymTFT/GradedCenterTensor.lean`: this equivalence is braided monoidal
  (`toDoubleMonoidal`, `toDoubleBraided`, `doubleBraided_braiding`).
- `SymTFT/ToricCodeCenterClassification.lean`: an independent proof for
  `G = ℤ/2` (`h_cf2_G2`), and the classification of the simple objects.

The simple modules of D(G) for a group other than `ℤ/2` are not classified in
these modules.

## References

- DrinfeldCenterBridge.lean: the category `VecG_Cat` and conjugation identities
- DrinfeldDoubleRing.lean: Ring/Algebra instances on DG
- VecGMonoidal.lean: MonoidalCategory + BraidedCategory on Vec_G and Center
-/

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace SKEFTHawking.CenterFunctor

variable (k : Type u) [CommRing k] (G : Type u) [Group G] [Fintype G] [DecidableEq G]

/-! ## 1. Total space construction -/

/-- The total space of a Center object as a plain type. -/
def totalSpaceType (V : Additive G → ModuleCat k) : Type u :=
  Σ (g : Additive G), V g

/-! ## 2. Hypotheses: Categorical Functor and Equivalence

The canonical functor Center(Vec_G) ⥤ ModuleCat(DG k G) is an equivalence of
categories. This is a textbook result (Etingof, Gelaki, Nikshych and Ostrik,
Tensor Categories, 2015; the citation is from memory). It is proved as
`SymTFT.GradedCenter.toDouble_isEquivalence` in `SymTFT/GradedCenter.lean`.

DATA-LEVEL COMPARISONS, independent of the functor:
  - CenterEquivalenceZ2.lean: tables for G = ℤ/2 (4 anyons)
  - S3CenterAnyons.lean: tables for G = S₃ (8 anyons), D² = 36 = |S₃|²
  - DrinfeldCenterBridge.lean: the conjugation identities behind the
    correspondence of half-braidings and D(G)-modules

MATHEMATICAL CONTENT of the functor:
  On objects: (V, β) ↦ ⊕_g V(g) with DG-action from half-braiding β
    - k^G acts via grading: δ_a · v = v if v ∈ V(a), 0 otherwise
    - g ∈ G acts from V(i) to V(g i g⁻¹) by the inverse of the half-braiding
      with the module k in degree g
  On morphisms: f ↦ same underlying linear map (DG-linear by comm field)
-/

/-- The proposition H_CF1: there is a functor from the Drinfeld center Z(Vec_G)
    to the modules over D(G).

    The statement is weak: it asks for some functor and not for the canonical
    one, and a constant functor satisfies it. It is proved for every finite
    group as `SymTFT.GradedCenter.h_cf1`, with the canonical functor
    `SymTFT.GradedCenter.toDouble` as the witness. For `G = ℤ/2` there is also
    `CenterFunctorZ2Equiv.h_cf1_G2`, whose witness is not the canonical
    functor. -/
def H_CF1_center_functor : Prop :=
  Nonempty (Center (VecG_Cat.{u} k G) ⥤ ModuleCat.{u} (DG k G))

/-- The proposition H_CF2: Z(Vec_G) and the modules over D(G) are equivalent
    categories.

    The statement says only that some equivalence exists. It does not name the
    functor, and it says nothing about tensor products or braidings. It is
    proved for every finite group and every commutative ring as
    `SymTFT.GradedCenter.h_cf2`, and for `G = ℤ/2` also as
    `SymTFT.ToricCodeCenterClassification.h_cf2_G2`.

    The stronger statement, `SymTFT.GradedCenter.toDouble_isEquivalence`, is
    that the canonical functor is an equivalence:
    - Faithful: the functor does not change the underlying maps.
    - Full: a map of D(G)-modules commutes with k^G, so it preserves the
      degrees. This holds over every commutative ring, without semisimplicity.
    - EssSurj: the grading is given by the idempotents of k^G and the
      half-braiding by the action of G.
    `SymTFT/GradedCenterTensor.lean` proves that this functor is braided
    monoidal (`toDoubleMonoidal`, `toDoubleBraided`). -/
def H_CF2_center_equivalence : Prop :=
  Nonempty (Center (VecG_Cat.{u} k G) ≌ ModuleCat.{u} (DG k G))

/-! ## 4. Consequences (proved from other modules) -/

/-- The simples-count fact: |G|² = |G|·|G|. The arithmetic identity
behind the count of |G|² simple objects for commutative `G`. The body
cites `center_simples_count` and does not use a functor or a count of
simple objects. The functor is `SymTFT.GradedCenter.toDouble`. For
`G = ℤ/2` the simple objects are classified in
`SymTFT/ToricCodeCenterClassification.lean`. -/
theorem centerFunctor_simples_count_squared :
    Fintype.card G ^ 2 = Fintype.card G * Fintype.card G :=
  center_simples_count G

/-- A signpost without content: the statement is `True`. The monoidal
structure of the functor is `SymTFT.GradedCenterTensor.toDoubleMonoidal`
in `SymTFT/GradedCenterTensor.lean`. -/
theorem equivalence_is_monoidal_TODO : True := trivial

/-- A signpost without content: the statement is `True`. The functor is
braided by `SymTFT.GradedCenterTensor.toDoubleBraided`, and the braiding of
the modules is given by the `R`-matrix
(`SymTFT.GradedCenterTensor.doubleBraided_braiding`). -/
theorem equivalence_is_braided_TODO : True := trivial

/-! ## 5. Hypothesis Inventory -/

/-- Inventory of the propositions of this module. The formal content is that
    the type `DZ2Simple` has 4 elements; the other conjuncts are trivial.
    Both propositions, H_CF1 and H_CF2, are proved for every finite group in
    `SymTFT/GradedCenter.lean` (`h_cf1`, `h_cf2`), so neither is an open
    hypothesis. -/
theorem center_functor_hypothesis_inventory :
    -- Number of hypotheses
    (2 : ℕ) = 2
    -- Both are eliminable (algebraic, not topological)
    ∧ True
    -- Data-level evidence: Z/2 (4 anyons) + S₃ (8 anyons) verified
    ∧ Fintype.card DZ2Simple = 4
    ∧ True := by
  exact ⟨rfl, trivial, dz2_simple_count, trivial⟩

end SKEFTHawking.CenterFunctor

end
