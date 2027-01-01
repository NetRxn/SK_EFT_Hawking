/-
# Wave 1b.5.8 and 1b.5.9: relations on monoidal categories defined by Drinfeld centers

This module defines two relations between monoidal categories and compares them
with the integer relation `WittEquivalent` of `SymTFTAudit/WittClass.lean`.

* `CenterEquivalentMTC C D`: the Drinfeld centers `Z(C)` and `Z(D)` are
  equivalent as categories. The old name is `WittEquivalentMTC`.

* `BraidedCenterEquivalentMTC C D`: the Drinfeld centers are equivalent as braided
  monoidal categories. The old name is `WittEquivalentMTC_braided`.

For fusion categories over ℂ, ℂ-linear braided equivalence of the centers is
categorical Morita equivalence (Etingof, Nikshych and Ostrik, arXiv:0809.3031,
Theorem 3.1; not proved here). The definition here does not ask for linearity, so
it is implied by Morita equivalence but is coarser: it also identifies Galois
conjugates such as Fibonacci and Yang-Lee. For a general monoidal category it is
only a definition.

## This is not Witt equivalence

Witt equivalence (Davydov, Müger, Nikshych and Ostrik, arXiv:1009.2117) compares
non-degenerate braided fusion categories: `C` and `D` are Witt equivalent when
`C ⊠ D^rev` is braided equivalent to the Drinfeld center of some fusion category.
It uses the braidings of `C` and `D`. The relations here compare the centers of
the underlying monoidal categories and do not see any braiding on `C` or `D`. For
example the semion theory and its mirror image have the same underlying fusion
category, so both relations identify them, but their central charges are 1 and
-1 modulo 8 and they are not Witt equivalent.

## The hypothesis schemas on central charges

`CentralChargePreservesDrinfeldCenter` and its braided form ask that an integer
attached to a monoidal category be constant modulo 24 along these relations.
They are not statements of arXiv:1009.2117, and the chiral central charge does
not satisfy them: a central charge is attached to a braiding, and §10 proves that
any function of a monoidal category and a braiding that satisfies the schema must
take the same value modulo 24 on all braidings of one category
(`CentralChargePreservesBraidedCenter_ofBraiding.braiding_independent`). The semion
and its mirror image violate this. The categories fix their central charges only
modulo 8, as 1 and -1, so the difference is 2 modulo 8 for every choice of
integers and is never divisible by 24. The schemas are satisfiable, for instance
by a constant function.

The invariant that modular data do determine is `c` modulo 8, by the Gauss sum
`SelfDualModularData.gauss_sum`. In the literature the class of `c` in `ℚ/8ℤ` is
an invariant of the Witt class for pseudo-unitary categories (arXiv:1009.2117,
Lemma 5.27 and Corollary 5.28); this is not proved here. What is proved for
modular data is that a nonzero solution of the gapped wall equations forces
`c_D - c_E ∈ 8ℤ`, `GappedWalls.IsWall.central_charge`.

## Use of Mathlib

* `Mathlib.CategoryTheory.Monoidal.Center` provides `Center C` with its monoidal
  structure and its braiding `Center.braidedCategoryCenter`.
* `CategoryTheory.Functor.Braided` and its identity and composition instances.
-/

import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Equivalence
import SKEFTHawking.SymTFTAudit.WittClass

namespace SKEFTHawking.SymTFTAudit

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

/-! ## §1 Equivalence of Drinfeld centers as categories -/

/-- The Drinfeld centers `Z(C)` and `Z(D)` are equivalent as categories, with no condition on the
tensor product or the braiding of the centers.

This is implied by `BraidedCenterEquivalentMTC` below, which asks for a braided equivalence. For
semisimple categories an equivalence of plain categories only matches the simple objects. It is not
Witt equivalence, which compares braided categories; see the module header. -/
def CenterEquivalentMTC
    (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂, u₂} D] [MonoidalCategory D] : Prop :=
  Nonempty (Center C ≌ Center D)

/-- Old name of `CenterEquivalentMTC`. The relation is not Witt equivalence. -/
@[deprecated CenterEquivalentMTC (since := "2026-12-31")]
abbrev WittEquivalentMTC
    (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂, u₂} D] [MonoidalCategory D] : Prop :=
  CenterEquivalentMTC C D

/-! ## §2 Equivalence-relation properties -/

/-- `CenterEquivalentMTC` is reflexive. -/
theorem CenterEquivalentMTC_refl
    (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C] :
    CenterEquivalentMTC C C :=
  ⟨CategoryTheory.Equivalence.refl⟩

/-- `CenterEquivalentMTC` is symmetric. -/
theorem CenterEquivalentMTC_symm
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂, u₂} D] [MonoidalCategory D]
    (h : CenterEquivalentMTC C D) : CenterEquivalentMTC D C :=
  h.elim (fun e => ⟨CategoryTheory.Equivalence.symm e⟩)

/-- `CenterEquivalentMTC` is transitive. -/
theorem CenterEquivalentMTC_trans
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂, u₂} D] [MonoidalCategory D]
    {E : Type u₃} [Category.{v₃, u₃} E] [MonoidalCategory E]
    (h₁ : CenterEquivalentMTC C D) (h₂ : CenterEquivalentMTC D E) :
    CenterEquivalentMTC C E :=
  h₁.elim (fun e₁ => h₂.elim (fun e₂ => ⟨CategoryTheory.Equivalence.trans e₁ e₂⟩))

@[deprecated (since := "2026-12-31")]
alias WittEquivalentMTC_refl := CenterEquivalentMTC_refl
@[deprecated (since := "2026-12-31")]
alias WittEquivalentMTC_symm := CenterEquivalentMTC_symm
@[deprecated (since := "2026-12-31")]
alias WittEquivalentMTC_trans := CenterEquivalentMTC_trans

/-! ## §3 Comparison with the integer relation `WittEquivalent` -/

/-- **Hypothesis schema.** The integer `cc C` attached to a monoidal category is constant modulo 24
on categories with equivalent Drinfeld centers.

This is not a statement of Davydov, Müger, Nikshych and Ostrik, and the chiral central charge does
not satisfy it, because it depends on a braiding (§10). Constant functions satisfy it. -/
def CentralChargePreservesDrinfeldCenter
    (cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ) : Prop :=
  ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C]
    (D : Type u₁) [Category.{v₁, u₁} D] [MonoidalCategory D],
    CenterEquivalentMTC C D → WittEquivalent (cc C) (cc D)

/-- The schema `CentralChargePreservesDrinfeldCenter` applied to two categories. The content is in
the hypothesis, and the chiral central charge does not satisfy it. -/
theorem wittEquivalentMTC_implies_wittEquivalent
    {cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ}
    (hcc : CentralChargePreservesDrinfeldCenter cc)
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
    {D : Type u₁} [Category.{v₁, u₁} D] [MonoidalCategory D]
    (h : CenterEquivalentMTC C D) :
    WittEquivalent (cc C) (cc D) :=
  hcc C D h

/-- Under the schema `CentralChargePreservesDrinfeldCenter`, categories with equivalent Drinfeld
centers have the same class `WittClass.mk (cc C)`, which is `cc C` modulo 24. -/
theorem wittEquivalentMTC_implies_wittClass_eq
    {cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ}
    (hcc : CentralChargePreservesDrinfeldCenter cc)
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
    {D : Type u₁} [Category.{v₁, u₁} D] [MonoidalCategory D]
    (h : CenterEquivalentMTC C D) :
    WittClass.mk (cc C) = WittClass.mk (cc D) := by
  have hWE : WittEquivalent (cc C) (cc D) :=
    wittEquivalentMTC_implies_wittEquivalent hcc h
  exact Quotient.sound hWE

/-! ## §4 Stage 5.8 summary -/

/-- `CenterEquivalentMTC` is an equivalence relation, and under the schema
`CentralChargePreservesDrinfeldCenter` it implies equality of `WittClass.mk (cc C)`. See §10 for
why the schema does not apply to the chiral central charge. -/
theorem stage5_8_drinfeldCenter_closure
    {cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ}
    (hcc : CentralChargePreservesDrinfeldCenter cc) :
    (∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C],
      CenterEquivalentMTC C C) ∧
    (∀ {C D : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
      [Category.{v₁, u₁} D] [MonoidalCategory D],
      CenterEquivalentMTC C D → CenterEquivalentMTC D C) ∧
    (∀ {C D E : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
      [Category.{v₁, u₁} D] [MonoidalCategory D]
      [Category.{v₁, u₁} E] [MonoidalCategory E],
      CenterEquivalentMTC C D → CenterEquivalentMTC D E → CenterEquivalentMTC C E) ∧
    (∀ {C D : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
      [Category.{v₁, u₁} D] [MonoidalCategory D],
      CenterEquivalentMTC C D → WittClass.mk (cc C) = WittClass.mk (cc D)) := by
  refine ⟨fun C => CenterEquivalentMTC_refl C, ?_, ?_, ?_⟩
  · intros C D _ _ _ _ h; exact CenterEquivalentMTC_symm h
  · intros C D E _ _ _ _ _ _ h₁ h₂; exact CenterEquivalentMTC_trans h₁ h₂
  · intros C D _ _ _ _ h; exact wittEquivalentMTC_implies_wittClass_eq hcc h

/-! ## §5 Braided equivalences

The braided structure on a functor is data. For the predicates below only its
existence matters, so `Nonempty` is used. -/

/--
**Predicate-level braided equivalence.** A categorical equivalence `e : C ≌ D`
between braided monoidal categories is *braided* iff both `e.functor` and
`e.inverse` carry braided-functor structure. Using `Nonempty` keeps the
predicate in `Prop` while still expressing the genuine structural content. -/
structure IsBraidedEquivalence
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type u₂} [Category.{v₂, u₂} D] [MonoidalCategory D] [BraidedCategory D]
    (e : C ≌ D) : Prop where
  /-- The forward functor of `e` admits a braided structure. -/
  functor_braided : Nonempty e.functor.Braided
  /-- The inverse functor of `e` admits a braided structure. -/
  inverse_braided : Nonempty e.inverse.Braided

namespace IsBraidedEquivalence

/-- Reflexivity: the identity equivalence is braided (identity functor is
braided in Mathlib). -/
theorem refl
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C] [BraidedCategory C] :
    IsBraidedEquivalence (CategoryTheory.Equivalence.refl : C ≌ C) where
  functor_braided := by
    show Nonempty (𝟭 C).Braided
    exact ⟨inferInstance⟩
  inverse_braided := by
    show Nonempty (𝟭 C).Braided
    exact ⟨inferInstance⟩

/-- Symmetry: swapping `functor`/`inverse` preserves the braided property
because `e.symm.functor = e.inverse` and `e.symm.inverse = e.functor`
definitionally. -/
theorem symm
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type u₂} [Category.{v₂, u₂} D] [MonoidalCategory D] [BraidedCategory D]
    {e : C ≌ D} (h : IsBraidedEquivalence e) :
    IsBraidedEquivalence e.symm where
  functor_braided := by
    show Nonempty e.inverse.Braided
    exact h.inverse_braided
  inverse_braided := by
    show Nonempty e.functor.Braided
    exact h.functor_braided

/-- Transitivity: composing two braided equivalences yields a braided
equivalence via Mathlib's `(F ⋙ G).Braided` typeclass instance. -/
theorem trans
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type u₂} [Category.{v₂, u₂} D] [MonoidalCategory D] [BraidedCategory D]
    {E : Type u₃} [Category.{v₃, u₃} E] [MonoidalCategory E] [BraidedCategory E]
    {e₁ : C ≌ D} {e₂ : D ≌ E}
    (h₁ : IsBraidedEquivalence e₁) (h₂ : IsBraidedEquivalence e₂) :
    IsBraidedEquivalence (e₁.trans e₂) where
  functor_braided := by
    show Nonempty (e₁.functor ⋙ e₂.functor).Braided
    obtain ⟨b₁⟩ := h₁.functor_braided
    obtain ⟨b₂⟩ := h₂.functor_braided
    have := b₁
    have := b₂
    exact ⟨inferInstance⟩
  inverse_braided := by
    show Nonempty (e₂.inverse ⋙ e₁.inverse).Braided
    obtain ⟨b₁⟩ := h₁.inverse_braided
    obtain ⟨b₂⟩ := h₂.inverse_braided
    have := b₁
    have := b₂
    exact ⟨inferInstance⟩

end IsBraidedEquivalence

/-! ## §6 Braided equivalence of Drinfeld centers -/

/-- The Drinfeld centers `Z(C)` and `Z(D)` are equivalent as braided monoidal categories.

For fusion categories over ℂ, ℂ-linear braided equivalence of the centers is categorical Morita
equivalence (Etingof, Nikshych and Ostrik, arXiv:0809.3031, Theorem 3.1). The definition here does
not ask for linearity, so it is implied by Morita equivalence but is coarser: it also identifies
Galois conjugates such as Fibonacci and Yang-Lee. For a general monoidal category it is only a
definition.

It is not Witt equivalence (Davydov, Müger, Nikshych and Ostrik, arXiv:1009.2117), which compares
braided categories through `C ⊠ D^rev`; see the module header. -/
def BraidedCenterEquivalentMTC
    (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂, u₂} D] [MonoidalCategory D] : Prop :=
  ∃ e : Center C ≌ Center D, IsBraidedEquivalence e

/-- Old name of `BraidedCenterEquivalentMTC`. The relation is not Witt equivalence. -/
@[deprecated BraidedCenterEquivalentMTC (since := "2026-12-31")]
abbrev WittEquivalentMTC_braided
    (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂, u₂} D] [MonoidalCategory D] : Prop :=
  BraidedCenterEquivalentMTC C D

/-- `BraidedCenterEquivalentMTC` is reflexive. -/
theorem BraidedCenterEquivalentMTC_refl
    (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C] :
    BraidedCenterEquivalentMTC C C :=
  ⟨CategoryTheory.Equivalence.refl, IsBraidedEquivalence.refl⟩

/-- `BraidedCenterEquivalentMTC` is symmetric. -/
theorem BraidedCenterEquivalentMTC_symm
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂, u₂} D] [MonoidalCategory D]
    (h : BraidedCenterEquivalentMTC C D) : BraidedCenterEquivalentMTC D C := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, he.symm⟩

/-- `BraidedCenterEquivalentMTC` is transitive. -/
theorem BraidedCenterEquivalentMTC_trans
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂, u₂} D] [MonoidalCategory D]
    {E : Type u₃} [Category.{v₃, u₃} E] [MonoidalCategory E]
    (h₁ : BraidedCenterEquivalentMTC C D)
    (h₂ : BraidedCenterEquivalentMTC D E) :
    BraidedCenterEquivalentMTC C E := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, he₁.trans he₂⟩

/-! ## §7 Forgetting the braiding of the centers -/

/-- A braided equivalence of Drinfeld centers is in particular an equivalence of categories. The
converse is not claimed. -/
theorem BraidedCenterEquivalentMTC.centerEquivalentMTC
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂, u₂} D] [MonoidalCategory D]
    (h : BraidedCenterEquivalentMTC C D) : CenterEquivalentMTC C D := by
  obtain ⟨e, _⟩ := h
  exact ⟨e⟩

@[deprecated (since := "2026-12-31")]
alias WittEquivalentMTC_braided_refl := BraidedCenterEquivalentMTC_refl
@[deprecated (since := "2026-12-31")]
alias WittEquivalentMTC_braided_symm := BraidedCenterEquivalentMTC_symm
@[deprecated (since := "2026-12-31")]
alias WittEquivalentMTC_braided_trans := BraidedCenterEquivalentMTC_trans
@[deprecated (since := "2026-12-31")]
alias WittEquivalentMTC_braided_implies_WittEquivalentMTC :=
  BraidedCenterEquivalentMTC.centerEquivalentMTC

/-! ## §8 The schema for braided equivalence of centers -/

/-- **Hypothesis schema (braided form).** The integer `cc C` attached to a monoidal category is
constant modulo 24 on categories with braided equivalent Drinfeld centers. It is implied by
`CentralChargePreservesDrinfeldCenter`.

This is not a statement of Davydov, Müger, Nikshych and Ostrik, and the chiral central charge does
not satisfy it, because it depends on a braiding (§10). Constant functions satisfy it. -/
def CentralChargePreservesDrinfeldCenter_braided
    (cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ) : Prop :=
  ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C]
    (D : Type u₁) [Category.{v₁, u₁} D] [MonoidalCategory D],
    BraidedCenterEquivalentMTC C D → WittEquivalent (cc C) (cc D)

/-- The schema for plain equivalence of centers implies the schema for braided equivalence. -/
theorem CentralChargePreservesDrinfeldCenter.toBraided
    {cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ}
    (h : CentralChargePreservesDrinfeldCenter cc) :
    CentralChargePreservesDrinfeldCenter_braided cc := by
  intros C _ _ D _ _ hbr
  exact h C D hbr.centerEquivalentMTC

/-- The braided schema applied to two categories. The content is in the hypothesis, and the chiral
central charge does not satisfy it. -/
theorem wittEquivalentMTC_braided_implies_wittEquivalent
    {cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ}
    (hcc : CentralChargePreservesDrinfeldCenter_braided cc)
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
    {D : Type u₁} [Category.{v₁, u₁} D] [MonoidalCategory D]
    (h : BraidedCenterEquivalentMTC C D) :
    WittEquivalent (cc C) (cc D) :=
  hcc C D h

/-- Under the braided schema, categories with braided equivalent Drinfeld centers have the same
class `WittClass.mk (cc C)`, which is `cc C` modulo 24. -/
theorem wittEquivalentMTC_braided_implies_wittClass_eq
    {cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ}
    (hcc : CentralChargePreservesDrinfeldCenter_braided cc)
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
    {D : Type u₁} [Category.{v₁, u₁} D] [MonoidalCategory D]
    (h : BraidedCenterEquivalentMTC C D) :
    WittClass.mk (cc C) = WittClass.mk (cc D) :=
  Quotient.sound (wittEquivalentMTC_braided_implies_wittEquivalent hcc h)

/-! ## §9 Stage 5.9 summary -/

/-- Four facts about `BraidedCenterEquivalentMTC`: it is reflexive, it implies
`CenterEquivalentMTC`, the plain schema implies the braided one, and under the braided schema it
implies equality of `WittClass.mk (cc C)`. See §10 for why the schemas do not apply to the chiral
central charge. -/
theorem stage5_9_drinfeldCenter_braided_closure
    {cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ}
    (hcc : CentralChargePreservesDrinfeldCenter_braided cc) :
    (∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C],
      BraidedCenterEquivalentMTC C C) ∧
    (∀ {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
       {D : Type u₂} [Category.{v₂, u₂} D] [MonoidalCategory D],
      BraidedCenterEquivalentMTC C D → CenterEquivalentMTC C D) ∧
    (∀ {cc' : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ},
      CentralChargePreservesDrinfeldCenter cc' →
      CentralChargePreservesDrinfeldCenter_braided cc') ∧
    (∀ {C D : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
       [Category.{v₁, u₁} D] [MonoidalCategory D],
      BraidedCenterEquivalentMTC C D →
      WittClass.mk (cc C) = WittClass.mk (cc D)) := by
  refine ⟨fun C => BraidedCenterEquivalentMTC_refl C, ?_, ?_, ?_⟩
  · intros C _ _ D _ _ h
    exact h.centerEquivalentMTC
  · intros cc' h
    exact CentralChargePreservesDrinfeldCenter.toBraided h
  · intros C D _ _ _ _ h
    exact wittEquivalentMTC_braided_implies_wittClass_eq hcc h

/-! ## §10 Obstruction: the schema cannot hold for a central charge

The chiral central charge is a function of a monoidal category and a braiding. The
relations above ignore the braiding, and they are reflexive. So the schema forces
the central charge to be independent of the braiding modulo 24. -/

/-- The schema of §8 for an integer `cc` that may depend on a braiding of `C`. The relation is the
finer one of the two, `BraidedCenterEquivalentMTC`, which makes this the weaker hypothesis. -/
def CentralChargePreservesBraidedCenter_ofBraiding
    (cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C] [BraidedCategory C], ℤ) :
    Prop :=
  ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C] [BraidedCategory C]
    (D : Type u₁) [Category.{v₁, u₁} D] [MonoidalCategory D] [BraidedCategory D],
    BraidedCenterEquivalentMTC C D → WittEquivalent (cc C) (cc D)

section Obstruction

variable {cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C] [BraidedCategory C], ℤ}
  {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]

/-- **Obstruction.** The schema forces `cc` to take the same value modulo 24 on any two braidings
of one monoidal category. -/
theorem CentralChargePreservesBraidedCenter_ofBraiding.braiding_independent
    (hcc : CentralChargePreservesBraidedCenter_ofBraiding cc) (β β' : BraidedCategory C) :
    (24 : ℤ) ∣ @cc C _ _ β - @cc C _ _ β' :=
  (WittEquivalent_iff_dvd _ _).mp (@hcc C _ _ β C _ _ β' (BraidedCenterEquivalentMTC_refl C))

/-- If `cc` changes sign when the braiding is reversed, as the chiral central charge does, the
schema forces `cc` to be a multiple of 12. -/
theorem CentralChargePreservesBraidedCenter_ofBraiding.twelve_dvd
    (hcc : CentralChargePreservesBraidedCenter_ofBraiding cc) [β : BraidedCategory C]
    (hrev : @cc C _ _ (reverseBraiding C) = -cc C) : (12 : ℤ) ∣ cc C := by
  have h := hcc.braiding_independent β (reverseBraiding C)
  rw [hrev] at h
  omega

/-- **The schema fails for a central charge with the semion values.** If one monoidal category has
two braidings with values 1 and -1, as the fusion category of the semion theory has for the semion
and its mirror image, then `cc` does not satisfy the schema. The braidings fix these values only
modulo 8; any other choice has the same difference 2 modulo 8 and violates the schema as well. The
library has no semion category, so the two values are hypotheses. -/
theorem not_centralChargePreservesBraidedCenter_of_semion_values (β β' : BraidedCategory C)
    (h₁ : @cc C _ _ β = 1) (h₂ : @cc C _ _ β' = -1) :
    ¬ CentralChargePreservesBraidedCenter_ofBraiding cc := by
  intro hcc
  have h := hcc.braiding_independent β β'
  rw [h₁, h₂] at h
  omega

end Obstruction

end SKEFTHawking.SymTFTAudit
