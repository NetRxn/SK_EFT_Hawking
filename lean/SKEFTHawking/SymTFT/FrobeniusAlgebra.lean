/-
# Phase 6r Wave 1c.1 — Frobenius algebras in monoidal categories

The Wave 1c boundary substrate begins with the Frobenius-algebra structure
required to specify Lagrangian algebras in the Drinfeld center (Wave 1c.2)
and gapped boundary conditions (Wave 1c.2). Per Wave 1a.1 §4.3 + Wave 3a.1
§Q2(c), Mathlib4 v4.29.1 provides:

- `Mon_(C)` algebras (via `MonObj` typeclass at
  `Mathlib.CategoryTheory.Monoidal.Mon_`).
- `Comon_(C)` coalgebras (via `ComonObj` typeclass at
  `Mathlib.CategoryTheory.Monoidal.Comon_`).
- `Hopf_(C)` Hopf algebras (Mathlib `Hopf_`).

…but does NOT provide the **Frobenius compatibility** between a `MonObj`
and `ComonObj` structure on the same object. This is the load-bearing
missing piece for Lagrangian algebras (which are commutative Frobenius
algebras satisfying connectedness + Frobenius-Perron-dimension condition).

This module ships the in-project `IsFrobeniusAlgebra` predicate on an
object equipped with both `MonObj` and `ComonObj` structures, plus the
commutative variant. The predicate captures the Frobenius compatibility
condition `(μ ⊗ 𝟙) ∘ (𝟙 ⊗ Δ) = Δ ∘ μ = (𝟙 ⊗ μ) ∘ (Δ ⊗ 𝟙)`.

## Tracked-Prop discipline

The predicates of this file are equations on the structure maps of an algebra
and a coalgebra, and the condition that a unit map is mono. None of them
contains the Frobenius-Perron-dimension condition of a Lagrangian algebra, and
no statement about gapped boundaries or about the characterization of Drinfeld
centers by Lagrangian algebras (DMNO 2010) is stated or proved here.

**Mathlib upstream-PR candidate.** The Frobenius-algebra-in-monoidal-C
predicate is a clean ~250 LoC addition fitting cleanly with Mon_/Comon_;
once stabilized, this would be a strong Mathlib4 upstream contribution
(no in-flight PR confirmed via Wave 1a.1 §4.3).

## References

- Davydov-Müger-Nikshych-Ostrik, "The Witt group of non-degenerate
  braided fusion categories," J. Reine Angew. Math. 677 (2013) 135;
  arXiv:1009.2117.
- Kock, "Frobenius Algebras and 2D Topological Quantum Field Theories,"
  Cambridge Univ. Press 2004.
- Fuchs-Schweigert-Valentino, "Bicategories for boundary conditions
  and for surface defects in 3-d TFT," arXiv:1203.4568, Commun. Math.
  Phys. 321 (2013) 543.
- Mathlib4 `Mathlib.CategoryTheory.Monoidal.Mon_`,
  `Mathlib.CategoryTheory.Monoidal.Comon_`.
-/
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

namespace SKEFTHawking.SymTFT

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ## §1. The Frobenius-compatibility predicate -/

/-- **`IsFrobeniusAlgebra X`** — predicate on an object `X` of a
monoidal category, equipped with both `MonObj X` (algebra structure:
unit `η`, multiplication `μ`) and `ComonObj X` (coalgebra structure:
counit `ε`, comultiplication `Δ`), stating the **Frobenius compatibility
condition**:

```
(μ ⊗ 𝟙) ∘ (𝟙 ⊗ Δ) = Δ ∘ μ = (𝟙 ⊗ μ) ∘ (Δ ⊗ 𝟙)
```

Per Kock (Cambridge 2004), this is the standard definition of a
Frobenius algebra in a monoidal category: the comultiplication is a
bimodule map for the multiplication.

**Note on tensored-with-1 morphisms.** Encoded via Mathlib's
`whiskerLeft` / `whiskerRight` notation: `X ◁ f` for `𝟙_X ⊗ f` and
`f ▷ X` for `f ⊗ 𝟙_X`. The compatibility equations live in
`(X ⊗ X ⟶ X ⊗ X)`.

The two equations are all that the predicate says. The characterization of
Drinfeld centers by Lagrangian algebras (DMNO 2010) is not stated or proved
here. -/
def IsFrobeniusAlgebra (X : C) [MonObj X] [ComonObj X] : Prop :=
  -- Left Frobenius compatibility:
  --   (μ ⊗ 𝟙) ∘ α⁻¹ ∘ (𝟙 ⊗ Δ) = Δ ∘ μ : X ⊗ X ⟶ X ⊗ X
  ((X ◁ ComonObj.comul) ≫ (α_ X X X).inv ≫ MonObj.mul ▷ X) =
    (MonObj.mul ≫ ComonObj.comul (X := X)) ∧
  -- Right Frobenius compatibility:
  --   (𝟙 ⊗ μ) ∘ α ∘ (Δ ⊗ 𝟙) = Δ ∘ μ : X ⊗ X ⟶ X ⊗ X
  (ComonObj.comul ▷ X ≫ (α_ X X X).hom ≫ X ◁ MonObj.mul) =
    (MonObj.mul ≫ ComonObj.comul (X := X))

/-! ## §2. The commutative-Frobenius-algebra predicate

A *commutative* Frobenius algebra `A` in a braided monoidal category
satisfies the additional `μ ∘ β_{A,A} = μ` condition (commutativity).
In DMNO 2010 a Lagrangian algebra of a non-degenerate braided fusion category
`C` is a connected étale (commutative and separable) algebra `L` with
`FPdim(L)² = FPdim(C)`. This section has the commutative predicate. The
predicate `IsLagrangianAlgebra` of `LagrangianAlgebra.lean` adds the unit and
separability conditions and omits the dimension condition. -/

/-- **`IsCommFrobeniusAlgebra X`** — Frobenius algebra `X` whose
multiplication is commutative under the braiding. Requires a
`BraidedCategory` instance on the ambient category. -/
def IsCommFrobeniusAlgebra
    [BraidedCategory C] (X : C) [MonObj X] [ComonObj X] : Prop :=
  IsFrobeniusAlgebra X ∧
  -- Commutativity: μ ∘ β_{X,X} = μ
  ((β_ X X).hom ≫ MonObj.mul (X := X)) = MonObj.mul (X := X)

/-! ## §3. Connected and separable algebras

The unit condition and the separability condition of this section are two of the
conditions on a Lagrangian algebra in DMNO 2010. The dimension condition
`FPdim(L)² = FPdim(C)` is not among the predicates of this file, and the tensor
unit satisfies all of them. -/

/-- **`IsConnectedAlgebra X`** — predicate on a `MonObj X` stating that
the algebra is *connected*: the unit map `η : 𝟙_C ⟶ X` is a
monomorphism (the unit is an inclusion-of-summand, ruling out
non-trivial idempotents that factor through the unit).

**Phase 6r-prime W2.1 substantive ship (2026-05-25)**: strengthens the
Phase 6r `:= True` placeholder to require `Mono` on the unit map. The
full standard categorical "connected" condition (no nontrivial central
idempotents in `End(X)`) requires additional Mathlib substrate (`End`
ring infrastructure for objects in monoidal categories); the
mono-on-unit version captures the load-bearing inclusion content and is
strictly stronger than the placeholder.

Per Wave 3a.1 §Q2(c), connectedness is one of three conditions
characterizing Lagrangian algebras (DMNO 2010); the other two are
étale (commutative + separable) and the Frobenius-Perron-dimension
condition. -/
def IsConnectedAlgebra (X : C) [MonObj X] : Prop :=
  Mono (MonObj.one (X := X))

/-- **`IsSeparableAlgebra X`** — Kock 2004 §2.4 separability condition
for a Frobenius algebra: the comultiplication `Δ : X ⟶ X ⊗ X` is a
right-section of the multiplication `μ : X ⊗ X ⟶ X`, i.e.,
`Δ ≫ μ = 𝟙 X`.

**Phase 6r-prime W2.1 substantive ship (2026-05-25) + adversarial-review
round-1 remediation (2026-05-25)**:
- v1: strengthened the Phase 6r `:= True` placeholder to `∃ s : X ⟶ X ⊗ X,
  s ≫ μ = 𝟙 X` — flagged by adversarial review as too weak (the existential
  witness `s` had no connection to the `ComonObj` coalgebra structure;
  this is a generic retract condition, not Kock §2.4 separability).
- v2 (this version): tied the section explicitly to the coalgebra
  comultiplication. Now requires `ComonObj X` as a typeclass argument
  (consistent with the `IsEtaleAlgebra` consumer, which already has both
  `MonObj X` and `ComonObj X`). Body is the standard Frobenius-separability
  `comul ≫ mul = 𝟙 X` per Kock 2004 §2.4 and DMNO 2010 arXiv:1009.2117.

Per Wave 3a.1 §Q2(c), separability + commutativity = étale; combined
with connectedness + the Frobenius-Perron-dimension condition, these
characterize Lagrangian algebras (DMNO 2010 arXiv:1009.2117). -/
def IsSeparableAlgebra (X : C) [MonObj X] [ComonObj X] : Prop :=
  ComonObj.comul (X := X) ≫ MonObj.mul (X := X) = 𝟙 X

/-- **`IsEtaleAlgebra X`**: commutative Frobenius and separable. A connected étale algebra is
Lagrangian in the sense of DMNO 2010 only with the dimension condition, which is not included. -/
def IsEtaleAlgebra
    [BraidedCategory C] (X : C) [MonObj X] [ComonObj X] : Prop :=
  IsCommFrobeniusAlgebra X ∧ IsSeparableAlgebra X

/-! ## §4. Predicate-substrate properties -/

theorem isCommFrobeniusAlgebra_imp_isFrobeniusAlgebra
    [BraidedCategory C] {X : C} [MonObj X] [ComonObj X]
    (h : IsCommFrobeniusAlgebra X) : IsFrobeniusAlgebra X := h.1

theorem isEtaleAlgebra_imp_isCommFrobeniusAlgebra
    [BraidedCategory C] {X : C} [MonObj X] [ComonObj X]
    (h : IsEtaleAlgebra X) : IsCommFrobeniusAlgebra X := h.1

end SKEFTHawking.SymTFT
