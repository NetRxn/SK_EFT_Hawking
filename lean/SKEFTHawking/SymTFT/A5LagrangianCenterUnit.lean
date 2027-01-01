/-
# Phase 6r-prime A5(d): `IsLagrangianAlgebra` on the unit of the center

The tensor unit of `Center C` satisfies `IsLagrangianAlgebra`, for every
monoidal category `C`. That predicate asks for a commutative separable
Frobenius algebra whose unit map is a monomorphism, and omits the dimension
condition `FPdim(L)² = FPdim(Center C)`. The tensor unit is a Lagrangian
algebra in the sense of Davydov, Müger, Nikshych and Ostrik (arXiv:1009.2117)
only if the total dimension of the center is 1. So the results below are not
existence theorems for Lagrangian algebras, and they give no gapped boundary.

The Frobenius compatibility equations on the unit reduce via simp +
monoidal-coherence lemmas since both `MonObj.mul = (λ_).hom` and
`ComonObj.comul = (λ_).inv` on the unit, and the unit-tensor-unit
braiding is the identity (via the unitor-braiding coherence).
-/
import SKEFTHawking.SymTFT.A5VacuumMonObj
import SKEFTHawking.SymTFT.LagrangianAlgebra
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

namespace SKEFTHawking.SymTFT

open CategoryTheory MonoidalCategory A5VacuumMonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace A5LagrangianCenterUnit

attribute [local instance] instComonObjCenterUnit

/-- **`isFrobeniusAlgebra_center_unit`** — substantive
IsFrobeniusAlgebra on Center unit. The Frobenius compatibility
equations reduce to monoidal coherence triangles on the unit, which
close via `simp; coherence`. -/
theorem isFrobeniusAlgebra_center_unit :
    IsFrobeniusAlgebra (𝟙_ (CategoryTheory.Center C)) := by
  refine ⟨?_, ?_⟩
  · show ((𝟙_ (CategoryTheory.Center C)) ◁ (λ_ _).inv ≫
        (α_ _ _ _).inv ≫ (λ_ _).hom ▷ _) = (λ_ _).hom ≫ (λ_ _).inv
    simp
    coherence
  · show ((λ_ _).inv ▷ (𝟙_ (CategoryTheory.Center C)) ≫
        (α_ _ _ _).hom ≫ _ ◁ (λ_ _).hom) = (λ_ _).hom ≫ (λ_ _).inv
    simp
    coherence

/-- **`isCommFrobeniusAlgebra_center_unit`** — the Center unit is a
commutative Frobenius algebra: Frobenius compatibility (above) +
braiding-invariance of the multiplication. The braiding on the
unit-tensor-unit reduces to identity via `Center.braiding` being the
identity on the monoidal unit. -/
theorem isCommFrobeniusAlgebra_center_unit :
    IsCommFrobeniusAlgebra (𝟙_ (CategoryTheory.Center C)) := by
  refine ⟨isFrobeniusAlgebra_center_unit, ?_⟩
  show ((β_ _ _).hom ≫ (λ_ _).hom) = (λ_ _).hom
  simp
  coherence

/-- **`isLagrangianAlgebra_center_unit`**: the tensor unit of `Center C` satisfies
`IsLagrangianAlgebra`, that is, its unit map is mono and it is a commutative separable Frobenius
algebra. The predicate omits the dimension condition, so this does not say that the unit is a
Lagrangian algebra. -/
theorem isLagrangianAlgebra_center_unit :
    IsLagrangianAlgebra (𝟙_ (CategoryTheory.Center C)) :=
  ⟨isConnectedAlgebra_center_unit,
   ⟨isCommFrobeniusAlgebra_center_unit, isSeparableAlgebra_center_unit⟩⟩

/-- The same statement as `isLagrangianAlgebra_center_unit`, under a second name. -/
theorem a5_d_lagrangian_closure :
    IsLagrangianAlgebra (𝟙_ (CategoryTheory.Center C)) :=
  isLagrangianAlgebra_center_unit

/-! ## §2. An object of `Center C` satisfying `IsLagrangianAlgebra`

The tensor unit satisfies the predicate in every `Center C`. The existence of a
Lagrangian algebra in a Drinfeld center, with the dimension condition, is a
theorem of Davydov, Müger, Nikshych and Ostrik for fusion categories and is not
proved here. -/

/-- **`exists_lagrangianAlgebra_center`**: every `Center C` contains an object satisfying
`IsLagrangianAlgebra`, namely the tensor unit. The predicate omits the dimension condition, so this
is not the existence of a Lagrangian algebra. -/
theorem exists_lagrangianAlgebra_center :
    ∃ (L : CategoryTheory.Center C),
      ∃ (_ : MonObj L) (_ : ComonObj L), IsLagrangianAlgebra L := by
  refine ⟨𝟙_ (CategoryTheory.Center C), instMonObjCenterUnit,
    instComonObjCenterUnit, isLagrangianAlgebra_center_unit⟩

/-- **`center_hasLagrangianAlgebra_witness`**: `exists_lagrangianAlgebra_center` as a statement
`Nonempty` about the type of such objects, again with the tensor unit as witness and without the
dimension condition. -/
theorem center_hasLagrangianAlgebra_witness :
    Nonempty (Σ' (L : CategoryTheory.Center C), Σ' (_ : MonObj L)
      (_ : ComonObj L), IsLagrangianAlgebra L) :=
  ⟨𝟙_ (CategoryTheory.Center C), instMonObjCenterUnit,
   instComonObjCenterUnit, isLagrangianAlgebra_center_unit⟩

end A5LagrangianCenterUnit

end SKEFTHawking.SymTFT
