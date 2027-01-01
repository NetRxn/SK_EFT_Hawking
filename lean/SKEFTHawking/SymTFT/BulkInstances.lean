/-
# The center of a discrete monoidal category

For a monoid `G`, `dijkgraafWittenBulk G` is the Drinfeld center of
`Discrete G`, the monoidal category with the elements of `G` as objects, the
product of `G` as tensor product, and only identity morphisms. This is the
pointed monoidal category of `G` without linear structure.

It is not the category `Z(Vec_G)` of anyons of the Dijkgraaf-Witten theory of a
finite group `G` (Dijkgraaf and Witten, Commun. Math. Phys. 129 (1990) 393).
The category `Vec_G` of graded vector spaces has direct sums and linear maps,
and the irreducible representations of the centralizers of `G`, which label the
charges in `Z(Vec_G)`, come from them. By the results of
`SymTFT/ToricCodeBulk.lean` the objects of `dijkgraafWittenBulk G` are the
central elements of `G`, each with exactly one half-braiding
(`ToricCodeBulk.centerDiscreteEquiv`), and the only morphisms are identities
(`ToricCodeBulk.center_discrete_isDiscrete`).

`toricCodeBulk` is the case of the multiplicative monoid of `ZMod 2`, which is
not a group. It has two objects (`ToricCodeBulk.toricCodeBulk_card`) and is not
equivalent to the center of `ℤ/2`-graded modules over a nontrivial commutative
ring (`ToricCodeBulk.toricCodeBulk_not_equivalent`). For `k = ℂ` that
center (its finite-dimensional objects) is the category of anyons of the toric
code. In characteristic 2 it is not: there `e` is isomorphic to the vacuum
(`ToricCodeBulk.centerAnyon_electric_iso_vacuum`). It is `Center (VecG_Cat k G2)` in
`CenterFunctorZ2Equiv.lean`, and `SymTFT/ToricCodeBulk.lean` relates its four anyons to the modular
data of `GappedWalls.toricModular`.

The theorems of this file say that these centers have a braiding, which every
Drinfeld center has.
-/
import SKEFTHawking.SymTFT.Basic
import SKEFTHawking.SymTFT.BulkTQFT
import SKEFTHawking.SymTFT.DrinfeldCenterAsBulk
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.ZMod.Basic

namespace SKEFTHawking.SymTFT

open CategoryTheory

universe v u

/-! ## §1. The center of `Discrete G` -/

/-- **`dijkgraafWittenBulk G`**: the Drinfeld center of the discrete monoidal category on a monoid
`G`. Its objects are the central elements of `G` and its only morphisms are identities. It is not
the center of the category of `G`-graded vector spaces, which describes the Dijkgraaf-Witten theory
of a finite group. -/
abbrev dijkgraafWittenBulk (G : Type u) [Monoid G] : Type u :=
  Center (Discrete G)

instance (G : Type u) [Monoid G] : Category (dijkgraafWittenBulk G) :=
  inferInstance

noncomputable instance (G : Type u) [Monoid G] :
    MonoidalCategory (dijkgraafWittenBulk G) :=
  inferInstance

/-- `dijkgraafWittenBulk G` has a braiding, as every Drinfeld center. This is all that `Is3DTQFT`
says. -/
theorem dijkgraafWittenBulk_is3DTQFT (G : Type u) [Monoid G] :
    Is3DTQFT (dijkgraafWittenBulk G) :=
  drinfeldCenter_is3DTQFT (Discrete G)

/-! ## §2. The case `ZMod 2` -/

/-- **`toricCodeBulk`**: the Drinfeld center of the discrete monoidal category on the multiplicative
monoid of `ZMod 2`, which is not a group. It has two objects and only identity morphisms.

It is not the category of anyons of the toric code. That category is the center of `ℤ/2`-graded
complex vector spaces, which has four simple objects. See `SymTFT/ToricCodeBulk.lean`, where
`ToricCodeBulk.toricCodeBulk_not_equivalent` states that the two are not equivalent. -/
abbrev toricCodeBulk : Type :=
  dijkgraafWittenBulk (ZMod 2)

/-- `toricCodeBulk` has a braiding. This is not a statement about the toric code. -/
theorem toricCodeBulk_is3DTQFT : Is3DTQFT toricCodeBulk :=
  dijkgraafWittenBulk_is3DTQFT (ZMod 2)

end SKEFTHawking.SymTFT
