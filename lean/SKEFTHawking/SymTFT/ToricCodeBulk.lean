import SKEFTHawking.SymTFT.BulkInstances
import SKEFTHawking.SymTFT.ToricCodeLagrangianAnyons
import SKEFTHawking.SymTFT.A5VacuumPlusElectric
import SKEFTHawking.CenterFunctorZ2Equiv
import SKEFTHawking.GappedWalls

/-!
# The toric code: center, modular data and boundary vectors

The anyons of the toric code (Kitaev, Ann. Phys. 303 (2003) 2) are the simple objects of the center
of the category of `ℤ/2`-graded complex vector spaces. This file relates the descriptions of the
toric code in the library: `toricCodeBulk` of `SymTFT/BulkInstances.lean`, the objects of
`Center (VecG_Cat k G2)` in `CenterFunctorZ2Equiv.lean`, the labels `ToricAnyon` of
`ToricCodeCenter.lean`, and the modular data `GappedWalls.toricModular`. Everything here is
standard.

## Theorems about categories

* `toricCodeBulk` is the center of a discrete category. The objects of such a center are the central
  elements of the monoid (`centerDiscreteEquiv`) and its only morphisms are identities
  (`center_discrete_isDiscrete`). `toricCodeBulk` has two objects (`toricCodeBulk_card`) and is not
  equivalent to the center of graded modules (`toricCodeBulk_not_equivalent`).
* The four objects `centerAnyon k a` of the center of `ℤ/2`-graded `k`-modules are pairwise not
  isomorphic if `1 ≠ -1` in `k` (`centerAnyon_iso_iff`). Their tensor products follow the group law
  of `ℤ/2 × ℤ/2` (`centerAnyon_fusion`), and their braidings are multiples of the identity by the
  phases of `ToricCodeCenter.lean` (`centerAnyon_monodromy`, `centerAnyon_selfBraiding`).
* The fusion coefficients, the `S`-matrix and the twists of `toricModular` are those of the center:
  `toricModular_fusion_iff_center` if `1 ≠ -1` in `k`, and `toricModular_S_iff_center` and
  `toricModular_twist_iff_center` in characteristic zero.

## Comparisons of data

* `toricModular_fusion`, `toricModular_S` and `toricModular_twist` compare the tables of
  `ToricCodeCenter.lean` with those of `GappedWalls.lean`.
* `isBoundaryVector_iff_lagrangianAnyonSet`: the solutions of the boundary equations in natural
  numbers with vacuum entry 1 are the multiplicity vectors of the sets that satisfy
  `IsLagrangianAnyonSet`. Both sides are finite combinatorics, and no algebra object or boundary
  enters. In the literature the two solutions are the Lagrangian algebras `1 ⊕ e` and `1 ⊕ m`
  (Davydov, Müger, Nikshych and Ostrik, arXiv:1009.2117) and the two boundaries of the toric code
  (Bravyi and Kitaev, arXiv:quant-ph/9811052).

## What is not proved here

This file proves, over a field with `2 ≠ 0`, that there are no nonzero morphisms between different
anyons (`centerAnyon_hom_eq_zero`) and that endomorphisms are scalars (`centerAnyon_end`). It does
not prove that the objects `centerAnyon k a` are simple objects in the sense of `Simple`, that they
are all simple objects, that every object is a direct sum of them, or that the center is equivalent
to the modules over the quantum double of `ℤ/2`. These results are in
`ToricCodeCenterClassification.lean`: `centerAnyon_simple`, `simple_existsUnique_centerAnyon`,
`exists_isColimit_anyons` and `centerEquivDouble`. `GradedCenterTensor.lean` proves, for every
finite group, that the center of graded modules is equivalent to the modules over the quantum double
as a braided monoidal category (`toDoubleBraided`).

There is no pivotal or ribbon structure and no trace here. So `S` and the twists are compared with
scalars of braidings and not with their categorical definitions. Objects are not required to be
finite-dimensional.
-/

open CategoryTheory MonoidalCategory

namespace SKEFTHawking.SymTFT.ToricCodeBulk

open SKEFTHawking SKEFTHawking.CenterFunctorZ2 SKEFTHawking.CenterFunctorZ2Equiv

universe u

/-! ## 1. The center of a discrete monoidal category -/

section Discrete

variable (G : Type u) [Monoid G]

/-- An object of a discrete monoidal category has at most one half-braiding. -/
theorem halfBraiding_discrete_subsingleton (X : Discrete G) : Subsingleton (HalfBraiding X) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨β, _, _⟩ := a
  obtain ⟨β', _, _⟩ := b
  have h : β = β' := funext fun U => Iso.ext (Subsingleton.elim _ _)
  subst h
  rfl

/-- An object of a discrete monoidal category has a half-braiding exactly when the element of `G` is
central. -/
theorem nonempty_halfBraiding_discrete_iff (X : Discrete G) :
    Nonempty (HalfBraiding X) ↔ X.as ∈ Submonoid.center G := by
  rw [Submonoid.mem_center_iff]
  constructor
  · rintro ⟨b⟩ g
    exact (Discrete.eq_of_hom (b.β ⟨g⟩).hom).symm
  · intro h
    exact ⟨{ β := fun U => Discrete.eqToIso (h U.as).symm
             monoidal := fun _ _ => Subsingleton.elim _ _
             naturality := fun _ => Subsingleton.elim _ _ }⟩

/-- **The objects of the center of a discrete monoidal category** are the central elements of the
monoid, each with its unique half-braiding. This is a bijection of objects, not only of isomorphism
classes. -/
noncomputable def centerDiscreteEquiv : Center (Discrete G) ≃ Submonoid.center G where
  toFun X := ⟨X.1.as, (nonempty_halfBraiding_discrete_iff G X.1).mp ⟨X.2⟩⟩
  invFun g := ⟨⟨g.1⟩, ((nonempty_halfBraiding_discrete_iff G ⟨g.1⟩).mpr g.2).some⟩
  left_inv X := by
    have := halfBraiding_discrete_subsingleton G X.1
    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  right_inv _ := rfl

/-- **The center of a discrete monoidal category is discrete**: its only morphisms are
identities. -/
theorem center_discrete_isDiscrete : IsDiscrete (Center (Discrete G)) where
  subsingleton _ _ := ⟨fun _ _ => Center.ext _ _ (Subsingleton.elim _ _)⟩
  eq_of_hom {X Y} f := by
    obtain ⟨⟨x⟩, b⟩ := X
    obtain ⟨⟨y⟩, c⟩ := Y
    obtain rfl : x = y := Discrete.eq_of_hom f.f
    have := halfBraiding_discrete_subsingleton G ⟨x⟩
    rw [Subsingleton.elim b c]

end Discrete

/-- **`toricCodeBulk` has two objects**, the elements 0 and 1 of the multiplicative monoid of
`ZMod 2`. The center of the category of `ℤ/2`-graded vector spaces has four objects that are
pairwise not isomorphic, see `centerAnyon_iso_iff`. -/
theorem toricCodeBulk_card : Nat.card toricCodeBulk = 2 := by
  rw [Nat.card_congr (centerDiscreteEquiv (ZMod 2)),
    Nat.card_congr (Equiv.subtypeUnivEquiv fun x => ?_), Nat.card_zmod]
  exact Submonoid.mem_center_iff.mpr fun g => mul_comm g x

/-- **`toricCodeBulk` is not equivalent to the center of `ℤ/2`-graded `k`-modules** for a nontrivial
commutative ring `k`, as a category: the vacuum has two different endomorphisms, zero and the
identity, and `toricCodeBulk` has only identity morphisms. Instance: `k = ℂ`. -/
theorem toricCodeBulk_not_equivalent (k : Type) [CommRing k] [Nontrivial k] :
    IsEmpty (toricCodeBulk ≌ Center (VecG_Cat k G2)) := by
  refine ⟨fun E => ?_⟩
  have := center_discrete_isDiscrete (ZMod 2)
  let z : lineGraded k eAdd ⟶ lineGraded k eAdd := fun _ => 0
  let f : vacuumAnyon k ⟶ vacuumAnyon k := (Center.ofBraided (VecG_Cat k G2)).map z
  have h : f = 𝟙 _ := E.inverse.map_injective (Subsingleton.elim _ _)
  have h0 : (0 : ModuleCat.of k k ⟶ ModuleCat.of k k) = 𝟙 _ :=
    congrFun (congrArg Center.Hom.f h) eAdd
  have h1 := congrArg (fun g => g.hom (1 : k)) h0
  exact zero_ne_one h1

/-! ## 2. The modular data -/

/-- The anyons of `ToricCodeCenter.lean` in the order `1, e, m, ψ` of `GappedWalls.toricS`. -/
def anyonIndex : ToricAnyon ≃ Fin 4 where
  toFun
    | .vacuum => 0
    | .electric => 1
    | .magnetic => 2
    | .fermion => 3
  invFun := ![.vacuum, .electric, .magnetic, .fermion]
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The fusion coefficients of `toricModular` are those of `toricFusion`. This compares two tables.
The relation to the center is `toricModular_fusion_iff_center`. -/
theorem toricModular_fusion (a b c : ToricAnyon) :
    GappedWalls.toricModular.N (anyonIndex a) (anyonIndex b) (anyonIndex c) =
      if toricFusion a b = c then 1 else 0 := by
  change GappedWalls.toricFusion _ _ _ = _
  revert a b c
  decide

/-- The twists `(1, 1, 1, -1)` of `toricModular` are the self-braiding phases `braidingPhase a a`.
This compares two tables. The relation to the center is `toricModular_twist_iff_center`. -/
theorem toricModular_twist (a : ToricAnyon) :
    GappedWalls.toricModular.θ (anyonIndex a) = (braidingPhase a a : ℂ) := by
  change (![1, 1, 1, -1] : Fin 4 → ℂ) (anyonIndex a) = _
  cases a <;> simp [anyonIndex, braidingPhase, toricGrading, toricCharacter]

/-- The entries of the `S`-matrix of `toricModular` are half the double braiding phases
`braidingPhase a b * braidingPhase b a`. This compares two tables. The relation to the center is
`toricModular_S_iff_center`. -/
theorem toricModular_S (a b : ToricAnyon) :
    2 * GappedWalls.toricModular.S (anyonIndex a) (anyonIndex b) =
      ((braidingPhase a b * braidingPhase b a : ℤ) : ℂ) := by
  change 2 * ((GappedWalls.toricS (anyonIndex a) (anyonIndex b) : ℝ) : ℂ) = _
  cases a <;> cases b <;>
    simp [anyonIndex, braidingPhase, toricGrading, toricCharacter, GappedWalls.toricS] <;> norm_num

/-! ## 3. Boundary vectors -/

/-- **The boundary equations of the toric code, solved** over the complex numbers: `z_ψ = 0` and
`z_1 = z_e + z_m`. The solutions form a space of dimension two. -/
theorem toric_isBoundaryVector_iff (z : Fin 4 → ℂ) :
    GappedWalls.IsBoundaryVector GappedWalls.toricModular z ↔ z 3 = 0 ∧ z 0 = z 1 + z 2 := by
  have hS : ∀ a : Fin 4, (GappedWalls.toricModular.S.mulVec z) a =
      ∑ b : Fin 4, ((GappedWalls.toricS a b : ℝ) : ℂ) * z b := fun _ => rfl
  have hθ : GappedWalls.toricModular.θ = (![1, 1, 1, -1] : Fin 4 → ℂ) := rfl
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h2 (3 : Fin 4)
    rw [hθ] at h3
    have h3' : z 3 = 0 := by
      have : -z 3 = z 3 := by simpa using h3
      linear_combination (-1 / 2 : ℂ) * this
    have h0 := (hS 0).symm.trans (congrFun h1 (0 : Fin 4))
    simp only [Fin.sum_univ_four, GappedWalls.toricS, h3'] at h0
    simp at h0
    exact ⟨h3', by linear_combination (-2 : ℂ) * h0⟩
  · rintro ⟨h3, h0⟩
    have key : ∀ a : Fin 4, ∑ b : Fin 4, ((GappedWalls.toricS a b : ℝ) : ℂ) * z b = z a := by
      intro a
      fin_cases a <;> simp [Fin.sum_univ_four, GappedWalls.toricS, h3, h0] <;> ring
    have key2 : ∀ a : Fin 4, (![1, 1, 1, -1] : Fin 4 → ℂ) a * z a = z a := by
      intro a
      fin_cases a <;> simp [h3]
    exact ⟨funext fun a => (hS a).trans (key a), key2⟩

/-- **The integral boundary vectors of the toric code.** Among the vectors of natural numbers with
vacuum entry 1, the solutions of the boundary equations are `(1, 1, 0, 0)` and `(1, 0, 1, 0)`, in
the order `1, e, m, ψ`. None of the conditions nonnegative, integral and normalized can be dropped,
see `toric_boundaryVector_controls`. -/
theorem toric_integral_isBoundaryVector_iff (z : Fin 4 → ℕ) (h0 : z 0 = 1) :
    GappedWalls.IsBoundaryVector GappedWalls.toricModular (fun i : Fin 4 => (z i : ℂ)) ↔
      z = ![1, 1, 0, 0] ∨ z = ![1, 0, 1, 0] := by
  rw [toric_isBoundaryVector_iff]
  constructor
  · rintro ⟨h3, h⟩
    have h3' : z 3 = 0 := by exact_mod_cast h3
    have h' : z 0 = z 1 + z 2 := by exact_mod_cast h
    rcases Nat.eq_zero_or_pos (z 2) with h2 | h2
    · left
      have h1 : z 1 = 1 := by omega
      ext i
      fin_cases i <;> simp [h0, h1, h2, h3']
    · right
      have h1 : z 1 = 0 := by omega
      have h2' : z 2 = 1 := by omega
      ext i
      fin_cases i <;> simp [h0, h1, h2', h3']
  · rintro (rfl | rfl) <;> simp

/-- The multiplicity vector of a set of anyons: 1 for the anyons in the set and 0 for the others, in
the order `1, e, m, ψ`. -/
def anyonMultiplicity (S : Finset ToricAnyon) (i : Fin 4) : ℕ :=
  if anyonIndex.symm i ∈ S then 1 else 0

/-- **The two classifications agree.** A vector of natural numbers with vacuum entry 1 solves the
boundary equations `S z = z`, `θ_a z_a = z_a` of the toric code exactly when it is the multiplicity
vector of a set of anyons that satisfies `IsLagrangianAnyonSet`. Both sides have the two solutions
`{1, e}` and `{1, m}`. This is a comparison of two conditions on finite data. It does not construct
a Lagrangian algebra or a boundary. Instance: `z = (1, 1, 0, 0)`, see
`GappedWalls.toric_boundary`. -/
theorem isBoundaryVector_iff_lagrangianAnyonSet (z : Fin 4 → ℕ) (h0 : z 0 = 1) :
    GappedWalls.IsBoundaryVector GappedWalls.toricModular (fun i : Fin 4 => (z i : ℂ)) ↔
      ∃ S : Finset ToricAnyon, IsLagrangianAnyonSet S ∧ z = anyonMultiplicity S := by
  have he : anyonMultiplicity lagrangianElectricSet = ![1, 1, 0, 0] := by decide
  have hm : anyonMultiplicity lagrangianMagneticSet = ![1, 0, 1, 0] := by decide
  rw [toric_integral_isBoundaryVector_iff z h0]
  constructor
  · rintro (h | h)
    · exact ⟨_, isLagrangianAnyonSet_electric, h.trans he.symm⟩
    · exact ⟨_, isLagrangianAnyonSet_magnetic, h.trans hm.symm⟩
  · rintro ⟨S, hS, rfl⟩
    rcases isLagrangianAnyonSet_classification S hS with rfl | rfl
    · exact Or.inl he
    · exact Or.inr hm

/-- **Each condition on the vector is needed.** Three solutions of the boundary equations that are
not the multiplicity vector of a set of anyons:
* `(1, 1/2, 1/2, 0)`, nonnegative with vacuum entry 1, and not integral. It is the mean of the two
  solutions of `toric_integral_isBoundaryVector_iff`.
* `(2, 1, 1, 0)`, in natural numbers, with vacuum entry 2. It is the sum of the two.
* `(1, 2, -1, 0)`, in integers with vacuum entry 1, and not nonnegative. -/
theorem toric_boundaryVector_controls :
    ∀ v ∈ ({![1, 1 / 2, 1 / 2, 0], ![2, 1, 1, 0], ![1, 2, -1, 0]} : Set (Fin 4 → ℂ)),
      GappedWalls.IsBoundaryVector GappedWalls.toricModular v ∧
        ∀ S : Finset ToricAnyon, v ≠ fun i => (anyonMultiplicity S i : ℂ) := by
  have h01 : ∀ S i, (anyonMultiplicity S i : ℂ) = 0 ∨ (anyonMultiplicity S i : ℂ) = 1 := by
    intro S i
    unfold anyonMultiplicity
    split_ifs <;> simp
  rintro v (rfl | rfl | rfl) <;>
    refine ⟨(toric_isBoundaryVector_iff _).mpr (by norm_num), fun S h => ?_⟩
  · have h1 := congrFun h 1
    rcases h01 S 1 with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
  · have h1 := congrFun h 0
    rcases h01 S 0 with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
  · have h1 := congrFun h 1
    rcases h01 S 1 with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1

/-! ## 4. The four anyons in the center of `ℤ/2`-graded modules -/

section Center

/-- Naturality of a twisted braiding. -/
private lemma twisted_comm {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {V W : C} (f : V ⟶ W) {U : C} (s : U ⟶ U) :
    f ▷ U ≫ (β_ W U).hom ≫ s ▷ W = ((β_ V U).hom ≫ s ▷ V) ≫ U ◁ f := by
  rw [BraidedCategory.braiding_naturality_left_assoc, whisker_exchange, Category.assoc]

/-- The tensor product of two twisted braidings. -/
private lemma twisted_tensor {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (V W : C) {U : C} (s t : U ⟶ U) :
    (α_ V W U).hom ≫ V ◁ ((β_ W U).hom ≫ t ▷ W) ≫ (α_ V U W).inv ≫
        ((β_ V U).hom ≫ s ▷ V) ▷ W ≫ (α_ U V W).hom =
      (β_ (V ⊗ W) U).hom ≫ (t ≫ s) ▷ (V ⊗ W) := by
  rw [BraidedCategory.braiding_tensor_left_hom]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (V ◁ t),
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_left, associator_naturality_left_assoc]

variable (k : Type) [CommRing k]

/-- The anyons of `ToricCodeCenter.lean` as objects of the center of `ℤ/2`-graded `k`-modules: the
module `k` in degree 0 for `1` and `e` and in degree 1 for `m` and `ψ`, with the half-braiding
twisted by the sign character of `ℤ/2` for `e` and `ψ`. The objects are those of
`CenterFunctorZ2Equiv.lean`. -/
noncomputable def centerAnyon : ToricAnyon → Center (VecG_Cat k G2)
  | .vacuum => vacuumAnyon k
  | .electric => electricAnyon k
  | .magnetic => magneticAnyon k
  | .fermion => fermionAnyon k

/-- The action of the character of an anyon on a graded module. -/
private noncomputable def charEndo (a : ToricAnyon) (U : VecG_Cat k G2) : U ⟶ U :=
  match a with
  | .vacuum => 𝟙 U
  | .electric => signEndo k U
  | .magnetic => 𝟙 U
  | .fermion => signEndo k U

private lemma centerAnyon_β (a : ToricAnyon) (U : VecG_Cat k G2) :
    ((centerAnyon k a).2.β U).hom =
      (β_ (centerAnyon k a).1 U).hom ≫ charEndo k a U ▷ (centerAnyon k a).1 := by
  cases a
  · exact (by rw [id_whiskerRight, Category.comp_id] :
      (β_ (lineGraded k eAdd) U).hom =
        (β_ (lineGraded k eAdd) U).hom ≫ 𝟙 U ▷ lineGraded k eAdd)
  · rfl
  · exact (by rw [id_whiskerRight, Category.comp_id] :
      (β_ (lineGraded k aAdd) U).hom =
        (β_ (lineGraded k aAdd) U).hom ≫ 𝟙 U ▷ lineGraded k aAdd)
  · rfl

private lemma charEndo_comp (a b : ToricAnyon) (U : VecG_Cat k G2) :
    charEndo k b U ≫ charEndo k a U = charEndo k (toricFusion a b) U := by
  cases a <;> cases b <;> simp [charEndo, toricFusion, signEndo_sq]

private lemma centerAnyon_tensor_β (a b : ToricAnyon) (U : VecG_Cat k G2) :
    ((centerAnyon k a ⊗ centerAnyon k b).2.β U).hom =
      (β_ ((centerAnyon k a).1 ⊗ (centerAnyon k b).1) U).hom ≫
        charEndo k (toricFusion a b) U ▷ ((centerAnyon k a).1 ⊗ (centerAnyon k b).1) := by
  rw [← charEndo_comp, ← twisted_tensor, ← centerAnyon_β, ← centerAnyon_β]
  rfl

private lemma eq_eAdd_or_eq_aAdd (n : Additive G2) : n = eAdd ∨ n = aAdd := by
  revert n
  decide

private lemma isZero_line_e : Limits.IsZero (lineGraded k eAdd aAdd) :=
  ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit)

private lemma isZero_line_a : Limits.IsZero (lineGraded k aAdd eAdd) :=
  ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit)

private lemma line_e_iso_unit : Nonempty (lineGraded k eAdd ≅ 𝟙_ (VecG_Cat k G2)) := by
  have h : ∀ n, Nonempty (lineGraded k eAdd n ≅ (𝟙_ (VecG_Cat k G2)) n) := by
    intro n
    rcases eq_eAdd_or_eq_aAdd n with rfl | rfl
    · exact ⟨Iso.refl (𝟙_ (ModuleCat k))⟩
    · exact ⟨(isZero_line_e k).iso (Limits.IsInitial.isZero
        (GradedObject.Monoidal.isInitialTensorUnitApply aAdd (by decide)))⟩
  exact ⟨{ hom := fun n => (h n).some.hom
           inv := fun n => (h n).some.inv
           hom_inv_id := funext fun n => (h n).some.hom_inv_id
           inv_hom_id := funext fun n => (h n).some.inv_hom_id }⟩

private lemma centerAnyon_underlying (a b : ToricAnyon) :
    Nonempty ((centerAnyon k a).1 ⊗ (centerAnyon k b).1 ≅ (centerAnyon k (toricFusion a b)).1) := by
  obtain ⟨u⟩ := line_e_iso_unit k
  have hl : ∀ L : VecG_Cat k G2, Nonempty (lineGraded k eAdd ⊗ L ≅ L) :=
    fun L => ⟨whiskerRightIso u L ≪≫ λ_ L⟩
  have hr : ∀ L : VecG_Cat k G2, Nonempty (L ⊗ lineGraded k eAdd ≅ L) :=
    fun L => ⟨whiskerLeftIso L u ≪≫ ρ_ L⟩
  have haa : Nonempty (lineGraded k aAdd ⊗ lineGraded k aAdd ≅ lineGraded k eAdd) :=
    ⟨uu_iso_graded k ≪≫ u.symm⟩
  cases a <;> cases b <;> first | exact hl _ | exact hr _ | exact haa

/-- **Fusion in the center.** The tensor product of two anyons is the anyon given by `toricFusion`,
the group law of `ℤ/2 × ℤ/2`. This is an isomorphism in the center, compatible with the
half-braidings. -/
theorem centerAnyon_fusion (a b : ToricAnyon) :
    Nonempty (centerAnyon k a ⊗ centerAnyon k b ≅ centerAnyon k (toricFusion a b)) := by
  obtain ⟨φ⟩ := centerAnyon_underlying k a b
  let f : centerAnyon k a ⊗ centerAnyon k b ⟶ centerAnyon k (toricFusion a b) :=
    { f := φ.hom
      comm := fun U => by
        rw [centerAnyon_β, centerAnyon_tensor_β]
        exact twisted_comm φ.hom _ }
  have : IsIso f.f := φ.isIso_hom
  exact ⟨Center.isoMk f⟩

/-- The vacuum anyon is the unit object of the center. -/
theorem centerAnyon_vacuum : Nonempty (centerAnyon k .vacuum ≅ 𝟙_ (Center (VecG_Cat k G2))) := by
  obtain ⟨u⟩ := line_e_iso_unit k
  exact ⟨(Center.ofBraided (VecG_Cat k G2)).mapIso u ≪≫
    (Functor.Monoidal.εIso (Center.ofBraided (VecG_Cat k G2))).symm⟩

private lemma signEndo_line_e : signEndo k (lineGraded k eAdd) = 𝟙 _ := by
  funext n
  rcases eq_eAdd_or_eq_aAdd n with rfl | rfl
  · exact signEndo_eAdd k _
  · exact (isZero_line_e k).eq_of_src _ _

private lemma signEndo_line_a : signEndo k (lineGraded k aAdd) = -𝟙 _ := by
  funext n
  rcases eq_eAdd_or_eq_aAdd n with rfl | rfl
  · exact (isZero_line_a k).eq_of_src _ _
  · exact signEndo_aAdd k _

private lemma charEndo_centerAnyon (a b : ToricAnyon) :
    charEndo k a (centerAnyon k b).1 = braidingPhase a b • 𝟙 (centerAnyon k b).1 := by
  have he := signEndo_line_e k
  have ha := signEndo_line_a k
  have h1 : ∀ U : VecG_Cat k G2, 𝟙 U = (1 : ℤ) • 𝟙 U := fun U => (one_smul ℤ _).symm
  have h2 : ∀ U : VecG_Cat k G2, -𝟙 U = (-1 : ℤ) • 𝟙 U := fun U => (neg_one_zsmul _).symm
  cases a <;> cases b <;>
    first
    | exact h1 _
    | exact he.trans (h1 _)
    | exact ha.trans (h2 _)

/-- The braiding of two anyons in the center is the braiding of graded modules times
`braidingPhase`. -/
theorem centerAnyon_braiding (a b : ToricAnyon) :
    (β_ (centerAnyon k a) (centerAnyon k b)).hom.f =
      braidingPhase a b • (β_ (centerAnyon k a).1 (centerAnyon k b).1).hom := by
  refine (centerAnyon_β k a (centerAnyon k b).1).trans ?_
  have h : (braidingPhase a b • 𝟙 (centerAnyon k b).1) ▷ (centerAnyon k a).1 =
      braidingPhase a b • 𝟙 ((centerAnyon k b).1 ⊗ (centerAnyon k a).1) := by
    rw [← id_whiskerRight]
    exact (tensorRight (centerAnyon k a).1).map_zsmul
  rw [charEndo_centerAnyon, h, Preadditive.comp_zsmul, Category.comp_id]

/-- The braiding of graded modules is symmetric. -/
private lemma vecG_symmetry (X Y : VecG_Cat k G2) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := by
  funext n
  have hι : ∀ (X Y : VecG_Cat k G2) (p : GradedObject.Monoidal.tensorObj X Y n ⟶
      GradedObject.Monoidal.tensorObj Y X n) (_ : p = (β_ X Y).hom n) (i j : Additive G2)
      (hij : i + j = n) (hji : j + i = n),
      GradedObject.Monoidal.ιTensorObj X Y i j n hij ≫ p =
        (β_ (X i) (Y j)).hom ≫ GradedObject.Monoidal.ιTensorObj Y X j i n hji := by
    intro X Y p hp i j hij hji
    rw [hp, vecG_braiding_hom_apply]
    exact GradedObject.Monoidal.ι_tensorObjDesc _ i j hij
  have key : ∀ (p : GradedObject.Monoidal.tensorObj X Y n ⟶ GradedObject.Monoidal.tensorObj Y X n)
      (q : GradedObject.Monoidal.tensorObj Y X n ⟶ GradedObject.Monoidal.tensorObj X Y n)
      (_ : p = (β_ X Y).hom n) (_ : q = (β_ Y X).hom n), p ≫ q = 𝟙 _ := by
    intro p q hp hq
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j hij => ?_
    have hji : j + i = n := by rw [add_comm, hij]
    rw [← Category.assoc, hι X Y p hp i j hij hji, Category.assoc, hι Y X q hq j i hji hij,
      SymmetricCategory.symmetry_assoc, Category.comp_id]
  exact key _ _ rfl rfl

private lemma zsmul_comp_zsmul {C : Type*} [Category* C] [Preadditive C] {X Y Z : C} (m n : ℤ)
    (f : X ⟶ Y) (g : Y ⟶ Z) : (m • f) ≫ (n • g) = (m * n) • (f ≫ g) := by
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]

/-- **The double braiding in the center** of the anyons `a` and `b` is
`braidingPhase a b * braidingPhase b a` times the identity. For `e` and `m` it is -1. The statement
is about the underlying morphism of graded modules, which determines the morphism in the center. -/
theorem centerAnyon_monodromy (a b : ToricAnyon) :
    ((β_ (centerAnyon k a) (centerAnyon k b)).hom ≫
        (β_ (centerAnyon k b) (centerAnyon k a)).hom).f =
      (braidingPhase a b * braidingPhase b a) • 𝟙 (centerAnyon k a ⊗ centerAnyon k b).1 := by
  rw [Center.comp_f, centerAnyon_braiding, centerAnyon_braiding]
  exact (zsmul_comp_zsmul _ _ _ _).trans
    (congrArg ((braidingPhase a b * braidingPhase b a) • ·) (vecG_symmetry k _ _))

private lemma isZero_line (d i : Additive G2) (hi : i ≠ d) :
    Limits.IsZero (lineGraded k d i) := by
  have h : lineGraded k d i = ModuleCat.of k PUnit := by simp [lineGraded, singleGraded, hi]
  rw [h]
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit)

private lemma line_braiding_diag (d : Additive G2) :
    (β_ (lineGraded k d d) (lineGraded k d d)).hom = 𝟙 _ := by
  have hu : lineGraded k d d = 𝟙_ (ModuleCat k) := by simp [lineGraded, singleGraded]; rfl
  rw [hu, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

private lemma line_braiding_component (d i j n : Additive G2) (hij : i + j = n)
    (hji : j + i = n) :
    (β_ (lineGraded k d i) (lineGraded k d j)).hom ≫
        GradedObject.Monoidal.ιTensorObj (lineGraded k d) (lineGraded k d) j i n hji =
      GradedObject.Monoidal.ιTensorObj (lineGraded k d) (lineGraded k d) i j n hij := by
  by_cases hi : i = d
  · by_cases hj : j = d
    · subst hi
      subst hj
      rw [line_braiding_diag, Category.id_comp]
    · exact (Functor.map_isZero (tensorLeft _) (isZero_line k d j hj)).eq_of_src _ _
  · exact (Functor.map_isZero (tensorRight _) (isZero_line k d i hi)).eq_of_src _ _

private lemma line_braiding_self (d : Additive G2) :
    (β_ (lineGraded k d) (lineGraded k d)).hom = 𝟙 _ := by
  funext n
  rw [vecG_braiding_hom_apply]
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j hij => ?_
  rw [GradedObject.Monoidal.ι_tensorObjDesc]
  exact (line_braiding_component k d i j n hij _).trans (Category.comp_id _).symm

/-- **The self-braiding in the center** of the anyon `a` is `braidingPhase a a` times the identity:
-1 for `ψ` and 1 for the others. For an invertible object of dimension 1 this number is the
twist. -/
theorem centerAnyon_selfBraiding (a : ToricAnyon) :
    (β_ (centerAnyon k a) (centerAnyon k a)).hom.f =
      braidingPhase a a • 𝟙 (centerAnyon k a ⊗ centerAnyon k a).1 := by
  rw [centerAnyon_braiding]
  congr 1
  cases a
  · exact line_braiding_self k eAdd
  · exact line_braiding_self k eAdd
  · exact line_braiding_self k aAdd
  · exact line_braiding_self k aAdd

/-- Tensoring with an object whose square is the unit is faithful. -/
private lemma whiskerLeft_injective {C : Type*} [Category* C] [MonoidalCategory C] {U V W : C}
    (φ : U ⊗ U ≅ 𝟙_ C) {g h : V ⟶ W} (e : U ◁ g = U ◁ h) : g = h := by
  have e1 : (U ⊗ U) ◁ g = (U ⊗ U) ◁ h := by
    rw [tensor_whiskerLeft, tensor_whiskerLeft, e]
  have e2 : 𝟙_ C ◁ g = 𝟙_ C ◁ h := by
    rw [← cancel_epi (φ.hom ▷ V), ← whisker_exchange, ← whisker_exchange, e1]
  rw [id_whiskerLeft, id_whiskerLeft, cancel_epi, cancel_mono] at e2
  exact e2

private lemma hom_eq_neg {a b : ToricAnyon} (h : toricCharacter a ≠ toricCharacter b)
    (f : centerAnyon k a ⟶ centerAnyon k b) : f.f = -f.f := by
  let U := lineGraded k aAdd
  have h1 := f.comm U
  rw [centerAnyon_β, centerAnyon_β, twisted_comm, Category.assoc, Category.assoc,
    cancel_epi] at h1
  have hs : charEndo k a U = -charEndo k b U := by
    have ha : signEndo k U = -𝟙 U := signEndo_line_a k
    cases a <;> cases b <;>
      first
      | exact absurd rfl h
      | exact ha
      | exact (neg_eq_iff_eq_neg.mpr ha).symm
  have hs2 : charEndo k b U ≫ charEndo k b U = 𝟙 U := by
    cases b
    · exact Category.comp_id _
    · exact signEndo_sq k U
    · exact Category.comp_id _
    · exact signEndo_sq k U
  rw [hs] at h1
  have hn : (-charEndo k b U) ▷ (centerAnyon k a).1 = -(charEndo k b U ▷ (centerAnyon k a).1) :=
    (tensorRight (centerAnyon k a).1).map_neg
  have hn' : U ◁ (-f.f) = -(U ◁ f.f) := (tensorLeft U).map_neg
  refine whiskerLeft_injective (uu_iso_graded k) (?_ : U ◁ f.f = U ◁ (-f.f))
  rw [hn']
  rw [hn, Preadditive.neg_comp] at h1
  have h2 := congrArg (fun g => charEndo k b U ▷ (centerAnyon k a).1 ≫ g) h1
  simp only [Preadditive.comp_neg, ← comp_whiskerRight_assoc, hs2, id_whiskerRight,
    Category.id_comp] at h2
  exact h2

/-- A multiple `m • 𝟙` of the identity of an anyon determines `m` as an element of `k`. -/
private lemma zsmul_id_eval (a : ToricAnyon) (m n : ℤ)
    (h : m • 𝟙 (centerAnyon k a).1 = n • 𝟙 (centerAnyon k a).1) : (m : k) = n := by
  have key : ∀ d : Additive G2, (m • 𝟙 (lineGraded k d) = n • 𝟙 (lineGraded k d)) →
      (∃ φ : (lineGraded k d ⟶ lineGraded k d) →+ k, φ (𝟙 _) = 1) → (m : k) = n := by
    rintro d h ⟨φ, hφ⟩
    have h1 := congrArg φ h
    rwa [map_zsmul, map_zsmul, hφ, zsmul_one, zsmul_one] at h1
  have he : ∃ φ : (lineGraded k eAdd ⟶ lineGraded k eAdd) →+ k, φ (𝟙 _) = 1 :=
    ⟨AddMonoidHom.mk' (fun g => (g eAdd).hom (1 : k)) fun _ _ => rfl, rfl⟩
  have ha : ∃ φ : (lineGraded k aAdd ⟶ lineGraded k aAdd) →+ k, φ (𝟙 _) = 1 :=
    ⟨AddMonoidHom.mk' (fun g => (g aAdd).hom (1 : k)) fun _ _ => rfl, rfl⟩
  cases a
  · exact key eAdd h he
  · exact key eAdd h he
  · exact key aAdd h ha
  · exact key aAdd h ha

private lemma zsmul_id_tensor_iff [CharZero k] (a b : ToricAnyon) (m n : ℤ) :
    m • 𝟙 ((centerAnyon k a).1 ⊗ (centerAnyon k b).1) =
      n • 𝟙 ((centerAnyon k a).1 ⊗ (centerAnyon k b).1) ↔ m = n := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨φ⟩ := centerAnyon_underlying k a b
  have h1 := congrArg (fun g => φ.inv ≫ g ≫ φ.hom) h
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
    Iso.inv_hom_id] at h1
  exact_mod_cast zsmul_id_eval k _ m n h1

private lemma id_ne_neg_id (hk : (1 : k) ≠ -1) (a : ToricAnyon) :
    𝟙 (centerAnyon k a).1 ≠ -𝟙 (centerAnyon k a).1 := by
  intro h
  refine hk ?_
  cases a
  · exact congrArg (fun g => g.hom (1 : k)) (congrFun h eAdd)
  · exact congrArg (fun g => g.hom (1 : k)) (congrFun h eAdd)
  · exact congrArg (fun g => g.hom (1 : k)) (congrFun h aAdd)
  · exact congrArg (fun g => g.hom (1 : k)) (congrFun h aAdd)

private lemma isEmpty_line_iso (hk : (1 : k) ≠ -1) :
    IsEmpty (lineGraded k eAdd ≅ lineGraded k aAdd) := by
  refine ⟨fun φ => id_ne_neg_id k hk .vacuum ?_⟩
  change 𝟙 (lineGraded k eAdd) = -𝟙 (lineGraded k eAdd)
  funext n
  rcases eq_eAdd_or_eq_aAdd n with rfl | rfl
  · exact ((isZero_line_a k).of_iso ((GradedObject.eval eAdd).mapIso φ)).eq_of_src _ _
  · exact (isZero_line_e k).eq_of_src _ _

/-- **The four anyons are pairwise not isomorphic in the center**, if `1 ≠ -1` in `k`. Instance:
`k = ℂ`. The condition cannot be dropped, see `centerAnyon_electric_iso_vacuum`. -/
theorem centerAnyon_iso_iff (hk : (1 : k) ≠ -1) (a b : ToricAnyon) :
    Nonempty (centerAnyon k a ≅ centerAnyon k b) ↔ a = b := by
  refine ⟨fun ⟨φ⟩ => ?_, fun h => h ▸ ⟨Iso.refl _⟩⟩
  have hchar : toricCharacter a = toricCharacter b := by
    by_contra h
    refine id_ne_neg_id k hk a ?_
    have e : φ.hom.f ≫ φ.inv.f = 𝟙 (centerAnyon k a).1 := congrArg Center.Hom.f φ.hom_inv_id
    rw [← e, ← Preadditive.neg_comp, ← hom_eq_neg k h φ.hom]
  have ψ : (centerAnyon k a).1 ≅ (centerAnyon k b).1 := (Center.forget _).mapIso φ
  have hn := isEmpty_line_iso k hk
  cases a <;> cases b <;>
    first
    | rfl
    | exact absurd hchar (by decide)
    | exact (hn.false ψ).elim
    | exact (hn.false ψ.symm).elim

/-- If `1 = -1` in `k`, the sign character is trivial and the anyon `e` is isomorphic to the vacuum
in the center. Instance: `k = ZMod 2`. -/
theorem centerAnyon_electric_iso_vacuum (hk : (1 : k) = -1) :
    Nonempty (centerAnyon k .electric ≅ centerAnyon k .vacuum) := by
  have hs : ∀ U : VecG_Cat k G2, signEndo k U = 𝟙 U := by
    intro U
    funext n
    rcases eq_eAdd_or_eq_aAdd n with rfl | rfl
    · exact signEndo_eAdd k U
    · rw [signEndo_aAdd]
      apply ModuleCat.hom_ext
      ext v
      change -v = v
      rw [← neg_one_smul k v, ← hk, one_smul]
  let f : centerAnyon k .electric ⟶ centerAnyon k .vacuum :=
    { f := 𝟙 (lineGraded k eAdd)
      comm := fun U => by
        rw [centerAnyon_β, centerAnyon_β]
        refine (twisted_comm (𝟙 (lineGraded k eAdd)) _).trans ?_
        change ((β_ (lineGraded k eAdd) U).hom ≫ 𝟙 U ▷ _) ≫ _ =
          ((β_ (lineGraded k eAdd) U).hom ≫ signEndo k U ▷ _) ≫ _
        rw [hs]
        rfl }
  have : IsIso f.f := inferInstanceAs (IsIso (𝟙 (lineGraded k eAdd)))
  exact ⟨Center.isoMk f⟩

/-- **There are no nonzero morphisms between different anyons** over a field in which `2 ≠ 0`.
Instance: `k = ℂ`, `a = e`, `b` the vacuum. -/
theorem centerAnyon_hom_eq_zero (k : Type) [Field k] (h2 : (2 : k) ≠ 0) {a b : ToricAnyon}
    (hab : a ≠ b) (f : centerAnyon k a ⟶ centerAnyon k b) : f.f = 0 := by
  by_cases h : toricCharacter a = toricCharacter b
  · funext n
    have h0 : Limits.IsZero ((centerAnyon k a).1 n) ∨ Limits.IsZero ((centerAnyon k b).1 n) := by
      have he := isZero_line_e k
      rcases eq_eAdd_or_eq_aAdd n with rfl | rfl <;> cases a <;> cases b <;>
        first
        | exact absurd rfl hab
        | exact absurd h (by decide)
        | exact Or.inl he
        | exact Or.inr he
    rcases h0 with h0 | h0
    · exact h0.eq_of_src _ _
    · exact h0.eq_of_tgt _ _
  · have hf := hom_eq_neg k h f
    funext n
    apply ModuleCat.hom_ext
    ext v
    have hv : (f.f n).hom v = -(f.f n).hom v := congrArg (fun g => g.hom v) (congrFun hf n)
    have hv2 : (2 : k) • (f.f n).hom v = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hv
    exact (smul_eq_zero.mp hv2).resolve_left h2

/-- **Endomorphisms of an anyon are scalars**: an endomorphism acts on the underlying graded module
as multiplication by one element of `k`. -/
theorem centerAnyon_end (a : ToricAnyon) (f : centerAnyon k a ⟶ centerAnyon k a) :
    ∃ c : k, ∀ (n : Additive G2) (v : (centerAnyon k a).1 n), (f.f n).hom v = c • v := by
  have key : ∀ (M : ModuleCat k) (_ : M = ModuleCat.of k k) (g : M ⟶ M),
      ∃ c : k, ∀ v : M, g.hom v = c • v := by
    rintro _ rfl g
    refine ⟨g.hom (1 : k), fun v => ?_⟩
    change g.hom (v : k) = g.hom (1 : k) * v
    have := g.hom.map_smul (v : k) (1 : k)
    rw [smul_eq_mul, mul_one] at this
    rw [this, smul_eq_mul, mul_comm]
  have hz : ∀ (M : ModuleCat k) (_ : Limits.IsZero M) (g : M ⟶ M) (c : k) (v : M),
      g.hom v = c • v := by
    intro M hM g c v
    have := ModuleCat.subsingleton_of_isZero hM
    exact Subsingleton.elim _ _
  have he : ∀ g : lineGraded k eAdd ⟶ lineGraded k eAdd,
      ∃ c : k, ∀ n (v : lineGraded k eAdd n), (g n).hom v = c • v := by
    intro g
    obtain ⟨c, hc⟩ := key _ rfl (g eAdd)
    refine ⟨c, fun n => ?_⟩
    rcases eq_eAdd_or_eq_aAdd n with rfl | rfl
    · exact hc
    · exact hz _ (isZero_line_e k) _ c
  have ha : ∀ g : lineGraded k aAdd ⟶ lineGraded k aAdd,
      ∃ c : k, ∀ n (v : lineGraded k aAdd n), (g n).hom v = c • v := by
    intro g
    obtain ⟨c, hc⟩ := key _ rfl (g aAdd)
    refine ⟨c, fun n => ?_⟩
    rcases eq_eAdd_or_eq_aAdd n with rfl | rfl
    · exact hz _ (isZero_line_a k) _ c
    · exact hc
  cases a
  · exact he f.f
  · exact he f.f
  · exact ha f.f
  · exact ha f.f

/-! ## 5. The center and the modular data -/

/-- **The fusion coefficients of `toricModular` are the fusion rules of the center**: the
coefficient `N_ab^c` is 1 exactly when `a ⊗ b` is isomorphic to `c` in the center. Instance:
`k = ℂ`. -/
theorem toricModular_fusion_iff_center (hk : (1 : k) ≠ -1) (a b c : ToricAnyon) :
    GappedWalls.toricModular.N (anyonIndex a) (anyonIndex b) (anyonIndex c) = 1 ↔
      Nonempty (centerAnyon k a ⊗ centerAnyon k b ≅ centerAnyon k c) := by
  obtain ⟨φ⟩ := centerAnyon_fusion k a b
  have h : Nonempty (centerAnyon k a ⊗ centerAnyon k b ≅ centerAnyon k c) ↔
      toricFusion a b = c := by
    rw [← centerAnyon_iso_iff k hk]
    exact ⟨fun ⟨ψ⟩ => ⟨φ.symm ≪≫ ψ⟩, fun ⟨ψ⟩ => ⟨φ ≪≫ ψ⟩⟩
  rw [h, toricModular_fusion]
  split_ifs with h' <;> simp [h']

/-- **The `S`-matrix of `toricModular` is the double braiding of the center**, divided by the total
quantum dimension 2: the double braiding of `a` and `b` is `n` times the identity exactly when
`2 S_ab = n`. Such an `n` exists by `centerAnyon_monodromy`. Instance: `k = ℂ`. -/
theorem toricModular_S_iff_center [CharZero k] (a b : ToricAnyon) (n : ℤ) :
    ((β_ (centerAnyon k a) (centerAnyon k b)).hom ≫
        (β_ (centerAnyon k b) (centerAnyon k a)).hom).f =
      n • 𝟙 (centerAnyon k a ⊗ centerAnyon k b).1 ↔
      2 * GappedWalls.toricModular.S (anyonIndex a) (anyonIndex b) = n := by
  rw [centerAnyon_monodromy, toricModular_S, Int.cast_inj]
  exact zsmul_id_tensor_iff k a b _ n

/-- **The twists of `toricModular` are the self-braidings of the center**: the braiding of `a` with
itself is `n` times the identity exactly when `θ_a = n`. Such an `n` exists by
`centerAnyon_selfBraiding`. Instance: `k = ℂ`. -/
theorem toricModular_twist_iff_center [CharZero k] (a : ToricAnyon) (n : ℤ) :
    (β_ (centerAnyon k a) (centerAnyon k a)).hom.f =
      n • 𝟙 (centerAnyon k a ⊗ centerAnyon k a).1 ↔
      GappedWalls.toricModular.θ (anyonIndex a) = n := by
  rw [centerAnyon_selfBraiding, toricModular_twist, Int.cast_inj]
  exact zsmul_id_tensor_iff k a a _ n

end Center

end SKEFTHawking.SymTFT.ToricCodeBulk
