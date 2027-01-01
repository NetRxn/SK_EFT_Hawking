import SKEFTHawking.CenterFunctorZ2Equiv
import SKEFTHawking.SymTFT.VecGPreadditive

/-!
# The half-braiding with the generator of `ℤ/2` is an involution

An object of the Drinfeld center of the category of `ℤ/2`-graded `k`-modules is a graded module with
a half-braiding. Its half-braiding with the module `k` in degree 1 gives an endomorphism of the
graded module, the action of the generator of `ℤ/2`. `CenterFunctorZ2Equiv.lean` extracts the two
components of this endomorphism and states that their squares are the identity as two tracked
hypotheses, `H_CFZ2_sq_e` and `H_CFZ2_sq_a`. Both are true for every commutative ring `k` in `Type`,
and this file proves them.

## The proof

Write `U` for the module `k` in degree 1. Since `U ⊗ U` is isomorphic to the unit, tensoring with
`U` is full and faithful (`tensorRight_full_faithful`). Hence the half-braiding of `X` with `U` is
`r ▷ U` followed by the braiding of graded modules, for a unique endomorphism `r`. By the
compatibility of half-braidings with tensor products, the half-braiding with `U ⊗ U` is then
`(r ≫ r) ▷ (U ⊗ U)` followed by the braiding (`twisted_monoidal`). By naturality
along `U ⊗ U ≅ 𝟙` it is the braiding itself, so `r ≫ r` is the identity
(`halfBraiding_eq_involution`). The argument holds in every braided category and needs no
computation with summands of triple tensor products.

## Main results

* `h_cfz2_sq_e`, `h_cfz2_sq_a`: the two hypotheses hold.
* `extractBraidAction_e_involutive`, `extractBraidAction_a_involutive`, `doubleModule` and
  `centerToDouble`: the results that depended on them, without hypotheses.
* `braidAction`: the action of the generator as one graded map.

The description of the center by the action of the group on the grading is standard (Etingof,
Gelaki, Nikshych and Ostrik, Tensor Categories, 2015). No novelty is claimed.
-/

open CategoryTheory MonoidalCategory

namespace SKEFTHawking.SymTFT.CenterBraidSquare

open SKEFTHawking SKEFTHawking.CenterFunctorZ2 SKEFTHawking.CenterFunctorZ2Equiv

/-! ## 1. Half-braidings in a braided category -/

section General

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The composition of two twisted braidings `r ▷ U ≫ β ≫ p ▷ V`, in the form of the monoidal axiom
of a half-braiding. -/
theorem twisted_monoidal {V U U' : C} (r s : V ⟶ V) (p : U ⟶ U) (q : U' ⟶ U') :
    (α_ V U U').inv ≫ (r ▷ U ≫ (β_ V U).hom ≫ p ▷ V) ▷ U' ≫ (α_ U V U').hom ≫
        U ◁ (s ▷ U' ≫ (β_ V U').hom ≫ q ▷ V) ≫ (α_ U U' V).inv =
      (r ≫ s) ▷ (U ⊗ U') ≫ (β_ V (U ⊗ U')).hom ≫ (p ⊗ₘ q) ▷ V := by
  have h1 : (r ▷ U ≫ (β_ V U).hom ≫ p ▷ V) ▷ U' ≫ (α_ U V U').hom ≫ U ◁ s ▷ U' =
      ((r ≫ s) ▷ U ≫ (β_ V U).hom ≫ p ▷ V) ▷ U' ≫ (α_ U V U').hom := by
    rw [← associator_naturality_middle, ← comp_whiskerRight_assoc]
    congr 2
    simp only [Category.assoc, comp_whiskerRight]
    rw [← whisker_exchange, BraidedCategory.braiding_naturality_left_assoc s]
  have h2 : p ▷ V ▷ U' ≫ (α_ U V U').hom ≫ U ◁ (β_ V U').hom ≫ U ◁ q ▷ V ≫ (α_ U U' V).inv =
      (α_ U V U').hom ≫ U ◁ (β_ V U').hom ≫ (α_ U U' V).inv ≫ (p ⊗ₘ q) ▷ V := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, MonoidalCategory.tensorHom_def,
      comp_whiskerRight, ← associator_inv_naturality_left_assoc,
      ← associator_inv_naturality_middle]
  calc _ = (α_ V U U').inv ≫ ((r ▷ U ≫ (β_ V U).hom ≫ p ▷ V) ▷ U' ≫ (α_ U V U').hom ≫
        U ◁ s ▷ U') ≫ U ◁ (β_ V U').hom ≫ U ◁ q ▷ V ≫ (α_ U U' V).inv := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
        rw [h1]
        simp only [comp_whiskerRight, Category.assoc]
        rw [h2, BraidedCategory.braiding_tensor_right_hom]
        simp

omit [BraidedCategory C] in
/-- Tensoring on the right with an object whose square is the unit is full and faithful. -/
theorem tensorRight_full_faithful {U : C} (φ : U ⊗ U ≅ 𝟙_ C) :
    (tensorRight U).Full ∧ (tensorRight U).Faithful := by
  let e : tensorRight U ⋙ tensorRight U ≅ 𝟭 C :=
    (tensorRightTensor U U).symm ≪≫
      NatIso.ofComponents (fun X => whiskerLeftIso X φ ≪≫ ρ_ X) (fun {X Y} f => by
        change f ▷ (U ⊗ U) ≫ Y ◁ φ.hom ≫ (ρ_ Y).hom = (X ◁ φ.hom ≫ (ρ_ X).hom) ≫ f
        rw [Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc])
  have hf : (tensorRight U ⋙ tensorRight U).Faithful := Functor.Faithful.of_iso e.symm
  have hF : (tensorRight U ⋙ tensorRight U).Full := Functor.Full.of_iso e.symm
  have h1 : (tensorRight U).Faithful := Functor.Faithful.of_comp (tensorRight U) (tensorRight U)
  exact ⟨Functor.Full.of_comp_faithful (tensorRight U) (tensorRight U), h1⟩

/-- The half-braiding with the unit object. -/
theorem halfBraiding_unit (X : Center C) :
    (X.2.β (𝟙_ C)).hom = (β_ X.1 (𝟙_ C)).hom := by
  have h := congrArg Center.Hom.f (braiding_tensorUnit_right X)
  simp only [Center.comp_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f] at h
  rw [braiding_tensorUnit_right]
  exact h

/-- **A half-braiding with an object whose square is the unit is an involution.** In a braided
category let `U ⊗ U` be isomorphic to the unit, and let `X` be an object of the center. The
half-braiding of `X` with `U` is the braiding composed with an endomorphism of the underlying object
of `X`, and the square of this endomorphism is the identity. Instance: the object `k` in degree 1 of
`ℤ/2`-graded modules, where the endomorphism is `1` or `-1` on the four anyons. -/
theorem halfBraiding_eq_involution (X : Center C) {U : C} (φ : U ⊗ U ≅ 𝟙_ C) :
    ∃ r : X.1 ⟶ X.1, r ≫ r = 𝟙 X.1 ∧ (X.2.β U).hom = r ▷ U ≫ (β_ X.1 U).hom := by
  obtain ⟨hF, hf⟩ := tensorRight_full_faithful φ
  obtain ⟨r, hr⟩ := (tensorRight U).map_surjective ((X.2.β U).hom ≫ (β_ X.1 U).inv)
  have hr' : (X.2.β U).hom = r ▷ U ≫ (β_ X.1 U).hom := by
    rw [Iso.eq_comp_inv] at hr
    exact hr.symm
  refine ⟨r, ?_, hr'⟩
  have h1 : (X.2.β (U ⊗ U)).hom = (r ≫ r) ▷ (U ⊗ U) ≫ (β_ X.1 (U ⊗ U)).hom := by
    have h := twisted_monoidal (V := X.1) r r (𝟙 U) (𝟙 U)
    simp only [id_whiskerRight, Category.comp_id, id_tensorHom_id] at h
    rw [X.2.monoidal, hr', h]
  have h2 : (X.2.β (U ⊗ U)).hom = (β_ X.1 (U ⊗ U)).hom := by
    rw [← cancel_mono (φ.hom ▷ X.1), ← X.2.naturality, halfBraiding_unit,
      BraidedCategory.braiding_naturality_right]
  have h3 : (r ≫ r) ▷ (U ⊗ U) = 𝟙 X.1 ▷ (U ⊗ U) := by
    rw [← cancel_mono (β_ X.1 (U ⊗ U)).hom, ← h1, h2, id_whiskerRight, Category.id_comp]
  have h4 : ((r ≫ r) ▷ U) ▷ U = (𝟙 X.1 ▷ U) ▷ U := by
    rw [← cancel_mono (α_ _ _ _).hom, associator_naturality_left, associator_naturality_left, h3]
  exact (tensorRight U).map_injective ((tensorRight U).map_injective h4)

end General

/-! ## 2. Graded modules -/

section Graded

variable (k : Type) [CommRing k]

/-- The braiding of graded modules on a summand of the tensor product. -/
private lemma ι_braiding' (X Y : VecG_Cat k G2) (i j n : Additive G2)
    (p : GradedObject.Monoidal.tensorObj X Y n ⟶ GradedObject.Monoidal.tensorObj Y X n)
    (hp : p = (β_ X Y).hom n) (hij : i + j = n) (hji : j + i = n) :
    GradedObject.Monoidal.ιTensorObj X Y i j n hij ≫ p =
      (β_ (X i) (Y j)).hom ≫ GradedObject.Monoidal.ιTensorObj Y X j i n hji := by
  rw [hp, vecG_braiding_hom_apply]
  exact GradedObject.Monoidal.ι_tensorObjDesc _ i j hij

private lemma ι_braiding (X Y : VecG_Cat k G2) (i j n : Additive G2) (hij : i + j = n)
    (hji : j + i = n) :
    GradedObject.Monoidal.ιTensorObj X Y i j n hij ≫ (β_ X Y).hom n =
      (β_ (X i) (Y j)).hom ≫ GradedObject.Monoidal.ιTensorObj Y X j i n hji :=
  ι_braiding' k X Y i j n _ rfl hij hji

/-- The braiding of graded modules is symmetric. -/
theorem vecG_braiding_symmetric (X Y : VecG_Cat k G2) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := by
  funext n
  have key : ∀ (p : GradedObject.Monoidal.tensorObj X Y n ⟶ GradedObject.Monoidal.tensorObj Y X n)
      (q : GradedObject.Monoidal.tensorObj Y X n ⟶ GradedObject.Monoidal.tensorObj X Y n)
      (_ : p = (β_ X Y).hom n) (_ : q = (β_ Y X).hom n), p ≫ q = 𝟙 _ := by
    intro p q hp hq
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j hij => ?_
    have hji : j + i = n := by rw [add_comm, hij]
    rw [← Category.assoc, ι_braiding' k X Y i j n p hp hij hji, Category.assoc,
      ι_braiding' k Y X j i n q hq hji hij,
      SymmetricCategory.symmetry_assoc, Category.comp_id]
  exact key _ _ rfl rfl

/-- **The action of the generator of `ℤ/2`** on the underlying graded module of an object of the
center: the involution `r` such that the half-braiding with the module `k` in degree 1 is
`r ▷ U` followed by the braiding of graded modules. Its components are `extractBraidAction_e` and
`extractBraidAction_a`, see `braidAction_eAdd` and `braidAction_aAdd`. -/
noncomputable def braidAction (X : Center (VecG_Cat k G2)) : X.1 ⟶ X.1 :=
  (halfBraiding_eq_involution X (uu_iso_graded k)).choose

/-- The action of the generator is an involution. -/
theorem braidAction_sq (X : Center (VecG_Cat k G2)) :
    braidAction k X ≫ braidAction k X = 𝟙 X.1 :=
  (halfBraiding_eq_involution X (uu_iso_graded k)).choose_spec.1

/-- The half-braiding with the module `k` in degree 1, in terms of the action of the generator. -/
theorem halfBraiding_line (X : Center (VecG_Cat k G2)) :
    (X.2.β (lineGraded k aAdd)).hom =
      braidAction k X ▷ lineGraded k aAdd ≫ (β_ X.1 (lineGraded k aAdd)).hom :=
  (halfBraiding_eq_involution X (uu_iso_graded k)).choose_spec.2

/-- The action of the generator is the only endomorphism that gives the half-braiding with the
module `k` in degree 1. -/
theorem braidAction_unique (X : Center (VecG_Cat k G2)) (r : X.1 ⟶ X.1)
    (h : (X.2.β (lineGraded k aAdd)).hom =
      r ▷ lineGraded k aAdd ≫ (β_ X.1 (lineGraded k aAdd)).hom) : braidAction k X = r := by
  have := (tensorRight_full_faithful (uu_iso_graded k)).2
  refine (tensorRight (lineGraded k aAdd)).map_injective ?_
  exact (cancel_mono (β_ X.1 (lineGraded k aAdd)).hom).mp ((halfBraiding_line k X).symm.trans h)

/-- The double swap is trivial: this is the content of `H_CFZ2_sq_e` and `H_CFZ2_sq_a` before taking
components. -/
theorem halfBraiding_double_swap (X : Center (VecG_Cat k G2)) :
    (X.2.β (lineGraded k aAdd)).hom ≫ (β_ (lineGraded k aAdd) X.1).hom ≫
        (X.2.β (lineGraded k aAdd)).hom = (β_ X.1 (lineGraded k aAdd)).hom := by
  rw [halfBraiding_line, Category.assoc, reassoc_of% (vecG_braiding_symmetric k X.1 _),
    ← comp_whiskerRight_assoc, braidAction_sq, id_whiskerRight, Category.id_comp]

section Glue

variable {D : Type*} [Category* D]

private lemma glue_swap {P Q R S A : D} {i : P ⟶ Q} {m : Q ⟶ R} {s : P ⟶ S} {j : S ⟶ R}
    {d : R ⟶ A} {d' : S ⟶ A} {ρ : P ⟶ A} (h1 : i ≫ m = s ≫ j) (h2 : j ≫ d = d')
    (h3 : s ≫ d' = ρ) : i ≫ m ≫ d = ρ := by
  rw [← Category.assoc, h1, Category.assoc, h2, h3]

private lemma glue_square {P Q R A : D} {i : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ Q} {b' : Q ⟶ R}
    {m : Q ⟶ R} {d : R ⟶ A} {ρ : P ⟶ A} (h : b ≫ c ≫ b' = m) (h' : i ≫ m ≫ d = ρ) :
    i ≫ b ≫ c ≫ b' ≫ d = ρ := by
  rw [← h', ← h]
  simp only [Category.assoc]

private lemma glue_action {P Q R A : D} {i : P ⟶ Q} {b : Q ⟶ R} {w : Q ⟶ Q} {m : Q ⟶ R}
    {d : R ⟶ A} {ρ : P ⟶ A} {ρ' : A ⟶ P} {r : A ⟶ A} {r' : P ⟶ P} (hb : b = w ≫ m)
    (hi : i ≫ w = r' ≫ i) (hs : i ≫ m ≫ d = ρ) (hr : ρ' ≫ r' ≫ ρ = r) :
    r = ρ' ≫ i ≫ b ≫ d := by
  rw [← hr, ← hs, hb, Category.assoc, reassoc_of% hi]

private lemma rightUnitor_conjugation [MonoidalCategory D] {V : D} (r : V ⟶ V) :
    (ρ_ V).inv ≫ (r ⊗ₘ 𝟙 (𝟙_ D)) ≫ (ρ_ V).hom = r := by
  simp

end Glue

/-- The braiding of graded modules on the component `V 0 ⊗ k`. -/
private lemma swap_e (V : VecG_Cat k G2) :
    GradedObject.Monoidal.ιTensorObj V (lineGraded k aAdd) eAdd aAdd aAdd (by decide) ≫
        (BraidedCategory.braiding V (lineGraded k aAdd)).hom aAdd ≫
        (GradedObject.Monoidal.tensorObjDesc (A := V eAdd)
          (fun i₁ i₂ (hij : i₁ + i₂ = aAdd) =>
            if h₁ : i₁ = aAdd then
              have h₂ : i₂ = eAdd := by
                subst h₁; revert i₂; intro i₂ hij; revert hij; revert i₂; decide
              (eqToHom (show lineGraded k aAdd i₁ ⊗ V i₂ =
                  𝟙_ (ModuleCat k) ⊗ V eAdd by
                subst h₁; subst h₂; rfl)) ≫ (λ_ (V eAdd)).hom
            else 0)) = (ρ_ (V eAdd)).hom := by
  refine glue_swap
    (ι_braiding k V _ eAdd aAdd aAdd (by decide) (by decide))
    ((GradedObject.Monoidal.ι_tensorObjDesc _ aAdd eAdd
      (show aAdd + eAdd = aAdd by decide)).trans (dite_eq_left rfl)) ?_
  change (β_ (V eAdd) (𝟙_ (ModuleCat k))).hom ≫ 𝟙 _ ≫ (λ_ (V eAdd)).hom = _
  rw [Category.id_comp, braiding_leftUnitor]

/-- The braiding of graded modules on the component `V 1 ⊗ k`. -/
private lemma swap_a (V : VecG_Cat k G2) :
    GradedObject.Monoidal.ιTensorObj V (lineGraded k aAdd) aAdd aAdd eAdd (by decide) ≫
        (BraidedCategory.braiding V (lineGraded k aAdd)).hom eAdd ≫
        (GradedObject.Monoidal.tensorObjDesc (A := V aAdd)
          (fun i₁ i₂ (hij : i₁ + i₂ = eAdd) =>
            if h₁ : i₁ = aAdd then
              have h₂ : i₂ = aAdd := by
                subst h₁; revert i₂; intro i₂ hij; revert hij; revert i₂; decide
              (eqToHom (show lineGraded k aAdd i₁ ⊗ V i₂ =
                  𝟙_ (ModuleCat k) ⊗ V aAdd by
                subst h₁; subst h₂; rfl)) ≫ (λ_ (V aAdd)).hom
            else 0)) = (ρ_ (V aAdd)).hom := by
  refine glue_swap
    (ι_braiding k V _ aAdd aAdd eAdd (by decide) (by decide))
    ((GradedObject.Monoidal.ι_tensorObjDesc _ aAdd aAdd
      (show aAdd + aAdd = eAdd by decide)).trans (dite_eq_left rfl)) ?_
  change (β_ (V aAdd) (𝟙_ (ModuleCat k))).hom ≫ 𝟙 _ ≫ (λ_ (V aAdd)).hom = _
  rw [Category.id_comp, braiding_leftUnitor]

/-- **`H_CFZ2_sq_e` holds** for every commutative ring `k`: this removes the first tracked
hypothesis of `CenterFunctorZ2Equiv.lean`. Instance: `k = ℂ`. -/
theorem h_cfz2_sq_e : H_CFZ2_sq_e k := fun X =>
  glue_square (congrFun (halfBraiding_double_swap k X) aAdd) (swap_e k X.1)

/-- **`H_CFZ2_sq_a` holds** for every commutative ring `k`: this removes the second tracked
hypothesis of `CenterFunctorZ2Equiv.lean`. Instance: `k = ℂ`. -/
theorem h_cfz2_sq_a : H_CFZ2_sq_a k := fun X =>
  glue_square (congrFun (halfBraiding_double_swap k X) eAdd) (swap_a k X.1)

/-- The component of the action of the generator in degree 0. -/
theorem braidAction_eAdd (X : Center (VecG_Cat k G2)) :
    braidAction k X eAdd = extractBraidAction_e k X :=
  glue_action (congrFun (halfBraiding_line k X) aAdd)
    (GradedObject.Monoidal.ι_tensorHom (braidAction k X) (𝟙 (lineGraded k aAdd))
      eAdd aAdd aAdd (by decide)) (swap_e k X.1)
    (rightUnitor_conjugation (braidAction k X eAdd))

/-- The component of the action of the generator in degree 1. -/
theorem braidAction_aAdd (X : Center (VecG_Cat k G2)) :
    braidAction k X aAdd = extractBraidAction_a k X :=
  glue_action (congrFun (halfBraiding_line k X) eAdd)
    (GradedObject.Monoidal.ι_tensorHom (braidAction k X) (𝟙 (lineGraded k aAdd))
      aAdd aAdd eAdd (by decide)) (swap_a k X.1)
    (rightUnitor_conjugation (braidAction k X aAdd))

/-! ## 3. The unconditional forms of the results of `CenterFunctorZ2Equiv.lean` -/

/-- The action of the generator on the component of degree 0 is an involution, without hypotheses on
the center: `extractBraidAction_e_sq` with `H_CFZ2_sq_e` proved. -/
theorem extractBraidAction_e_involutive (X : Center (VecG_Cat k G2)) :
    extractBraidAction_e k X ≫ extractBraidAction_e k X = 𝟙 _ :=
  extractBraidAction_e_sq k (h_cfz2_sq_e k) X

/-- The action of the generator on the component of degree 1 is an involution, without hypotheses on
the center: `extractBraidAction_a_sq` with `H_CFZ2_sq_a` proved. -/
theorem extractBraidAction_a_involutive (X : Center (VecG_Cat k G2)) :
    extractBraidAction_a k X ≫ extractBraidAction_a k X = 𝟙 _ :=
  extractBraidAction_a_sq k (h_cfz2_sq_a k) X

/-- The module over the Drinfeld double of `ℤ/2` on the total space `X 0 × X 1` of an object of the
center: `canonicalModule` with its two hypotheses proved. The functions on `ℤ/2` act by the grading
and the generator by the half-braiding. -/
noncomputable abbrev doubleModule (X : Center (VecG_Cat k G2)) :
    Module (DG k G2) (X.1 eAdd × X.1 aAdd) :=
  canonicalModule k (h_cfz2_sq_e k) (h_cfz2_sq_a k) X

/-- **The functor from the center of `ℤ/2`-graded modules to the modules over the Drinfeld double**:
`canonicalCenterToRep` with its two hypotheses proved. -/
noncomputable def centerToDouble : Center (VecG_Cat k G2) ⥤ ModuleCat (DG k G2) :=
  canonicalCenterToRep k (h_cfz2_sq_e k) (h_cfz2_sq_a k)

end Graded

end SKEFTHawking.SymTFT.CenterBraidSquare
