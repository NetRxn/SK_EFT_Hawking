import SKEFTHawking.SymTFT.CenterPreadditive
import SKEFTHawking.SymTFT.CenterBraidSquare
import SKEFTHawking.SymTFT.ToricCodeBulk

/-!
# The center of `ℤ/2`-graded modules: Drinfeld double, simple objects, semisimplicity

The anyons of the toric code (Kitaev, Ann. Phys. 303 (2003) 2) are the simple objects of the
Drinfeld center of `ℤ/2`-graded vector spaces. `ToricCodeBulk.lean` constructs four objects
`centerAnyon k a` of this center and computes their fusion and braiding. This file proves that they
are simple, that there are no other simple objects, and that every object is a direct sum of them.
It also identifies the center with the category of modules over the Drinfeld double `DG k G2`.

## The method

An object `X` of the center is a graded module with the involution `braidAction k X` of
`CenterBraidSquare.lean`. Morphisms of the center are the graded maps that commute with the
involutions (`exists_center_hom_iff`), and every involution of a graded module occurs
(`braidAction_ofInvolution`). Hence the center is the category of graded modules with an
involution. The functions on `ℤ/2` and the group algebra of `ℤ/2` generate the double, so this is
the category of its modules.

## Main results

For every commutative ring `k` (in `Type`):
* `centerEquivDouble`: the functor `centerToDouble` is an equivalence from the center to the modules
  over the Drinfeld double of `ℤ/2`. `h_cf2_G2` records this as a proof of the hypothesis
  `H_CF2_center_equivalence` of `CenterFunctor.lean` for the group `ℤ/2`.
* `center_mono_iff`: monomorphisms of the center are the morphisms with injective components.

For a field `k`, with `2 ≠ 0` except in the second item:
* `center_isSplitMono`: every monomorphism of the center splits.
* `centerAnyon_simple`: the four anyons are simple objects, in every characteristic. In
  characteristic 2 they are not pairwise distinct (`ToricCodeBulk.centerAnyon_electric_iso_vacuum`).
* `simple_existsUnique_centerAnyon`: every simple object is isomorphic to exactly one anyon. No
  condition on the dimension is assumed.
* `exists_isColimit_anyons`: every object is a coproduct of anyons, in any dimension.
* `exists_isBilimit_anyons`: an object with finite-dimensional components is a finite biproduct of
  anyons, and the anyon `a` occurs as often as the dimension of its sector `anyonSector k X a`.

## Scope

The condition `2 ≠ 0` cannot be dropped in the splitting: in characteristic 2 the exchange of two
basis vectors in degree 0 is an involution with an invariant line that has no invariant complement.
This is a remark and not proved here.

The equivalence `centerEquivDouble` is an equivalence of categories. It is not proved here that it
is monoidal or braided. The results are for the group `ℤ/2`, not for a general finite group. All of
this is standard (Drinfeld, Proc. ICM 1986; Etingof, Gelaki, Nikshych and Ostrik, Tensor
Categories, 2015), and no novelty is claimed.
-/

open CategoryTheory MonoidalCategory

namespace SKEFTHawking.SymTFT.ToricCodeCenterClassification

open SKEFTHawking SKEFTHawking.CenterFunctorZ2 SKEFTHawking.CenterFunctorZ2Equiv
  SKEFTHawking.SymTFT.CenterBraidSquare SKEFTHawking.SymTFT.ToricCodeBulk

/-! ## 1. Morphisms of the center -/

section Morphisms

variable (k : Type) [CommRing k]

private lemma degree_cases (n : Additive G2) : n = eAdd ∨ n = aAdd := by
  revert n
  decide

private lemma lineGraded_self (n : Additive G2) : lineGraded k n n = ModuleCat.of k k := by
  simp [lineGraded, singleGraded]

private lemma isZero_lineGraded {n i : Additive G2} (h : i ≠ n) :
    Limits.IsZero (lineGraded k n i) := by
  have h' : lineGraded k n i = ModuleCat.of k PUnit := by simp [lineGraded, singleGraded, h]
  rw [h']
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit)

private lemma exists_map_of_eq {M L : ModuleCat k} (h : L = ModuleCat.of k k) (w : M) :
    ∃ (g : L ⟶ M) (x : L), g.hom x = w := by
  subst h
  exact ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k M w), (1 : k),
    LinearMap.toSpanSingleton_apply_one k M w⟩

/-- Every homogeneous element of a graded module is in the image of a map from a line. -/
private lemma exists_line_map {W : VecG_Cat k G2} (n : Additive G2) (w : W n) :
    ∃ (g : lineGraded k n ⟶ W) (x : lineGraded k n n), (g n).hom x = w := by
  obtain ⟨g, x, h⟩ := exists_map_of_eq k (lineGraded_self k n) w
  refine ⟨fun i => if hi : i = n then eqToHom (by rw [hi]) ≫ g ≫ eqToHom (by rw [hi]) else 0,
    x, ?_⟩
  dsimp only
  rw [dite_eq_left rfl]
  simpa using h

/-- Two maps out of a tensor product of graded modules agree if they agree on lines in the second
factor. -/
private lemma tensor_hom_ext {V W Z : VecG_Cat k G2} {h h' : V ⊗ W ⟶ Z}
    (H : ∀ (n : Additive G2) (g : lineGraded k n ⟶ W), V ◁ g ≫ h = V ◁ g ≫ h') : h = h' := by
  funext n
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j hij => ?_
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun v w => ?_
  obtain ⟨g, x, hx⟩ := exists_line_map k j w
  have hι := GradedObject.Monoidal.ι_tensorHom (𝟙 V) g i j n hij
  have key : ∀ f : V ⊗ W ⟶ Z,
      (GradedObject.Monoidal.ιTensorObj V W i j n hij ≫ f n).hom (v ⊗ₜ w) =
        (GradedObject.Monoidal.ιTensorObj V (lineGraded k j) i j n hij ≫
          (V ◁ g ≫ f) n).hom (v ⊗ₜ x) := by
    intro f
    have h1 := congrArg (fun m => (m ≫ f n).hom (v ⊗ₜ x)) hι
    refine Eq.trans ?_ h1.symm
    rw [← hx]
    rfl
  exact (key h).trans ((congrArg (fun m : V ⊗ lineGraded k j ⟶ Z =>
    (GradedObject.Monoidal.ιTensorObj V (lineGraded k j) i j n hij ≫ m n).hom (v ⊗ₜ x))
      (H j g)).trans (key h').symm)

private lemma unit_iso_line : Nonempty (𝟙_ (VecG_Cat k G2) ≅ lineGraded k eAdd) := by
  have h : ∀ n, Nonempty ((𝟙_ (VecG_Cat k G2)) n ≅ lineGraded k eAdd n) := by
    intro n
    rcases degree_cases n with rfl | rfl
    · exact ⟨Iso.refl (𝟙_ (ModuleCat k))⟩
    · exact ⟨(Limits.IsInitial.isZero (GradedObject.Monoidal.isInitialTensorUnitApply aAdd
        (by decide))).iso (isZero_lineGraded k (by decide))⟩
  exact ⟨{ hom := fun n => (h n).some.hom
           inv := fun n => (h n).some.inv
           hom_inv_id := funext fun n => (h n).some.hom_inv_id
           inv_hom_id := funext fun n => (h n).some.inv_hom_id }⟩

/-- **A half-braiding of a graded module is determined by its value on the module `k` in degree 1**:
a graded map between objects of the center that commutes with the half-braidings there commutes with
them everywhere. Instance: multiplication by any element of `k` on an anyon. The hypothesis is a
condition: the identity map between the equal underlying modules of `1` and `e` violates it if
`1 ≠ -1` in `k`. -/
theorem comm_of_comm_line {X Y : Center (VecG_Cat k G2)} (f : X.1 ⟶ Y.1)
    (h : f ▷ lineGraded k aAdd ≫ (Y.2.β (lineGraded k aAdd)).hom =
      (X.2.β (lineGraded k aAdd)).hom ≫ lineGraded k aAdd ◁ f) (W : VecG_Cat k G2) :
    f ▷ W ≫ (Y.2.β W).hom = (X.2.β W).hom ≫ W ◁ f := by
  have transport : ∀ {U W : VecG_Cat k G2} (g : U ⟶ W),
      f ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ f →
        X.1 ◁ g ≫ f ▷ W ≫ (Y.2.β W).hom = X.1 ◁ g ≫ (X.2.β W).hom ≫ W ◁ f := by
    intro U W g hU
    rw [whisker_exchange_assoc, Y.2.naturality, reassoc_of% hU, whisker_exchange,
      reassoc_of% (X.2.naturality g)]
  have hunit : f ▷ 𝟙_ _ ≫ (Y.2.β (𝟙_ _)).hom = (X.2.β (𝟙_ _)).hom ≫ 𝟙_ _ ◁ f := by
    rw [halfBraiding_unit, halfBraiding_unit, BraidedCategory.braiding_naturality_left]
  obtain ⟨u⟩ := unit_iso_line k
  have he : f ▷ lineGraded k eAdd ≫ (Y.2.β (lineGraded k eAdd)).hom =
      (X.2.β (lineGraded k eAdd)).hom ≫ lineGraded k eAdd ◁ f := by
    rw [← cancel_epi (X.1 ◁ u.hom)]
    exact transport u.hom hunit
  refine tensor_hom_ext k fun n g => ?_
  rcases degree_cases n with rfl | rfl
  · exact transport g he
  · exact transport g h

/-- **Morphisms of the center are the graded maps that commute with the action of the generator.**
-/
theorem exists_center_hom_iff {X Y : Center (VecG_Cat k G2)} (f : X.1 ⟶ Y.1) :
    (∃ g : X ⟶ Y, g.f = f) ↔ braidAction k X ≫ f = f ≫ braidAction k Y := by
  have hline : f ▷ lineGraded k aAdd ≫ (Y.2.β (lineGraded k aAdd)).hom =
      (X.2.β (lineGraded k aAdd)).hom ≫ lineGraded k aAdd ◁ f ↔
        braidAction k X ≫ f = f ≫ braidAction k Y := by
    rw [halfBraiding_line, halfBraiding_line, Category.assoc,
      ← BraidedCategory.braiding_naturality_left, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, cancel_mono]
    have := (tensorRight_full_faithful (uu_iso_graded k)).2
    exact ⟨fun h => ((tensorRight (lineGraded k aAdd)).map_injective h).symm, fun h => by rw [h]⟩
  rw [← hline]
  exact ⟨fun ⟨g, hg⟩ => hg ▸ g.comm _, fun h => ⟨⟨f, comm_of_comm_line k f h⟩, rfl⟩⟩

end Morphisms

/-! ## 2. Objects of the center from involutions -/

section Objects

variable (k : Type) [CommRing k]

/-- The projection of a graded module to its component of degree `g`. -/
noncomputable def degreeProj (g : Additive G2) (W : VecG_Cat k G2) : W ⟶ W :=
  fun n => if n = g then 𝟙 (W n) else 0

private lemma degreeProj_self (g : Additive G2) (W : VecG_Cat k G2) :
    degreeProj k g W g = 𝟙 (W g) := ite_eq_left rfl

private lemma degreeProj_ne {g n : Additive G2} (h : n ≠ g) (W : VecG_Cat k G2) :
    degreeProj k g W n = 0 := ite_eq_right h

private lemma degreeProj_natural (g : Additive G2) {W W' : VecG_Cat k G2} (f : W ⟶ W') :
    f ≫ degreeProj k g W' = degreeProj k g W ≫ f := by
  funext n
  change f n ≫ degreeProj k g W' n = degreeProj k g W n ≫ f n
  by_cases h : n = g
  · subst h
    rw [degreeProj_self, degreeProj_self, Category.id_comp, Category.comp_id]
  · rw [degreeProj_ne k h, degreeProj_ne k h, Limits.zero_comp, Limits.comp_zero]

private lemma degreeProj_idem (g : Additive G2) (W : VecG_Cat k G2) :
    degreeProj k g W ≫ degreeProj k g W = degreeProj k g W := by
  funext n
  change degreeProj k g W n ≫ degreeProj k g W n = degreeProj k g W n
  by_cases h : n = g
  · subst h
    rw [degreeProj_self, Category.id_comp]
  · rw [degreeProj_ne k h, Limits.zero_comp]

private lemma degreeProj_orthogonal {g h : Additive G2} (hgh : g ≠ h) (W : VecG_Cat k G2) :
    degreeProj k g W ≫ degreeProj k h W = 0 := by
  funext n
  change degreeProj k g W n ≫ degreeProj k h W n = 0
  by_cases hn : n = g
  · rw [degreeProj_ne k (fun h' => hgh (hn.symm.trans h')), Limits.comp_zero]
  · rw [degreeProj_ne k hn, Limits.zero_comp]

private lemma degreeProj_add (W : VecG_Cat k G2) :
    degreeProj k eAdd W + degreeProj k aAdd W = 𝟙 W := by
  funext n
  change degreeProj k eAdd W n + degreeProj k aAdd W n = 𝟙 (W n)
  rcases degree_cases n with rfl | rfl
  · rw [degreeProj_self, degreeProj_ne k (by decide), add_zero]
  · rw [degreeProj_self, degreeProj_ne k (by decide), zero_add]

private lemma tensorHom_zero_or (M N : ModuleCat k) (f : M ⟶ M) (g : N ⟶ N)
    (h : f = 0 ∨ g = 0) : f ⊗ₘ g = 0 := by
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun v w => ?_
  rcases h with rfl | rfl
  · exact TensorProduct.zero_tmul _ _
  · exact TensorProduct.tmul_zero _ _

private lemma ι_degreeProj (g h : Additive G2) (W W' : VecG_Cat k G2) (i j n : Additive G2)
    (hij : i + j = n) :
    GradedObject.Monoidal.ιTensorObj W W' i j n hij ≫
        GradedObject.Monoidal.tensorHom (degreeProj k g W) (degreeProj k h W') n =
      if i = g ∧ j = h then GradedObject.Monoidal.ιTensorObj W W' i j n hij else 0 := by
  rw [GradedObject.Monoidal.ι_tensorHom]
  split_ifs with hc
  · obtain ⟨rfl, rfl⟩ := hc
    rw [degreeProj_self, degreeProj_self, id_tensorHom_id, Category.id_comp]
  · have h0 : degreeProj k g W i = 0 ∨ degreeProj k h W' j = 0 := by
      by_cases hi : i = g
      · exact Or.inr (degreeProj_ne k (fun hj => hc ⟨hi, hj⟩) _)
      · exact Or.inl (degreeProj_ne k hi _)
    rw [tensorHom_zero_or k _ _ _ _ h0, Limits.zero_comp]

private lemma degreeProj_tensor_aux (d g h g' h' : Additive G2)
    (hd : ∀ i j : Additive G2, i + j = d ↔ (i = g ∧ j = h) ∨ (i = g' ∧ j = h'))
    (hg : g ≠ g') (W W' : VecG_Cat k G2) :
    degreeProj k d (W ⊗ W') =
      (degreeProj k g W ⊗ₘ degreeProj k h W') + (degreeProj k g' W ⊗ₘ degreeProj k h' W') := by
  funext n
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j hij => ?_
  refine Eq.trans ?_ (Preadditive.comp_add _ _ _ _ _ _).symm
  refine Eq.trans ?_ (congrArg₂ (· + ·) (ι_degreeProj k g h W W' i j n hij)
    (ι_degreeProj k g' h' W W' i j n hij)).symm
  by_cases hn : n = d
  · subst hn
    rw [degreeProj_self]
    refine (Category.comp_id _).trans ?_
    rcases (hd i j).mp hij with hc | hc
    · rw [ite_eq_left hc, ite_eq_right (fun h => hg (hc.1.symm.trans h.1))]
      exact (add_zero _).symm
    · rw [ite_eq_left hc, ite_eq_right (fun h => hg (h.1.symm.trans hc.1))]
      exact (zero_add _).symm
  · have hc : ¬ i + j = d := fun h => hn (hij.symm.trans h)
    rw [hd, not_or] at hc
    rw [degreeProj_ne k hn, ite_eq_right hc.1, ite_eq_right hc.2]
    exact Limits.comp_zero.trans (add_zero _).symm

private lemma degreeProj_tensor_e (W W' : VecG_Cat k G2) :
    degreeProj k eAdd (W ⊗ W') = (degreeProj k eAdd W ⊗ₘ degreeProj k eAdd W') +
      (degreeProj k aAdd W ⊗ₘ degreeProj k aAdd W') :=
  degreeProj_tensor_aux k _ _ _ _ _ (by decide) (by decide) W W'

private lemma degreeProj_tensor_a (W W' : VecG_Cat k G2) :
    degreeProj k aAdd (W ⊗ W') = (degreeProj k eAdd W ⊗ₘ degreeProj k aAdd W') +
      (degreeProj k aAdd W ⊗ₘ degreeProj k eAdd W') :=
  degreeProj_tensor_aux k _ _ _ _ _ (by decide) (by decide) W W'

private lemma involution_aux {C : Type*} [Category* C] [Preadditive C] {A : C} {P Q R : A ⟶ A}
    (hP : P ≫ P = P) (hQ : Q ≫ Q = Q) (hPQ : P ≫ Q = 0) (hQP : Q ≫ P = 0) (h1 : P + Q = 𝟙 A)
    (hR : R ≫ R = 𝟙 A) (hRP : R ≫ P = P ≫ R) (hRQ : R ≫ Q = Q ≫ R) :
    (P + Q ≫ R) ≫ (P + Q ≫ R) = 𝟙 A := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  rw [hP, hRP, reassoc_of% hRQ, hR, reassoc_of% hQP, reassoc_of% hPQ, reassoc_of% hQ,
    Limits.zero_comp, add_zero, zero_add, Category.comp_id, h1]

variable {k}

/-- The automorphism of `W ⊗ V` that acts on `W_g ⊗ V` by the `g`-th power of an involution of
`V`. -/
private noncomputable def degreeTwist {V : VecG_Cat k G2} (r : V ⟶ V) (hr : r ≫ r = 𝟙 V)
    (W : VecG_Cat k G2) : W ⊗ V ≅ W ⊗ V := by
  have h : (degreeProj k eAdd W ▷ V + degreeProj k aAdd W ▷ V ≫ W ◁ r) ≫
      (degreeProj k eAdd W ▷ V + degreeProj k aAdd W ▷ V ≫ W ◁ r) = 𝟙 (W ⊗ V) := by
    refine involution_aux ?_ ?_ ?_ ?_ ?_ ?_ (whisker_exchange _ _) (whisker_exchange _ _)
    · rw [← comp_whiskerRight, degreeProj_idem]
    · rw [← comp_whiskerRight, degreeProj_idem]
    · rw [← comp_whiskerRight, degreeProj_orthogonal k (by decide),
        MonoidalPreadditive.zero_whiskerRight]
    · rw [← comp_whiskerRight, degreeProj_orthogonal k (by decide),
        MonoidalPreadditive.zero_whiskerRight]
    · rw [← MonoidalPreadditive.add_whiskerRight, degreeProj_add, id_whiskerRight]
    · rw [← MonoidalCategory.whiskerLeft_comp, hr, MonoidalCategory.whiskerLeft_id]
  exact ⟨_, _, h, h⟩

private lemma degreeTwist_hom {V : VecG_Cat k G2} (r : V ⟶ V) (hr : r ≫ r = 𝟙 V)
    (W : VecG_Cat k G2) : (β_ V W).hom ≫ (degreeTwist r hr W).hom =
      𝟙 V ▷ W ≫ (β_ V W).hom ≫ degreeProj k eAdd W ▷ V +
        r ▷ W ≫ (β_ V W).hom ≫ degreeProj k aAdd W ▷ V := by
  change (β_ V W).hom ≫ (degreeProj k eAdd W ▷ V + degreeProj k aAdd W ▷ V ≫ W ◁ r) = _
  rw [Preadditive.comp_add, ← whisker_exchange, id_whiskerRight, Category.id_comp,
    BraidedCategory.braiding_naturality_left_assoc]

/-- **The half-braiding of an involution.** An involution `r` of a graded module `V` gives the
half-braiding `V ⊗ W ⟶ W ⊗ V`, `v ⊗ w ↦ w ⊗ r ^ g v` for `w` of degree `g`. -/
noncomputable def involutionHalfBraiding {V : VecG_Cat k G2} (r : V ⟶ V) (hr : r ≫ r = 𝟙 V) :
    HalfBraiding V where
  β W := β_ V W ≪≫ degreeTwist r hr W
  monoidal W W' := by
    simp only [Iso.trans_hom, degreeTwist_hom, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
    rw [twisted_monoidal, twisted_monoidal, twisted_monoidal, twisted_monoidal,
      degreeProj_tensor_e, degreeProj_tensor_a]
    simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, Category.id_comp,
      Category.comp_id, hr]
    abel
  naturality {W W'} f := by
    have h : f ▷ V ≫ (degreeTwist r hr W').hom = (degreeTwist r hr W).hom ≫ f ▷ V := by
      change f ▷ V ≫ (degreeProj k eAdd W' ▷ V + degreeProj k aAdd W' ▷ V ≫ W' ◁ r) =
        (degreeProj k eAdd W ▷ V + degreeProj k aAdd W ▷ V ≫ W ◁ r) ≫ f ▷ V
      rw [Preadditive.comp_add, Preadditive.add_comp, ← comp_whiskerRight, degreeProj_natural,
        comp_whiskerRight, ← comp_whiskerRight_assoc, degreeProj_natural, comp_whiskerRight_assoc,
        Category.assoc, whisker_exchange]
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ← h,
      BraidedCategory.braiding_naturality_right_assoc]

/-- The object of the center given by a graded module with an involution. -/
noncomputable def ofInvolution {V : VecG_Cat k G2} (r : V ⟶ V) (hr : r ≫ r = 𝟙 V) :
    Center (VecG_Cat k G2) := ⟨V, involutionHalfBraiding r hr⟩

private lemma degreeProj_line_e : degreeProj k eAdd (lineGraded k aAdd) = 0 := by
  funext n
  rcases degree_cases n with rfl | rfl
  · exact (isZero_lineGraded k (by decide)).eq_of_src _ _
  · exact degreeProj_ne k (by decide) _

/-- **Every involution of a graded module is the action of the generator for a half-braiding.** -/
theorem braidAction_ofInvolution {V : VecG_Cat k G2} (r : V ⟶ V) (hr : r ≫ r = 𝟙 V) :
    braidAction k (ofInvolution r hr) = r := by
  have h0 := degreeProj_line_e (k := k)
  have ha : degreeProj k aAdd (lineGraded k aAdd) = 𝟙 _ := by
    rw [← degreeProj_add, h0, zero_add]
  refine braidAction_unique k (ofInvolution r hr) r ((degreeTwist_hom r hr _).trans ?_)
  rw [h0, ha, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero, Limits.comp_zero,
    zero_add, id_whiskerRight, Category.comp_id]
  rfl

end Objects

/-! ## 3. The Drinfeld double -/

section Double

variable (k : Type) [CommRing k]

private lemma basis_coeff (x g : G2) (p : G2 × G2) :
    (DG.basis k G2 x g).coeff p = if p.1 = x ∧ p.2 = g then 1 else 0 := rfl

private lemma canonicalSMul_ee (X : Center (VecG_Cat k G2)) (v : X.1 eAdd × X.1 aAdd) :
    canonicalSMul k X (DG.basis k G2 e e) v = (v.1, 0) := by
  simp [canonicalSMul, basis_coeff]

private lemma canonicalSMul_ae (X : Center (VecG_Cat k G2)) (v : X.1 eAdd × X.1 aAdd) :
    canonicalSMul k X (DG.basis k G2 a e) v = (0, v.2) := by
  simp [canonicalSMul, basis_coeff, a_ne_e.symm]

private lemma canonicalSMul_ea (X : Center (VecG_Cat k G2)) (v : X.1 eAdd × X.1 aAdd) :
    canonicalSMul k X (DG.basis k G2 e a) v = ((braidAction k X eAdd).hom v.1, 0) := by
  rw [braidAction_eAdd]
  simp [canonicalSMul, basis_coeff, a_ne_e.symm]

private lemma canonicalSMul_aa (X : Center (VecG_Cat k G2)) (v : X.1 eAdd × X.1 aAdd) :
    canonicalSMul k X (DG.basis k G2 a a) v = (0, (braidAction k X aAdd).hom v.2) := by
  rw [braidAction_aAdd]
  simp [canonicalSMul, basis_coeff, a_ne_e.symm]

private lemma canonicalSMul_algebraMap (X : Center (VecG_Cat k G2)) (c : k)
    (v : X.1 eAdd × X.1 aAdd) :
    canonicalSMul k X (algebraMap k (DG k G2) c) v = (c • v.1, c • v.2) := by
  simp [canonicalSMul, algebraMap_coeff]

/-- A function on the two degrees with given values. -/
private lemma exists_graded {P : Additive G2 → Type*} (x : P eAdd) (y : P aAdd) :
    ∃ f : ∀ n, P n, f eAdd = x ∧ f aAdd = y :=
  ⟨fun n => if h : n = eAdd then cast (by rw [h]) x else
    cast (by rw [(degree_cases n).resolve_left h]) y, dite_eq_left rfl,
    dite_eq_right (by decide)⟩

/-- **The functor from the center to the modules over the Drinfeld double is faithful.** -/
theorem centerToDouble_faithful : (centerToDouble k).Faithful where
  map_injective {X Y} f g h := by
    have hv : ∀ v : X.1 eAdd × X.1 aAdd, ((f.f eAdd).hom v.1, (f.f aAdd).hom v.2) =
        ((g.f eAdd).hom v.1, (g.f aAdd).hom v.2) :=
      fun v => congrArg (fun m => m.hom v) h
    apply Center.ext
    funext n
    apply ModuleCat.hom_ext
    ext v
    rcases degree_cases n with rfl | rfl
    · exact congrArg Prod.fst (hv (v, 0))
    · exact congrArg Prod.snd (hv (0, v))

/-- **The functor from the center to the modules over the Drinfeld double is full.** -/
theorem centerToDouble_full : (centerToDouble k).Full where
  map_surjective {X Y} g := by
    let φ : X.1 eAdd × X.1 aAdd → Y.1 eAdd × Y.1 aAdd := fun v => g.hom v
    have hadd : ∀ v w, φ (v + w) = φ v + φ w := fun v w => g.hom.map_add v w
    have hsmul : ∀ d v, φ (canonicalSMul k X d v) = canonicalSMul k Y d (φ v) :=
      fun d v => g.hom.map_smul d v
    have h1 : ∀ v, φ (v, 0) = ((φ (v, 0)).1, 0) := fun v => by
      have h := hsmul (DG.basis k G2 e e) (v, 0)
      rwa [canonicalSMul_ee, canonicalSMul_ee] at h
    have h2 : ∀ v, φ (0, v) = (0, (φ (0, v)).2) := fun v => by
      have h := hsmul (DG.basis k G2 a e) (0, v)
      rwa [canonicalSMul_ae, canonicalSMul_ae] at h
    have hsum : ∀ v, φ v = ((φ (v.1, 0)).1, (φ (0, v.2)).2) := fun v => by
      have hv : v = (v.1, 0) + (0, v.2) := by simp
      conv_lhs => rw [hv, hadd, h1, h2, Prod.mk_add_mk, add_zero, zero_add]
    let fe : X.1 eAdd →ₗ[k] Y.1 eAdd :=
      { toFun := fun v => (φ (v, 0)).1
        map_add' := fun v w => by
          rw [← Prod.fst_add, ← hadd, Prod.mk_add_mk, add_zero]
        map_smul' := fun c v => by
          have h := hsmul (algebraMap k _ c) (v, 0)
          rw [canonicalSMul_algebraMap, canonicalSMul_algebraMap, smul_zero] at h
          exact congrArg Prod.fst h }
    let fa : X.1 aAdd →ₗ[k] Y.1 aAdd :=
      { toFun := fun v => (φ (0, v)).2
        map_add' := fun v w => by
          rw [← Prod.snd_add, ← hadd, Prod.mk_add_mk, add_zero]
        map_smul' := fun c v => by
          have h := hsmul (algebraMap k _ c) (0, v)
          rw [canonicalSMul_algebraMap, canonicalSMul_algebraMap, smul_zero] at h
          exact congrArg Prod.snd h }
    obtain ⟨f, he, ha⟩ := exists_graded (P := fun n => X.1 n ⟶ Y.1 n)
      (ModuleCat.ofHom fe) (ModuleCat.ofHom fa)
    have hf : braidAction k X ≫ f = f ≫ braidAction k Y := by
      funext n
      apply ModuleCat.hom_ext
      ext v
      rcases degree_cases n with rfl | rfl
      · change (f eAdd).hom ((braidAction k X eAdd).hom v) =
          (braidAction k Y eAdd).hom ((f eAdd).hom v)
        rw [he]
        have h := hsmul (DG.basis k G2 e a) (v, 0)
        rw [canonicalSMul_ea, canonicalSMul_ea] at h
        exact congrArg Prod.fst h
      · change (f aAdd).hom ((braidAction k X aAdd).hom v) =
          (braidAction k Y aAdd).hom ((f aAdd).hom v)
        rw [ha]
        have h := hsmul (DG.basis k G2 a a) (0, v)
        rw [canonicalSMul_aa, canonicalSMul_aa] at h
        exact congrArg Prod.snd h
    obtain ⟨m, hm⟩ := (exists_center_hom_iff k f).mpr hf
    refine ⟨m, ?_⟩
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun v => ?_
    change ((m.f eAdd).hom v.1, (m.f aAdd).hom v.2) = φ v
    rw [hm, he, ha]
    exact (hsum v).symm

section Reconstruction

variable (M : Type) [AddCommGroup M] [Module (DG k G2) M] [Module k M]
  [IsScalarTower k (DG k G2) M]

private lemma basis_mul_basis (x y g h : G2) :
    DG.basis k G2 x g * DG.basis k G2 y h = if x = y then DG.basis k G2 x (g * h) else 0 := by
  rw [DG.basis_mul, mul_comm g y, mul_inv_cancel_right]

private lemma dg_expand (d : DG k G2) :
    d = d.coeff (e, e) • DG.basis k G2 e e + d.coeff (e, a) • DG.basis k G2 e a +
      (d.coeff (a, e) • DG.basis k G2 a e + d.coeff (a, a) • DG.basis k G2 a a) := by
  apply DG.ext
  funext ⟨x, g⟩
  change d.coeff (x, g) = d.coeff (e, e) * (DG.basis k G2 e e).coeff (x, g) +
    d.coeff (e, a) * (DG.basis k G2 e a).coeff (x, g) +
      (d.coeff (a, e) * (DG.basis k G2 a e).coeff (x, g) +
        d.coeff (a, a) * (DG.basis k G2 a a).coeff (x, g))
  have hc : ∀ y : G2, y = e ∨ y = a := by decide
  rcases hc x with rfl | rfl <;> rcases hc g with rfl | rfl <;>
    simp [basis_coeff, a_ne_e.symm]

private lemma basis_add : DG.basis k G2 e e + DG.basis k G2 a e = 1 := by
  apply DG.ext
  funext ⟨x, g⟩
  change (DG.basis k G2 e e).coeff (x, g) + (DG.basis k G2 a e).coeff (x, g) =
    (1 : DG k G2).coeff (x, g)
  have hc : ∀ y : G2, y = e ∨ y = a := by decide
  rcases hc x with rfl | rfl <;> rcases hc g with rfl | rfl <;>
    simp [basis_coeff, a_ne_e.symm]

/-- The component of degree `x` of a module over the Drinfeld double. -/
private def part (x : G2) : Submodule k M where
  carrier := {m | DG.basis k G2 x e • m = m}
  add_mem' {m n} hm hn := by
    change _ • (m + n) = m + n
    rw [smul_add, hm, hn]
  zero_mem' := smul_zero _
  smul_mem' c m hm := by
    change _ • c • m = c • m
    rw [smul_comm, hm]

/-- The action of the generator on the component of degree `x`. -/
private def partAct (x : G2) : part k M x →ₗ[k] part k M x where
  toFun m := ⟨DG.basis k G2 x a • m.1, by
    change _ • _ • m.1 = _
    rw [← mul_smul, basis_mul_basis, ite_eq_left rfl, one_mul]⟩
  map_add' m n := Subtype.ext (smul_add _ _ _)
  map_smul' c m := Subtype.ext (smul_comm _ _ _)

private lemma partAct_sq (x : G2) (m : part k M x) : partAct k M x (partAct k M x m) = m := by
  apply Subtype.ext
  change _ • _ • m.1 = _
  rw [← mul_smul, basis_mul_basis, ite_eq_left rfl, a_mul_a]
  exact m.2

private lemma basis_smul_part {x y : G2} (h : x ≠ y) (g : G2) (m : part k M y) :
    DG.basis k G2 x g • m.1 = 0 := by
  rw [← (show DG.basis k G2 y e • m.1 = m.1 from m.2), ← mul_smul, basis_mul_basis,
    ite_eq_right h, zero_smul]

/-- The graded module of a module over the Drinfeld double. -/
private noncomputable def gradedPart : VecG_Cat k G2 :=
  fun n => ModuleCat.of k (part k M n.toMul)

private noncomputable def gradedPartAct : gradedPart k M ⟶ gradedPart k M :=
  fun n => ModuleCat.ofHom (partAct k M n.toMul)

private lemma gradedPartAct_sq : gradedPartAct k M ≫ gradedPartAct k M = 𝟙 _ := by
  funext n
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun m => partAct_sq k M n.toMul m

private lemma smul_part_add (d : DG k G2) (u : part k M e) (w : part k M a) :
    d • (u.1 + w.1) = (d.coeff (e, e) • u + d.coeff (e, a) • partAct k M e u).1 +
      (d.coeff (a, e) • w + d.coeff (a, a) • partAct k M a w).1 := by
  change _ = (d.coeff (e, e) • u.1 + d.coeff (e, a) • DG.basis k G2 e a • u.1) +
    (d.coeff (a, e) • w.1 + d.coeff (a, a) • DG.basis k G2 a a • w.1)
  have hu : DG.basis k G2 e e • u.1 = u.1 := u.2
  have hw : DG.basis k G2 a e • w.1 = w.1 := w.2
  conv_lhs => rw [dg_expand k d]
  simp only [add_smul, smul_add, smul_assoc, basis_smul_part k M a_ne_e,
    basis_smul_part k M a_ne_e.symm, hu, hw, smul_zero, add_zero, zero_add]

end Reconstruction

/-- **Every module over the Drinfeld double comes from an object of the center.** -/
theorem centerToDouble_essSurj : (centerToDouble k).EssSurj where
  mem_essImage M := by
    let _ : Module k M := Module.compHom M (algebraMap k (DG k G2))
    have : IsScalarTower k (DG k G2) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let X : Center (VecG_Cat k G2) := ofInvolution (gradedPartAct k M) (gradedPartAct_sq k M)
    have hX : braidAction k X = gradedPartAct k M := braidAction_ofInvolution _ _
    have he : extractBraidAction_e k X = ModuleCat.ofHom (partAct k M e) :=
      (braidAction_eAdd k X).symm.trans (congrFun hX eAdd)
    have ha : extractBraidAction_a k X = ModuleCat.ofHom (partAct k M a) :=
      (braidAction_aAdd k X).symm.trans (congrFun hX aAdd)
    let φ : part k M e × part k M a → M := fun v => v.1.1 + v.2.1
    have hsmul : ∀ (d : DG k G2) (v : part k M e × part k M a),
        φ (canonicalSMul k X d v) = d • φ v := by
      intro d v
      refine Eq.trans ?_ (smul_part_add k M d v.1 v.2).symm
      unfold canonicalSMul
      rw [he, ha]
      rfl
    let L : (centerToDouble k).obj X →ₗ[DG k G2] M :=
      { toFun := φ
        map_add' := fun v w => by
          change (v.1.1 + w.1.1) + (v.2.1 + w.2.1) = (v.1.1 + v.2.1) + (w.1.1 + w.2.1)
          abel
        map_smul' := hsmul }
    have hproj : ∀ (x : G2) (m : M), DG.basis k G2 x e • DG.basis k G2 x e • m =
        DG.basis k G2 x e • m := fun x m => by
      rw [← mul_smul, basis_mul_basis, ite_eq_left rfl, one_mul]
    have hbij : Function.Bijective φ := by
      constructor
      · intro v w h
        have h' : ∀ x : G2, DG.basis k G2 x e • φ v = DG.basis k G2 x e • φ w := fun x => by rw [h]
        have h1 := h' e
        have h2 := h' a
        have hv1 : DG.basis k G2 e e • v.1.1 = v.1.1 := v.1.2
        have hw1 : DG.basis k G2 e e • w.1.1 = w.1.1 := w.1.2
        have hv2 : DG.basis k G2 a e • v.2.1 = v.2.1 := v.2.2
        have hw2 : DG.basis k G2 a e • w.2.1 = w.2.1 := w.2.2
        simp only [φ, smul_add, basis_smul_part k M a_ne_e, basis_smul_part k M a_ne_e.symm,
          hv1, hw1, hv2, hw2, add_zero, zero_add] at h1 h2
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      · intro m
        refine ⟨(⟨DG.basis k G2 e e • m, hproj e m⟩, ⟨DG.basis k G2 a e • m, hproj a m⟩), ?_⟩
        change DG.basis k G2 e e • m + DG.basis k G2 a e • m = m
        rw [← add_smul, basis_add, one_smul]
    exact ⟨X, ⟨(LinearEquiv.ofBijective L hbij).toModuleIso⟩⟩

/-- **The center of `ℤ/2`-graded modules is the category of modules over the Drinfeld double of
`ℤ/2`**, for every commutative ring `k`. The equivalence is the functor `centerToDouble`. -/
noncomputable def centerEquivDouble : Center (VecG_Cat k G2) ≌ ModuleCat (DG k G2) :=
  haveI := centerToDouble_faithful k
  haveI := centerToDouble_full k
  haveI := centerToDouble_essSurj k
  haveI : (centerToDouble k).IsEquivalence := { }
  (centerToDouble k).asEquivalence

/-- The functor of `centerEquivDouble` is the one given by the half-braiding. -/
theorem centerEquivDouble_functor : (centerEquivDouble k).functor = centerToDouble k := rfl

/-- The hypothesis `H_CF2_center_equivalence` of `CenterFunctor.lean` holds for `ℤ/2` and every
commutative ring `k`. Instance: `k = ℂ`. -/
theorem h_cf2_G2 : CenterFunctor.H_CF2_center_equivalence k G2 := ⟨centerEquivDouble k⟩

end Double

/-! ## 4. Monomorphisms and isomorphisms of the center -/

section Mono

variable (k : Type) [CommRing k]

/-- A morphism of the center is a monomorphism exactly when its components are injective. -/
theorem center_mono_iff {X Y : Center (VecG_Cat k G2)} (f : X ⟶ Y) :
    Mono f ↔ ∀ n : Additive G2, Function.Injective (f.f n).hom := by
  constructor
  · intro hf
    have h : Mono ((centerEquivDouble k).functor.map f) := inferInstance
    have hinj : Function.Injective
        (fun v : X.1 eAdd × X.1 aAdd => ((f.f eAdd).hom v.1, (f.f aAdd).hom v.2)) :=
      (ModuleCat.mono_iff_injective _).mp h
    intro n u v huv
    rcases degree_cases n with rfl | rfl
    · exact congrArg Prod.fst (@hinj (u, 0) (v, 0) (Prod.ext huv rfl))
    · exact congrArg Prod.snd (@hinj (0, u) (0, v) (Prod.ext rfl huv))
  · intro h
    refine ⟨fun g g' hg => ?_⟩
    apply Center.ext
    funext n
    apply ModuleCat.hom_ext
    ext v
    exact h n (congrArg (fun m => (m.f n).hom v) hg)

/-- A morphism of the center is an isomorphism if its components are bijective. -/
theorem center_isIso_of_bijective {X Y : Center (VecG_Cat k G2)} (f : X ⟶ Y)
    (h : ∀ n : Additive G2, Function.Bijective (f.f n).hom) : IsIso f := by
  have hn : ∀ n, IsIso (f.f n) := fun n => (ConcreteCategory.isIso_iff_bijective (f.f n)).mpr (h n)
  have : IsIso f.f := ⟨fun n => inv (f.f n), funext fun n => IsIso.hom_inv_id (f.f n),
    funext fun n => IsIso.inv_hom_id (f.f n)⟩
  exact (Center.isoMk f).isIso_hom

private lemma braidAction_comm {X Y : Center (VecG_Cat k G2)} (f : X ⟶ Y) (n : Additive G2)
    (v : X.1 n) :
    (f.f n).hom ((braidAction k X n).hom v) = (braidAction k Y n).hom ((f.f n).hom v) :=
  congrArg (fun m => (m n).hom v) ((exists_center_hom_iff k f.f).mp ⟨f, rfl⟩)

private lemma braidAction_braidAction (X : Center (VecG_Cat k G2)) (n : Additive G2) (v : X.1 n) :
    (braidAction k X n).hom ((braidAction k X n).hom v) = v :=
  congrArg (fun m => (m n).hom v) (braidAction_sq k X)

/-- **Every monomorphism of the center splits** over a field in which `2 ≠ 0`: a left inverse of
graded modules is averaged over `ℤ/2`. Instance: `k = ℂ` and the inclusion of an anyon in a direct
sum. -/
theorem center_isSplitMono (k : Type) [Field k] (h2 : (2 : k) ≠ 0) {X Y : Center (VecG_Cat k G2)}
    (f : X ⟶ Y) [Mono f] : IsSplitMono f := by
  have hinj := (center_mono_iff k f).mp inferInstance
  choose s hs using fun n =>
    LinearMap.exists_leftInverse_of_injective (f.f n).hom (LinearMap.ker_eq_bot.mpr (hinj n))
  have hs' : ∀ n v, s n ((f.f n).hom v) = v := fun n v => LinearMap.congr_fun (hs n) v
  let t : Y.1 ⟶ X.1 := fun n => ModuleCat.ofHom
    ((2 : k)⁻¹ • (s n + (braidAction k X n).hom ∘ₗ s n ∘ₗ (braidAction k Y n).hom))
  have ht : ∀ n v, (t n).hom v =
      (2 : k)⁻¹ • (s n v + (braidAction k X n).hom (s n ((braidAction k Y n).hom v))) :=
    fun _ _ => rfl
  have hcomm : braidAction k Y ≫ t = t ≫ braidAction k X := by
    funext n
    apply ModuleCat.hom_ext
    ext v
    change (t n).hom ((braidAction k Y n).hom v) = (braidAction k X n).hom ((t n).hom v)
    rw [ht, ht, map_smul, map_add, braidAction_braidAction, braidAction_braidAction, add_comm]
  obtain ⟨g, hg⟩ := (exists_center_hom_iff k t).mpr hcomm
  refine ⟨⟨⟨g, ?_⟩⟩⟩
  apply Center.ext
  funext n
  apply ModuleCat.hom_ext
  ext v
  change (g.f n).hom ((f.f n).hom v) = v
  rw [hg, ht, ← braidAction_comm, hs', hs', braidAction_braidAction, ← two_smul k v, smul_smul,
    inv_mul_cancel₀ h2, one_smul]

end Mono

/-! ## 5. The four anyons are the simple objects -/

section Simple

/-- The degree of an anyon: its flux `toricGrading`, as an index of the grading. -/
def fluxDegree (a : ToricAnyon) : Additive G2 :=
  Additive.ofMul (Multiplicative.ofAdd (toricGrading a))

private lemma centerAnyon_eq_line (k : Type) [CommRing k] (a : ToricAnyon) :
    (centerAnyon k a).1 = lineGraded k (fluxDegree a) := by
  cases a <;> rfl

/-- **The generator of `ℤ/2` acts on an anyon by its character**: by `1` on `1` and `m` and by `-1`
on `e` and `ψ`. -/
theorem braidAction_centerAnyon (k : Type) [CommRing k] (a : ToricAnyon) :
    braidAction k (centerAnyon k a) = toricCharacter a • 𝟙 (centerAnyon k a).1 := by
  have h1 : ∀ V : VecG_Cat k G2, braidAction k (Center.ofBraidedObj V) = (1 : ℤ) • 𝟙 V := by
    intro V
    refine braidAction_unique k (Center.ofBraidedObj V) _ ?_
    rw [one_smul]
    change (β_ V _).hom = 𝟙 V ▷ _ ≫ (β_ V _).hom
    rw [id_whiskerRight, Category.id_comp]
  have hs : signEndo k (lineGraded k aAdd) = -𝟙 _ := by
    funext n
    rcases degree_cases n with rfl | rfl
    · exact (isZero_lineGraded k (by decide)).eq_of_src _ _
    · exact signEndo_aAdd k _
  have h2 : ∀ V : VecG_Cat k G2, braidAction k (⟨V, signHalfBraiding k V⟩ : Center _) =
      (-1 : ℤ) • 𝟙 V := by
    intro V
    refine braidAction_unique k (⟨V, signHalfBraiding k V⟩ : Center _) _ ?_
    rw [neg_one_zsmul]
    change (β_ V _).hom ≫ signEndo k _ ▷ V = (-𝟙 V) ▷ _ ≫ (β_ V _).hom
    rw [hs, CenterPreadditive.neg_whiskerRight, CenterPreadditive.neg_whiskerRight,
      Preadditive.comp_neg, Preadditive.neg_comp, id_whiskerRight, id_whiskerRight,
      Category.id_comp, Category.comp_id]
  cases a
  · exact h1 _
  · exact h2 _
  · exact h1 _
  · exact h2 _

/-- A generator of a line, and the maps out of a line. -/
private lemma exists_generator (k : Type) [CommRing k] {n : Additive G2} {L : VecG_Cat k G2}
    (hL : L = lineGraded k n) : ∃ x : L n, (∀ y : L n, ∃ c : k, y = c • x) ∧
      (∀ c : k, c • x = 0 → c = 0) ∧ (∀ i, i ≠ n → ∀ y : L i, y = 0) ∧
        ∀ (W : VecG_Cat k G2) (w : W n), ∃ g : L ⟶ W, (g n).hom x = w := by
  subst hL
  have key : ∀ M : ModuleCat k, M = ModuleCat.of k k → ∃ x : M, (∀ y : M, ∃ c : k, y = c • x) ∧
      (∀ c : k, c • x = 0 → c = 0) ∧
        ∀ (N : ModuleCat k) (w : N), ∃ g : M ⟶ N, g.hom x = w := by
    rintro _ rfl
    refine ⟨(1 : k), fun y => ⟨y, ?_⟩, fun c hc => ?_, fun N w =>
      ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k N w),
        LinearMap.toSpanSingleton_apply_one k N w⟩⟩
    · exact (mul_one (y : k)).symm
    · exact (mul_one c).symm.trans hc
  obtain ⟨x, h1, h2, h3⟩ := key _ (lineGraded_self k n)
  refine ⟨x, h1, h2, fun i hi y => ?_, fun W w => ?_⟩
  · have := ModuleCat.subsingleton_of_isZero (isZero_lineGraded k hi)
    exact Subsingleton.elim _ _
  · obtain ⟨g, hg⟩ := h3 (W n) w
    refine ⟨fun i => if hi : i = n then eqToHom (by rw [hi]) ≫ g ≫ eqToHom (by rw [hi]) else 0, ?_⟩
    dsimp only
    rw [dite_eq_left rfl]
    simpa using hg

/-- The generator of the underlying module of an anyon. -/
private noncomputable def anyonGen (k : Type) [CommRing k] (a : ToricAnyon) :
    (centerAnyon k a).1 (fluxDegree a) :=
  (exists_generator k (centerAnyon_eq_line k a)).choose

private lemma anyonGen_spec (k : Type) [CommRing k] (a : ToricAnyon) :
    (∀ y, ∃ c : k, y = c • anyonGen k a) ∧ (∀ c : k, c • anyonGen k a = 0 → c = 0) ∧
      (∀ i, i ≠ fluxDegree a → ∀ y : (centerAnyon k a).1 i, y = 0) ∧
        ∀ (W : VecG_Cat k G2) (w : W (fluxDegree a)),
          ∃ g : (centerAnyon k a).1 ⟶ W, (g (fluxDegree a)).hom (anyonGen k a) = w :=
  (exists_generator k (centerAnyon_eq_line k a)).choose_spec

private lemma anyon_map_ext (k : Type) [CommRing k] {a : ToricAnyon} {W : VecG_Cat k G2}
    {g g' : (centerAnyon k a).1 ⟶ W}
    (h : (g (fluxDegree a)).hom (anyonGen k a) = (g' (fluxDegree a)).hom (anyonGen k a)) :
    g = g' := by
  obtain ⟨h1, -, h3, -⟩ := anyonGen_spec k a
  funext n
  apply ModuleCat.hom_ext
  ext v
  by_cases hn : n = fluxDegree a
  · subst hn
    obtain ⟨c, rfl⟩ := h1 v
    rw [map_smul, map_smul, h]
  · rw [h3 n hn v, map_zero, map_zero]

private lemma braidAction_anyonGen (k : Type) [CommRing k] (a : ToricAnyon) :
    (braidAction k (centerAnyon k a) (fluxDegree a)).hom (anyonGen k a) =
      toricCharacter a • anyonGen k a := by
  rw [braidAction_centerAnyon]
  rfl

/-- A vector in the degree of an anyon on which the generator of `ℤ/2` acts by the character of the
anyon is the image of the generator of the anyon under a morphism of the center. -/
private lemma exists_anyon_map (k : Type) [CommRing k] (a : ToricAnyon)
    (X : Center (VecG_Cat k G2)) (w : X.1 (fluxDegree a))
    (hw : (braidAction k X (fluxDegree a)).hom w = toricCharacter a • w) :
    ∃ g : centerAnyon k a ⟶ X, (g.f (fluxDegree a)).hom (anyonGen k a) = w := by
  obtain ⟨g, hg⟩ := (anyonGen_spec k a).2.2.2 X.1 w
  have hcomm : braidAction k (centerAnyon k a) ≫ g = g ≫ braidAction k X := by
    apply anyon_map_ext k
    change (g _).hom ((braidAction k (centerAnyon k a) _).hom (anyonGen k a)) =
      (braidAction k X _).hom ((g _).hom (anyonGen k a))
    rw [braidAction_anyonGen, map_zsmul, hg, hw]
  obtain ⟨m, hm⟩ := (exists_center_hom_iff k g).mpr hcomm
  exact ⟨m, by rw [hm, hg]⟩

/-- **The four anyons are simple objects of the center** of `ℤ/2`-graded vector spaces over a field.
Instance: `k = ℂ`. -/
theorem centerAnyon_simple (k : Type) [Field k] (a : ToricAnyon) : Simple (centerAnyon k a) := by
  obtain ⟨h1, h2, h3, -⟩ := anyonGen_spec k a
  have hne : anyonGen k a ≠ 0 := fun h => one_ne_zero (h2 1 (by rw [h, smul_zero]))
  constructor
  intro Y f hf
  constructor
  · rintro hi rfl
    have h : 𝟙 (centerAnyon k a) = 0 := by
      rw [← IsIso.inv_hom_id (0 : Y ⟶ centerAnyon k a), Limits.comp_zero]
    exact hne (congrArg (fun m => (m.f (fluxDegree a)).hom (anyonGen k a)) h)
  · intro hf0
    have hinj := (center_mono_iff k f).mp hf
    obtain ⟨y, hy⟩ : ∃ y : Y.1 (fluxDegree a), (f.f (fluxDegree a)).hom y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hf0 (Center.ext _ _ ?_)
      funext n
      apply ModuleCat.hom_ext
      ext v
      by_cases hn : n = fluxDegree a
      · subst hn
        exact hcon v
      · exact h3 n hn _
    refine center_isIso_of_bijective k f fun n => ⟨hinj n, fun w => ?_⟩
    by_cases hn : n = fluxDegree a
    · subst hn
      obtain ⟨c, hc⟩ := h1 ((f.f (fluxDegree a)).hom y)
      obtain ⟨d, rfl⟩ := h1 w
      have hc0 : c ≠ 0 := fun h => hy (by rw [hc, h, zero_smul])
      refine ⟨(d * c⁻¹) • y, ?_⟩
      rw [map_smul, hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    · exact ⟨0, by rw [map_zero, h3 n hn w]⟩

private lemma toricCharacter_sq (a : ToricAnyon) : toricCharacter a * toricCharacter a = 1 := by
  cases a <;> rfl

/-- **Classification of the simple objects.** Over a field in which `2 ≠ 0`, every simple object of
the center of `ℤ/2`-graded vector spaces is isomorphic to exactly one of the four anyons
`1, e, m, ψ`. Finiteness of the dimension is not assumed: a simple object is generated by one
homogeneous eigenvector. Instance: `k = ℂ`; the simple objects exist by `centerAnyon_simple`. -/
theorem simple_existsUnique_centerAnyon (k : Type) [Field k] (h2 : (2 : k) ≠ 0)
    (X : Center (VecG_Cat k G2)) [Simple X] : ∃! a, Nonempty (X ≅ centerAnyon k a) := by
  have hk : (1 : k) ≠ -1 := fun h => h2 (by
    rw [← one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp h)
  obtain ⟨a, w, hw0, hw⟩ : ∃ (a : ToricAnyon) (w : X.1 (fluxDegree a)), w ≠ 0 ∧
      (braidAction k X (fluxDegree a)).hom w = toricCharacter a • w := by
    obtain ⟨n, v, hv⟩ : ∃ (n : Additive G2) (v : X.1 n), v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine id_ne_zero X (Center.ext _ _ ?_)
      funext n
      apply ModuleCat.hom_ext
      ext v
      exact (hcon n v).trans (hcon n _).symm
    obtain ⟨w, hw0, hw⟩ : ∃ w : X.1 n, w ≠ 0 ∧ ((braidAction k X n).hom w = (1 : ℤ) • w ∨
        (braidAction k X n).hom w = (-1 : ℤ) • w) := by
      by_cases hp : v + (braidAction k X n).hom v = 0
      · refine ⟨v, hv, Or.inr ?_⟩
        rw [neg_one_zsmul]
        exact (neg_eq_of_add_eq_zero_right hp).symm
      · refine ⟨_, hp, Or.inl ?_⟩
        rw [map_add, braidAction_braidAction, one_zsmul, add_comm]
    rcases degree_cases n with rfl | rfl <;> rcases hw with hw | hw
    · exact ⟨.vacuum, w, hw0, hw⟩
    · exact ⟨.electric, w, hw0, hw⟩
    · exact ⟨.magnetic, w, hw0, hw⟩
    · exact ⟨.fermion, w, hw0, hw⟩
  obtain ⟨g, hg⟩ := exists_anyon_map k a X w hw
  obtain ⟨h1, -, h3, -⟩ := anyonGen_spec k a
  have hmono : Mono g := by
    refine (center_mono_iff k g).mpr fun n => ?_
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_cases hn : n = fluxDegree a
    · subst hn
      obtain ⟨c, rfl⟩ := h1 u
      rw [map_smul, hg] at hu
      rw [(smul_eq_zero.mp hu).resolve_right hw0, zero_smul]
    · exact h3 n hn u
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hw0 hg.symm
  have hiso : IsIso g := isIso_of_mono_of_ne_zero hg0
  refine ⟨a, ⟨(asIso g).symm⟩, fun b ⟨φ⟩ => ?_⟩
  exact ((centerAnyon_iso_iff k hk a b).mp ⟨asIso g ≪≫ φ⟩).symm

/-- The simple objects of the center are the objects isomorphic to one of the four anyons. -/
theorem simple_iff_centerAnyon (k : Type) [Field k] (h2 : (2 : k) ≠ 0)
    (X : Center (VecG_Cat k G2)) : Simple X ↔ ∃ a, Nonempty (X ≅ centerAnyon k a) := by
  refine ⟨fun _ => (simple_existsUnique_centerAnyon k h2 X).exists, fun ⟨a, ⟨φ⟩⟩ => ?_⟩
  have := centerAnyon_simple k a
  exact Simple.of_iso φ

end Simple

/-! ## 6. Every object is a direct sum of anyons -/

section Decomposition

variable (k : Type) [Field k]

/-- The vectors in the degree of the anyon `a` on which the generator of `ℤ/2` acts by the character
of `a`. They are the images of the generator of `a` under the morphisms from `a` to `X`. -/
def anyonSector (X : Center (VecG_Cat k G2)) (a : ToricAnyon) :
    Submodule k (X.1 (fluxDegree a)) where
  carrier := {w | (braidAction k X (fluxDegree a)).hom w = toricCharacter a • w}
  add_mem' {v w} hv hw := by
    change _ = _ • (v + w)
    rw [map_add, hv, hw, smul_add]
  zero_mem' := by
    change _ = _ • (0 : X.1 (fluxDegree a))
    rw [map_zero, smul_zero]
  smul_mem' c v hv := by
    change _ = _ • c • v
    rw [map_smul, hv, smul_comm]

private lemma half_mem {M : Type} [AddCommGroup M] [Module k M] (ρ : M →ₗ[k] M) (s : ℤ)
    (hs : s * s = 1) (v : M) (hρ : ρ (ρ v) = v) :
    ρ ((2 : k)⁻¹ • (v + s • ρ v)) = s • ((2 : k)⁻¹ • (v + s • ρ v)) := by
  rw [map_smul, map_add, map_zsmul, hρ, smul_comm s, smul_add s, smul_smul s s, hs, one_smul,
    add_comm]

/-- The projection to the sector of an anyon. -/
private noncomputable def sectorProj (X : Center (VecG_Cat k G2)) (a : ToricAnyon) :
    X.1 (fluxDegree a) →ₗ[k] anyonSector k X a :=
  LinearMap.codRestrict _
    ((2 : k)⁻¹ • (LinearMap.id + toricCharacter a • (braidAction k X (fluxDegree a)).hom))
    fun v => half_mem k (braidAction k X (fluxDegree a)).hom (toricCharacter a)
      (toricCharacter_sq a) v (braidAction_braidAction k X _ v)

private lemma half_same (h2 : (2 : k) ≠ 0) {M : Type} [AddCommGroup M] [Module k M] {v r : M}
    {s t : ℤ} (hr : r = s • v) (hs : t * s = 1) : (2 : k)⁻¹ • (v + t • r) = v := by
  rw [hr, smul_smul, hs, one_smul, ← two_smul k v, smul_smul, inv_mul_cancel₀ h2, one_smul]

private lemma half_opposite {M : Type} [AddCommGroup M] [Module k M] {v r : M}
    {s t : ℤ} (hr : r = s • v) (hs : t * s = -1) : (2 : k)⁻¹ • (v + t • r) = 0 := by
  rw [hr, smul_smul, hs, neg_one_zsmul, add_neg_cancel, smul_zero]

private lemma half_eigen {M : Type} [AddCommGroup M] [Module k M] (ρ : M →ₗ[k] M) (s : ℤ)
    (hs : s * s = 1) (v : M) (hρ : ρ (ρ v) = v) :
    (2 : k)⁻¹ • (ρ v + s • ρ (ρ v)) = s • ((2 : k)⁻¹ • (v + s • ρ v)) := by
  rw [← half_mem k ρ s hs v hρ, map_smul, map_add, map_zsmul]

private lemma sectorProj_braid (X : Center (VecG_Cat k G2)) (a : ToricAnyon)
    (v : X.1 (fluxDegree a)) : sectorProj k X a ((braidAction k X (fluxDegree a)).hom v) =
      toricCharacter a • sectorProj k X a v :=
  Subtype.ext (half_eigen k (braidAction k X (fluxDegree a)).hom (toricCharacter a)
    (toricCharacter_sq a) v (braidAction_braidAction k X _ v))

/-- The sum of the projections to two sectors of the same degree and opposite characters. -/
private lemma half_add_half (h2 : (2 : k) ≠ 0) {M : Type} [AddCommGroup M] [Module k M] (v r : M) :
    (2 : k)⁻¹ • (v + (1 : ℤ) • r) + (2 : k)⁻¹ • (v + (-1 : ℤ) • r) = v := by
  rw [one_zsmul, neg_one_zsmul, ← smul_add, add_add_add_comm, add_neg_cancel, add_zero,
    ← two_smul k v, smul_smul, inv_mul_cancel₀ h2, one_smul]

private lemma eq_of_sum {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f g : M →ₗ[k] N) {p q v : M} (hv : p + q = v) (hp : f p = g p) (hq : f q = g q) :
    f v = g v := by
  rw [← hv, map_add, map_add, hp, hq]

/-- A morphism out of an object of the center is determined by its values on the four sectors. -/
private lemma hom_ext_sector (h2 : (2 : k) ≠ 0) {X Y : Center (VecG_Cat k G2)} {f g : X ⟶ Y}
    (h : ∀ a, ∀ w ∈ anyonSector k X a,
      (f.f (fluxDegree a)).hom w = (g.f (fluxDegree a)).hom w) : f = g := by
  apply Center.ext
  funext n
  apply ModuleCat.hom_ext
  ext v
  rcases degree_cases n with rfl | rfl
  · exact eq_of_sum k (f.f eAdd).hom (g.f eAdd).hom (half_add_half k h2 v _)
      (h .vacuum _ (sectorProj k X .vacuum v).2) (h .electric _ (sectorProj k X .electric v).2)
  · exact eq_of_sum k (f.f aAdd).hom (g.f aAdd).hom (half_add_half k h2 v _)
      (h .magnetic _ (sectorProj k X .magnetic v).2) (h .fermion _ (sectorProj k X .fermion v).2)

/-- Linear maps on the four sectors that preserve the characters glue to a morphism of the
center. -/
private lemma exists_hom_of_sectors (h2 : (2 : k) ≠ 0) (X Y : Center (VecG_Cat k G2))
    (L : ∀ a, anyonSector k X a →ₗ[k] Y.1 (fluxDegree a))
    (hL : ∀ a w, (braidAction k Y (fluxDegree a)).hom (L a w) = toricCharacter a • L a w) :
    ∃ m : X ⟶ Y, ∀ a (w : anyonSector k X a), (m.f (fluxDegree a)).hom w.1 = L a w := by
  let L₁ : X.1 eAdd →ₗ[k] Y.1 eAdd := L .vacuum ∘ₗ sectorProj k X .vacuum
  let L₂ : X.1 eAdd →ₗ[k] Y.1 eAdd := L .electric ∘ₗ sectorProj k X .electric
  let L₃ : X.1 aAdd →ₗ[k] Y.1 aAdd := L .magnetic ∘ₗ sectorProj k X .magnetic
  let L₄ : X.1 aAdd →ₗ[k] Y.1 aAdd := L .fermion ∘ₗ sectorProj k X .fermion
  obtain ⟨f, he, ha⟩ := exists_graded (P := fun n => X.1 n ⟶ Y.1 n)
    (ModuleCat.ofHom (L₁ + L₂)) (ModuleCat.ofHom (L₃ + L₄))
  have hP : ∀ a (v : X.1 (fluxDegree a)),
      L a (sectorProj k X a ((braidAction k X (fluxDegree a)).hom v)) =
        (braidAction k Y (fluxDegree a)).hom (L a (sectorProj k X a v)) := fun a v => by
    rw [sectorProj_braid, map_zsmul, hL]
  have hcomm : braidAction k X ≫ f = f ≫ braidAction k Y := by
    funext n
    apply ModuleCat.hom_ext
    ext v
    rcases degree_cases n with rfl | rfl
    · change (f eAdd).hom ((braidAction k X eAdd).hom v) =
        (braidAction k Y eAdd).hom ((f eAdd).hom v)
      rw [he]
      exact (congrArg₂ (fun p q : Y.1 eAdd => p + q) (hP .vacuum v) (hP .electric v)).trans
        ((braidAction k Y eAdd).hom.map_add (L₁ v) (L₂ v)).symm
    · change (f aAdd).hom ((braidAction k X aAdd).hom v) =
        (braidAction k Y aAdd).hom ((f aAdd).hom v)
      rw [ha]
      exact (congrArg₂ (fun p q : Y.1 aAdd => p + q) (hP .magnetic v) (hP .fermion v)).trans
        ((braidAction k Y aAdd).hom.map_add (L₃ v) (L₄ v)).symm
  obtain ⟨m, hm⟩ := (exists_center_hom_iff k f).mpr hcomm
  refine ⟨m, fun a w => ?_⟩
  have hsame : sectorProj k X a w.1 = w :=
    Subtype.ext (half_same k h2 w.2 (toricCharacter_sq a))
  have hzero : ∀ (b : ToricAnyon) (z : anyonSector k X b), z = 0 → L b z = 0 :=
    fun b z hz => by rw [hz, map_zero]
  rw [hm]
  cases a
  · have h0 := hzero .electric (sectorProj k X .electric w.1)
      (Subtype.ext (half_opposite k w.2 rfl))
    change (f eAdd).hom w.1 = _
    rw [he]
    exact (congrArg₂ (fun p q : Y.1 eAdd => p + q) (congrArg (L .vacuum) hsame) h0).trans
      (add_zero _)
  · have h0 := hzero .vacuum (sectorProj k X .vacuum w.1)
      (Subtype.ext (half_opposite k w.2 rfl))
    change (f eAdd).hom w.1 = _
    rw [he]
    exact (congrArg₂ (fun p q : Y.1 eAdd => p + q) h0 (congrArg (L .electric) hsame)).trans
      (zero_add _)
  · have h0 := hzero .fermion (sectorProj k X .fermion w.1)
      (Subtype.ext (half_opposite k w.2 rfl))
    change (f aAdd).hom w.1 = _
    rw [ha]
    exact (congrArg₂ (fun p q : Y.1 aAdd => p + q) (congrArg (L .magnetic) hsame) h0).trans
      (add_zero _)
  · have h0 := hzero .magnetic (sectorProj k X .magnetic w.1)
      (Subtype.ext (half_opposite k w.2 rfl))
    change (f aAdd).hom w.1 = _
    rw [ha]
    exact (congrArg₂ (fun p q : Y.1 aAdd => p + q) h0 (congrArg (L .fermion) hsame)).trans
      (zero_add _)

/-- **Bases of the four sectors decompose an object of the center into anyons.** The index `⟨a, i⟩`
contributes one copy of the anyon `a`, and `X` is the coproduct of these copies. Instance: `k = ℂ`,
any object `X`, and the bases that exist because the sectors are vector spaces. -/
theorem exists_isColimit_of_bases (h2 : (2 : k) ≠ 0) (X : Center (VecG_Cat k G2))
    {I : ToricAnyon → Type} (b : ∀ a, Module.Basis (I a) k (anyonSector k X a)) :
    ∃ ι : ∀ j : Σ a, I a, centerAnyon k j.1 ⟶ X,
      Nonempty (Limits.IsColimit (Limits.Cofan.mk X ι)) := by
  choose ι hι using fun j : Σ a, I a =>
    exists_anyon_map k j.1 X (b j.1 j.2).1 (b j.1 j.2).2
  have hdesc : ∀ (Y : Center (VecG_Cat k G2)) (h : ∀ j : Σ a, I a, centerAnyon k j.1 ⟶ Y),
      ∃ m : X ⟶ Y, ∀ j, ι j ≫ m = h j := by
    intro Y h
    let L : ∀ a, anyonSector k X a →ₗ[k] Y.1 (fluxDegree a) := fun a =>
      (b a).constr k fun i => ((h ⟨a, i⟩).f (fluxDegree a)).hom (anyonGen k a)
    have hLb : ∀ a i, L a (b a i) = ((h ⟨a, i⟩).f (fluxDegree a)).hom (anyonGen k a) :=
      fun a i => (b a).constr_basis k _ i
    have hL : ∀ a w, (braidAction k Y (fluxDegree a)).hom (L a w) = toricCharacter a • L a w := by
      intro a w
      have e : (braidAction k Y (fluxDegree a)).hom ∘ₗ L a = toricCharacter a • L a := by
        refine (b a).ext fun i => ?_
        change (braidAction k Y (fluxDegree a)).hom (L a (b a i)) =
          toricCharacter a • L a (b a i)
        rw [hLb, ← braidAction_comm, braidAction_anyonGen, map_zsmul]
      exact LinearMap.congr_fun e w
    obtain ⟨m, hm⟩ := exists_hom_of_sectors k h2 X Y L hL
    refine ⟨m, fun ⟨a, i⟩ => Center.ext _ _ (anyon_map_ext k ?_)⟩
    change (m.f (fluxDegree a)).hom (((ι ⟨a, i⟩).f (fluxDegree a)).hom (anyonGen k a)) = _
    rw [hι ⟨a, i⟩]
    exact (hm a (b a i)).trans (hLb a i)
  have huniq : ∀ (Y : Center (VecG_Cat k G2)) (m m' : X ⟶ Y), (∀ j, ι j ≫ m = ι j ≫ m') →
      m = m' := by
    intro Y m m' h
    refine hom_ext_sector k h2 fun a w hw => ?_
    have e : (m.f (fluxDegree a)).hom ∘ₗ (anyonSector k X a).subtype =
        (m'.f (fluxDegree a)).hom ∘ₗ (anyonSector k X a).subtype := by
      refine (b a).ext fun i => ?_
      change (m.f (fluxDegree a)).hom (b a i).1 = (m'.f (fluxDegree a)).hom (b a i).1
      rw [← hι ⟨a, i⟩]
      exact congrArg (fun g => (g.f (fluxDegree a)).hom (anyonGen k a)) (h ⟨a, i⟩)
    exact LinearMap.congr_fun e ⟨w, hw⟩
  choose d hd using hdesc
  refine ⟨ι, ⟨Limits.Cofan.IsColimit.mk (Limits.Cofan.mk X ι) (fun t => d t.pt t.inj) ?_ ?_⟩⟩
  · exact fun t j => hd t.pt t.inj j
  · exact fun t m hm => huniq _ _ _ fun j => (hm j).trans (hd t.pt t.inj j).symm

/-- **Every object of the center is a direct sum of anyons** over a field in which `2 ≠ 0`, without
a condition on the dimension. Instance: `k = ℂ` and any object, for example an infinite-dimensional
graded vector space with the braiding of graded modules. -/
theorem exists_isColimit_anyons (h2 : (2 : k) ≠ 0) (X : Center (VecG_Cat k G2)) :
    ∃ (J : Type) (f : J → ToricAnyon) (ι : ∀ j, centerAnyon k (f j) ⟶ X),
      Nonempty (Limits.IsColimit (Limits.Cofan.mk X ι)) := by
  obtain ⟨ι, h⟩ := exists_isColimit_of_bases k h2 X
    fun a => Module.Basis.ofVectorSpace k (anyonSector k X a)
  exact ⟨_, _, ι, h⟩

/-- **Every finite-dimensional object of the center is a finite biproduct of anyons**, over a field
in which `2 ≠ 0`. The anyon `a` occurs as often as the dimension of its sector `anyonSector k X a`.
Instance: `k = ℂ` and `X` an anyon or a tensor product of anyons. -/
theorem exists_isBilimit_anyons (h2 : (2 : k) ≠ 0) (X : Center (VecG_Cat k G2))
    [∀ n, FiniteDimensional k (X.1 n)] :
    ∃ b : Limits.Bicone (fun j : Σ a, Fin (Module.finrank k (anyonSector k X a)) =>
      centerAnyon k j.1), Nonempty (b.pt ≅ X) ∧ Nonempty b.IsBilimit := by
  obtain ⟨ι, ⟨h⟩⟩ := exists_isColimit_of_bases k h2 X
    fun a => Module.finBasis k (anyonSector k X a)
  exact ⟨Limits.Bicone.ofColimitCocone h, ⟨Iso.refl _⟩,
    ⟨Limits.biconeIsBilimitOfColimitCoconeOfIsColimit h⟩⟩

end Decomposition

end SKEFTHawking.SymTFT.ToricCodeCenterClassification
