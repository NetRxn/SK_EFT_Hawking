import SKEFTHawking.CenterFunctor
import SKEFTHawking.VecGMonoidal

/-!
# The Drinfeld center of `G`-graded modules

Let `G` be a finite group, not necessarily commutative, and let `k` be a commutative ring. This file
proves that the Drinfeld center of the category `VecG_Cat k G` of `G`-graded `k`-modules is
equivalent to the category of modules over the Drinfeld double `DG k G`. The ring and the group are
in the same universe.

## The method

The half-braiding of an object `X` with the module `k` in degree `g` gives linear maps from the
component of degree `i` to the component of degree `g i g⁻¹`. These maps form an action of `G`
(`ConjugationAction`, `centerAction`): the product rule is the axiom of a half-braiding for tensor
products, and the unit rule is its value on the unit object. By naturality the action determines all
half-braidings (`halfBraiding_tm`), morphisms of the center are the graded maps that commute with
the action (`exists_hom_iff`), and every action occurs (`centerAction_ofAction`). Graded modules
with such an action are the modules over the double, in which the functions on `G` act by the
grading.

The proofs compute with the elements `tm h x y`, the tensor product of homogeneous elements `x` of
degree `i` and `y` of degree `j` in degree `n`, where `h : i + j = n`. The degrees are in
`Additive G` as in `VecG_Cat`, so `+` is the product of `G` and need not be commutative.

## Main results

* `centerAction`, `halfBraiding_tm`, `exists_hom_iff`, `centerAction_ofAction`: the center as the
  category of graded modules with an action of `G` by conjugation on the degrees.
* `toDouble`: the functor to the modules over the Drinfeld double, with the action of the basis
  elements in `basis_smul`.
* `toDouble_isEquivalence`, `centerEquivDouble`: this functor is an equivalence.
* `h_cf1`, `h_cf2`: the hypotheses of `CenterFunctor.lean`, for every finite group `G`.

The results are standard: Drinfeld, Proc. ICM 1986; Majid, Rend. Circ. Mat. Palermo Suppl. 26
(1991); Joyal and Street, J. Pure Appl. Algebra 71 (1991); Etingof, Gelaki, Nikshych and Ostrik,
Tensor Categories (2015). The citations are from memory and were not checked against the sources. No
novelty is claimed.
-/

open CategoryTheory MonoidalCategory

universe u

namespace SKEFTHawking.SymTFT.GradedCenter

open SKEFTHawking

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [Fintype G] [DecidableEq G]

/-! ## 1. Elements of tensor products of graded modules -/

section Elements

variable {X Y Z W : VecG_Cat k G}

omit [Fintype G] [DecidableEq G] in
/-- The value of a composition of graded maps. -/
theorem comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (n : Additive G) (x : X n) :
    ((f ≫ g) n).hom x = (g n).hom ((f n).hom x) := rfl

omit [Fintype G] [DecidableEq G] in
/-- The inverse of an isomorphism of graded modules is a left inverse in each degree. -/
theorem iso_hom_inv (e : X ≅ Y) (n : Additive G) (x : X n) :
    (e.inv n).hom ((e.hom n).hom x) = x :=
  congrArg (fun m : X ⟶ X => (m n).hom x) e.hom_inv_id

omit [Fintype G] [DecidableEq G] in
/-- The inverse of an isomorphism of graded modules is a right inverse in each degree. -/
theorem iso_inv_hom (e : X ≅ Y) (n : Additive G) (y : Y n) :
    (e.hom n).hom ((e.inv n).hom y) = y :=
  congrArg (fun m : Y ⟶ Y => (m n).hom y) e.inv_hom_id

/-- The homogeneous element `x ⊗ y` of a tensor product of graded modules, as a bilinear map. -/
noncomputable def tm {i j n : Additive G} (h : i + j = n) :
    X i →ₗ[k] Y j →ₗ[k] ((X ⊗ Y : VecG_Cat k G) n : ModuleCat k) :=
  TensorProduct.curry (GradedObject.Monoidal.ιTensorObj X Y i j n h).hom

/-- Linear maps out of a component of a tensor product agree if they agree on the elements
`x ⊗ y`. -/
theorem linear_ext {n : Additive G} {M : Type u} [AddCommGroup M] [Module k M]
    {f g : ((X ⊗ Y : VecG_Cat k G) n : ModuleCat k) →ₗ[k] M}
    (H : ∀ (i j : Additive G) (h : i + j = n) (x : X i) (y : Y j),
      f (tm h x y) = g (tm h x y)) : f = g := by
  have h : (ModuleCat.ofHom f : (X ⊗ Y : VecG_Cat k G) n ⟶ ModuleCat.of k M) =
      ModuleCat.ofHom g :=
    GradedObject.Monoidal.tensorObj_ext _ _ fun i j h =>
      ModuleCat.hom_ext (TensorProduct.ext' fun x y => H i j h x y)
  exact congrArg ModuleCat.Hom.hom h

/-- Maps out of a tensor product of graded modules agree if they agree on the elements `x ⊗ y`. -/
theorem graded_ext {f g : X ⊗ Y ⟶ Z}
    (H : ∀ (i j n : Additive G) (h : i + j = n) (x : X i) (y : Y j),
      (f n).hom (tm h x y) = (g n).hom (tm h x y)) : f = g :=
  funext fun n => ModuleCat.hom_ext (linear_ext fun i j h x y => H i j n h x y)

/-- The linear map out of a component of a tensor product with given values on `x ⊗ y`. -/
noncomputable def desc {n : Additive G} {M : ModuleCat.{u} k}
    (f : ∀ i j : Additive G, i + j = n → X i →ₗ[k] Y j →ₗ[k] M) :
    (X ⊗ Y : VecG_Cat k G) n ⟶ M :=
  GradedObject.Monoidal.tensorObjDesc fun i j h => ModuleCat.ofHom (TensorProduct.lift (f i j h))

/-- The value of `desc f` on `x ⊗ y`. -/
theorem desc_tm {n : Additive G} {M : ModuleCat.{u} k}
    (f : ∀ i j : Additive G, i + j = n → X i →ₗ[k] Y j →ₗ[k] M) {i j : Additive G}
    (h : i + j = n) (x : X i) (y : Y j) : (desc f).hom (tm h x y) = f i j h x y :=
  congrArg (fun m => m.hom (x ⊗ₜ[k] y)) (GradedObject.Monoidal.ι_tensorObjDesc
    (fun i j h => ModuleCat.ofHom (TensorProduct.lift (f i j h))) i j h)

/-- The value of a tensor product of maps on `x ⊗ y`. -/
theorem tensorHom_tm (f : X ⟶ Z) (g : Y ⟶ W) {i j n : Additive G} (h : i + j = n)
    (x : X i) (y : Y j) :
    ((f ⊗ₘ g) n).hom (tm h x y) = tm h ((f i).hom x) ((g j).hom y) :=
  congrArg (fun m => m.hom (x ⊗ₜ[k] y)) (GradedObject.Monoidal.ι_tensorHom f g i j n h)

/-- The value of `f ▷ Y` on `x ⊗ y`. -/
theorem whiskerRight_tm (f : X ⟶ Z) {i j n : Additive G} (h : i + j = n)
    (x : X i) (y : Y j) : ((f ▷ Y) n).hom (tm h x y) = tm h ((f i).hom x) y :=
  tensorHom_tm f (𝟙 Y) h x y

/-- The value of `X ◁ g` on `x ⊗ y`. -/
theorem whiskerLeft_tm (g : Y ⟶ W) {i j n : Additive G} (h : i + j = n)
    (x : X i) (y : Y j) : ((X ◁ g) n).hom (tm h x y) = tm h x ((g j).hom y) :=
  tensorHom_tm (𝟙 X) g h x y

/-- The associator maps `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`. -/
theorem associator_hom_tm {i j l p q n : Additive G} (h : i + j = p) (h' : p + l = n)
    (hq : j + l = q) (hq' : i + q = n) (x : X i) (y : Y j) (z : Z l) :
    ((α_ X Y Z).hom n).hom (tm h' (tm h x y) z) = tm hq' x (tm hq y z) := by
  subst h hq
  exact congrArg (fun m => m.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z))
    (GradedObject.Monoidal.ιTensorObj₃'_associator_hom X Y Z i j l n h')

/-- The inverse of the associator maps `x ⊗ (y ⊗ z)` to `(x ⊗ y) ⊗ z`. -/
theorem associator_inv_tm {i j l p q n : Additive G} (h : i + j = p) (h' : p + l = n)
    (hq : j + l = q) (hq' : i + q = n) (x : X i) (y : Y j) (z : Z l) :
    ((α_ X Y Z).inv n).hom (tm hq' x (tm hq y z)) = tm h' (tm h x y) z := by
  rw [← associator_hom_tm h h' hq hq', iso_hom_inv]

/-- The unit element of the unit graded module. -/
noncomputable def unitElt : (𝟙_ (VecG_Cat k G)) 0 :=
  (GradedObject.Monoidal.tensorUnit₀ (I := Additive G) (C := ModuleCat k)).inv.hom (1 : k)

/-- The inverse of the left unitor maps `x` to `1 ⊗ x`. -/
theorem leftUnitor_inv (i : Additive G) (x : X i) :
    ((λ_ X).inv i).hom x = tm (zero_add i) (unitElt (k := k)) x := rfl

/-- The inverse of the right unitor maps `x` to `x ⊗ 1`. -/
theorem rightUnitor_inv (i : Additive G) (x : X i) :
    ((ρ_ X).inv i).hom x = tm (add_zero i) x (unitElt (k := k)) := rfl

/-- The left unitor maps `1 ⊗ x` to `x`. -/
theorem leftUnitor_hom_tm (i : Additive G) (x : X i) :
    ((λ_ X).hom i).hom (tm (zero_add i) (unitElt (k := k)) x) = x := by
  rw [← leftUnitor_inv]
  exact congrArg (fun m => (m i).hom x) (λ_ X).inv_hom_id

/-- The right unitor maps `x ⊗ 1` to `x`. -/
theorem rightUnitor_hom_tm (i : Additive G) (x : X i) :
    ((ρ_ X).hom i).hom (tm (add_zero i) x (unitElt (k := k))) = x := by
  rw [← rightUnitor_inv]
  exact congrArg (fun m => (m i).hom x) (ρ_ X).inv_hom_id

/-- Maps out of a triple tensor product agree if they agree on the elements `x ⊗ (y ⊗ z)`. -/
theorem graded_ext₃ {f g : X ⊗ (Y ⊗ Z) ⟶ W}
    (H : ∀ (i j l p n : Additive G) (h : j + l = p) (h' : i + p = n) (x : X i) (y : Y j) (z : Z l),
      (f n).hom (tm h' x (tm h y z)) = (g n).hom (tm h' x (tm h y z))) : f = g :=
  graded_ext fun i p n h' x t => LinearMap.congr_fun (linear_ext
    (f := (f n).hom ∘ₗ tm (X := X) (Y := Y ⊗ Z) h' x)
    (g := (g n).hom ∘ₗ tm (X := X) (Y := Y ⊗ Z) h' x) fun j l h y z => H i j l p n h h' x y z) t

end Elements

/-! ## 2. Lines -/

section Lines

variable {X : VecG_Cat k G}

variable (k) in
/-- The module `k` in degree `g`, as functions on the proofs of `a = g`. -/
def line (g : Additive G) : VecG_Cat k G := fun a => ModuleCat.of k (PLift (a = g) → k)

variable (k) in
/-- The generator of a line. -/
def gen (g : Additive G) : line k g g := fun _ => (1 : k)

/-- The map from a line with a given value on the generator. -/
def lineMap {g : Additive G} (w : X g) : line k g ⟶ X := fun a =>
  if h : a = g then ModuleCat.ofHom ((LinearMap.proj (R := k) (φ := fun _ => k)
    (PLift.up h)).smulRight (h ▸ w : X a)) else 0

omit [Fintype G] in
/-- The value of `lineMap w` on the generator is `w`. -/
theorem lineMap_gen {g : Additive G} (w : X g) : (lineMap w g).hom (gen k g) = w := by
  have h : lineMap w g = ModuleCat.ofHom ((LinearMap.proj (R := k) (φ := fun _ => k)
    (PLift.up (rfl : g = g))).smulRight w) := dite_eq_left rfl
  rw [h]
  exact one_smul k w

/-- The identity map between components of equal degree. -/
private def castMap (X : VecG_Cat k G) {a i : Additive G} (h : a = i) : X a →ₗ[k] X i :=
  h ▸ LinearMap.id

/-- The coefficient `x` of an element `x ⊗ gen` of `X ⊗ line g`. -/
private noncomputable def coef {i g n : Additive G} (h : i + g = n) :
    ((X ⊗ line k g : VecG_Cat k G) n : ModuleCat k) →ₗ[k] X i :=
  (desc (M := X i) fun a b hab => if hb : b = g then
    LinearMap.mk₂ k (fun (x : X a) (c : line k g b) => (c ⟨hb⟩ : k) •
      castMap X (add_right_cancel (hab.trans (hb ▸ h.symm))) x)
      (fun _ _ _ => by rw [map_add, smul_add])
      (fun _ _ _ => by rw [map_smul, smul_comm])
      (fun _ _ _ => add_smul _ _ _)
      (fun _ _ _ => mul_smul _ _ _) else 0).hom

private theorem coef_tm {i g n : Additive G} (h : i + g = n) (x : X i) :
    coef h (tm h x (gen k g)) = x := by
  refine (desc_tm _ h x (gen k g)).trans ?_
  rw [dite_eq_left rfl]
  exact one_smul k x

private theorem tm_coef {i g n : Additive G} (h : i + g = n)
    (z : ((X ⊗ line k g : VecG_Cat k G) n : ModuleCat k)) :
    tm h (coef h z) (gen k g) = z := by
  refine LinearMap.congr_fun (linear_ext (f := (tm h).flip (gen k g) ∘ₗ coef h)
    (g := LinearMap.id) fun a b hab x c => ?_) z
  by_cases hb : b = g
  · subst hb
    obtain rfl : a = i := add_right_cancel (hab.trans h.symm)
    have hc : c = (c ⟨rfl⟩ : k) • gen k b := funext fun _ => (mul_one _).symm
    rw [hc, map_smul, map_smul, map_smul]
    congr 1
    exact congrArg (fun y => tm h y (gen k b)) (coef_tm h x)
  · have hc : c = 0 := funext fun p => absurd p.down hb
    rw [hc, map_zero, map_zero, map_zero]

/-- The map `x ↦ x ⊗ gen` is injective. -/
theorem tm_gen_injective {i g n : Additive G} (h : i + g = n) {x y : X i}
    (hxy : tm h x (gen k g) = tm h y (gen k g)) : x = y := by
  rw [← coef_tm h x, hxy, coef_tm]

end Lines

/-! ## 3. Actions of `G` on graded modules -/

/-- An action of `G` on a graded module that moves the degrees by conjugation: the element `g`
maps the component of degree `i` to the component of degree `g i g⁻¹`. The degrees are in the
additive notation of `VecG_Cat`, and the target degree `j` is given by the equation
`g + i = j + g`. -/
structure ConjugationAction (V : VecG_Cat k G) where
  /-- The action of `g` on the component of degree `i`. -/
  act : ∀ {g i j : Additive G}, g + i = j + g → (V i →ₗ[k] V j)
  /-- The neutral element acts as the identity. -/
  act_zero : ∀ {i : Additive G} (h : 0 + i = i + 0) (x : V i), act h x = x
  /-- The action is compatible with the product of `G`. -/
  act_add : ∀ {g g' i l j : Additive G} (h' : g' + i = l + g') (h : g + l = j + g)
    (hh : g + g' + i = j + (g + g')) (x : V i), act h (act h' x) = act hh x

namespace ConjugationAction

variable {V : VecG_Cat k G} (A : ConjugationAction V)

omit [Fintype G] [DecidableEq G] in
/-- Two actions agree if the elements of `G` act in the same way. -/
theorem ext {A B : ConjugationAction V}
    (H : ∀ {g i j : Additive G} (h : g + i = j + g) (x : V i), A.act h x = B.act h x) :
    A = B := by
  cases A
  cases B
  congr
  funext g i j h
  exact LinearMap.ext (H h)

omit [Fintype G] [DecidableEq G] in
/-- Equal elements of `G` act in the same way. -/
theorem act_congr {g g' i j : Additive G} (hg : g = g') (h : g + i = j + g)
    (h' : g' + i = j + g') (x : V i) : A.act h x = A.act h' x := by
  subst hg
  rfl

omit [Fintype G] [DecidableEq G] in
/-- The action of `g⁻¹` after the action of `g`. -/
theorem act_neg_act {g i j : Additive G} (h : g + i = j + g) (h' : -g + j = i + -g) (x : V i) :
    A.act h' (A.act h x) = x := by
  rw [A.act_add h h' (by simp), A.act_congr (neg_add_cancel g) _ (by simp), A.act_zero]

omit [Fintype G] [DecidableEq G] in
/-- The action of `g` after the action of `g⁻¹`. -/
theorem act_act_neg {g i j : Additive G} (h : g + i = j + g) (h' : -g + j = i + -g) (x : V j) :
    A.act h (A.act h' x) = x := by
  rw [A.act_add h' h (by simp), A.act_congr (add_neg_cancel g) _ (by simp), A.act_zero]

end ConjugationAction

/-! ## 4. From half-braidings to actions -/

section OfCenter

omit [Fintype G] [DecidableEq G] in
private theorem neg_rel {g i j : Additive G} (h : g + i = j + g) : -g + j = i + -g := by
  rw [neg_add_eq_iff_eq_add, ← add_assoc, h, add_neg_cancel_right]

variable (X : Center (VecG_Cat k G))

/-- The map `X i → X j` given by the inverse of the half-braiding with the line of degree `g`. -/
private noncomputable def centerAct {g i j : Additive G} (h : g + i = j + g) :
    X.1 i →ₗ[k] X.1 j :=
  coef h.symm ∘ₗ ((X.2.β (line k g)).inv (g + i)).hom ∘ₗ tm (Y := X.1) rfl (gen k g)

private theorem centerAct_line {g i j n : Additive G} (h : g + i = j + g) (h₁ : g + i = n)
    (h₂ : j + g = n) (x : X.1 i) :
    ((X.2.β (line k g)).inv n).hom (tm h₁ (gen k g) x) = tm h₂ (centerAct X h x) (gen k g) := by
  subst h₁
  exact (tm_coef h₂ _).symm

private theorem centerAct_tm (W : VecG_Cat k G) {g i j n : Additive G} (h : g + i = j + g)
    (h₁ : g + i = n) (h₂ : j + g = n) (w : W g) (x : X.1 i) :
    ((X.2.β W).hom n).hom (tm h₂ (centerAct X h x) w) = tm h₁ w x := by
  have h1 := congrArg (fun m : X.1 ⊗ line k g ⟶ W ⊗ X.1 =>
    (m n).hom (tm h₂ (centerAct X h x) (gen k g))) (X.2.naturality (lineMap w))
  rw [comp_hom, comp_hom, whiskerLeft_tm, lineMap_gen, ← centerAct_line X h h₁ h₂, iso_inv_hom,
    whiskerRight_tm, lineMap_gen] at h1
  exact h1

private theorem halfBraiding_unit_hom :
    (X.2.β (𝟙_ (VecG_Cat k G))).hom = (ρ_ X.1).hom ≫ (λ_ X.1).inv := by
  have h := congrArg Center.Hom.f (braiding_tensorUnit_right X)
  simp only [Center.comp_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f] at h
  exact h

/-- **The action of `G` on an object of the center.** The element `g` acts by the inverse of the
half-braiding with the module `k` in degree `g`, see `halfBraiding_tm`. -/
noncomputable def centerAction : ConjugationAction X.1 where
  act h := centerAct X h
  act_zero {i} h x := by
    have h1 := centerAct_tm X (𝟙_ _) h (zero_add i) (add_zero i) unitElt x
    rw [halfBraiding_unit_hom, comp_hom, rightUnitor_hom_tm, leftUnitor_inv] at h1
    have h2 := congrArg ((λ_ X.1).hom i).hom h1
    rwa [leftUnitor_hom_tm, leftUnitor_hom_tm] at h2
  act_add {g g' i l j} h' h hh x := by
    have h1 : ((X.2.β (line k g ⊗ line k g')).hom (g + g' + i)).hom
        (tm hh.symm (centerAct X h (centerAct X h' x)) (tm rfl (gen k g) (gen k g'))) =
        tm rfl (tm rfl (gen k g) (gen k g')) x := by
      have e1 : j + g + g' = g + g' + i := by rw [add_assoc, hh]
      have e2 : g + (l + g') = g + g' + i := by rw [← h', add_assoc]
      rw [X.2.monoidal, comp_hom, comp_hom, comp_hom, comp_hom,
        associator_inv_tm rfl e1 rfl hh.symm, whiskerRight_tm,
        centerAct_tm X _ h h rfl, associator_hom_tm h e1 rfl e2, whiskerLeft_tm,
        centerAct_tm X _ h' h' rfl, associator_inv_tm rfl rfl h' e2]
    have h2 := centerAct_tm X (line k g ⊗ line k g') hh rfl hh.symm
      (tm rfl (gen k g) (gen k g')) x
    have h3 := congrArg ((X.2.β (line k g ⊗ line k g')).inv (g + g' + i)).hom (h1.trans h2.symm)
    rw [iso_hom_inv, iso_hom_inv] at h3
    have h4 := congrArg ((α_ X.1 (line k g) (line k g')).inv (g + g' + i)).hom h3
    have e1 : j + g + g' = g + g' + i := by rw [add_assoc, hh]
    rw [associator_inv_tm rfl e1, associator_inv_tm rfl e1] at h4
    exact tm_gen_injective rfl (tm_gen_injective e1 h4)

/-- **The half-braiding of an object of the center in terms of the action of `G`**: it maps
`g x ⊗ w` to `w ⊗ x`, for `w` of degree `g`. -/
theorem halfBraiding_tm (W : VecG_Cat k G) {g i j n : Additive G} (h : g + i = j + g)
    (h₁ : g + i = n) (h₂ : j + g = n) (w : W g) (x : X.1 i) :
    ((X.2.β W).hom n).hom (tm h₂ ((centerAction X).act h x) w) = tm h₁ w x :=
  centerAct_tm X W h h₁ h₂ w x

/-- The inverse of the half-braiding maps `w ⊗ x` to `g x ⊗ w`, for `w` of degree `g`. -/
theorem halfBraiding_inv_tm (W : VecG_Cat k G) {g i j n : Additive G} (h : g + i = j + g)
    (h₁ : g + i = n) (h₂ : j + g = n) (w : W g) (x : X.1 i) :
    ((X.2.β W).inv n).hom (tm h₁ w x) = tm h₂ ((centerAction X).act h x) w := by
  rw [← halfBraiding_tm X W h h₁ h₂, iso_hom_inv]

/-- **Morphisms of the center are the graded maps that commute with the action of `G`.** -/
theorem exists_hom_iff {X Y : Center (VecG_Cat k G)} (f : X.1 ⟶ Y.1) :
    (∃ m : X ⟶ Y, m.f = f) ↔ ∀ {g i j : Additive G} (h : g + i = j + g) (x : X.1 i),
      (f j).hom ((centerAction X).act h x) = (centerAction Y).act h ((f i).hom x) := by
  constructor
  · rintro ⟨m, rfl⟩ g i j h x
    have h1 := congrArg (fun t : X.1 ⊗ line k g ⟶ line k g ⊗ Y.1 =>
      (t (g + i)).hom (tm h.symm ((centerAction X).act h x) (gen k g))) (m.comm (line k g))
    rw [comp_hom, comp_hom, whiskerRight_tm, halfBraiding_tm X _ h rfl, whiskerLeft_tm] at h1
    have h2 := congrArg ((Y.2.β (line k g)).inv (g + i)).hom h1
    rw [iso_hom_inv, halfBraiding_inv_tm Y _ h rfl h.symm] at h2
    exact tm_gen_injective h.symm h2
  · intro H
    refine ⟨⟨f, fun W => graded_ext fun j g n hn x w => ?_⟩, rfl⟩
    have h : g + (-g + j + g) = j + g := by simp [← add_assoc]
    obtain ⟨y, rfl⟩ : ∃ y, (centerAction X).act h y = x :=
      ⟨_, (centerAction X).act_act_neg h (neg_rel h) x⟩
    rw [comp_hom, comp_hom, whiskerRight_tm, H, halfBraiding_tm X W h (h.trans hn),
      halfBraiding_tm Y W h (h.trans hn), whiskerLeft_tm]

end OfCenter

/-! ## 5. From actions to half-braidings -/

section ToCenter

variable {V : VecG_Cat k G} (A : ConjugationAction V)

private noncomputable def braidHom (W : VecG_Cat k G) : V ⊗ W ⟶ W ⊗ V := fun n =>
  desc fun i g h => (tm (X := W) (Y := V) (i := g) (j := -g + i + g) (n := n)
    (by rw [← h]; simp [← add_assoc])).flip ∘ₗ
      A.act (g := -g) (i := i) (j := -g + i + g) (by simp)

private noncomputable def braidInv (W : VecG_Cat k G) : W ⊗ V ⟶ V ⊗ W := fun n =>
  desc fun g i h => ((tm (X := V) (Y := W) (i := g + i + -g) (j := g) (n := n)
    (by rw [← h]; simp)) ∘ₗ A.act (g := g) (i := i) (j := g + i + -g) (by simp)).flip

private theorem braidHom_tm (W : VecG_Cat k G) {g i j n : Additive G} (h : -g + j = i + -g)
    (h₁ : g + i = n) (h₂ : j + g = n) (w : W g) (x : V j) :
    (braidHom A W n).hom (tm h₂ x w) = tm h₁ w (A.act h x) := by
  obtain rfl : i = -g + j + g := by rw [h]; simp
  exact desc_tm _ h₂ x w

private theorem braidInv_tm (W : VecG_Cat k G) {g i j n : Additive G} (h : g + i = j + g)
    (h₁ : g + i = n) (h₂ : j + g = n) (w : W g) (x : V i) :
    (braidInv A W n).hom (tm h₁ w x) = tm h₂ (A.act h x) w := by
  obtain rfl : j = g + i + -g := by rw [h]; simp
  exact desc_tm _ h₁ w x

/-- **The half-braiding of an action of `G`**: it maps `x ⊗ w` to `w ⊗ g⁻¹ x`, for `w` of
degree `g`. -/
noncomputable def actionHalfBraiding : HalfBraiding V where
  β W :=
    { hom := braidHom A W
      inv := braidInv A W
      hom_inv_id := graded_ext fun j g n h x w => by
        have e : g + (-g + j + g) = j + g := by simp [← add_assoc]
        rw [comp_hom, braidHom_tm A W (neg_rel e) (e.trans h) h, braidInv_tm A W e _ h,
          A.act_act_neg e (neg_rel e)]
        rfl
      inv_hom_id := graded_ext fun g i n h w x => by
        have e : g + i = (g + i + -g) + g := by simp
        rw [comp_hom, braidInv_tm A W e h (e.symm.trans h), braidHom_tm A W (neg_rel e) h,
          A.act_neg_act e (neg_rel e)]
        rfl }
  monoidal W W' := graded_ext₃ fun i g g' p n hp hn x w w' => by
    have e : g + (-g + i + g) = i + g := by simp [← add_assoc]
    have e' : g' + (-g' + (-g + i + g) + g') = (-g + i + g) + g' := by simp [← add_assoc]
    have hg : -g' + -g = -p := by rw [← hp, neg_add_rev]
    have hh : -p + i = (-g' + (-g + i + g) + g') + -p := by rw [← hg]; simp [add_assoc]
    have n1 : i + g + g' = n := by rw [add_assoc, hp, hn]
    have n2 : g + (-g + i + g + g') = n := by rw [← n1]; simp [← add_assoc]
    have n3 : p + (-g' + (-g + i + g) + g') = n := by
      rw [← n2, ← hp, add_assoc, e']
    change (braidHom A (W ⊗ W') n).hom _ = (((α_ V W W').inv ≫ braidHom A W ▷ W' ≫
      (α_ W V W').hom ≫ W ◁ braidHom A W' ≫ (α_ W W' V).inv) n).hom _
    rw [comp_hom, comp_hom, comp_hom, comp_hom, associator_inv_tm rfl n1, whiskerRight_tm,
      braidHom_tm A W (neg_rel e) e, associator_hom_tm e n1 rfl n2, whiskerLeft_tm,
      braidHom_tm A W' (neg_rel e') e', associator_inv_tm hp n3, braidHom_tm A _ hh n3,
      A.act_add (neg_rel e) (neg_rel e') (by rw [hg]; exact hh), A.act_congr hg _ hh]
  naturality {W W'} f := graded_ext fun i g n h x w => by
    have e : g + (-g + i + g) = i + g := by simp [← add_assoc]
    change ((V ◁ f ≫ braidHom A W') n).hom _ = ((braidHom A W ≫ f ▷ V) n).hom _
    rw [comp_hom, comp_hom, whiskerLeft_tm, braidHom_tm A W (neg_rel e) (e.trans h),
      braidHom_tm A W' (neg_rel e) (e.trans h), whiskerRight_tm]

/-- The object of the center given by a graded module with an action of `G`. -/
noncomputable def ofAction : Center (VecG_Cat k G) := ⟨V, actionHalfBraiding A⟩

/-- **Every action of `G` by conjugation on the degrees comes from a half-braiding.** -/
theorem centerAction_ofAction : centerAction (ofAction A) = A :=
  ConjugationAction.ext fun {g i j} h x => by
    have h1 := halfBraiding_inv_tm (ofAction A) (line k g) h rfl h.symm (gen k g) x
    exact tm_gen_injective h.symm (h1.symm.trans (braidInv_tm A (line k g) h rfl h.symm _ x))

end ToCenter

/-! ## 6. The modules over the Drinfeld double -/

section Double

omit [Fintype G] [DecidableEq G] in
/-- The element `g` maps the degree `g⁻¹ a g` to the degree `a`. -/
theorem conj_rel (a g : G) :
    Additive.ofMul g + Additive.ofMul (g⁻¹ * a * g) = Additive.ofMul a + Additive.ofMul g := by
  rw [← ofMul_mul, ← ofMul_mul]
  congr 1
  group

section Action

variable {V : VecG_Cat k G} (A : ConjugationAction V)

/-- The action of the Drinfeld double on the total space of a graded module with an action of `G`.
-/
private noncomputable def dgSMul (d : DG k G) (v : ∀ a : Additive G, V a) (a : Additive G) :
    V a :=
  ∑ g : G, d.coeff (a.toMul, g) • A.act (conj_rel a.toMul g) (v (Additive.ofMul _))

omit [Fintype G] [DecidableEq G] in
private theorem act_index {g g' i i' j : Additive G} (hg : g = g') (hi : i = i')
    (h : g + i = j + g) (h' : g' + i' = j + g') (v : ∀ a : Additive G, V a) :
    A.act h (v i) = A.act h' (v i') := by
  subst hg hi
  rfl

private theorem dgSMul_mul (d d' : DG k G) (v : ∀ a : Additive G, V a) :
    dgSMul A (d * d') v = dgSMul A d (dgSMul A d' v) := by
  funext a
  have hL : dgSMul A (d * d') v a = ∑ g : G, ∑ h : G,
      (d.coeff (a.toMul, g) * d'.coeff (g⁻¹ * a.toMul * g, g⁻¹ * h)) •
        A.act (conj_rel a.toMul h) (v (Additive.ofMul _)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_smul
  rw [hL]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  change _ = _ • A.act _ (∑ g' : G, _)
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [map_smul, smul_smul, Equiv.coe_mulLeft, inv_mul_cancel_left]
  congr 1
  have hi : (g * g')⁻¹ * a.toMul * (g * g') = g'⁻¹ * (g⁻¹ * a.toMul * g) * g' := by group
  have hh : Additive.ofMul g + Additive.ofMul g' +
      Additive.ofMul (g'⁻¹ * (g⁻¹ * a.toMul * g) * g') =
        a + (Additive.ofMul g + Additive.ofMul g') := by
    rw [← hi, ← ofMul_mul]
    exact conj_rel a.toMul (g * g')
  refine Eq.trans ?_ (A.act_add (conj_rel _ g') (conj_rel a.toMul g) hh _).symm
  exact act_index A (ofMul_mul g g') (congrArg Additive.ofMul hi) _ hh v

/-- **The module over the Drinfeld double given by an action of `G` on a graded module.** The
underlying space is the direct sum (a finite product) of the components, the functions on `G` act by
the grading, and `G` acts by the given action, see `basis_smul`. -/
@[reducible]
noncomputable def doubleModule : Module (DG k G) (∀ a : Additive G, V a) where
  smul := dgSMul A
  one_smul v := funext fun a => by
    change ∑ g : G, (if g = 1 then (1 : k) else 0) • _ = _
    rw [Finset.sum_eq_single 1 (fun g _ hg => by rw [ite_eq_right hg, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_smul]
    exact (act_index A rfl (by simp) _ (by simp) v).trans (A.act_zero _ _)
  mul_smul := dgSMul_mul A
  smul_zero d := funext fun a => by
    change ∑ g : G, d.coeff (a.toMul, g) • A.act (conj_rel a.toMul g) 0 = 0
    simp
  smul_add _ _ _ := funext fun _ => (Finset.sum_congr rfl fun _ _ =>
    (congrArg _ (map_add _ _ _)).trans (smul_add _ _ _)).trans Finset.sum_add_distrib
  add_smul _ _ _ := funext fun _ =>
    (Finset.sum_congr rfl fun _ _ => add_smul _ _ _).trans Finset.sum_add_distrib
  zero_smul v := funext fun a => by
    change ∑ g : G, (0 : k) • _ = 0
    simp

/-- The action of a general element of the Drinfeld double. -/
theorem smul_apply (d : DG k G) (v : ∀ a : Additive G, V a) (a : Additive G) :
    letI := doubleModule A
    (d • v) a = ∑ g : G, d.coeff (a.toMul, g) • A.act (conj_rel a.toMul g) (v (Additive.ofMul _)) :=
  rfl

/-- **The element `δ_j g` of the Drinfeld double** applies `g` to the component of degree
`i = g⁻¹ j g` and puts the result in degree `j`. -/
theorem basis_smul {g i j : Additive G} (h : g + i = j + g) (v : ∀ a : Additive G, V a) :
    letI := doubleModule A
    DG.basis k G j.toMul g.toMul • v = Pi.single j (A.act h (v i)) := by
  let _ := doubleModule A
  funext a
  rw [smul_apply]
  change ∑ g' : G, (if a.toMul = j.toMul ∧ g' = g.toMul then (1 : k) else 0) • _ = _
  by_cases ha : a = j
  · subst ha
    rw [Finset.sum_eq_single g.toMul
      (fun g' _ hg => by rw [ite_eq_right (fun h => hg h.2), zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left ⟨rfl, rfl⟩, one_smul,
      Pi.single_eq_same]
    refine act_index A rfl ?_ _ h v
    have h' : i = -g + a + g := by rw [add_assoc, ← h, neg_add_cancel_left]
    rw [h']
    rfl
  · rw [Pi.single_eq_of_ne ha]
    exact Finset.sum_eq_zero fun g' _ => by rw [ite_eq_right (fun h => ha h.1), zero_smul]

/-- The elements of `k` act on the components. -/
theorem algebraMap_smul_eq (c : k) (v : ∀ a : Additive G, V a) :
    letI := doubleModule A
    algebraMap k (DG k G) c • v = c • v := by
  let _ := doubleModule A
  funext a
  rw [smul_apply]
  change ∑ g : G, (if g = 1 then c else 0) • _ = _
  rw [Finset.sum_eq_single 1 (fun g _ hg => by rw [ite_eq_right hg, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  exact congrArg (c • ·) ((act_index A rfl (by simp) _ (by simp) v).trans (A.act_zero _ _))

end Action

variable (k G)

/-- **The functor from the center of `G`-graded modules to the modules over the Drinfeld double.**
It maps an object to the direct sum of its components, with the action `doubleModule` of the
double. -/
noncomputable def toDouble : Center (VecG_Cat k G) ⥤ ModuleCat.{u} (DG k G) where
  obj X :=
    letI := doubleModule (centerAction X)
    ModuleCat.of (DG k G) (∀ a : Additive G, X.1 a)
  map {X Y} f :=
    letI := doubleModule (centerAction X)
    letI := doubleModule (centerAction Y)
    ModuleCat.ofHom
      { toFun := fun v a => (f.f a).hom (v a)
        map_add' := fun v w => funext fun a => map_add _ _ _
        map_smul' := fun d v => funext fun a => by
          rw [smul_apply]
          refine (map_sum (f.f a).hom _ _).trans (Finset.sum_congr rfl fun g _ => ?_)
          rw [map_smul, (exists_hom_iff f.f).mp ⟨f, rfl⟩]
          rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The functor `toDouble` is faithful.** -/
theorem toDouble_faithful : (toDouble k G).Faithful where
  map_injective {X Y} f g h := by
    apply Center.ext
    funext a
    apply ModuleCat.hom_ext
    ext x
    have h1 := congrFun (congrArg (fun m => m.hom (Pi.single a x)) h) a
    change (f.f a).hom (Pi.single (M := fun a => X.1 a) a x a) =
      (g.f a).hom (Pi.single (M := fun a => X.1 a) a x a) at h1
    rwa [Pi.single_eq_same] at h1

/-- **The functor `toDouble` is full**, over every commutative ring. A map of modules over the
double commutes with the functions on `G`, so it preserves the degrees. -/
theorem toDouble_full : (toDouble k G).Full where
  map_surjective {X Y} m := by
    let _ := doubleModule (centerAction X)
    let _ := doubleModule (centerAction Y)
    let φ : (∀ a : Additive G, X.1 a) →ₗ[DG k G] (∀ a : Additive G, Y.1 a) := m.hom
    have hφ : ∀ (v : ∀ a : Additive G, X.1 a) (b : Additive G),
        φ v b = φ (Pi.single b (v b)) b := fun v b => by
      have h0 : (0 : Additive G) + b = b + 0 := by simp
      have h1 := φ.map_smul (DG.basis k G b.toMul (0 : Additive G).toMul) v
      rw [basis_smul _ h0, basis_smul _ h0, (centerAction X).act_zero,
        (centerAction Y).act_zero] at h1
      rw [h1, Pi.single_eq_same]
    let f : X.1 ⟶ Y.1 := fun a => ModuleCat.ofHom
      { toFun := fun x => φ (Pi.single a x) a
        map_add' := fun x y => by rw [Pi.single_add, map_add, Pi.add_apply]
        map_smul' := fun c x => by
          rw [Pi.single_smul, ← algebraMap_smul_eq (centerAction X), map_smul,
            algebraMap_smul_eq (centerAction Y)]
          rfl }
    obtain ⟨t, ht⟩ := (exists_hom_iff f).mpr fun {g i j} h x => by
      have h1 := congrFun (φ.map_smul (DG.basis k G j.toMul g.toMul) (Pi.single i x)) j
      rw [basis_smul _ h, basis_smul _ h, Pi.single_eq_same, Pi.single_eq_same] at h1
      exact h1
    refine ⟨t, ModuleCat.hom_ext (LinearMap.ext fun v => funext fun b => ?_)⟩
    change (t.f b).hom (v b) = φ v b
    rw [ht]
    exact (hφ v b).symm

section Reconstruction

variable {k G} (M : Type u) [AddCommGroup M] [Module (DG k G) M] [Module k M]
  [IsScalarTower k (DG k G) M]

private theorem basis_mul_basis (a b g h : G) (hab : a = g * b * g⁻¹) :
    DG.basis k G a g * DG.basis k G b h = DG.basis k G a (g * h) := by
  rw [DG.basis_mul, ite_eq_left hab]

/-- The expansion of an element of the Drinfeld double in the basis `δ_a g`. -/
theorem dg_expand (d : DG k G) :
    d = ∑ a : G, ∑ g : G, d.coeff (a, g) • DG.basis k G a g := by
  let c : DG k G →+ (G × G → k) := ⟨⟨DG.coeff, rfl⟩, fun _ _ => rfl⟩
  apply DG.ext
  change c d = c _
  simp only [map_sum]
  funext ⟨x, h⟩
  simp only [Finset.sum_apply]
  change _ = ∑ a : G, ∑ g : G, d.coeff (a, g) * (if x = a ∧ h = g then 1 else 0)
  rw [Finset.sum_eq_single x (fun a _ ha => Finset.sum_eq_zero fun g _ => by
      rw [ite_eq_right (fun h => ha h.1.symm), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single h (fun g _ hg => by rw [ite_eq_right (fun h => hg h.2.symm), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left ⟨rfl, rfl⟩, mul_one]
  rfl

/-- The unit of the Drinfeld double is the sum of the idempotents `δ_a`. -/
theorem sum_basis_one : ∑ a : G, DG.basis k G a 1 = 1 := by
  rw [dg_expand (1 : DG k G)]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ = ∑ g : G, (if g = 1 then (1 : k) else 0) • _
  rw [Finset.sum_eq_single 1 (fun g _ hg => by rw [ite_eq_right hg, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_smul]

/-- The component of degree `a` of a module over the Drinfeld double. -/
private def part (a : G) : Submodule k M where
  carrier := {m | DG.basis k G a 1 • m = m}
  add_mem' {m n} hm hn := by
    change _ • (m + n) = m + n
    rw [smul_add, hm, hn]
  zero_mem' := smul_zero _
  smul_mem' c m hm := by
    change _ • c • m = c • m
    rw [smul_comm, hm]

private theorem basis_smul_part (a b g : G) (m : part (k := k) M b) (hab : a ≠ g * b * g⁻¹) :
    DG.basis k G a g • m.1 = 0 := by
  rw [← (show DG.basis k G b 1 • m.1 = m.1 from m.2), ← mul_smul, DG.basis_mul,
    ite_eq_right hab, zero_smul]

/-- The graded module of a module over the Drinfeld double. -/
private def gradedPart : VecG_Cat k G := fun a => ModuleCat.of k (part (k := k) M a.toMul)

private def partAction : ConjugationAction (gradedPart (k := k) (G := G) M) where
  act {g _ j} _ :=
    { toFun := fun m => ⟨DG.basis k G j.toMul g.toMul • m.1, by
        change _ • _ • m.1 = _
        rw [← mul_smul, basis_mul_basis _ _ _ _ (by simp), one_mul]⟩
      map_add' := fun m n => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c m => Subtype.ext (smul_comm _ _ _) }
  act_zero {i} h m := Subtype.ext m.2
  act_add {g g' i l j} h' h hh m := Subtype.ext (by
    change DG.basis k G _ _ • DG.basis k G _ _ • m.1 = DG.basis k G _ _ • m.1
    rw [← mul_smul, basis_mul_basis]
    · rfl
    · exact (mul_inv_eq_iff_eq_mul.mpr (show g.toMul * l.toMul = j.toMul * g.toMul from
        congrArg Additive.toMul h)).symm)

private theorem smul_part_sum (d : DG k G)
    (v : ∀ a : Additive G, gradedPart (k := k) (G := G) M a) :
    ∑ a : Additive G, (dgSMul (partAction M) d v a).1 = d • ∑ a : Additive G, (v a).1 := by
  have h1 : ∀ a g : G, DG.basis k G a g • ∑ b : Additive G, (v b).1 =
      DG.basis k G a g • (v (Additive.ofMul (g⁻¹ * a * g))).1 := fun a g => by
    rw [Finset.smul_sum]
    refine Finset.sum_eq_single _ (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)
    refine basis_smul_part M a b.toMul g (v b) ?_
    rintro rfl
    exact hb (by simp [mul_assoc])
  conv_rhs => rw [dg_expand d, Finset.sum_smul]
  refine Eq.trans ?_ (Equiv.sum_comp (Additive.toMul (α := G)) _)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_smul]
  refine (map_sum (part (k := k) M a.toMul).subtype _ _).trans (Finset.sum_congr rfl fun g _ => ?_)
  rw [smul_assoc]
  exact congrArg (d.coeff _ • ·) (h1 _ _).symm

end Reconstruction

/-- **Every module over the Drinfeld double comes from an object of the center.** The component of
degree `a` is the image of the idempotent `δ_a`. -/
theorem toDouble_essSurj : (toDouble k G).EssSurj where
  mem_essImage M := by
    let _ : Module k M := Module.compHom M (algebraMap k (DG k G))
    have : IsScalarTower k (DG k G) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let X : Center (VecG_Cat k G) := ofAction (partAction (k := k) (G := G) M)
    have hX : centerAction X = partAction (k := k) (G := G) M := centerAction_ofAction _
    let _ := doubleModule (centerAction X)
    let L : (∀ a : Additive G, X.1 a) →ₗ[DG k G] M :=
      { toFun := fun v => ∑ a : Additive G, (v a).1
        map_add' := fun v w => Finset.sum_add_distrib
        map_smul' := fun d v => by
          change ∑ a : Additive G, (dgSMul (centerAction X) d v a).1 = _
          rw [hX]
          exact smul_part_sum M d v }
    have hpart : ∀ (v : ∀ a : Additive G, X.1 a) (b : Additive G),
        DG.basis k G b.toMul 1 • L v = (v b).1 := fun v b => by
      change _ • ∑ a : Additive G, (v a).1 = _
      rw [Finset.smul_sum, Finset.sum_eq_single b (fun a _ ha => ?_)
        (fun h => absurd (Finset.mem_univ _) h)]
      · exact (v b).2
      · refine basis_smul_part M b.toMul a.toMul 1 (v a) fun h => ?_
        exact ha (by simpa using h.symm)
    have hbij : Function.Bijective L := by
      refine ⟨fun v w h => funext fun b => Subtype.ext ?_, fun m => ?_⟩
      · rw [← hpart v b, h, hpart]
      · refine ⟨fun a => ⟨DG.basis k G a.toMul 1 • m, ?_⟩, ?_⟩
        · change _ • _ • m = _
          rw [← mul_smul, basis_mul_basis _ _ _ _ (by simp), one_mul]
        · change ∑ a : Additive G, DG.basis k G a.toMul 1 • m = m
          have hs : ∑ a : Additive G, DG.basis k G a.toMul 1 = 1 :=
            (Equiv.sum_comp (Additive.toMul (α := G)) fun a => DG.basis k G a 1).trans
              sum_basis_one
          rw [← Finset.sum_smul, hs, one_smul]
    exact ⟨X, ⟨(LinearEquiv.ofBijective L hbij).toModuleIso⟩⟩

/-- **The center of `G`-graded modules is the category of modules over the Drinfeld double of `G`**,
for every finite group `G` and every commutative ring `k`: the functor `toDouble`, which takes the
direct sum of the components with the action of `G` given by the half-braidings, is an equivalence.
Instance: `k = ℂ` and `G` the symmetric group on three letters. -/
theorem toDouble_isEquivalence : (toDouble k G).IsEquivalence where
  faithful := toDouble_faithful k G
  full := toDouble_full k G
  essSurj := toDouble_essSurj k G

/-- The equivalence of `toDouble_isEquivalence`. It is an equivalence of categories. Tensor products
and braidings are the subject of `GradedCenterTensor.lean`. -/
noncomputable def centerEquivDouble : Center (VecG_Cat k G) ≌ ModuleCat.{u} (DG k G) :=
  haveI := toDouble_isEquivalence k G
  (toDouble k G).asEquivalence

/-- The functor of `centerEquivDouble` is the one given by the half-braidings. -/
theorem centerEquivDouble_functor : (centerEquivDouble k G).functor = toDouble k G := rfl

/-- The hypothesis `H_CF1_center_functor` of `CenterFunctor.lean` holds for every finite group. That
hypothesis asks only for some functor, and a constant functor satisfies it. The functor given here
is `toDouble`, and the stronger statement is `toDouble_isEquivalence`. -/
theorem h_cf1 : CenterFunctor.H_CF1_center_functor k G := ⟨toDouble k G⟩

/-- The hypothesis `H_CF2_center_equivalence` of `CenterFunctor.lean` holds for every finite group.
That hypothesis asks only for some equivalence. The stronger statement, for the functor given by the
half-braidings, is `toDouble_isEquivalence`. -/
theorem h_cf2 : CenterFunctor.H_CF2_center_equivalence k G := ⟨centerEquivDouble k G⟩

end Double

end SKEFTHawking.SymTFT.GradedCenter
