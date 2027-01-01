import SKEFTHawking.SymTFT.GradedCenter
import SKEFTHawking.SymTFT.CenterBraidSquare

/-!
# The center of `G`-graded modules and the Drinfeld double: tensor products and braiding

`GradedCenter.lean` proves, for a finite group `G` and a commutative ring `k`, that the functor
`toDouble` from the Drinfeld center of `G`-graded `k`-modules to the modules over the Drinfeld
double `DG k G` is an equivalence of categories. This file proves that it is an equivalence of
braided monoidal categories.

## The structures

* The double is a bialgebra (`doubleBialgebra`): the coproduct of `δ_a g` is the sum of
  `δ_b g ⊗ δ_c g` over the pairs with `b c = a` (`doubleComul_basis`), and the counit of `δ_a g` is
  1 if `a = 1` and 0 otherwise.
* Modules over a bialgebra form a monoidal category (`moduleMonoidal`), with the tensor product over
  `k`. For the double this is `doubleMonoidal`.
* The `R`-matrix is the sum over `g` of `g⁻¹ ⊗ δ_g` (`rMatrix`). The braiding `M ⊗ N ⟶ N ⊗ M` is
  its action followed by the exchange of the factors. The inverse and the order of the factors come
  from the convention for half-braidings: an object `X` of the center passes `w` of degree `g` by
  `x ⊗ w ↦ w ⊗ g⁻¹ x`.

These structures are definitions and not instances.

## Main results

* `centerAction_tensor`: `G` acts diagonally on a tensor product in the center.
* `toDoubleTensor`, `toDoubleMonoidal`: the functor `toDouble` is monoidal.
* `doubleBraided`, `toDoubleBraided`: the modules over the double form a braided monoidal category
  for which `toDouble` is a braided functor. The braiding is defined by transport from the center.
* `doubleBraided_braiding`: this braiding is the braiding by the `R`-matrix, for all modules.
* `braidAction_tensor`: for `ℤ/2`, the involution `braidAction` of `CenterBraidSquare.lean` on a
  tensor product is the tensor product of the involutions.

## Scope

The ring `k` and the group `G` are in the same universe. The antipode of the double and the duals of
modules are not treated. The axioms of an `R`-matrix are not stated as identities in tensor powers
of the double: the hexagon identities hold for the braiding because it is transported from the
center.

The results are standard: Drinfeld, Proc. ICM 1986; Majid, Rend. Circ. Mat. Palermo Suppl. 26
(1991); Joyal and Street, J. Pure Appl. Algebra 71 (1991); Etingof, Gelaki, Nikshych and Ostrik,
Tensor Categories (2015). The citations are from memory and were not checked against the sources. No
novelty is claimed.
-/

open CategoryTheory MonoidalCategory

universe u

namespace SKEFTHawking.SymTFT.GradedCenterTensor

open SKEFTHawking SKEFTHawking.SymTFT.GradedCenter
open scoped TensorProduct

/-! ## 1. Tensor products of modules over a bialgebra -/

section Bialgebra

variable (k : Type u) [CommRing k] {A : Type u} [Ring A]

section Scalars

variable [Algebra k A]

/-- The `k`-module underlying a module over a `k`-algebra. -/
@[reducible]
def scalarModule (M : ModuleCat.{u} A) : Module k M := Module.compHom M (algebraMap k A)

attribute [local instance] scalarModule

/-- The actions of `k` and of `A` on a module are compatible. -/
theorem scalarTower (M : ModuleCat.{u} A) : IsScalarTower k A M :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] scalarTower

variable (A) in
/-- The functor from modules over a `k`-algebra to `k`-modules. -/
def scalars : ModuleCat.{u} A ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k M
  map f := ModuleCat.ofHom (f.hom.restrictScalars k)

/-- The functor to `k`-modules is faithful. -/
theorem scalars_faithful : (scalars k A).Faithful where
  map_injective {M N} f g h := by
    apply ModuleCat.hom_ext
    ext x
    exact congrArg (fun m => m.hom x) h

/-- A map of `k`-modules that commutes with `A`, as a map of `A`-modules. -/
def liftHom {M N : ModuleCat.{u} A} (f : M →ₗ[k] N) (h : ∀ (a : A) (x : M), f (a • x) = a • f x) :
    M ⟶ N :=
  ModuleCat.ofHom { toFun := f, map_add' := f.map_add, map_smul' := h }

/-- An isomorphism of `k`-modules that commutes with `A`, as an isomorphism of `A`-modules. -/
def liftIso {M N : ModuleCat.{u} A} (f : M ≃ₗ[k] N) (h : ∀ (a : A) (x : M), f (a • x) = a • f x) :
    M ≅ N :=
  LinearEquiv.toModuleIso { f with map_smul' := h }

/-- The map `a ↦ a • m`. -/
def orbit (M : ModuleCat.{u} A) (m : M) : A →ₗ[k] M := (Algebra.lsmul k k M).toLinearMap.flip m

end Scalars

variable [Bialgebra k A]

attribute [local instance] scalarModule scalarTower

/-- The action of `A` on the tensor product of two modules, by the coproduct. -/
noncomputable def tensorAct (M N : ModuleCat.{u} A) : A →ₐ[k] Module.End k (M ⊗[k] N) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := M) (N := N)).comp
    ((Algebra.TensorProduct.map (Algebra.lsmul k k M) (Algebra.lsmul k k N)).comp
      (Bialgebra.comulAlgHom k A))

/-- The tensor product of two modules over a bialgebra: the tensor product over `k`, with the action
by the coproduct. -/
noncomputable def tensorMod (M N : ModuleCat.{u} A) : ModuleCat.{u} A :=
  letI : Module A (M ⊗[k] N) := Module.compHom _ (tensorAct k M N).toRingHom
  ModuleCat.of A (M ⊗[k] N)

/-- The tensor product over `k` is the `k`-module underlying the tensor product. -/
noncomputable def tensorEquiv (M N : ModuleCat.{u} A) : M ⊗[k] N ≃ₗ[k] tensorMod k M N where
  toFun t := t
  invFun t := t
  map_add' _ _ := rfl
  map_smul' c t := by
    change _ = tensorAct k M N (algebraMap k A c) t
    rw [AlgHom.commutes]
    rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The action of a bialgebra on a tensor product. -/
theorem smul_tmul_eq (M N : ModuleCat.{u} A) (a : A) (m : M) (n : N) :
    a • tensorEquiv k M N (m ⊗ₜ[k] n) =
      tensorEquiv k M N (TensorProduct.map (orbit k M m) (orbit k N n)
        (Coalgebra.comul (R := k) a)) := by
  change (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := M) (N := N)
    (Algebra.TensorProduct.map (Algebra.lsmul k k M)
      (Algebra.lsmul k k N) (Coalgebra.comul (R := k) a))) (m ⊗ₜ[k] n) = _
  generalize Coalgebra.comul (R := k) a = z
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, hx, hy, map_add]
    rfl

/-- A property of the elements of a tensor product that holds for `m ⊗ n` and for sums. -/
theorem tensor_induction {M N : ModuleCat.{u} A} {p : tensorMod k M N → Prop}
    (t : tensorMod k M N) (h1 : ∀ m n, p (tensorEquiv k M N (m ⊗ₜ[k] n)))
    (h2 : ∀ x y, p x → p y → p (x + y)) : p t :=
  TensorProduct.inductionOn (motive := p) t h1 h2

/-- Maps out of a tensor product agree if they agree on the elements `m ⊗ n`. -/
theorem tensor_hom_ext {M N P : ModuleCat.{u} A} {f g : tensorMod k M N ⟶ P}
    (h : ∀ m n, f.hom (tensorEquiv k M N (m ⊗ₜ[k] n)) = g.hom (tensorEquiv k M N (m ⊗ₜ[k] n))) :
    f = g := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun t => ?_
  refine tensor_induction k (p := fun t => f.hom t = g.hom t) t h fun x y hx hy => ?_
  rw [map_add, map_add, hx, hy]

variable (A) in
/-- The trivial module over a bialgebra, by the counit. -/
noncomputable def unitMod : ModuleCat.{u} A :=
  letI : Module A k := Module.compHom _ (Bialgebra.counitAlgHom k A).toRingHom
  ModuleCat.of A k

variable (A) in
/-- The module `k` is the `k`-module underlying the trivial module. -/
noncomputable def unitEquiv : k ≃ₗ[k] unitMod k A where
  toFun t := t
  invFun t := t
  map_add' _ _ := rfl
  map_smul' c t := by
    change _ = Bialgebra.counitAlgHom k A (algebraMap k A c) * _
    rw [AlgHom.commutes]
    rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The action of a bialgebra on the trivial module. -/
theorem smul_unit (a : A) (c : k) :
    a • unitEquiv k A c = unitEquiv k A (Coalgebra.counit (R := k) a * c) := rfl

/-- The tensor product of two maps, as a map of `k`-modules. -/
noncomputable def tensorMapLinear {M M' N N' : ModuleCat.{u} A} (f : M ⟶ M') (g : N ⟶ N') :
    tensorMod k M N →ₗ[k] tensorMod k M' N' :=
  (tensorEquiv k M' N').toLinearMap ∘ₗ TensorProduct.map (f.hom.restrictScalars k)
    (g.hom.restrictScalars k) ∘ₗ (tensorEquiv k M N).symm.toLinearMap

/-- The tensor product of two maps of modules over a bialgebra. -/
noncomputable def tensorMap {M M' N N' : ModuleCat.{u} A} (f : M ⟶ M') (g : N ⟶ N') :
    tensorMod k M N ⟶ tensorMod k M' N' :=
  liftHom k (tensorMapLinear k f g) fun a t => by
    refine tensor_induction k (p := fun t => tensorMapLinear k f g (a • t) =
      a • tensorMapLinear k f g t) t (fun m n => ?_) fun x y hx hy => ?_
    · change _ = a • tensorEquiv k M' N' (f.hom m ⊗ₜ[k] g.hom n)
      rw [smul_tmul_eq, smul_tmul_eq]
      change tensorEquiv k M' N' (TensorProduct.map _ _ (TensorProduct.map _ _ _)) = _
      rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp]
      congr 3 <;> ext x
      · exact f.hom.map_smul x m
      · exact g.hom.map_smul x n
    · rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The value of a tensor product of maps on `m ⊗ n`. -/
theorem tensorMap_tmul {M M' N N' : ModuleCat.{u} A} (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N) :
    (tensorMap k f g).hom (tensorEquiv k M N (m ⊗ₜ[k] n)) =
      tensorEquiv k M' N' (f.hom m ⊗ₜ[k] g.hom n) := rfl

/-- The associativity isomorphism of `k`-modules. -/
noncomputable def assocEquiv (M N P : ModuleCat.{u} A) :
    tensorMod k (tensorMod k M N) P ≃ₗ[k] tensorMod k M (tensorMod k N P) :=
  (tensorEquiv k _ P).symm ≪≫ₗ
    TensorProduct.congr (tensorEquiv k M N).symm (LinearEquiv.refl k P) ≪≫ₗ
      TensorProduct.assoc k M N P ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl k M) (tensorEquiv k N P) ≪≫ₗ tensorEquiv k M _

private theorem assoc_orbit (M N P : ModuleCat.{u} A) (m : M) (n : N) (p : P) (z : A ⊗[k] A) :
    assocEquiv k M N P (tensorEquiv k _ P (TensorProduct.map
      (orbit k (tensorMod k M N) (tensorEquiv k M N (m ⊗ₜ[k] n))) (orbit k P p) z)) =
    tensorEquiv k M _ (TensorProduct.map (orbit k M m)
      ((tensorEquiv k N P).toLinearMap ∘ₗ TensorProduct.map (orbit k N n) (orbit k P p))
        (TensorProduct.assoc k A A A ((Coalgebra.comul (R := k)).rTensor A z))) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul]
    change assocEquiv k M N P (tensorEquiv k _ P ((x • _) ⊗ₜ[k] _)) = _
    rw [smul_tmul_eq]
    generalize Coalgebra.comul (R := k) x = w
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul x x' => rfl

private theorem map_orbit (M N P : ModuleCat.{u} A) (m : M) (n : N) (p : P) (z : A ⊗[k] A) :
    TensorProduct.map (orbit k M m)
      ((tensorEquiv k N P).toLinearMap ∘ₗ TensorProduct.map (orbit k N n) (orbit k P p))
        ((Coalgebra.comul (R := k)).lTensor A z) =
    TensorProduct.map (orbit k M m)
      (orbit k (tensorMod k N P) (tensorEquiv k N P (n ⊗ₜ[k] p))) z := by
  rw [LinearMap.lTensor, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  congr 2
  ext x
  exact (smul_tmul_eq k N P x n p).symm

/-- The associativity isomorphism of modules over a bialgebra. -/
noncomputable def assocIso (M N P : ModuleCat.{u} A) :
    tensorMod k (tensorMod k M N) P ≅ tensorMod k M (tensorMod k N P) :=
  liftIso k (assocEquiv k M N P) fun a t => by
    refine tensor_induction k (p := fun t => assocEquiv k M N P (a • t) =
      a • assocEquiv k M N P t) t (fun s p => ?_) fun x y hx hy => ?_
    · refine tensor_induction k (p := fun s => assocEquiv k M N P
        (a • tensorEquiv k _ P (s ⊗ₜ[k] p)) =
          a • assocEquiv k M N P (tensorEquiv k _ P (s ⊗ₜ[k] p))) s (fun m n => ?_)
            fun x y hx hy => ?_
      · rw [smul_tmul_eq, assoc_orbit, Coalgebra.coassoc_apply, map_orbit]
        exact (smul_tmul_eq k M _ a m _).symm
      · rw [TensorProduct.add_tmul, map_add, smul_add, map_add, hx, hy, map_add, smul_add]
    · rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The left unit isomorphism of `k`-modules. -/
noncomputable def lidEquiv (M : ModuleCat.{u} A) : tensorMod k (unitMod k A) M ≃ₗ[k] M :=
  (tensorEquiv k _ M).symm ≪≫ₗ
    TensorProduct.congr (unitEquiv k A).symm (LinearEquiv.refl k M) ≪≫ₗ TensorProduct.lid k M

/-- The right unit isomorphism of `k`-modules. -/
noncomputable def ridEquiv (M : ModuleCat.{u} A) : tensorMod k M (unitMod k A) ≃ₗ[k] M :=
  (tensorEquiv k M _).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl k M) (unitEquiv k A).symm ≪≫ₗ TensorProduct.rid k M

private theorem lid_orbit (M : ModuleCat.{u} A) (c : k) (m : M) (z : A ⊗[k] A) :
    lidEquiv k M (tensorEquiv k _ M (TensorProduct.map
      (orbit k (unitMod k A) (unitEquiv k A c)) (orbit k M m) z)) =
    c • orbit k M m (TensorProduct.lid k A ((Coalgebra.counit (R := k)).rTensor A z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul x y =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_smul, mul_comm]
    rfl

private theorem rid_orbit (M : ModuleCat.{u} A) (c : k) (m : M) (z : A ⊗[k] A) :
    ridEquiv k M (tensorEquiv k M _ (TensorProduct.map (orbit k M m)
      (orbit k (unitMod k A) (unitEquiv k A c)) z)) =
    c • orbit k M m (TensorProduct.rid k A ((Coalgebra.counit (R := k)).lTensor A z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, smul_smul, mul_comm]
    rfl

/-- The left unit isomorphism of modules over a bialgebra. -/
noncomputable def lidIso (M : ModuleCat.{u} A) : tensorMod k (unitMod k A) M ≅ M :=
  liftIso k (lidEquiv k M) fun a t => by
    refine tensor_induction k (p := fun t => lidEquiv k M (a • t) = a • lidEquiv k M t) t
      (fun c m => ?_) fun x y hx hy => ?_
    · rw [smul_tmul_eq]
      refine (lid_orbit k M c m _).trans ?_
      rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
      exact (smul_comm (M := A) (N := k) a c m).symm
    · rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The right unit isomorphism of modules over a bialgebra. -/
noncomputable def ridIso (M : ModuleCat.{u} A) : tensorMod k M (unitMod k A) ≅ M :=
  liftIso k (ridEquiv k M) fun a t => by
    refine tensor_induction k (p := fun t => ridEquiv k M (a • t) = a • ridEquiv k M t) t
      (fun m c => ?_) fun x y hx hy => ?_
    · rw [smul_tmul_eq]
      refine (rid_orbit k M c m _).trans ?_
      rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
      exact (smul_comm (M := A) (N := k) a c m).symm
    · rw [smul_add, map_add, hx, hy, map_add, smul_add]

variable (A) in
/-- The operations of the monoidal category of modules over a bialgebra. -/
@[reducible]
noncomputable def moduleMonoidalStruct : MonoidalCategoryStruct (ModuleCat.{u} A) where
  tensorObj M N := tensorMod k M N
  whiskerLeft M _ _ f := tensorMap k (𝟙 M) f
  whiskerRight f N := tensorMap k f (𝟙 N)
  tensorHom f g := tensorMap k f g
  tensorUnit := unitMod k A
  associator M N P := assocIso k M N P
  leftUnitor M := lidIso k M
  rightUnitor M := ridIso k M

variable (A) in
/-- **The monoidal category of modules over a bialgebra**: the tensor product over `k` with the
action by the coproduct. It is a definition and not an instance: for a commutative algebra it would
compete with the tensor product over the algebra. -/
@[reducible]
noncomputable def moduleMonoidal : MonoidalCategory (ModuleCat.{u} A) :=
  letI := moduleMonoidalStruct k A
  haveI := scalars_faithful k (A := A)
  Monoidal.induced (scalars k A)
    { μIso := fun M N => (tensorEquiv k M N).toModuleIso
      εIso := (unitEquiv k A).toModuleIso
      whiskerLeft_eq := fun _ _ _ _ => rfl
      whiskerRight_eq := fun _ _ => rfl
      tensorHom_eq := fun _ _ => rfl
      associator_eq := fun _ _ _ => rfl
      leftUnitor_eq := fun _ => rfl
      rightUnitor_eq := fun _ => rfl }

end Bialgebra

/-! ## 2. The coproduct of the Drinfeld double -/

section Coproduct

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [Fintype G] [DecidableEq G]

/-- Linear maps out of the Drinfeld double agree if they agree on the basis `δ_a g`. -/
theorem dg_ext {M : Type*} [AddCommGroup M] [Module k M] {f f' : DG k G →ₗ[k] M}
    (h : ∀ a g : G, f (DG.basis k G a g) = f' (DG.basis k G a g)) : f = f' := by
  refine LinearMap.ext fun d => ?_
  rw [dg_expand d]
  simp only [map_sum, map_smul, h]

/-- The linear map out of the Drinfeld double with given values on the basis `δ_a g`. -/
noncomputable def ofBasis {M : Type*} [AddCommGroup M] [Module k M] (f : G → G → M) :
    DG k G →ₗ[k] M where
  toFun d := ∑ a : G, ∑ g : G, d.coeff (a, g) • f a g
  map_add' d d' := by
    change ∑ a : G, ∑ g : G, (d.coeff (a, g) + d'.coeff (a, g)) • f a g = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c d := by
    change ∑ a : G, ∑ g : G, (c * d.coeff (a, g)) • f a g = c • _
    simp only [mul_smul, Finset.smul_sum]

/-- The value of `ofBasis f` on a basis element. -/
theorem ofBasis_basis {M : Type*} [AddCommGroup M] [Module k M] (f : G → G → M) (a g : G) :
    ofBasis (k := k) f (DG.basis k G a g) = f a g := by
  change ∑ a' : G, ∑ g' : G, (if a' = a ∧ g' = g then (1 : k) else 0) • f a' g' = _
  rw [Finset.sum_eq_single a (fun a' _ ha => Finset.sum_eq_zero fun g' _ => by
      rw [ite_eq_right (fun h => ha h.1), zero_smul]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single g (fun g' _ hg => by rw [ite_eq_right (fun h => hg h.2), zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left ⟨rfl, rfl⟩, one_smul]

private theorem mul_of_basis {B : Type*} [Ring B] [Algebra k B] (f : DG k G →ₗ[k] B)
    (H : ∀ a g b h : G, f (DG.basis k G a g * DG.basis k G b h) =
      f (DG.basis k G a g) * f (DG.basis k G b h)) (x y : DG k G) : f (x * y) = f x * f y := by
  have h1 : ∀ a g : G, ∀ y, f (DG.basis k G a g * y) = f (DG.basis k G a g) * f y := fun a g =>
    LinearMap.congr_fun (dg_ext (f := f ∘ₗ LinearMap.mulLeft k (DG.basis k G a g))
      (f' := LinearMap.mulLeft k (f (DG.basis k G a g)) ∘ₗ f) fun b h => H a g b h)
  exact LinearMap.congr_fun (dg_ext (f := f ∘ₗ LinearMap.mulRight k y)
    (f' := LinearMap.mulRight k (f y) ∘ₗ f) fun a g => h1 a g y) x

private noncomputable def comulLinear : DG k G →ₗ[k] DG k G ⊗[k] DG k G :=
  ofBasis fun a g => ∑ b : G, DG.basis k G b g ⊗ₜ[k] DG.basis k G (b⁻¹ * a) g

private noncomputable def counitLinear : DG k G →ₗ[k] k :=
  ofBasis fun a _ => if a = 1 then 1 else 0

private theorem comulLinear_one : comulLinear (1 : DG k G) = 1 := by
  rw [← sum_basis_one, map_sum]
  simp only [comulLinear, ofBasis_basis]
  rw [Finset.sum_comm]
  have h : ∀ b : G, ∑ a : G, DG.basis k G b 1 ⊗ₜ[k] DG.basis k G (b⁻¹ * a) 1 =
      DG.basis k G b 1 ⊗ₜ[k] (1 : DG k G) := fun b => by
    rw [← TensorProduct.tmul_sum, ← sum_basis_one]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft b⁻¹) fun a => DG.basis k G a 1
  rw [Finset.sum_congr rfl fun b _ => h b, ← TensorProduct.sum_tmul, sum_basis_one]
  rfl

private theorem comulLinear_mul (x y : DG k G) :
    comulLinear (x * y) = comulLinear x * comulLinear y := by
  refine mul_of_basis comulLinear (fun a g b h => ?_) x y
  have hR : comulLinear (DG.basis k G a g) * comulLinear (DG.basis k G b h) = ∑ c : G,
      if a = g * b * g⁻¹ then DG.basis k G c (g * h) ⊗ₜ[k] DG.basis k G (c⁻¹ * a) (g * h)
        else 0 := by
    simp only [comulLinear, ofBasis_basis]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single (g⁻¹ * c * g) (fun c' _ hc' => ?_)
      (fun h => absurd (Finset.mem_univ _) h)]
    · have h1 : c = g * (g⁻¹ * c * g) * g⁻¹ := by group
      have h2 : (c⁻¹ * a = g * ((g⁻¹ * c * g)⁻¹ * b) * g⁻¹) ↔ a = g * b * g⁻¹ := by
        have h3 : g * ((g⁻¹ * c * g)⁻¹ * b) * g⁻¹ = c⁻¹ * (g * b * g⁻¹) := by group
        rw [h3, mul_right_inj]
      rw [Algebra.TensorProduct.tmul_mul_tmul, DG.basis_mul, DG.basis_mul, ite_eq_left h1]
      simp only [h2]
      split_ifs
      · rfl
      · exact TensorProduct.tmul_zero _ _
    · rw [Algebra.TensorProduct.tmul_mul_tmul, DG.basis_mul, ite_eq_right, TensorProduct.zero_tmul]
      rintro rfl
      exact hc' (by group)
  rw [hR, DG.basis_mul]
  split_ifs
  · exact ofBasis_basis _ _ _
  · rw [map_zero, Finset.sum_const_zero]

private theorem counitLinear_one : counitLinear (1 : DG k G) = 1 := by
  rw [← sum_basis_one, map_sum]
  simp only [counitLinear, ofBasis_basis]
  rw [Finset.sum_ite_eq' Finset.univ (1 : G) fun _ => (1 : k)]
  exact ite_eq_left (Finset.mem_univ _)

private theorem counitLinear_mul (x y : DG k G) :
    counitLinear (x * y) = counitLinear x * counitLinear y := by
  refine mul_of_basis counitLinear (fun a g b h => ?_) x y
  have h1 : ∀ c g' : G, counitLinear (DG.basis k G c g') = if c = 1 then 1 else 0 :=
    fun c g' => ofBasis_basis _ _ _
  rw [DG.basis_mul, h1, h1]
  by_cases hb : b = 1
  · subst hb
    by_cases ha : a = 1
    · subst ha
      simp [h1]
    · simp [ha]
  · by_cases ha : a = 1
    · subst ha
      have h2 : ¬ 1 = g * b * g⁻¹ := fun h => hb (by
        have h3 : b = g⁻¹ * (g * b * g⁻¹) * g := by group
        rw [h3, ← h]
        group)
      rw [ite_eq_right h2, map_zero, ite_eq_right hb, mul_zero]
    · rw [ite_eq_right ha, zero_mul]
      split_ifs
      · rw [h1, ite_eq_right ha]
      · exact map_zero _

/-- The coproduct of the Drinfeld double, see `doubleComul_basis`. -/
noncomputable def doubleComul : DG k G →ₐ[k] DG k G ⊗[k] DG k G :=
  AlgHom.ofLinearMap comulLinear comulLinear_one comulLinear_mul

/-- The counit of the Drinfeld double, see `doubleCounit_basis`. -/
noncomputable def doubleCounit : DG k G →ₐ[k] k :=
  AlgHom.ofLinearMap counitLinear counitLinear_one counitLinear_mul

/-- The coproduct of `δ_a g` is the sum of `δ_b g ⊗ δ_c g` over the pairs with `b c = a`. -/
theorem doubleComul_basis (a g : G) : doubleComul (DG.basis k G a g) =
    ∑ b : G, DG.basis k G b g ⊗ₜ[k] DG.basis k G (b⁻¹ * a) g := ofBasis_basis _ _ _

/-- The counit of `δ_a g` is 1 if `a = 1` and 0 otherwise. -/
theorem doubleCounit_basis (a g : G) : doubleCounit (DG.basis k G a g) =
    if a = 1 then (1 : k) else 0 := ofBasis_basis _ _ _

variable (k G)

/-- **The Drinfeld double as a bialgebra.** It is a definition and not an instance. -/
@[reducible]
noncomputable def doubleBialgebra : Bialgebra k (DG k G) :=
  Bialgebra.ofAlgHom doubleComul doubleCounit
    (AlgHom.toLinearMap_injective (dg_ext fun a g => by
      change Algebra.TensorProduct.assoc k k k (DG k G) (DG k G) (DG k G)
        (Algebra.TensorProduct.map doubleComul (AlgHom.id k (DG k G)) (doubleComul _)) =
          Algebra.TensorProduct.map (AlgHom.id k (DG k G)) doubleComul (doubleComul _)
      simp only [doubleComul_basis, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum, Algebra.TensorProduct.assoc_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Equiv.sum_comp (Equiv.mulLeft b)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_inv_rev, mul_assoc]))
    (AlgHom.toLinearMap_injective (dg_ext fun a g => by
      change Algebra.TensorProduct.map doubleCounit (AlgHom.id k (DG k G)) (doubleComul _) =
        (1 : k) ⊗ₜ[k] DG.basis k G a g
      simp only [doubleComul_basis, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        doubleCounit_basis]
      rw [Finset.sum_eq_single 1 (fun b _ hb => by
        rw [ite_eq_right hb, TensorProduct.zero_tmul]) (fun h => absurd (Finset.mem_univ _) h),
        ite_eq_left rfl, inv_one, one_mul]))
    (AlgHom.toLinearMap_injective (dg_ext fun a g => by
      change Algebra.TensorProduct.map (AlgHom.id k (DG k G)) doubleCounit (doubleComul _) =
        DG.basis k G a g ⊗ₜ[k] (1 : k)
      simp only [doubleComul_basis, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        doubleCounit_basis]
      rw [Finset.sum_eq_single a (fun b _ hb => by
        rw [ite_eq_right (fun h => hb (inv_mul_eq_one.mp h)), TensorProduct.tmul_zero])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left (inv_mul_cancel a)]))

end Coproduct

/-! ## 3. The action of `G` on a tensor product in the center -/

section Action

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [Fintype G] [DecidableEq G]

/-- The half-braiding with a line determines the action. -/
theorem centerAction_eq (X : Center (VecG_Cat k G)) {g i j n : Additive G} (h : g + i = j + g)
    (h₁ : g + i = n) (h₂ : j + g = n) (x : X.1 i) (y : X.1 j)
    (H : ((X.2.β (line k g)).hom n).hom (tm h₂ y (gen k g)) = tm h₁ (gen k g) x) :
    (centerAction X).act h x = y := by
  have h3 := congrArg ((X.2.β (line k g)).inv n).hom H
  rw [iso_hom_inv, halfBraiding_inv_tm X _ h h₁ h₂] at h3
  exact (tm_gen_injective h₂ h3).symm

/-- **The action of `G` on a tensor product in the center is diagonal**: `g (x ⊗ y) = g x ⊗ g y`. -/
theorem centerAction_tensor (X Y : Center (VecG_Cat k G)) {g i i' j j' n n' : Additive G}
    (hi : g + i = i' + g) (hj : g + j = j' + g) (h : g + n = n' + g) (e : i + j = n)
    (e' : i' + j' = n') (x : X.1 i) (y : Y.1 j) :
    (centerAction (X ⊗ Y)).act h (tm (X := X.1) (Y := Y.1) e x y) =
      tm (X := X.1) (Y := Y.1) e' ((centerAction X).act hi x) ((centerAction Y).act hj y) := by
  have e2 : g + i + j = g + n := by rw [add_assoc, e]
  have e3 : i' + (g + j) = g + n := by rw [hj, ← add_assoc, e', h]
  have key : (((α_ X.1 Y.1 (line k g)).hom ≫ X.1 ◁ (Y.2.β (line k g)).hom ≫
      (α_ X.1 (line k g) Y.1).inv ≫ (X.2.β (line k g)).hom ▷ Y.1 ≫
        (α_ (line k g) X.1 Y.1).hom) (g + n)).hom (tm (X := X.1 ⊗ Y.1) h.symm
          (tm e' ((centerAction X).act hi x) ((centerAction Y).act hj y)) (gen k g)) =
      tm (Y := X.1 ⊗ Y.1) rfl (gen k g) (tm e x y) := by
    rw [comp_hom, comp_hom, comp_hom, comp_hom, associator_hom_tm e' h.symm hj.symm e3,
      whiskerLeft_tm, halfBraiding_tm Y _ hj rfl, associator_inv_tm hi.symm e2 rfl e3,
      whiskerRight_tm, halfBraiding_tm X _ hi rfl, associator_hom_tm rfl e2 e rfl]
  exact centerAction_eq (X ⊗ Y) h rfl h.symm _ _ key

/-- The action of `G` on the unit object is trivial. -/
theorem centerAction_unit {g : Additive G} (h : g + 0 = 0 + g) :
    (centerAction (𝟙_ (Center (VecG_Cat k G)))).act h (unitElt (k := k)) = unitElt (k := k) := by
  have h1 : (((λ_ (line k g)).hom ≫ (ρ_ (line k g)).inv) g).hom
      (tm (zero_add g) (unitElt (k := k)) (gen k g)) =
        tm (add_zero g) (gen k g) (unitElt (k := k)) := by
    rw [comp_hom, leftUnitor_hom_tm, rightUnitor_inv]
  exact centerAction_eq (𝟙_ (Center (VecG_Cat k G))) h (add_zero g) (zero_add g) _ _ h1

end Action

/-! ## 4. The functor to the modules over the double is monoidal -/

section Monoidal

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [Fintype G] [DecidableEq G]

attribute [local instance] doubleBialgebra scalarModule scalarTower

/-- The element of the total space with the component `x` in degree `i`. -/
noncomputable def homog (X : Center (VecG_Cat k G)) (i : Additive G) (x : X.1 i) :
    (toDouble k G).obj X := Pi.single (M := fun a => X.1 a) i x

/-- `homog` is additive. -/
theorem homog_add (X : Center (VecG_Cat k G)) (i : Additive G) (x y : X.1 i) :
    homog X i (x + y) = homog X i x + homog X i y :=
  Pi.single_add (f := fun a => X.1 a) i x y

/-- The elements of `k` act on the components of a total space. -/
theorem scalar_apply (X : Center (VecG_Cat k G)) (c : k) (v : (toDouble k G).obj X)
    (a : Additive G) : (c • v) a = c • (v a : X.1 a) :=
  congrFun (algebraMap_smul_eq (centerAction X) c v) a

/-- A property of the elements of a total space that holds for homogeneous elements and for sums. -/
theorem homog_induction {X : Center (VecG_Cat k G)} {p : (toDouble k G).obj X → Prop}
    (v : (toDouble k G).obj X) (h0 : p 0) (h1 : ∀ i x, p (homog X i x))
    (h2 : ∀ v w, p v → p w → p (v + w)) : p v := by
  rw [← Finset.univ_sum_single (M := fun a => X.1 a) v]
  exact Finset.sum_induction _ p (fun _ _ => h2 _ _) h0 fun i _ => h1 i _

/-- The element `δ_a g` maps a homogeneous element `x` of degree `i` to `g x` if `a = g i g⁻¹`, and
to 0 otherwise. -/
theorem basis_homog (X : Center (VecG_Cat k G)) {g i j : Additive G} (h : g + i = j + g)
    (x : X.1 i) (a : Additive G) :
    (DG.basis k G a.toMul g.toMul • homog X i x : (toDouble k G).obj X) =
      if a = j then homog X j ((centerAction X).act h x) else 0 := by
  have ha : g + (-g + a + g) = a + g := by simp [← add_assoc]
  refine (basis_smul (centerAction X) ha (Pi.single (M := fun a => X.1 a) i x)).trans ?_
  split_ifs with hj
  · subst hj
    obtain rfl : -g + a + g = i := by rw [add_assoc, ← h, neg_add_cancel_left]
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne, map_zero, Pi.single_zero]
    · rfl
    · rintro rfl
      exact hj (add_right_cancel (ha.symm.trans h))

/-- `homog` is compatible with the elements of `k`. -/
theorem homog_smul (X : Center (VecG_Cat k G)) (i : Additive G) (c : k) (x : X.1 i) :
    homog X i (c • x) = c • homog X i x := by
  refine (Pi.single_smul (f := fun a => X.1 a) i c x).trans ?_
  exact (algebraMap_smul_eq (centerAction X) c _).symm

/-- `homog` as a linear map. -/
noncomputable def homogLinear (X : Center (VecG_Cat k G)) (i : Additive G) :
    X.1 i →ₗ[k] (toDouble k G).obj X where
  toFun := homog X i
  map_add' := homog_add X i
  map_smul' := homog_smul X i

omit [Fintype G] [DecidableEq G] in
private theorem split_add (i n : Additive G) : i + (-i + n) = n := by simp

/-- The product of two elements of total spaces. -/
noncomputable def mulLinear (X Y : Center (VecG_Cat k G)) :
    (toDouble k G).obj X →ₗ[k] (toDouble k G).obj Y →ₗ[k] (toDouble k G).obj (X ⊗ Y) :=
  LinearMap.mk₂ k (fun v w n => ∑ i : Additive G,
      tm (X := X.1) (Y := Y.1) (split_add i n) (v i) (w (-i + n)))
    (fun v v' w => funext fun n => (Finset.sum_congr rfl fun i _ =>
      LinearMap.congr_fun (map_add (tm (X := X.1) (Y := Y.1) (split_add i n)) (v i) (v' i))
        (w (-i + n))).trans Finset.sum_add_distrib)
    (fun c v w => funext fun n => by
      refine Eq.trans ?_ (scalar_apply (X ⊗ Y) c _ n).symm
      refine (Finset.sum_congr rfl fun i _ => ?_).trans Finset.smul_sum.symm
      exact (congrArg (fun t => tm (X := X.1) (Y := Y.1) (split_add i n) t (w (-i + n)))
        (scalar_apply X c v i)).trans
          (LinearMap.congr_fun (map_smul (tm (X := X.1) (Y := Y.1) (split_add i n)) c (v i)) _))
    (fun v w w' => funext fun n => (Finset.sum_congr rfl fun i _ =>
      map_add (tm (X := X.1) (Y := Y.1) (split_add i n) (v i)) (w _) (w' _)).trans
        Finset.sum_add_distrib)
    (fun c v w => funext fun n => by
      refine Eq.trans ?_ (scalar_apply (X ⊗ Y) c _ n).symm
      refine (Finset.sum_congr rfl fun i _ => ?_).trans Finset.smul_sum.symm
      exact (congrArg (tm (X := X.1) (Y := Y.1) (split_add i n) (v i))
        (scalar_apply Y c w (-i + n))).trans
          (map_smul (tm (X := X.1) (Y := Y.1) (split_add i n) (v i)) c _))

/-- The product of homogeneous elements. -/
theorem mulLinear_homog (X Y : Center (VecG_Cat k G)) {i j n : Additive G} (h : i + j = n)
    (x : X.1 i) (y : Y.1 j) : mulLinear X Y (homog X i x) (homog Y j y) =
      homog (X ⊗ Y) n (tm (X := X.1) (Y := Y.1) h x y) := by
  funext a
  change ∑ i' : Additive G, tm (X := X.1) (Y := Y.1) (split_add i' a)
    (Pi.single (M := fun a => X.1 a) i x i') (Pi.single (M := fun a => Y.1 a) j y (-i' + a)) =
      Pi.single (M := fun a => (X.1 ⊗ Y.1 : VecG_Cat k G) a) n (tm h x y) a
  rw [Finset.sum_eq_single i (fun i' _ hi => by
    rw [Pi.single_eq_of_ne hi, map_zero, LinearMap.zero_apply])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  by_cases ha : a = n
  · subst ha
    obtain rfl : -i + a = j := by rw [← h, neg_add_cancel_left]
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne, map_zero]
    rintro rfl
    exact ha (by rw [← h, split_add])

private noncomputable def splitAt (X Y : Center (VecG_Cat k G)) (n : Additive G) :
    ((X.1 ⊗ Y.1 : VecG_Cat k G) n : ModuleCat k) →ₗ[k]
      (toDouble k G).obj X ⊗[k] (toDouble k G).obj Y :=
  (desc (X := X.1) (Y := Y.1)
    (M := ModuleCat.of k ((toDouble k G).obj X ⊗[k] (toDouble k G).obj Y)) fun i j _ =>
      (TensorProduct.mk k _ _).compl₁₂ (homogLinear X i) (homogLinear Y j)).hom

/-- The splitting of an element of the total space of a tensor product. -/
private noncomputable def splitLinear (X Y : Center (VecG_Cat k G)) :
    (toDouble k G).obj (X ⊗ Y) →ₗ[k] (toDouble k G).obj X ⊗[k] (toDouble k G).obj Y where
  toFun w := ∑ n : Additive G, splitAt X Y n (w n)
  map_add' v w := (Finset.sum_congr rfl fun n _ => map_add (splitAt X Y n) (v n) (w n)).trans
    Finset.sum_add_distrib
  map_smul' c w := (Finset.sum_congr rfl fun n _ =>
    (congrArg (splitAt X Y n) (scalar_apply (X ⊗ Y) c w n)).trans
      (map_smul (splitAt X Y n) c _)).trans Finset.smul_sum.symm

private theorem splitLinear_homog (X Y : Center (VecG_Cat k G)) {i j n : Additive G}
    (h : i + j = n) (x : X.1 i) (y : Y.1 j) :
    splitLinear X Y (homog (X ⊗ Y) n (tm (X := X.1) (Y := Y.1) h x y)) =
      homog X i x ⊗ₜ[k] homog Y j y := by
  change ∑ a : Additive G, splitAt X Y a (Pi.single (M := fun a => (X.1 ⊗ Y.1 : VecG_Cat k G) a) n
    (tm h x y) a) = _
  rw [Finset.sum_eq_single n (fun a _ ha => by rw [Pi.single_eq_of_ne ha, map_zero])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  exact desc_tm _ h x y

/-- Additive maps out of a total space agree if they agree on homogeneous elements. -/
theorem homog_ext {X : Center (VecG_Cat k G)} {N : Type*} [AddCommGroup N]
    {f f' : (toDouble k G).obj X →+ N} (h : ∀ i x, f (homog X i x) = f' (homog X i x)) : f = f' :=
  AddMonoidHom.ext fun v => homog_induction (p := fun v => f v = f' v) v
    (by rw [map_zero, map_zero]) h fun v w hv hw => by rw [map_add, map_add, hv, hw]

/-- Linear maps out of a tensor product of total spaces agree if they agree on the tensor products
of homogeneous elements. -/
theorem homog_tensor_ext {X Y : Center (VecG_Cat k G)} {N : Type*} [AddCommGroup N] [Module k N]
    {f f' : (toDouble k G).obj X ⊗[k] (toDouble k G).obj Y →ₗ[k] N}
    (h : ∀ i x j y, f (homog X i x ⊗ₜ[k] homog Y j y) = f' (homog X i x ⊗ₜ[k] homog Y j y)) :
    f = f' := by
  refine TensorProduct.ext' fun v w => ?_
  refine homog_induction (p := fun v => f (v ⊗ₜ[k] w) = f' (v ⊗ₜ[k] w)) v ?_ (fun i x => ?_)
    fun v v' hv hv' => ?_
  · rw [TensorProduct.zero_tmul, map_zero, map_zero]
  · refine homog_induction (p := fun w => f (homog X i x ⊗ₜ[k] w) = f' (homog X i x ⊗ₜ[k] w)) w
      ?_ (fun j y => h i x j y) fun w w' hw hw' => ?_
    · rw [TensorProduct.tmul_zero, map_zero, map_zero]
    · rw [TensorProduct.tmul_add, map_add, map_add, hw, hw']
  · rw [TensorProduct.add_tmul, map_add, map_add, hv, hv']

/-- Linear maps out of the total space of a tensor product agree if they agree on the homogeneous
elements `x ⊗ y`. -/
theorem tensor_homog_ext {X Y : Center (VecG_Cat k G)} {N : Type u} [AddCommGroup N] [Module k N]
    {f f' : (toDouble k G).obj (X ⊗ Y) →ₗ[k] N}
    (h : ∀ (i j n : Additive G) (e : i + j = n) (x : X.1 i) (y : Y.1 j),
      f (homog (X ⊗ Y) n (tm (X := X.1) (Y := Y.1) e x y)) =
        f' (homog (X ⊗ Y) n (tm (X := X.1) (Y := Y.1) e x y))) : f = f' := by
  refine LinearMap.ext fun v => DFunLike.congr_fun (homog_ext (X := X ⊗ Y)
    (f := f.toAddMonoidHom) (f' := f'.toAddMonoidHom) fun n t => ?_) v
  exact LinearMap.congr_fun (linear_ext (X := X.1) (Y := Y.1)
    (f := f ∘ₗ homogLinear (X ⊗ Y) n) (g := f' ∘ₗ homogLinear (X ⊗ Y) n)
      fun i j e x y => h i j n e x y) t

/-- The total space of a tensor product is the tensor product of the total spaces, as a
`k`-module. -/
noncomputable def mulEquiv (X Y : Center (VecG_Cat k G)) :
    tensorMod k ((toDouble k G).obj X) ((toDouble k G).obj Y) ≃ₗ[k] (toDouble k G).obj (X ⊗ Y) :=
  (tensorEquiv k _ _).symm ≪≫ₗ
    LinearEquiv.ofLinearMap (TensorProduct.lift (mulLinear X Y)) (splitLinear X Y)
      (tensor_homog_ext fun i j n e x y => by
        change TensorProduct.lift (mulLinear X Y) (splitLinear X Y _) = _
        rw [splitLinear_homog, TensorProduct.lift.tmul, mulLinear_homog X Y e]
        rfl)
      (homog_tensor_ext fun i x j y => by
        change splitLinear X Y (TensorProduct.lift (mulLinear X Y) _) = _
        rw [TensorProduct.lift.tmul, mulLinear_homog X Y rfl, splitLinear_homog]
        rfl)

/-- The value of `mulEquiv` on homogeneous elements. -/
theorem mulEquiv_homog (X Y : Center (VecG_Cat k G)) {i j n : Additive G} (e : i + j = n)
    (x : X.1 i) (y : Y.1 j) :
    mulEquiv X Y (tensorEquiv k _ _ (homog X i x ⊗ₜ[k] homog Y j y)) =
      homog (X ⊗ Y) n (tm (X := X.1) (Y := Y.1) e x y) :=
  (TensorProduct.lift.tmul _ _).trans (mulLinear_homog X Y e x y)

private theorem mulEquiv_basis_smul (X Y : Center (VecG_Cat k G)) (a g i j : Additive G)
    (x : X.1 i) (y : Y.1 j) :
    mulEquiv X Y (DG.basis k G a.toMul g.toMul •
      tensorEquiv k _ _ (homog X i x ⊗ₜ[k] homog Y j y)) =
    DG.basis k G a.toMul g.toMul • mulEquiv X Y
      (tensorEquiv k _ _ (homog X i x ⊗ₜ[k] homog Y j y)) := by
  have hi : g + i = (g + i + -g) + g := by simp
  have hj : g + j = (g + j + -g) + g := by simp
  have hn : g + (i + j) = ((g + i + -g) + (g + j + -g)) + g := by simp [add_assoc]
  have hR : DG.basis k G a.toMul g.toMul • mulEquiv X Y
      (tensorEquiv k _ _ (homog X i x ⊗ₜ[k] homog Y j y)) =
      if a = (g + i + -g) + (g + j + -g) then homog (X ⊗ Y) _ (tm (X := X.1) (Y := Y.1) rfl
        ((centerAction X).act hi x) ((centerAction Y).act hj y)) else 0 :=
    (congrArg (DG.basis k G a.toMul g.toMul • ·) (mulEquiv_homog X Y rfl x y)).trans
      ((basis_homog (X ⊗ Y) hn _ a).trans (congrArg (fun t => if a = (g + i + -g) + (g + j + -g)
        then homog (X ⊗ Y) _ t else 0) (centerAction_tensor X Y hi hj hn rfl rfl x y)))
  have hL : DG.basis k G a.toMul g.toMul •
      tensorEquiv k _ _ (homog X i x ⊗ₜ[k] homog Y j y) =
      if a = (g + i + -g) + (g + j + -g) then tensorEquiv k _ _ (homog X _
        ((centerAction X).act hi x) ⊗ₜ[k] homog Y _ ((centerAction Y).act hj y)) else 0 := by
    have hsum : TensorProduct.map (orbit k _ (homog X i x)) (orbit k _ (homog Y j y))
        (doubleComul (DG.basis k G a.toMul g.toMul)) = ∑ b : G,
          (DG.basis k G b g.toMul • homog X i x) ⊗ₜ[k]
            (DG.basis k G (b⁻¹ * a.toMul) g.toMul • homog Y j y) := by
      rw [doubleComul_basis, map_sum]
      rfl
    refine (smul_tmul_eq k _ _ _ _ _).trans ((congrArg (tensorEquiv k _ _) hsum).trans ?_)
    rw [Finset.sum_eq_single (g + i + -g).toMul (fun b _ hb => ?_)
      (fun h => absurd (Finset.mem_univ _) h)]
    · rw [basis_homog X hi, ite_eq_left rfl]
      have h2 := basis_homog Y hj y (-(g + i + -g) + a)
      rw [show ((g + i + -g).toMul)⁻¹ * a.toMul = (-(g + i + -g) + a).toMul from rfl, h2]
      have h3 : (-(g + i + -g) + a = g + j + -g) ↔ a = (g + i + -g) + (g + j + -g) :=
        neg_add_eq_iff_eq_add
      simp only [h3]
      split_ifs
      · rfl
      · rw [TensorProduct.tmul_zero, map_zero]
    · have h2 := (basis_homog X hi x (Additive.ofMul b)).trans
        (ite_eq_right fun h => hb (congrArg Additive.toMul h))
      exact (congrArg (· ⊗ₜ[k] _) h2).trans (TensorProduct.zero_tmul _ _)
  rw [hR, hL]
  split_ifs
  · exact mulEquiv_homog X Y rfl _ _
  · exact map_zero _

private theorem mulEquiv_smul (X Y : Center (VecG_Cat k G)) (d : DG k G)
    (t : tensorMod k ((toDouble k G).obj X) ((toDouble k G).obj Y)) :
    mulEquiv X Y (d • t) = d • mulEquiv X Y t := by
  have h1 : ∀ i x j y, mulEquiv X Y (d • tensorEquiv k _ _ (homog X i x ⊗ₜ[k] homog Y j y)) =
      d • mulEquiv X Y (tensorEquiv k _ _ (homog X i x ⊗ₜ[k] homog Y j y)) := fun i x j y =>
    LinearMap.congr_fun (dg_ext (f := (mulEquiv X Y).toLinearMap ∘ₗ orbit k _ _)
      (f' := orbit k _ _) fun a g =>
        mulEquiv_basis_smul X Y (Additive.ofMul a) (Additive.ofMul g) i j x y) d
  exact LinearMap.congr_fun (homog_tensor_ext
    (f := (mulEquiv X Y).toLinearMap ∘ₗ Algebra.lsmul k k _ d ∘ₗ (tensorEquiv k _ _).toLinearMap)
    (f' := Algebra.lsmul k k _ d ∘ₗ (mulEquiv X Y).toLinearMap ∘ₗ
      (tensorEquiv k _ _).toLinearMap) h1) t

variable (k G) in
/-- **The monoidal category of modules over the Drinfeld double of `G`**, with the tensor product
over `k` and the action by the coproduct `doubleComul`. It is a definition and not an instance. -/
@[reducible]
noncomputable def doubleMonoidal : MonoidalCategory (ModuleCat.{u} (DG k G)) :=
  moduleMonoidal k (DG k G)

attribute [local instance] doubleMonoidal

/-- **The functor to the modules over the Drinfeld double respects tensor products.** -/
noncomputable def toDoubleTensor (X Y : Center (VecG_Cat k G)) :
    (toDouble k G).obj X ⊗ (toDouble k G).obj Y ≅ (toDouble k G).obj (X ⊗ Y) :=
  liftIso k (mulEquiv X Y) (mulEquiv_smul X Y)

/-- The value of `toDoubleTensor` on homogeneous elements. -/
theorem toDoubleTensor_homog (X Y : Center (VecG_Cat k G)) {i j n : Additive G} (e : i + j = n)
    (x : X.1 i) (y : Y.1 j) :
    (toDoubleTensor X Y).hom.hom (tensorEquiv k _ _ (homog X i x ⊗ₜ[k] homog Y j y)) =
      homog (X ⊗ Y) n (tm (X := X.1) (Y := Y.1) e x y) := mulEquiv_homog X Y e x y

/-- The value of the functor on a homogeneous element. -/
theorem map_homog {X Y : Center (VecG_Cat k G)} (f : X ⟶ Y) (i : Additive G) (x : X.1 i) :
    ((toDouble k G).map f).hom (homog X i x) = homog Y i ((f.f i).hom x) := by
  funext a
  change (f.f a).hom (Pi.single (M := fun a => X.1 a) i x a) =
    Pi.single (M := fun a => Y.1 a) i _ a
  by_cases ha : a = i
  · subst ha
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne ha, map_zero]

private theorem unit_expand (t : (𝟙_ (VecG_Cat k G)) 0) :
    ((GradedObject.Monoidal.tensorUnit₀ (I := Additive G) (C := ModuleCat k)).hom.hom t : k) •
      unitElt (k := k) = t := by
  let e := GradedObject.Monoidal.tensorUnit₀ (I := Additive G) (C := ModuleCat k)
  refine (map_smul e.inv.hom (e.hom.hom t : k) (1 : k)).symm.trans ?_
  refine (congrArg e.inv.hom (mul_one (e.hom.hom t : k))).trans ?_
  exact congrArg (fun m => m.hom t) e.hom_inv_id

variable (k G) in
/-- The module `k` is the total space of the unit object, as a `k`-module. -/
noncomputable def oneEquiv :
    unitMod k (DG k G) ≃ₗ[k] (toDouble k G).obj (𝟙_ (Center (VecG_Cat k G))) :=
  (unitEquiv k (DG k G)).symm ≪≫ₗ
    { toFun := fun c => homog (𝟙_ (Center (VecG_Cat k G))) 0 (c • unitElt (k := k))
      map_add' := fun c c' => (congrArg (homog (𝟙_ (Center (VecG_Cat k G))) 0)
        (add_smul c c' _)).trans (homog_add _ _ _ _)
      map_smul' := fun c c' => (congrArg (homog (𝟙_ (Center (VecG_Cat k G))) 0)
        (mul_smul c c' _)).trans (homog_smul _ _ _ _)
      invFun := fun v => (GradedObject.Monoidal.tensorUnit₀ (I := Additive G)
        (C := ModuleCat k)).hom.hom (v 0)
      left_inv := fun c => by
        have h1 : homog (𝟙_ (Center (VecG_Cat k G))) 0 (c • unitElt (k := k)) 0 =
          c • unitElt (k := k) := Pi.single_eq_same _ _
        refine (congrArg _ h1).trans ((map_smul _ c _).trans ?_)
        have h2 : (GradedObject.Monoidal.tensorUnit₀ (I := Additive G)
            (C := ModuleCat k)).hom.hom (unitElt (k := k)) = (1 : k) :=
          congrArg (fun m => m.hom (1 : k)) (GradedObject.Monoidal.tensorUnit₀ (I := Additive G)
            (C := ModuleCat k)).inv_hom_id
        rw [h2]
        exact mul_one c
      right_inv := fun v => by
        funext a
        by_cases ha : a = 0
        · subst ha
          exact (Pi.single_eq_same _ _).trans (unit_expand (v 0))
        · have : Subsingleton ((𝟙_ (Center (VecG_Cat k G))).1 a) :=
            ModuleCat.subsingleton_of_isZero (Limits.IsInitial.isZero
              (GradedObject.Monoidal.isInitialTensorUnitApply a ha))
          exact Subsingleton.elim _ _ }

/-- The value of `oneEquiv`. -/
theorem oneEquiv_apply (c : k) : oneEquiv k G (unitEquiv k (DG k G) c) =
    homog (𝟙_ (Center (VecG_Cat k G))) 0 (c • unitElt (k := k)) := rfl

private theorem oneEquiv_smul (d : DG k G) (c : k) :
    oneEquiv k G (d • unitEquiv k _ c) = d • oneEquiv k G (unitEquiv k _ c) := by
  refine LinearMap.congr_fun (dg_ext
    (f := (oneEquiv k G).toLinearMap ∘ₗ orbit k _ (unitEquiv k _ c))
    (f' := orbit k _ (oneEquiv k G (unitEquiv k _ c))) fun a g => ?_) d
  have h0 : Additive.ofMul g + 0 = 0 + Additive.ofMul g := by simp
  have h1 : (centerAction (𝟙_ (Center (VecG_Cat k G)))).act h0 (c • unitElt (k := k)) =
      c • unitElt (k := k) :=
    (map_smul ((centerAction (𝟙_ (Center (VecG_Cat k G)))).act h0) c _).trans
      (congrArg (c • ·) (centerAction_unit h0))
  have hR : DG.basis k G a g • oneEquiv k G (unitEquiv k _ c) = if Additive.ofMul a = 0 then
      homog (𝟙_ (Center (VecG_Cat k G))) 0 (c • unitElt (k := k)) else 0 :=
    (basis_homog (𝟙_ (Center (VecG_Cat k G))) h0 _ (Additive.ofMul a)).trans
      (congrArg (fun t => if Additive.ofMul a = 0 then
        homog (𝟙_ (Center (VecG_Cat k G))) 0 t else 0) h1)
  refine Eq.trans ?_ hR.symm
  change oneEquiv k G (unitEquiv k _ (doubleCounit (DG.basis k G a g) * c)) = _
  rw [doubleCounit_basis]
  by_cases ha : a = 1
  · subst ha
    rw [ite_eq_left rfl, one_mul]
    exact (ite_eq_left rfl).symm
  · rw [ite_eq_right ha, zero_mul, map_zero, map_zero]
    exact (ite_eq_right fun h => ha (congrArg Additive.toMul h)).symm

variable (k G) in
/-- The functor maps the unit object to the trivial module. -/
noncomputable def toDoubleUnit :
    𝟙_ (ModuleCat.{u} (DG k G)) ≅ (toDouble k G).obj (𝟙_ (Center (VecG_Cat k G))) :=
  liftIso k (oneEquiv k G) oneEquiv_smul

/-- Maps out of a tensor product of total spaces agree if they agree on the tensor products of
homogeneous elements. -/
theorem double_hom_ext {X Y : Center (VecG_Cat k G)} {P : ModuleCat.{u} (DG k G)}
    {f f' : (toDouble k G).obj X ⊗ (toDouble k G).obj Y ⟶ P}
    (h : ∀ i x j y, f.hom (tensorEquiv k _ _ (homog X i x ⊗ₜ[k] homog Y j y)) =
      f'.hom (tensorEquiv k _ _ (homog X i x ⊗ₜ[k] homog Y j y))) : f = f' := by
  refine tensor_hom_ext k fun m n => ?_
  exact LinearMap.congr_fun (homog_tensor_ext
    (f := f.hom.restrictScalars k ∘ₗ (tensorEquiv k _ _).toLinearMap)
    (f' := f'.hom.restrictScalars k ∘ₗ (tensorEquiv k _ _).toLinearMap) h) (m ⊗ₜ[k] n)

/-- Maps out of a triple tensor product of total spaces agree if they agree on the tensor products
of homogeneous elements. -/
theorem double_hom_ext₃ {X Y Z : Center (VecG_Cat k G)} {P : ModuleCat.{u} (DG k G)}
    {f f' : ((toDouble k G).obj X ⊗ (toDouble k G).obj Y) ⊗ (toDouble k G).obj Z ⟶ P}
    (h : ∀ i x j y l z, f.hom (tensorEquiv k _ _ (tensorEquiv k _ _
      (homog X i x ⊗ₜ[k] homog Y j y) ⊗ₜ[k] homog Z l z)) =
        f'.hom (tensorEquiv k _ _ (tensorEquiv k _ _
          (homog X i x ⊗ₜ[k] homog Y j y) ⊗ₜ[k] homog Z l z))) : f = f' := by
  refine tensor_hom_ext k fun t v => ?_
  refine homog_induction (p := fun v => f.hom (tensorEquiv k _ _ (t ⊗ₜ[k] v)) =
    f'.hom (tensorEquiv k _ _ (t ⊗ₜ[k] v))) v ?_ (fun l z => ?_) fun v w hv hw => ?_
  · rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
  · exact LinearMap.congr_fun (homog_tensor_ext
      (f := f.hom.restrictScalars k ∘ₗ (tensorEquiv k _ _).toLinearMap ∘ₗ
        (TensorProduct.mk k _ _).flip (homog Z l z) ∘ₗ (tensorEquiv k _ _).toLinearMap)
      (f' := f'.hom.restrictScalars k ∘ₗ (tensorEquiv k _ _).toLinearMap ∘ₗ
        (TensorProduct.mk k _ _).flip (homog Z l z) ∘ₗ (tensorEquiv k _ _).toLinearMap)
      fun i x j y => h i x j y l z) t
  · rw [TensorProduct.tmul_add, map_add, map_add, map_add, hv, hw]

private theorem unit_left_ext {X : Center (VecG_Cat k G)} {P : ModuleCat.{u} (DG k G)}
    {f f' : 𝟙_ (ModuleCat.{u} (DG k G)) ⊗ (toDouble k G).obj X ⟶ P}
    (h : ∀ (c : k) i x, f.hom (tensorEquiv k _ _ (unitEquiv k _ c ⊗ₜ[k] homog X i x)) =
      f'.hom (tensorEquiv k _ _ (unitEquiv k _ c ⊗ₜ[k] homog X i x))) : f = f' := by
  refine tensor_hom_ext k fun c v => ?_
  refine homog_induction (p := fun v => f.hom (tensorEquiv k _ _ (c ⊗ₜ[k] v)) =
    f'.hom (tensorEquiv k _ _ (c ⊗ₜ[k] v))) v ?_ (h c) fun v w hv hw => ?_
  · rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
  · rw [TensorProduct.tmul_add, map_add, map_add, map_add, hv, hw]

private theorem unit_right_ext {X : Center (VecG_Cat k G)} {P : ModuleCat.{u} (DG k G)}
    {f f' : (toDouble k G).obj X ⊗ 𝟙_ (ModuleCat.{u} (DG k G)) ⟶ P}
    (h : ∀ (c : k) i x, f.hom (tensorEquiv k _ _ (homog X i x ⊗ₜ[k] unitEquiv k _ c)) =
      f'.hom (tensorEquiv k _ _ (homog X i x ⊗ₜ[k] unitEquiv k _ c))) : f = f' := by
  refine tensor_hom_ext k fun v c => ?_
  refine homog_induction (p := fun v => f.hom (tensorEquiv k _ _ (v ⊗ₜ[k] c)) =
    f'.hom (tensorEquiv k _ _ (v ⊗ₜ[k] c))) v ?_ (h c) fun v w hv hw => ?_
  · rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  · rw [TensorProduct.add_tmul, map_add, map_add, map_add, hv, hw]

/-- The tensor structure of the functor to the modules over the Drinfeld double. -/
noncomputable def toDoubleCoreMonoidal : (toDouble k G).CoreMonoidal where
  εIso := toDoubleUnit k G
  μIso X Y := toDoubleTensor X Y
  μIso_hom_natural_left {X Y} f X' := double_hom_ext fun i x j y =>
    (congrArg (fun t => (toDoubleTensor Y X').hom.hom (tensorEquiv k _ _ (t ⊗ₜ[k] homog X' j y)))
      (map_homog f i x)).trans ((toDoubleTensor_homog Y X' rfl _ _).trans
        ((congrArg ((toDouble k G).map (f ▷ X')).hom (toDoubleTensor_homog X X' rfl x y)).trans
          ((map_homog (f ▷ X') _ _).trans
            (congrArg (homog (Y ⊗ X') _) (whiskerRight_tm f.f rfl x y)))).symm)
  μIso_hom_natural_right {X Y} X' f := double_hom_ext fun i x j y =>
    (congrArg (fun t => (toDoubleTensor X' Y).hom.hom (tensorEquiv k _ _ (homog X' i x ⊗ₜ[k] t)))
      (map_homog f j y)).trans ((toDoubleTensor_homog X' Y rfl _ _).trans
        ((congrArg ((toDouble k G).map (X' ◁ f)).hom (toDoubleTensor_homog X' X rfl x y)).trans
          ((map_homog (X' ◁ f) _ _).trans
            (congrArg (homog (X' ⊗ Y) _) (whiskerLeft_tm f.f rfl x y)))).symm)
  associativity X Y Z := double_hom_ext₃ fun i x j y l z => by
    have hL := (congrArg (fun t => ((toDouble k G).map (α_ X Y Z).hom).hom
      ((toDoubleTensor (X ⊗ Y) Z).hom.hom (tensorEquiv k _ _ (t ⊗ₜ[k] homog Z l z))))
        (toDoubleTensor_homog X Y rfl x y)).trans ((congrArg
          ((toDouble k G).map (α_ X Y Z).hom).hom (toDoubleTensor_homog (X ⊗ Y) Z
            (add_assoc i j l) (tm (X := X.1) (Y := Y.1) rfl x y) z)).trans
              ((map_homog (α_ X Y Z).hom _ _).trans (congrArg (homog (X ⊗ Y ⊗ Z) _)
                (associator_hom_tm (X := X.1) (Y := Y.1) (Z := Z.1) rfl (add_assoc i j l) rfl rfl
                  x y z))))
    have hR := (congrArg (fun t => (toDoubleTensor X (Y ⊗ Z)).hom.hom
      (tensorEquiv k _ _ (homog X i x ⊗ₜ[k] t))) (toDoubleTensor_homog Y Z rfl y z)).trans
        (toDoubleTensor_homog X (Y ⊗ Z) rfl x (tm (X := Y.1) (Y := Z.1) rfl y z))
    exact hL.trans hR.symm
  left_unitality X := unit_left_ext fun c i x => by
    have hR := (congrArg ((toDouble k G).map (λ_ X).hom).hom (toDoubleTensor_homog
      (𝟙_ (Center (VecG_Cat k G))) X (zero_add i) (c • unitElt (k := k)) x)).trans
        ((map_homog (λ_ X).hom i _).trans (congrArg (homog X i) (show
          ((λ_ X.1).hom i).hom (tm (zero_add i) (c • unitElt (k := k)) x) = c • x by
            rw [map_smul, LinearMap.smul_apply, map_smul, leftUnitor_hom_tm])))
    exact (homog_smul X i c x).symm.trans hR.symm
  right_unitality X := unit_right_ext fun c i x => by
    have hR := (congrArg ((toDouble k G).map (ρ_ X).hom).hom (toDoubleTensor_homog X
      (𝟙_ (Center (VecG_Cat k G))) (add_zero i) x (c • unitElt (k := k)))).trans
        ((map_homog (ρ_ X).hom i _).trans (congrArg (homog X i) (show
          ((ρ_ X.1).hom i).hom (tm (add_zero i) x (c • unitElt (k := k))) = c • x by
            rw [map_smul, map_smul, rightUnitor_hom_tm])))
    exact (homog_smul X i c x).symm.trans hR.symm

/-- **The functor from the center of `G`-graded modules to the modules over the Drinfeld double is
monoidal**, for every finite group `G` and every commutative ring `k`. The comparison map takes
`x ⊗ y` to `x ⊗ y` for homogeneous `x` and `y` (`toDoubleTensor_homog`). Instance: `k = ℂ` and `G`
the symmetric group on three letters. It is a definition and not an instance. -/
@[reducible]
noncomputable def toDoubleMonoidal : (toDouble k G).Monoidal :=
  (toDoubleCoreMonoidal (k := k) (G := G)).toMonoidal

/-! ## 5. The braiding and the `R`-matrix -/

variable (k G) in
/-- The `R`-matrix of the Drinfeld double: the sum over `g` of `g⁻¹ ⊗ δ_g`, where `g⁻¹` is the sum
of the elements `δ_a g⁻¹`. -/
noncomputable def rMatrix : DG k G ⊗[k] DG k G :=
  ∑ g : G, (∑ a : G, DG.basis k G a g⁻¹) ⊗ₜ[k] DG.basis k G g 1

/-- The braiding of two modules over the Drinfeld double by the `R`-matrix: the action of `rMatrix`
on `M ⊗ N` followed by the exchange of the factors. -/
noncomputable def rBraiding (M N : ModuleCat.{u} (DG k G)) : M ⊗[k] N →ₗ[k] N ⊗[k] M :=
  (TensorProduct.comm k M N).toLinearMap ∘ₗ
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := M) (N := N)
      (Algebra.TensorProduct.map (Algebra.lsmul k k M) (Algebra.lsmul k k N) (rMatrix k G))

/-- The value of the braiding by the `R`-matrix. -/
theorem rBraiding_tmul (M N : ModuleCat.{u} (DG k G)) (m : M) (n : N) :
    rBraiding M N (m ⊗ₜ[k] n) =
      ∑ g : G, (DG.basis k G g 1 • n) ⊗ₜ[k] ((∑ a : G, DG.basis k G a g⁻¹) • m) := by
  change TensorProduct.comm k M N (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := M)
    (N := N) (Algebra.TensorProduct.map (Algebra.lsmul k k M) (Algebra.lsmul k k N)
      (rMatrix k G)) (m ⊗ₜ[k] n)) = _
  rw [rMatrix, map_sum, map_sum, LinearMap.sum_apply, map_sum]
  rfl

/-- The braiding by the `R`-matrix is natural. -/
theorem rBraiding_natural {M M' N N' : ModuleCat.{u} (DG k G)} (f : M ⟶ M') (g : N ⟶ N') (m : M)
    (n : N) : rBraiding M' N' (f.hom m ⊗ₜ[k] g.hom n) =
      TensorProduct.map (g.hom.restrictScalars k) (f.hom.restrictScalars k)
        (rBraiding M N (m ⊗ₜ[k] n)) := by
  rw [rBraiding_tmul, rBraiding_tmul, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, ← map_smul]
  rfl

/-- The braiding by the `R`-matrix on homogeneous elements: `x ⊗ y` goes to `y ⊗ g⁻¹ x` for `y` of
degree `g`. -/
theorem rBraiding_homog (X Y : Center (VecG_Cat k G)) {g i j : Additive G} (h : -g + i = j + -g)
    (x : X.1 i) (y : Y.1 g) : rBraiding ((toDouble k G).obj X) ((toDouble k G).obj Y)
      (homog X i x ⊗ₜ[k] homog Y g y) =
        homog Y g y ⊗ₜ[k] homog X j ((centerAction X).act h x) := by
  have h0 : (0 : Additive G) + g = g + 0 := by simp
  have h1 : ∀ b : G, DG.basis k G b 1 • homog Y g y = if Additive.ofMul b = g then
      homog Y g y else 0 := fun b =>
    (basis_homog Y h0 y (Additive.ofMul b)).trans (congrArg (fun t => if Additive.ofMul b = g then
      homog Y g t else 0) ((centerAction Y).act_zero h0 y))
  have h2 : (∑ a : G, DG.basis k G a (g.toMul)⁻¹) • homog X i x =
      homog X j ((centerAction X).act h x) := by
    rw [Finset.sum_smul]
    refine (Finset.sum_eq_single j.toMul (fun a _ ha => ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · exact (basis_homog X h x (Additive.ofMul a)).trans
        (ite_eq_right fun h => ha (congrArg Additive.toMul h))
    · exact (basis_homog X h x j).trans (ite_eq_left rfl)
  rw [rBraiding_tmul]
  refine (Finset.sum_eq_single g.toMul (fun b _ hb => ?_)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · rw [(h1 b).trans (ite_eq_right fun h => hb (congrArg Additive.toMul h)),
      TensorProduct.zero_tmul]
  · rw [(h1 g.toMul).trans (ite_eq_left rfl), h2]

/-- **The functor to the modules over the Drinfeld double takes the braiding of the center to the
braiding by the `R`-matrix.** -/
theorem map_braiding_homog (X Y : Center (VecG_Cat k G))
    (t : (toDouble k G).obj X ⊗[k] (toDouble k G).obj Y) :
    ((toDouble k G).map (β_ X Y).hom).hom ((toDoubleTensor X Y).hom.hom (tensorEquiv k _ _ t)) =
      (toDoubleTensor Y X).hom.hom (tensorEquiv k _ _ (rBraiding _ _ t)) := by
  refine LinearMap.congr_fun (homog_tensor_ext
    (f := ((toDouble k G).map (β_ X Y).hom).hom.restrictScalars k ∘ₗ
      (toDoubleTensor X Y).hom.hom.restrictScalars k ∘ₗ (tensorEquiv k _ _).toLinearMap)
    (f' := (toDoubleTensor Y X).hom.hom.restrictScalars k ∘ₗ (tensorEquiv k _ _).toLinearMap ∘ₗ
      rBraiding _ _) fun i x g y => ?_) t
  have e : g + (-g + i + g) = i + g := by simp [← add_assoc]
  have e' : -g + i = (-g + i + g) + -g := by simp
  have h1 := halfBraiding_tm X Y.1 e e rfl y ((centerAction X).act e' x)
  rw [(centerAction X).act_act_neg e e'] at h1
  have hL := (congrArg ((toDouble k G).map (β_ X Y).hom).hom
    (toDoubleTensor_homog X Y rfl x y)).trans ((map_homog (β_ X Y).hom _ _).trans
      (congrArg (homog (Y ⊗ X) _) h1))
  have hR := (congrArg (fun t => (toDoubleTensor Y X).hom.hom (tensorEquiv k _ _ t))
    (rBraiding_homog X Y e' x y)).trans (toDoubleTensor_homog Y X e y _)
  exact hL.trans hR.symm

section Transport

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalCategory D]

/-- The braiding on the target of a monoidal equivalence. -/
@[reducible]
noncomputable def braidedOfEquivalence (e : C ≌ D) [e.functor.Monoidal] : BraidedCategory D :=
  letI := e.inverseMonoidal
  BraidedCategory.ofFullyFaithful e.inverse

/-- The functor of a monoidal equivalence is braided for the braiding `braidedOfEquivalence`. -/
@[reducible]
noncomputable def equivalenceBraided (e : C ≌ D) [e.functor.Monoidal] :
    letI := braidedOfEquivalence e
    e.functor.Braided :=
  letI := braidedOfEquivalence e
  letI := e.inverseMonoidal
  letI : e.inverse.Braided :=
    { braided := fun X Y => by
        change Functor.LaxMonoidal.μ e.inverse X Y ≫ e.inverse.map (e.inverse.preimageIso
          ((Functor.Monoidal.μIso e.inverse X Y).symm ≪≫ β_ _ _ ≪≫
            Functor.Monoidal.μIso e.inverse Y X)).hom = _
        rw [Functor.preimageIso_hom, Functor.map_preimage]
        simp }
  letI : (e.functor ⋙ e.inverse).LaxBraided := Functor.LaxBraided.ofNatIso e.unitIso
  letI : (e.functor ⋙ e.inverse).Braided := { }
  { braided := fun X Y => by
      apply e.inverse.map_injective
      have : (β_ ((e.functor ⋙ e.inverse).obj X) ((e.functor ⋙ e.inverse).obj Y)).hom =
          Functor.LaxMonoidal.μ (e.functor ⋙ e.inverse) X Y ≫
            (e.functor ⋙ e.inverse).map (β_ X Y).hom ≫
              Functor.OplaxMonoidal.δ (e.functor ⋙ e.inverse) Y X := by
        simp only [(e.functor ⋙ e.inverse).map_braiding X Y, Category.assoc,
          Functor.Monoidal.μ_δ, Category.comp_id, Functor.Monoidal.μ_δ_assoc]
      simp_all }

end Transport

variable (k G) in
/-- **The braided monoidal category of modules over the Drinfeld double of `G`.** The braiding is
transported from the center, and `doubleBraided_braiding` shows that it is the braiding by the
`R`-matrix. It is a definition and not an instance. -/
@[reducible]
noncomputable def doubleBraided : BraidedCategory (ModuleCat.{u} (DG k G)) :=
  letI : (centerEquivDouble k G).functor.Monoidal := toDoubleMonoidal
  braidedOfEquivalence (centerEquivDouble k G)

variable (k G) in
/-- **The equivalence from the center of `G`-graded modules to the modules over the Drinfeld double
is an equivalence of braided monoidal categories**: its functor is braided monoidal, for the tensor
product by the coproduct and the braiding by the `R`-matrix (`doubleBraided_braiding`). Instance:
`k = ℂ` and `G` the symmetric group on three letters. The braiding is transported, so this statement
alone holds by construction. The content is in `toDoubleMonoidal` and `doubleBraided_braiding`. -/
@[reducible]
noncomputable def toDoubleBraided : letI := doubleBraided k G
    (toDouble k G).Braided :=
  letI : (centerEquivDouble k G).functor.Monoidal := toDoubleMonoidal
  equivalenceBraided (centerEquivDouble k G)

/-- **The braiding of the modules over the Drinfeld double is the action of the `R`-matrix followed
by the exchange of the factors.** -/
theorem doubleBraided_braiding (M N : ModuleCat.{u} (DG k G)) (t : M ⊗[k] N) :
    letI := doubleBraided k G
    (β_ M N).hom.hom (tensorEquiv k M N t) = tensorEquiv k N M (rBraiding M N t) := by
  let _ := doubleBraided k G
  let _ := toDoubleBraided k G
  have h1 : ∀ (X Y : Center (VecG_Cat k G)) (t : (toDouble k G).obj X ⊗[k] (toDouble k G).obj Y),
      (β_ ((toDouble k G).obj X) ((toDouble k G).obj Y)).hom.hom (tensorEquiv k _ _ t) =
        tensorEquiv k _ _ (rBraiding _ _ t) := by
    intro X Y t
    have h2 : (toDoubleTensor X Y).hom ≫ (toDouble k G).map (β_ X Y).hom =
        (β_ ((toDouble k G).obj X) ((toDouble k G).obj Y)).hom ≫ (toDoubleTensor Y X).hom :=
      Functor.LaxBraided.braided (F := toDouble k G) X Y
    have h3 := congrArg (fun m => m.hom (tensorEquiv k _ _ t)) h2
    have h4 := h3.symm.trans (map_braiding_homog X Y t)
    have h5 := congrArg (toDoubleTensor Y X).inv.hom h4
    have h6 : ∀ s, (toDoubleTensor Y X).inv.hom ((toDoubleTensor Y X).hom.hom s) = s := fun s =>
      congrArg (fun m => m.hom s) (toDoubleTensor Y X).hom_inv_id
    exact (h6 _).symm.trans (h5.trans (h6 _))
  have := toDouble_essSurj k G
  let a := (toDouble k G).objObjPreimageIso M
  let b := (toDouble k G).objObjPreimageIso N
  have ha : ∀ m : M, a.hom.hom (a.inv.hom m) = m := fun m =>
    congrArg (fun f => f.hom m) a.inv_hom_id
  have hb : ∀ n : N, b.hom.hom (b.inv.hom n) = n := fun n =>
    congrArg (fun f => f.hom n) b.inv_hom_id
  have key : ∀ m n, (β_ M N).hom.hom (tensorEquiv k M N (m ⊗ₜ[k] n)) =
      tensorEquiv k N M (rBraiding M N (m ⊗ₜ[k] n)) := fun m n => by
    have h2 := congrArg (fun f => f.hom (tensorEquiv k _ _ (a.inv.hom m ⊗ₜ[k] b.inv.hom n)))
      (BraidedCategory.braiding_naturality a.hom b.hom)
    have h3 : (β_ M N).hom.hom (tensorEquiv k M N (a.hom.hom (a.inv.hom m) ⊗ₜ[k]
        b.hom.hom (b.inv.hom n))) = (tensorMap k b.hom a.hom).hom
          ((β_ ((toDouble k G).obj _) ((toDouble k G).obj _)).hom.hom
            (tensorEquiv k _ _ (a.inv.hom m ⊗ₜ[k] b.inv.hom n))) := h2
    rw [h1] at h3
    have h4 := rBraiding_natural a.hom b.hom (a.inv.hom m) (b.inv.hom n)
    rw [ha, hb] at h3 h4
    rw [h4]
    exact h3
  exact LinearMap.congr_fun (TensorProduct.ext' (g := (β_ M N).hom.hom.restrictScalars k ∘ₗ
    (tensorEquiv k M N).toLinearMap) (h := (tensorEquiv k N M).toLinearMap ∘ₗ rBraiding M N) key) t

end Monoidal

/-! ## 6. The group `ℤ/2` -/

section Two

open SKEFTHawking.CenterFunctorZ2 SKEFTHawking.CenterFunctorZ2Equiv
  SKEFTHawking.SymTFT.CenterBraidSquare

variable {k : Type} [CommRing k]

private theorem braiding_tm (X Y : VecG_Cat k G2) {i j n : Additive G2} (h : i + j = n)
    (h' : j + i = n) (x : X i) (y : Y j) :
    ((β_ X Y).hom n).hom (tm h x y) = tm h' y x := by
  rw [vecG_braiding_hom_apply]
  exact congrArg (fun m : X i ⊗ Y j ⟶ GradedObject.Monoidal.tensorObj Y X n =>
    m.hom (x ⊗ₜ[k] y)) (GradedObject.Monoidal.ι_tensorObjDesc (X₁ := X) (X₂ := Y) _ i j h)

/-- **For `ℤ/2` the action of this file is the involution `braidAction`** of
`CenterBraidSquare.lean`. -/
theorem braidAction_eq (X : Center (VecG_Cat k G2)) (n : Additive G2) (x : X.1 n) :
    (braidAction k X n).hom x = (centerAction X).act (g := aAdd) (add_comm _ _) x := by
  have h : braidAction k X = fun n => ModuleCat.ofHom
      ((centerAction X).act (g := aAdd) (i := n) (add_comm _ _)) := by
    refine braidAction_unique k X _ (graded_ext fun i j n hn x w => ?_)
    have hj : ∀ j : Additive G2, j = aAdd ∨ j = eAdd := by decide
    rcases hj j with rfl | rfl
    · rw [comp_hom, whiskerRight_tm]
      refine Eq.trans ?_ (braiding_tm X.1 _ hn ((add_comm _ _).trans hn) _ w).symm
      have h1 := halfBraiding_tm X (lineGraded k aAdd) (add_comm aAdd i)
        ((add_comm _ _).trans hn) hn w ((centerAction X).act (g := aAdd) (add_comm _ _) x)
      have h2 : (centerAction X).act (g := aAdd) (add_comm aAdd i)
          ((centerAction X).act (g := aAdd) (add_comm aAdd i) x) = x := by
        rw [(centerAction X).act_add _ _ (add_comm _ _),
          (centerAction X).act_congr (by decide : aAdd + aAdd = 0) _ (add_comm _ _),
          (centerAction X).act_zero]
      rwa [h2] at h1
    · have : Subsingleton (lineGraded k aAdd eAdd) := by
        change Subsingleton (ModuleCat.of k PUnit)
        infer_instance
      rw [Subsingleton.elim w 0, map_zero, map_zero, map_zero]
  rw [h]
  rfl

/-- **The action of the generator of `ℤ/2` on a tensor product is the tensor product of the
actions.** -/
theorem braidAction_tensor (X Y : Center (VecG_Cat k G2)) :
    braidAction k (X ⊗ Y) = (braidAction k X ⊗ₘ braidAction k Y : X.1 ⊗ Y.1 ⟶ X.1 ⊗ Y.1) :=
  graded_ext fun i j n h x y => by
    have h1 := tensorHom_tm (braidAction k X) (braidAction k Y) h x y
    rw [braidAction_eq X, braidAction_eq Y] at h1
    exact (braidAction_eq (X ⊗ Y) n _).trans
      ((centerAction_tensor X Y _ _ _ h h x y).trans h1.symm)

end Two

end SKEFTHawking.SymTFT.GradedCenterTensor
