import Mathlib.CategoryTheory.Abelian.Ext
import SKEFTHawking.A1ModuleCat
import SKEFTHawking.A1Exactness
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Derived Ext over the opposite of A(1) in degrees 0 to 4

For the trivial right `A(1)`-module `F₂`, Mathlib's derived-category `Abelian.Ext` of the module
with itself has dimension `1, 2, 2, 2, 3` over `F₂` in homological degrees `0, 1, 2, 3, 4`
(`derived_ext_low_degrees_finrank`). These are the ranks of the free modules `P₀ … P₄` of the
certified minimal resolution, and they agree with the dimensions of the cohomology of the `Hom`
complex proved in `A1ExtSubstantive`.

**Method.** Dimension shifting through the syzygies of the resolution. Exactness
(`A1Exactness.resolution_is_exact`) gives short exact sequences `0 → Kₖ → Pₖ → Kₖ₋₁ → 0` with
`Pₖ` projective, so `Extⁿ(F₂, F₂) ≅ Ext¹(Kₙ₋₂, F₂)`. Minimality (the unit rows of each differential
vanish) makes every map `Pₖ → F₂` vanish on `Kₖ`, which identifies `Ext¹(Kₙ₋₂, F₂)` with
`Hom(Kₙ₋₁, F₂)` and then with `Hom(Pₙ, F₂)`, of dimension `rank Pₙ`.

**What is covered.** Ungraded `Ext` in the category of left modules over the opposite algebra
(that is, right `A(1)`-modules): one total dimension per homological degree. There is no internal
grading, so no stems, and no product structure. Degree 5 is `a1op_derived_ext_five_finrank` in
`A1ExtFiveDerived`, by the same route with the sixth differential; that module states its result
for its own copy of the trivial module, which is definitionally the one used here.

The general lemmas below restate, in reusable form, steps that `A1ExtFiveDerived` keeps private.
-/

namespace SKEFTHawking.A1.Derived

open CategoryTheory CategoryTheory.Abelian SKEFTHawking.A1

local instance : HasExt.{0} (ModuleCat.{0} A1op) := hasExt_of_enoughProjectives _

/-! ## The trivial module -/

/-- The augmentation of the opposite algebra. -/
def augRing : A1op →+* F2 where
  toFun a := aug a.unop
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp
  map_mul' a b := by simp [MulOpposite.unop_mul, mul_comm]

local instance : Module A1op F2 := Module.compHom F2 augRing

local instance : SMulCommClass A1op F2 F2 where
  smul_comm a c x := by
    change augRing a * (c * x) = c * (augRing a * x)
    ring

/-- The trivial right `A(1)`-module `F₂`, as a left module over the opposite algebra. -/
abbrev trivialModule : ModuleCat.{0} A1op := ModuleCat.of A1op F2

/-- The augmentation `P₀ → F₂` as a module map. -/
def augLin : (Fin 1 → A1op) →ₗ[A1op] F2 :=
  { toFun := fun f => augRing (f 0)
    map_add' := by simp
    map_smul' := by
      intro a f
      change augRing (a * f 0) = augRing a * augRing (f 0)
      exact augRing.map_mul _ _ }

theorem augLin_surjective : Function.Surjective augLin := by
  intro y
  refine ⟨fun _ => algebraMap F2 A1op y, ?_⟩
  change aug ((algebraMap F2 A1op y).unop) = y
  exact aug.commutes y

/-! ## Dimension shifting along a projective presentation -/

/-- For a short exact sequence with projective middle term, the connecting map is bijective on
`Ext` in positive degrees. -/
theorem extShift_bijective {S : ShortComplex (ModuleCat.{0} A1op)}
    (hS : S.ShortExact) [Projective S.X₂] (Y : ModuleCat.{0} A1op) (n : Nat) :
    Function.Bijective (hS.extClass.precompOfLinear F2 Y
      (show 1 + (n + 1) = n + 2 by omega)) := by
  let L := hS.extClass.precompOfLinear F2 Y (show 1 + (n + 1) = n + 2 by omega)
  have hn : 1 + (n + 1) = n + 2 := by omega
  change Function.Bijective L
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS Y x hn
      (LinearMap.mem_ker.mp hx)
    rw [← hy, Ext.eq_zero_of_projective y, Ext.comp_zero]
  · exact fun y => Ext.contravariant_sequence_exact₃ hS Y y
      (Ext.eq_zero_of_projective _) hn

/-- Dimension shifting: `Extⁿ⁺¹(X₁, Y) ≅ Extⁿ⁺²(X₃, Y)`, linearly over `F₂`. -/
noncomputable def extShift {S : ShortComplex (ModuleCat.{0} A1op)}
    (hS : S.ShortExact) [Projective S.X₂] (Y : ModuleCat.{0} A1op) (n : Nat) :
    Ext S.X₁ Y (n + 1) ≃ₗ[F2] Ext S.X₃ Y (n + 2) :=
  LinearEquiv.ofBijective (hS.extClass.precompOfLinear F2 Y (by omega))
    (extShift_bijective hS Y n)

theorem extFirst_bijective {S : ShortComplex (ModuleCat.{0} A1op)}
    (hS : S.ShortExact) [Projective S.X₂] (Y : ModuleCat.{0} A1op)
    (hvanish : ∀ f : S.X₂ ⟶ Y, S.f ≫ f = 0) :
    Function.Bijective (hS.extClass.precompOfLinear F2 Y (show 1 + 0 = 1 by decide)) := by
  let L := hS.extClass.precompOfLinear F2 Y (show 1 + 0 = 1 by decide)
  change Function.Bijective L
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS Y x (show 1 + 0 = 1 by decide)
      (LinearMap.mem_ker.mp hx)
    rw [← hy, ← Ext.mk₀_linearEquiv₀_apply (R := F2) y, Ext.mk₀_comp_mk₀,
      hvanish, Ext.mk₀_zero]
  · exact fun y => Ext.contravariant_sequence_exact₃ hS Y y
      (Ext.eq_zero_of_projective _) (show 1 + 0 = 1 by decide)

/-- When every map from the projective middle term vanishes on the kernel, the first `Ext` of the
cokernel is the space of maps out of the kernel. -/
noncomputable def extFirst {S : ShortComplex (ModuleCat.{0} A1op)}
    (hS : S.ShortExact) [Projective S.X₂] (Y : ModuleCat.{0} A1op)
    (hvanish : ∀ f : S.X₂ ⟶ Y, S.f ≫ f = 0) :
    (S.X₁ ⟶ Y) ≃ₗ[F2] Ext S.X₃ Y 1 :=
  (Ext.linearEquiv₀ (R := F2)).symm.trans
    (LinearEquiv.ofBijective _ (extFirst_bijective hS Y hvanish))

/-! ## Short exact sequences of syzygies -/

section Sequences

variable {M N W : Type} [AddCommGroup M] [Module A1op M] [AddCommGroup N] [Module A1op N]
  [AddCommGroup W] [Module A1op W]

/-- A map with image the kernel of the next one, corestricted to that kernel. -/
def mapToKernel (f : M →ₗ[A1op] N) (g : N →ₗ[A1op] W)
    (h : LinearMap.range f = LinearMap.ker g) : M →ₗ[A1op] LinearMap.ker g :=
  f.codRestrict _ fun x => h ▸ LinearMap.mem_range_self f x

theorem mapToKernel_surjective (f : M →ₗ[A1op] N) (g : N →ₗ[A1op] W)
    (h : LinearMap.range f = LinearMap.ker g) : Function.Surjective (mapToKernel f g h) := by
  intro x
  have hy : (x : N) ∈ LinearMap.range f := h.symm ▸ x.property
  obtain ⟨y, hy⟩ := hy
  exact ⟨y, Subtype.ext hy⟩

theorem mapToKernel_ker (f : M →ₗ[A1op] N) (g : N →ₗ[A1op] W)
    (h : LinearMap.range f = LinearMap.ker g) : LinearMap.ker (mapToKernel f g h) = LinearMap.ker f :=
  LinearMap.ker_codRestrict _ _ _

theorem mem_ker_of_mem_ker_mapToKernel (f : M →ₗ[A1op] N) (g : N →ₗ[A1op] W)
    (h : LinearMap.range f = LinearMap.ker g) {x : M}
    (hx : x ∈ LinearMap.ker (mapToKernel f g h)) : x ∈ LinearMap.ker f := by
  rw [mapToKernel_ker] at hx
  exact hx

/-- The sequence `ker f → M → ker g` for an exact pair `f, g`. -/
def syzygySequence (f : M →ₗ[A1op] N) (g : N →ₗ[A1op] W)
    (h : LinearMap.range f = LinearMap.ker g) : ShortComplex (ModuleCat.{0} A1op) := by
  let i : ModuleCat.of A1op (LinearMap.ker f) ⟶ ModuleCat.of A1op M :=
    ModuleCat.ofHom (LinearMap.ker f).subtype
  let q : ModuleCat.of A1op M ⟶ ModuleCat.of A1op (LinearMap.ker g) :=
    ModuleCat.ofHom (mapToKernel f g h)
  refine ShortComplex.mk i q ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext x.property

theorem syzygySequence_shortExact (f : M →ₗ[A1op] N) (g : N →ₗ[A1op] W)
    (h : LinearMap.range f = LinearMap.ker g) : (syzygySequence f g h).ShortExact := by
  let S := syzygySequence f g h
  have : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr Subtype.val_injective
  have : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr (mapToKernel_surjective f g h)
  have hex : Function.Exact S.f.hom S.g.hom := by
    change Function.Exact (LinearMap.ker f).subtype (mapToKernel f g h)
    rw [LinearMap.exact_iff, mapToKernel, LinearMap.ker_codRestrict, Submodule.range_subtype]
  exact ⟨ShortComplex.exact_of_f_is_kernel S
    (ModuleCat.isLimitKernelFork S.f S.g hex Subtype.val_injective)⟩

/-- The sequence `ker p → M → N` for a surjection `p`. -/
def kernelSequence (p : M →ₗ[A1op] N) : ShortComplex (ModuleCat.{0} A1op) := by
  let i : ModuleCat.of A1op (LinearMap.ker p) ⟶ ModuleCat.of A1op M :=
    ModuleCat.ofHom (LinearMap.ker p).subtype
  let q : ModuleCat.of A1op M ⟶ ModuleCat.of A1op N := ModuleCat.ofHom p
  refine ShortComplex.mk i q ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact x.property

theorem kernelSequence_shortExact (p : M →ₗ[A1op] N) (hp : Function.Surjective p) :
    (kernelSequence p).ShortExact := by
  let S := kernelSequence p
  have : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr hp
  have : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr Subtype.val_injective
  have hex : Function.Exact S.f.hom S.g.hom := by
    change Function.Exact (LinearMap.ker p).subtype p
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  exact ⟨ShortComplex.exact_of_f_is_kernel S
    (ModuleCat.isLimitKernelFork S.f S.g hex Subtype.val_injective)⟩

end Sequences

/-- Precomposition with a surjection is a bijection on maps to `F₂` when every map to `F₂` factors
through it as a function. -/
theorem precomp_bijective {M N : Type} [AddCommGroup M] [Module A1op M] [AddCommMonoid N]
    [Module A1op N] (p : M →ₗ[A1op] N) (hp : Function.Surjective p)
    (hfac : ∀ (f : M →ₗ[A1op] F2) (z x : M), p z = p x → f z = f x) :
    Function.Bijective (LinearMap.lcomp F2 F2 p) := by
  constructor
  · intro f g hfg
    ext y
    obtain ⟨x, rfl⟩ := hp y
    exact LinearMap.congr_fun hfg x
  · intro f
    let lift : N → F2 := fun y => f (Classical.choose (hp y))
    have hlift (x : M) : lift (p x) = f x :=
      hfac f _ _ (Classical.choose_spec (hp (p x)))
    let descend : N →ₗ[A1op] F2 :=
      { toFun := lift
        map_add' := by
          intro y₁ y₂
          obtain ⟨x₁, rfl⟩ := hp y₁
          obtain ⟨x₂, rfl⟩ := hp y₂
          rw [← p.map_add, hlift, hlift, hlift, f.map_add]
        map_smul' := by
          intro a y
          obtain ⟨x, rfl⟩ := hp y
          rw [← p.map_smul, hlift, hlift, f.map_smul]
          rfl }
    refine ⟨descend, ?_⟩
    rw [LinearMap.lcomp_apply']
    apply LinearMap.ext
    intro x
    change lift (p x) = f x
    exact hlift x

/-- Maps to `F₂` out of the target of such a surjection are the maps out of its source. -/
noncomputable def precompEquiv {M N : Type} [AddCommGroup M] [Module A1op M] [AddCommMonoid N]
    [Module A1op N] (p : M →ₗ[A1op] N) (hp : Function.Surjective p)
    (hfac : ∀ (f : M →ₗ[A1op] F2) (z x : M), p z = p x → f z = f x) :
    (N →ₗ[A1op] F2) ≃ₗ[F2] (M →ₗ[A1op] F2) :=
  LinearEquiv.ofBijective _ (precomp_bijective p hp hfac)

/-- A map that kills a submodule takes equal values on elements with difference in it. -/
theorem eq_of_sub_mem_of_kills {M : Type} [AddCommGroup M] [Module A1op M]
    (K : Submodule A1op M) (φ : M →ₗ[A1op] F2) (hφ : ∀ x ∈ K, φ x = 0) {z x : M}
    (h : z - x ∈ K) : φ z = φ x := by
  have := hφ _ h
  rwa [map_sub, sub_eq_zero] at this

/-! ## Minimality: maps from a free module to `F₂` kill the image of a differential -/

theorem freeHom_kills_augmentation_kernel {r : Nat}
    (f : (Fin r → A1op) →ₗ[A1op] F2) (x : Fin r → A1op)
    (hx : ∀ i, augRing (x i) = 0) : f x = 0 := by
  have hsum : x = ∑ i, x i • Pi.single i (1 : A1op) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      simp [hne]
    · simp
  rw [hsum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  change augRing (x i) * f (Pi.single i 1) = 0
  simp [hx i]

theorem coordinate_at_unit {r : Nat} (x : Fin r → A1op) (i : Fin r) :
    augRing (x i) = coordEquiv r x ⟨i.val * 8, by omega⟩ := by
  have he := coordEquiv_apply r x i (0 : Idx)
  have hi : finProdFinEquiv (i, (0 : Idx)) = ⟨i.val * 8, by omega⟩ := by
    apply Fin.ext
    rw [finProdFinEquiv_val]
    simp [Nat.mul_comm]
  rw [hi] at he
  exact he.symm

/-- If the unit rows of a matrix vanish, the module map it defines lands in the augmentation
kernel of every coordinate. -/
theorem ofMatrixF2_augmentation_zero {r s : Nat}
    (A : Matrix (Fin (s * 8)) (Fin (r * 8)) F2)
    (hA : ∀ (i : Fin s) (j : Fin (r * 8)), A ⟨i.val * 8, by omega⟩ j = 0)
    (x : Fin r → A1op) (i : Fin s) : augRing (ofMatrixF2 A x i) = 0 := by
  rw [coordinate_at_unit, ofMatrixF2_apply, LinearEquiv.apply_symm_apply, Matrix.mulVec, dotProduct]
  simp [hA]

/-- A map from a free module to `F₂` kills the image of a minimal differential. -/
theorem hom_kills_range_ofMatrix {r s : Nat}
    (A : Matrix (Fin (s * 8)) (Fin (r * 8)) F2) (hlin)
    (hA : ∀ (i : Fin s) (j : Fin (r * 8)), A ⟨i.val * 8, by omega⟩ j = 0)
    (f : (Fin s → A1op) →ₗ[A1op] F2) (x : Fin s → A1op)
    (hx : x ∈ LinearMap.range (ofMatrix A hlin)) : f x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  exact freeHom_kills_augmentation_kernel f _ (ofMatrixF2_augmentation_zero A hA y)

theorem d2_unit_rows_zero : ∀ (i : Fin 2) (j : Fin 16), d2 ⟨i.val * 8, by omega⟩ j = 0 := by
  decide +kernel

theorem d3_unit_rows_zero : ∀ (i : Fin 2) (j : Fin 16), d3 ⟨i.val * 8, by omega⟩ j = 0 := by
  decide +kernel

theorem d4_unit_rows_zero : ∀ (i : Fin 2) (j : Fin 24), d4 ⟨i.val * 8, by omega⟩ j = 0 := by
  decide +kernel

theorem d5_unit_rows_zero : ∀ (i : Fin 3) (j : Fin 32), d5 ⟨i.val * 8, by omega⟩ j = 0 := by
  decide +kernel

/-! ## Exactness of the resolution as module maps -/

theorem ofMatrix_exact {r s t : Nat}
    (a : Matrix (Fin (t * 8)) (Fin (s * 8)) F2)
    (b : Matrix (Fin (s * 8)) (Fin (r * 8)) F2) (ha) (hb)
    (h : LinearMap.range b.mulVecLin = LinearMap.ker a.mulVecLin) :
    LinearMap.range (ofMatrix b hb) = LinearMap.ker (ofMatrix a ha) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply (coordEquiv t).injective
    have hby : b.mulVecLin (coordEquiv r y) ∈ LinearMap.ker a.mulVecLin :=
      h ▸ LinearMap.mem_range_self _ _
    have hab := LinearMap.mem_ker.mp hby
    change coordEquiv t (ofMatrixF2 a (ofMatrixF2 b y)) = coordEquiv t 0
    rw [ofMatrixF2_apply, LinearEquiv.apply_symm_apply, ofMatrixF2_apply,
      LinearEquiv.apply_symm_apply, map_zero]
    exact hab
  · intro hx
    have hx0 := congrArg (coordEquiv t) (LinearMap.mem_ker.mp hx)
    change coordEquiv t (ofMatrixF2 a x) = coordEquiv t 0 at hx0
    rw [ofMatrixF2_apply, LinearEquiv.apply_symm_apply, map_zero] at hx0
    have hx' : coordEquiv s x ∈ LinearMap.range b.mulVecLin := h.symm ▸ LinearMap.mem_ker.mpr hx0
    obtain ⟨y, hy⟩ := hx'
    refine ⟨(coordEquiv r).symm y, (coordEquiv s).injective ?_⟩
    change coordEquiv s (ofMatrixF2 b ((coordEquiv r).symm y)) = coordEquiv s x
    rw [ofMatrixF2_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hy

theorem augLin_coordinate (x : Fin 1 → A1op) :
    augLin x = (epsM.mulVec (coordEquiv 1 x)) 0 := by
  have hi : (finProdFinEquiv ((0 : Fin 1), (0 : Idx))).val = 0 := rfl
  have he := coordEquiv_apply 1 x (0 : Fin 1) (0 : Idx)
  rw [show finProdFinEquiv ((0 : Fin 1), (0 : Idx)) = 0 from Fin.ext hi] at he
  change aug ((x 0).unop) = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
  · rw [show epsM 0 0 = 1 from rfl, one_mul]
    exact he.symm
  · intro i _ hne
    simp [epsM, hne]
  · simp

theorem range_D1_eq_ker_augLin : LinearMap.range D1 = LinearMap.ker augLin := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [augLin_coordinate]
    change epsM.mulVec (coordEquiv 1 (ofMatrixF2 d1 w)) 0 = 0
    rw [ofMatrixF2_apply, LinearEquiv.apply_symm_apply]
    have h := LinearMap.mem_ker.mp
      (exact_at_P0.symm ▸ LinearMap.mem_range_self d1.mulVecLin (coordEquiv 2 w))
    exact congrFun h 0
  · intro hv
    have hv0 := LinearMap.mem_ker.mp hv
    rw [augLin_coordinate] at hv0
    have hz : epsM.mulVecLin (coordEquiv 1 v) = 0 := by
      funext i
      fin_cases i
      exact hv0
    have hr : coordEquiv 1 v ∈ LinearMap.range d1.mulVecLin :=
      exact_at_P0 ▸ LinearMap.mem_ker.mpr hz
    obtain ⟨w, hw⟩ := hr
    refine ⟨(coordEquiv 2).symm w, (coordEquiv 1).injective ?_⟩
    change coordEquiv 1 (ofMatrixF2 d1 ((coordEquiv 2).symm w)) = coordEquiv 1 v
    rw [ofMatrixF2_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hw

theorem range_D2_eq_ker_D1 : LinearMap.range D2 = LinearMap.ker D1 :=
  ofMatrix_exact (r := 2) (s := 2) (t := 1) d1 d2
    (fun b => by rw [d1_a1_linear b, blockR_eight b]) d2_a1_linear exact_at_P1.symm

theorem range_D3_eq_ker_D2 : LinearMap.range D3 = LinearMap.ker D2 :=
  ofMatrix_exact (r := 2) (s := 2) (t := 2) d2 d3 d2_a1_linear d3_a1_linear exact_at_P2.symm

theorem range_D4_eq_ker_D3 : LinearMap.range D4 = LinearMap.ker D3 :=
  ofMatrix_exact (r := 3) (s := 2) (t := 2) d3 d4 d3_a1_linear d4_a1_linear exact_at_P3.symm

theorem range_D5_eq_ker_D4 : LinearMap.range D5 = LinearMap.ker D4 :=
  ofMatrix_exact (r := 4) (s := 3) (t := 2) d4 d5 d4_a1_linear d5_a1_linear exact_at_P4.symm

/-! ## Maps from a free module kill its syzygy -/

theorem hom_P0_kills_ker_augLin (f : (Fin 1 → A1op) →ₗ[A1op] F2) (x : Fin 1 → A1op)
    (hx : x ∈ LinearMap.ker augLin) : f x = 0 := by
  apply freeHom_kills_augmentation_kernel
  intro i
  fin_cases i
  exact LinearMap.mem_ker.mp hx

theorem hom_P1_kills_ker_D1 (f : (Fin 2 → A1op) →ₗ[A1op] F2) (x : Fin 2 → A1op)
    (hx : x ∈ LinearMap.ker D1) : f x = 0 :=
  hom_kills_range_ofMatrix (r := 2) (s := 2) d2 d2_a1_linear d2_unit_rows_zero f x
    (range_D2_eq_ker_D1 ▸ hx)

theorem hom_P2_kills_ker_D2 (f : (Fin 2 → A1op) →ₗ[A1op] F2) (x : Fin 2 → A1op)
    (hx : x ∈ LinearMap.ker D2) : f x = 0 :=
  hom_kills_range_ofMatrix (r := 2) (s := 2) d3 d3_a1_linear d3_unit_rows_zero f x
    (range_D3_eq_ker_D2 ▸ hx)

theorem hom_P3_kills_ker_D3 (f : (Fin 2 → A1op) →ₗ[A1op] F2) (x : Fin 2 → A1op)
    (hx : x ∈ LinearMap.ker D3) : f x = 0 :=
  hom_kills_range_ofMatrix (r := 3) (s := 2) d4 d4_a1_linear d4_unit_rows_zero f x
    (range_D4_eq_ker_D3 ▸ hx)

theorem hom_P4_kills_ker_D4 (f : (Fin 3 → A1op) →ₗ[A1op] F2) (x : Fin 3 → A1op)
    (hx : x ∈ LinearMap.ker D4) : f x = 0 :=
  hom_kills_range_ofMatrix (r := 4) (s := 3) d5 d5_a1_linear d5_unit_rows_zero f x
    (range_D5_eq_ker_D4 ▸ hx)

/-! ## The identifications -/

/-- `Hom(ker g, F₂) ≅ Hom(M, F₂)` for an exact pair `f, g` out of a module `M` all of whose maps
to `F₂` kill `ker f`. -/
noncomputable def homSyzygyEquiv {M N W : Type} [AddCommGroup M] [Module A1op M]
    [AddCommGroup N] [Module A1op N] [AddCommGroup W] [Module A1op W]
    (f : M →ₗ[A1op] N) (g : N →ₗ[A1op] W) (h : LinearMap.range f = LinearMap.ker g)
    (hkill : ∀ (φ : M →ₗ[A1op] F2) (x : M), x ∈ LinearMap.ker f → φ x = 0) :
    (LinearMap.ker g →ₗ[A1op] F2) ≃ₗ[F2] (M →ₗ[A1op] F2) := by
  refine precompEquiv (mapToKernel f g h) (mapToKernel_surjective f g h) ?_
  intro φ z x hzx
  refine eq_of_sub_mem_of_kills (LinearMap.ker f) φ (hkill φ) ?_
  have h' : f z = f x := congrArg Subtype.val hzx
  rw [LinearMap.mem_ker, map_sub, h', sub_self]

/-- `Ext¹(ker g, F₂) ≅ Hom(ker f, F₂)` for an exact pair `f, g` out of a free module all of whose
maps to `F₂` kill `ker f`. -/
noncomputable def extFirstSyzygy {r : Nat} {N W : Type} [AddCommGroup N] [Module A1op N]
    [AddCommGroup W] [Module A1op W]
    (f : (Fin r → A1op) →ₗ[A1op] N) (g : N →ₗ[A1op] W) (h : LinearMap.range f = LinearMap.ker g)
    (hkill : ∀ (φ : (Fin r → A1op) →ₗ[A1op] F2) (x : Fin r → A1op),
      x ∈ LinearMap.ker f → φ x = 0) :
    (ModuleCat.of A1op (LinearMap.ker f) ⟶ trivialModule) ≃ₗ[F2]
      Ext (ModuleCat.of A1op (LinearMap.ker g)) trivialModule 1 := by
  letI : Projective (syzygySequence f g h).X₂ := (inferInstance : Projective (P r))
  apply extFirst (syzygySequence_shortExact f g h) trivialModule
  intro φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (x : LinearMap.ker f)
  exact hkill φ.hom x.1 x.2

/-- Dimension shifting along `ker f → Pᵣ → ker g`. -/
noncomputable def syzygyShift {r : Nat} {N W : Type} [AddCommGroup N] [Module A1op N]
    [AddCommGroup W] [Module A1op W]
    (f : (Fin r → A1op) →ₗ[A1op] N) (g : N →ₗ[A1op] W) (h : LinearMap.range f = LinearMap.ker g)
    (n : Nat) :
    Ext (ModuleCat.of A1op (LinearMap.ker f)) trivialModule (n + 1) ≃ₗ[F2]
      Ext (ModuleCat.of A1op (LinearMap.ker g)) trivialModule (n + 2) := by
  letI : Projective (syzygySequence f g h).X₂ := (inferInstance : Projective (P r))
  exact extShift (syzygySequence_shortExact f g h) trivialModule n

/-- Dimension shifting along `ker ε → P₀ → F₂`. -/
noncomputable def augShift (n : Nat) :
    Ext (ModuleCat.of A1op (LinearMap.ker augLin)) trivialModule (n + 1) ≃ₗ[F2]
      Ext trivialModule trivialModule (n + 2) := by
  letI : Projective (kernelSequence augLin).X₂ := (inferInstance : Projective (P 1))
  exact extShift (kernelSequence_shortExact augLin augLin_surjective) trivialModule n

/-- `Ext¹(F₂, F₂) ≅ Hom(ker ε, F₂)`. -/
noncomputable def augFirst :
    (ModuleCat.of A1op (LinearMap.ker augLin) ⟶ trivialModule) ≃ₗ[F2]
      Ext trivialModule trivialModule 1 := by
  letI : Projective (kernelSequence augLin).X₂ := (inferInstance : Projective (P 1))
  apply extFirst (kernelSequence_shortExact augLin augLin_surjective) trivialModule
  intro φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (x : LinearMap.ker augLin)
  exact hom_P0_kills_ker_augLin φ.hom x.1 x.2

/-! ## The dimensions -/

/-- **`dim Ext⁰(F₂, F₂) = 1`.** Mathlib's derived `Ext` of the trivial module over the opposite of
`A(1)`: ungraded, total dimension in this homological degree, no internal grading, no products. -/
theorem derived_ext_zero_finrank :
    Module.finrank F2 (Ext trivialModule trivialModule 0) = 1 := by
  have e₁ : (trivialModule ⟶ trivialModule) ≃ₗ[F2] (F2 →ₗ[A1op] F2) := ModuleCat.homLinearEquiv
  let h : Ext trivialModule trivialModule 0 ≃ₗ[F2] ((Fin 1 → A1op) →ₗ[A1op] F2) :=
    (Ext.linearEquiv₀ (R := F2)).trans (e₁.trans
      (precompEquiv augLin augLin_surjective fun φ z x hzx =>
        eq_of_sub_mem_of_kills (LinearMap.ker augLin) φ (hom_P0_kills_ker_augLin φ)
          (by rw [LinearMap.mem_ker, map_sub, hzx, sub_self])))
  exact h.finrank_eq.trans (finrank_hom_free 1)

/-- **`dim Ext¹(F₂, F₂) = 2`.** Mathlib's derived `Ext` of the trivial module over the opposite of
`A(1)`: ungraded, total dimension in this homological degree, no internal grading, no products. -/
theorem derived_ext_one_finrank :
    Module.finrank F2 (Ext trivialModule trivialModule 1) = 2 := by
  let h := augFirst.symm.trans (ModuleCat.homLinearEquiv.trans
    (homSyzygyEquiv D1 augLin range_D1_eq_ker_augLin hom_P1_kills_ker_D1))
  exact h.finrank_eq.trans (finrank_hom_free 2)

/-- **`dim Ext²(F₂, F₂) = 2`.** Mathlib's derived `Ext` of the trivial module over the opposite of
`A(1)`: ungraded, total dimension in this homological degree, no internal grading, no products. -/
theorem derived_ext_two_finrank :
    Module.finrank F2 (Ext trivialModule trivialModule 2) = 2 := by
  let h := (augShift 0).symm.trans
    ((extFirstSyzygy D1 augLin range_D1_eq_ker_augLin hom_P1_kills_ker_D1).symm.trans
      (ModuleCat.homLinearEquiv.trans
        (homSyzygyEquiv D2 D1 range_D2_eq_ker_D1 hom_P2_kills_ker_D2)))
  exact h.finrank_eq.trans (finrank_hom_free 2)

/-- **`dim Ext³(F₂, F₂) = 2`.** Mathlib's derived `Ext` of the trivial module over the opposite of
`A(1)`: ungraded, total dimension in this homological degree, no internal grading, no products. -/
theorem derived_ext_three_finrank :
    Module.finrank F2 (Ext trivialModule trivialModule 3) = 2 := by
  let h := (augShift 1).symm.trans
    ((syzygyShift D1 augLin range_D1_eq_ker_augLin 0).symm.trans
      ((extFirstSyzygy D2 D1 range_D2_eq_ker_D1 hom_P2_kills_ker_D2).symm.trans
        (ModuleCat.homLinearEquiv.trans
          (homSyzygyEquiv D3 D2 range_D3_eq_ker_D2 hom_P3_kills_ker_D3))))
  exact h.finrank_eq.trans (finrank_hom_free 2)

/-- **`dim Ext⁴(F₂, F₂) = 3`.** Mathlib's derived `Ext` of the trivial module over the opposite of
`A(1)`: ungraded, total dimension in this homological degree, no internal grading, no products. -/
theorem derived_ext_four_finrank :
    Module.finrank F2 (Ext trivialModule trivialModule 4) = 3 := by
  let h := (augShift 2).symm.trans
    ((syzygyShift D1 augLin range_D1_eq_ker_augLin 1).symm.trans
      ((syzygyShift D2 D1 range_D2_eq_ker_D1 0).symm.trans
        ((extFirstSyzygy D3 D2 range_D3_eq_ker_D2 hom_P3_kills_ker_D3).symm.trans
          (ModuleCat.homLinearEquiv.trans
            (homSyzygyEquiv D4 D3 range_D4_eq_ker_D3 hom_P4_kills_ker_D4)))))
  exact h.finrank_eq.trans (finrank_hom_free 3)

/-- **Derived `Ext` of the trivial right `A(1)`-module with itself has dimensions `1, 2, 2, 2, 3`
in degrees `0` to `4`.** Ungraded `Ext` over the opposite algebra: total dimension per homological
degree, with no internal grading and no products. -/
theorem derived_ext_low_degrees_finrank :
    Module.finrank F2 (Ext trivialModule trivialModule 0) = 1
    ∧ Module.finrank F2 (Ext trivialModule trivialModule 1) = 2
    ∧ Module.finrank F2 (Ext trivialModule trivialModule 2) = 2
    ∧ Module.finrank F2 (Ext trivialModule trivialModule 3) = 2
    ∧ Module.finrank F2 (Ext trivialModule trivialModule 4) = 3 :=
  ⟨derived_ext_zero_finrank, derived_ext_one_finrank, derived_ext_two_finrank,
    derived_ext_three_finrank, derived_ext_four_finrank⟩

end SKEFTHawking.A1.Derived
