import Mathlib.CategoryTheory.Abelian.Ext
import SKEFTHawking.A1ModuleCat
import Mathlib.LinearAlgebra.Matrix.Rank
import SKEFTHawking.A1Exactness
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Degree-five derived Ext over the opposite of A(1)

The sixth differential has four free right A(1)-generators. Finite matrix
certificates give exactness at the fifth free module and certify that deleting
any one of the four generator blocks lowers the rank.

Four projective short exact sequences reduce degree-five Ext to the first Ext
of the fourth syzygy. The augmentation and exactness certificates identify
that first Ext with the four-dimensional space of maps from the fifth free
module to the trivial module. The result uses Mathlib's derived-category Ext
over the category of left modules over the opposite algebra.
-/

namespace SKEFTHawking.A1
open Matrix
open scoped BigOperators

/-! ## The degree-six differential -/

/-- The four Milnor-coordinate supports of the degree-six generators in P₅. -/
private def degreeSixGeneratorBits : Fin 4 → Nat := ![0x2, 0x240, 0x24000, 0x4080000]

/-- Each block column contains the right translates of one generator. -/
def d6 : Matrix (Fin 32) (Fin 32) F2 := Matrix.of fun k i =>
  ∑ j : Idx, if (degreeSixGeneratorBits (⟨i.val / 8, by omega⟩ : Fin 4)).testBit (k.val / 8 * 8 + j.val)
    then Lmat j ⟨k.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩ else 0

private def rows5 : Fin 15 → Fin 24 := ![1, 3, 5, 6, 7, 11, 13, 14, 15, 18, 19, 20, 21, 22, 23]
private def cols5 : Fin 15 → Fin 32 := ![0, 2, 3, 6, 8, 10, 11, 14, 16, 18, 19, 22, 24, 25, 28]
private def inverseBits5 : Fin 15 → Nat := ![0x1, 0x2, 0x4, 0x10, 0x8, 0x20, 0x40, 0x100, 0x80, 0x1000, 0x2000, 0x2200, 0x400, 0x4000, 0x800]
private def rows6 : Fin 17 → Fin 32 := ![1, 3, 5, 6, 7, 11, 13, 14, 15, 19, 20, 21, 22, 23, 27, 30, 31]
private def cols6 : Fin 17 → Fin 32 := ![0, 2, 3, 6, 8, 10, 11, 14, 16, 18, 19, 22, 24, 25, 26, 28, 29]
private def inverseBits6 : Fin 17 → Nat := ![0x1, 0x2, 0x4, 0x10, 0x8, 0x20, 0x40, 0x100, 0x80, 0x1000, 0x1200, 0x400, 0x4000, 0x800, 0x2000, 0x8800, 0x10000]

private def binaryColumns {n : Nat} (columns : Fin n → Nat) : Matrix (Fin n) (Fin n) F2 :=
  Matrix.of fun i j => if (columns j).testBit i.val then 1 else 0

private theorem check_minor5 : d5.submatrix rows5 cols5 * binaryColumns inverseBits5 = 1 := by
  decide +kernel

private theorem check_minor6 : d6.submatrix rows6 cols6 * binaryColumns inverseBits6 = 1 := by
  decide +kernel

private theorem rank_le_of_submatrix_right_inverse {a b n : Nat}
    {A : Matrix (Fin a) (Fin b) F2} {r : Fin n → Fin a} {c : Fin n → Fin b}
    {inv : Matrix (Fin n) (Fin n) F2} (h : A.submatrix r c * inv = 1) : n ≤ A.rank := by
  have hProduct := Matrix.rank_mul_le_left (A.submatrix r c) inv
  rw [h, Matrix.rank_one, Fintype.card_fin] at hProduct
  exact hProduct.trans (Matrix.rank_submatrix_le A r c)

/-- The degree-six map has image in the kernel of the shipped degree-five map. -/
theorem d5_d6_zero : d5 * d6 = 0 := by decide +kernel

/-- The two explicit invertible minors saturate the rank-nullity bound. -/
theorem degreeFiveAndSixRanks : d5.rank = 15 ∧ d6.rank = 17 := by
  have h5 := rank_le_of_submatrix_right_inverse check_minor5
  have h6 := rank_le_of_submatrix_right_inverse check_minor6
  have hsum := Matrix.rank_add_rank_le_card_of_mul_eq_zero d5_d6_zero
  rw [Fintype.card_fin] at hsum
  omega

/-- Exactness at P₅ in the F₂-expanded Milnor coordinates. -/
theorem d6_image_eq_d5_kernel : LinearMap.range d6.mulVecLin = LinearMap.ker d5.mulVecLin := by
  have hcomp : d5.mulVecLin.comp d6.mulVecLin = 0 := by
    rw [← Matrix.mulVecLin_mul, d5_d6_zero]
    simp
  apply Submodule.eq_of_le_of_finrank_le (LinearMap.range_le_ker_iff.mpr hcomp)
  have hrange : Module.finrank F2 (LinearMap.range d5.mulVecLin) = 15 := degreeFiveAndSixRanks.1
  have hnull := d5.mulVecLin.finrank_range_add_finrank_ker
  rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
  change _ ≤ d6.rank
  rw [degreeFiveAndSixRanks.2]
  omega

/-- All four outgoing degree-five augmentation rows are zero. -/
theorem d6_augmentation_zero : ∀ (r : Fin 4) (c : Fin 32),
    d6 ⟨8 * r.val, by omega⟩ c = 0 := by decide +kernel

/-- The degree-six differential commutes with right multiplication by each basis element. -/
theorem d6_a1_linear : ∀ b : Idx, d6 * blockR 32 b = blockR 32 b * d6 := by
  decide +kernel

/-- The degree-six map of free right A(1)-modules. -/
noncomputable def D6 : (Fin 4 → A1op) →ₗ[A1op] (Fin 4 → A1op) := ofMatrix d6 d6_a1_linear

theorem D5_D6_zero : D5.comp D6 = 0 := comp_zero_of_mul_zero _ _ _ _ d5_d6_zero

/-- The complex of right A(1)-modules is exact at degree five. -/
theorem D6_image_eq_D5_kernel : LinearMap.range D6 = LinearMap.ker D5 := by
  apply le_antisymm (LinearMap.range_le_ker_iff.mpr D5_D6_zero)
  intro w hw
  have hz : d5.mulVecLin (coordEquiv 4 w) = 0 := by
    have hw0 : D5 w = 0 := LinearMap.mem_ker.mp hw
    have h := congrArg (coordEquiv 3) hw0
    change coordEquiv 3 (ofMatrixF2 d5 w) = coordEquiv 3 0 at h
    rw [ofMatrixF2_apply, LinearEquiv.apply_symm_apply, map_zero] at h
    exact h
  have hrange : coordEquiv 4 w ∈ LinearMap.range d6.mulVecLin := by
    rw [d6_image_eq_d5_kernel]
    exact LinearMap.mem_ker.mpr hz
  obtain ⟨v, hv⟩ := hrange
  refine ⟨(coordEquiv 4).symm v, (coordEquiv 4).injective ?_⟩
  change coordEquiv 4 (ofMatrixF2 d6 ((coordEquiv 4).symm v)) = coordEquiv 4 w
  rw [ofMatrixF2_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact hv

/-- Omit one whole block of eight right translates for the negative control. -/
def d6WithoutGenerator (g : Fin 4) : Matrix (Fin 32) (Fin 32) F2 :=
  Matrix.of fun i j => if j.val / 8 = g.val then 0 else d6 i j

private def spanColumns (n : Nat) (columns : Fin 32 → Nat) : Matrix (Fin n) (Fin 32) F2 :=
  Matrix.of fun i j => if (columns j).testBit i.val then 1 else 0

private theorem deletedBound0 : (d6WithoutGenerator 0).rank ≤ 14 := by
  let basisMatrix := d6.submatrix id (![8, 9, 10, 11, 14, 16, 18, 19, 22, 24, 25, 26, 28, 29] : Fin 14 → Fin 32)
  let coordinates := spanColumns 14
    ![0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
      0x1, 0x2, 0x4, 0x8, 0x8, 0x0, 0x10, 0x0,
      0x20, 0x10, 0x40, 0x80, 0x80, 0x0, 0x100, 0x0,
      0x200, 0x400, 0x800, 0x100, 0x1000, 0x2000, 0x0, 0x0]
  have h : basisMatrix * coordinates = d6WithoutGenerator 0 := by decide +kernel
  rw [← h]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_width basisMatrix)

private theorem deletedBound1 : (d6WithoutGenerator 1).rank ≤ 14 := by
  let basisMatrix := d6.submatrix id (![0, 2, 3, 6, 16, 17, 18, 19, 22, 24, 25, 26, 28, 29] : Fin 14 → Fin 32)
  let coordinates := spanColumns 14
    ![0x1, 0x0, 0x2, 0x4, 0x4, 0x0, 0x8, 0x0,
      0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
      0x10, 0x20, 0x40, 0x80, 0x80, 0x0, 0x100, 0x0,
      0x200, 0x400, 0x800, 0x100, 0x1000, 0x2000, 0x0, 0x0]
  have h : basisMatrix * coordinates = d6WithoutGenerator 1 := by decide +kernel
  rw [← h]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_width basisMatrix)

private theorem deletedBound2 : (d6WithoutGenerator 2).rank ≤ 14 := by
  let basisMatrix := d6.submatrix id (![0, 2, 3, 6, 8, 10, 11, 14, 24, 25, 26, 27, 28, 29] : Fin 14 → Fin 32)
  let coordinates := spanColumns 14
    ![0x1, 0x0, 0x2, 0x4, 0x4, 0x0, 0x8, 0x0,
      0x10, 0x8, 0x20, 0x40, 0x40, 0x0, 0x80, 0x0,
      0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
      0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x0, 0x0]
  have h : basisMatrix * coordinates = d6WithoutGenerator 2 := by decide +kernel
  rw [← h]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_width basisMatrix)

private theorem deletedBound3 : (d6WithoutGenerator 3).rank ≤ 12 := by
  let basisMatrix := d6.submatrix id (![0, 2, 3, 6, 8, 10, 11, 14, 16, 18, 19, 22] : Fin 12 → Fin 32)
  let coordinates := spanColumns 12
    ![0x1, 0x0, 0x2, 0x4, 0x4, 0x0, 0x8, 0x0,
      0x10, 0x8, 0x20, 0x40, 0x40, 0x0, 0x80, 0x0,
      0x100, 0x80, 0x200, 0x400, 0x400, 0x0, 0x800, 0x0,
      0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
  have h : basisMatrix * coordinates = d6WithoutGenerator 3 := by decide +kernel
  rw [← h]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_width basisMatrix)

/-- Deleting any generator block makes the degree-six image strictly too small. -/
theorem d6_generator_deletion_loses_rank (g : Fin 4) :
    (d6WithoutGenerator g).rank < d6.rank := by
  rw [degreeFiveAndSixRanks.2]
  fin_cases g
  · exact deletedBound0.trans_lt (by decide)
  · exact deletedBound1.trans_lt (by decide)
  · exact deletedBound2.trans_lt (by decide)
  · exact deletedBound3.trans_lt (by decide)

end SKEFTHawking.A1

namespace SKEFTHawking.A1

open CategoryTheory CategoryTheory.Abelian

/-! ## Dimension shifting for the derived Ext groups -/

local instance : HasExt.{0} (ModuleCat.{0} A1op) := hasExt_of_enoughProjectives _

private theorem extShiftBijective {S : ShortComplex (ModuleCat.{0} A1op)}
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

/-- Dimension shifting over the opposite A(1) algebra, preserving F₂-linearity. -/
private noncomputable def oppositeA1ExtShift {S : ShortComplex (ModuleCat.{0} A1op)}
    (hS : S.ShortExact) [Projective S.X₂] (Y : ModuleCat.{0} A1op) (n : Nat) :
    Ext S.X₁ Y (n + 1) ≃ₗ[F2] Ext S.X₃ Y (n + 2) :=
  LinearEquiv.ofBijective (hS.extClass.precompOfLinear F2 Y (by omega))
    (extShiftBijective hS Y n)

end SKEFTHawking.A1

namespace SKEFTHawking.A1

open CategoryTheory CategoryTheory.Abelian

local instance : HasExt.{0} (ModuleCat.{0} A1op) := hasExt_of_enoughProjectives _

private def kernelSequence {M N : ModuleCat.{0} A1op} (f : M ⟶ N) :
    ShortComplex (ModuleCat.{0} A1op) :=
  ShortComplex.mk (ModuleCat.ofHom f.hom.ker.subtype) f (by ext x; exact x.property)

private theorem kernelSequence_shortExact {M N : ModuleCat.{0} A1op} (f : M ⟶ N)
    (hf : Function.Surjective f.hom) : (kernelSequence f).ShortExact := by
  let S := kernelSequence f
  letI : Epi (kernelSequence f).g := (ModuleCat.epi_iff_surjective f).mpr hf
  have mono : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr Subtype.val_injective
  have hex : S.Exact := ShortComplex.exact_of_f_is_kernel S (ModuleCat.kernelIsLimit f)
  exact ⟨hex⟩

/-- The augmentation of the opposite algebra defines the trivial right A(1)-action on F₂. -/
def rightAugmentation : A1op →+* F2 where
  toFun a := aug a.unop
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp
  map_mul' a b := by simp [MulOpposite.unop_mul, mul_comm]

local instance : Module A1op F2 := Module.compHom F2 rightAugmentation

/-- The trivial right A(1)-module F₂ as a left module over the opposite algebra. -/
abbrev rightTrivialModule : ModuleCat.{0} A1op := ModuleCat.of A1op F2

private def augmentLinear : (Fin 1 → A1op) →ₗ[A1op] F2 :=
  { toFun := fun f => rightAugmentation (f 0)
    map_add' := by simp
    map_smul' := by
      intro a f
      change rightAugmentation (a * f 0) = rightAugmentation a * rightAugmentation (f 0)
      exact rightAugmentation.map_mul _ _ }

private def augment : P 1 ⟶ rightTrivialModule := ModuleCat.ofHom augmentLinear

private theorem augment_surjective : Function.Surjective augment.hom := by
  intro y
  refine ⟨fun _ => algebraMap F2 A1op y, ?_⟩
  change aug ((algebraMap F2 A1op y).unop) = y
  exact aug.commutes y

/-- The first shift is instantiated at the augmentation of the actual A(1) resolution. -/
private noncomputable def augmentationExtShift (n : Nat) :
    Ext (kernelSequence augment).X₁ rightTrivialModule (n + 1) ≃ₗ[F2] Ext rightTrivialModule rightTrivialModule (n + 2) := by
  letI : Projective (kernelSequence augment).X₂ := (inferInstance : Projective (P 1))
  exact oppositeA1ExtShift (kernelSequence_shortExact augment augment_surjective) rightTrivialModule n

private theorem extFirstBijective {S : ShortComplex (ModuleCat.{0} A1op)}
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

/-- The first Ext of a projective presentation is the kernel Hom space
when every map from the projective term vanishes on the kernel. -/
private noncomputable def oppositeA1ExtFirst {S : ShortComplex (ModuleCat.{0} A1op)}
    (hS : S.ShortExact) [Projective S.X₂] (Y : ModuleCat.{0} A1op)
    (hvanish : ∀ f : S.X₂ ⟶ Y, S.f ≫ f = 0) :
    (S.X₁ ⟶ Y) ≃ₗ[F2] Ext S.X₃ Y 1 :=
  (Ext.linearEquiv₀ (R := F2)).symm.trans
    (LinearEquiv.ofBijective _ (extFirstBijective hS Y hvanish))

private theorem ofMatrix_exact {r s t : Nat}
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

private theorem aug_coordinate (x : Fin 1 → A1op) : augmentLinear x = (epsM.mulVec (coordEquiv 1 x)) 0 := by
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

private theorem range_D1_eq_ker_augment : LinearMap.range D1 = LinearMap.ker augmentLinear := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [aug_coordinate]
    change epsM.mulVec (coordEquiv 1 (ofMatrixF2 d1 w)) 0 = 0
    rw [ofMatrixF2_apply, LinearEquiv.apply_symm_apply]
    have h := LinearMap.mem_ker.mp (exact_at_P0.symm ▸ LinearMap.mem_range_self d1.mulVecLin (coordEquiv 2 w))
    exact congrFun h 0
  · intro hv
    have hv0 := LinearMap.mem_ker.mp hv
    rw [aug_coordinate] at hv0
    have hz : epsM.mulVecLin (coordEquiv 1 v) = 0 := by
      funext i
      fin_cases i
      exact hv0
    have hr : coordEquiv 1 v ∈ LinearMap.range d1.mulVecLin := exact_at_P0 ▸ LinearMap.mem_ker.mpr hz
    obtain ⟨w, hw⟩ := hr
    refine ⟨(coordEquiv 2).symm w, (coordEquiv 1).injective ?_⟩
    change coordEquiv 1 (ofMatrixF2 d1 ((coordEquiv 2).symm w)) = coordEquiv 1 v
    rw [ofMatrixF2_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hw

private def mapToKernel {M N K : Type} [AddCommGroup M] [Module A1op M]
    [AddCommGroup N] [Module A1op N] [AddCommGroup K] [Module A1op K]
    (f : M →ₗ[A1op] N) (g : N →ₗ[A1op] K)
    (h : LinearMap.range f = LinearMap.ker g) : M →ₗ[A1op] LinearMap.ker g :=
  f.codRestrict _ fun x => h ▸ LinearMap.mem_range_self f x

private theorem mapToKernel_surjective {M N K : Type} [AddCommGroup M] [Module A1op M]
    [AddCommGroup N] [Module A1op N] [AddCommGroup K] [Module A1op K]
    (f : M →ₗ[A1op] N) (g : N →ₗ[A1op] K)
    (h : LinearMap.range f = LinearMap.ker g) : Function.Surjective (mapToKernel f g h) := by
  intro x
  have hy : (x : N) ∈ LinearMap.range f := h.symm ▸ x.property
  obtain ⟨y, hy⟩ := hy
  exact ⟨y, Subtype.ext hy⟩

private def kernelToKernelSequence {r s : Nat} {W : Type} [AddCommGroup W] [Module A1op W]
    (f : (Fin r → A1op) →ₗ[A1op] (Fin s → A1op)) (g : (Fin s → A1op) →ₗ[A1op] W)
    (h : LinearMap.range f = LinearMap.ker g) : ShortComplex (ModuleCat.{0} A1op) := by
  let i : ModuleCat.of A1op f.ker ⟶ P r := ModuleCat.ofHom f.ker.subtype
  let q : P r ⟶ ModuleCat.of A1op g.ker := ModuleCat.ofHom (mapToKernel f g h)
  refine ShortComplex.mk i q ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext x.property

private theorem kernelToKernelSequence_shortExact {r s : Nat} {W : Type}
    [AddCommGroup W] [Module A1op W]
    (f : (Fin r → A1op) →ₗ[A1op] (Fin s → A1op)) (g : (Fin s → A1op) →ₗ[A1op] W)
    (h : LinearMap.range f = LinearMap.ker g) : (kernelToKernelSequence f g h).ShortExact := by
  let S := kernelToKernelSequence f g h
  letI : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr Subtype.val_injective
  letI : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr (mapToKernel_surjective f g h)
  have hex : Function.Exact S.f.hom S.g.hom := by
    change Function.Exact f.ker.subtype (mapToKernel f g h)
    rw [LinearMap.exact_iff, mapToKernel, LinearMap.ker_codRestrict, Submodule.range_subtype]
  exact ⟨ShortComplex.exact_of_f_is_kernel S (ModuleCat.isLimitKernelFork S.f S.g hex Subtype.val_injective)⟩

private theorem range_D2_eq_ker_D1 : LinearMap.range D2 = LinearMap.ker D1 :=
  ofMatrix_exact (r := 2) (s := 2) (t := 1) d1 d2
    (fun b => by rw [d1_a1_linear b, blockR_eight b]) d2_a1_linear exact_at_P1.symm

private theorem range_D3_eq_ker_D2 : LinearMap.range D3 = LinearMap.ker D2 :=
  ofMatrix_exact (r := 2) (s := 2) (t := 2) d2 d3 d2_a1_linear d3_a1_linear exact_at_P2.symm

private theorem range_D4_eq_ker_D3 : LinearMap.range D4 = LinearMap.ker D3 :=
  ofMatrix_exact (r := 3) (s := 2) (t := 2) d3 d4 d3_a1_linear d4_a1_linear exact_at_P3.symm

private theorem range_D5_eq_ker_D4 : LinearMap.range D5 = LinearMap.ker D4 :=
  ofMatrix_exact (r := 4) (s := 3) (t := 2) d4 d5 d4_a1_linear d5_a1_linear exact_at_P4.symm

private noncomputable def kernelExtShift {r s : Nat} {W : Type}
    [AddCommGroup W] [Module A1op W]
    (f : (Fin r → A1op) →ₗ[A1op] (Fin s → A1op)) (g : (Fin s → A1op) →ₗ[A1op] W)
    (h : LinearMap.range f = LinearMap.ker g) (n : Nat) :
    Ext (ModuleCat.of A1op f.ker) rightTrivialModule (n + 1) ≃ₗ[F2]
      Ext (ModuleCat.of A1op g.ker) rightTrivialModule (n + 2) := by
  letI : Projective (kernelToKernelSequence f g h).X₂ := (inferInstance : Projective (P r))
  exact oppositeA1ExtShift (kernelToKernelSequence_shortExact f g h) rightTrivialModule n

/-- Four finite projective presentations shift the actual Ext⁵ to Ext¹. -/
noncomputable def a1ExtFiveShift :
    Ext (ModuleCat.of A1op D3.ker) rightTrivialModule 1 ≃ₗ[F2] Ext rightTrivialModule rightTrivialModule 5 :=
  ((kernelExtShift D3 D2 range_D3_eq_ker_D2 0).trans
    ((kernelExtShift D2 D1 range_D2_eq_ker_D1 1).trans
      ((kernelExtShift D1 augmentLinear range_D1_eq_ker_augment 2).trans
        (augmentationExtShift 3))))

local instance : SMulCommClass A1op F2 F2 where
  smul_comm a c x := by
    change rightAugmentation a * (c * x) = c * (rightAugmentation a * x)
    ring

private theorem freeHom_kills_augmentation_kernel {r : Nat}
    (f : (Fin r → A1op) →ₗ[A1op] F2) (x : Fin r → A1op)
    (hx : ∀ i, rightAugmentation (x i) = 0) : f x = 0 := by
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
  change rightAugmentation (x i) * f (Pi.single i 1) = 0
  simp [hx i]

private theorem coordinate_at_unit {r : Nat} (x : Fin r → A1op) (i : Fin r) :
    rightAugmentation (x i) = coordEquiv r x ⟨i.val * 8, by omega⟩ := by
  have he := coordEquiv_apply r x i (0 : Idx)
  have hi : finProdFinEquiv (i, (0 : Idx)) = ⟨i.val * 8, by omega⟩ := by
    apply Fin.ext
    rw [finProdFinEquiv_val]
    simp [Nat.mul_comm]
  rw [hi] at he
  exact he.symm

private theorem coordinate_differential_kills_augmentation {r s : Nat}
    (A : Matrix (Fin (s * 8)) (Fin (r * 8)) F2)
    (hA : ∀ (i : Fin s) (j : Fin (r * 8)), A ⟨i.val * 8, by omega⟩ j = 0)
    (x : Fin r → A1op) (i : Fin s) : rightAugmentation (ofMatrixF2 A x i) = 0 := by
  rw [coordinate_at_unit, ofMatrixF2_apply, LinearEquiv.apply_symm_apply, Matrix.mulVec, dotProduct]
  simp [hA]

private theorem d5_augmentation_zero : ∀ (r : Fin 3) (c : Fin 32),
    d5 ⟨r.val * 8, by omega⟩ c = 0 := by decide +kernel

private theorem every_hom_P4_kills_kernel_D4 (f : (Fin 3 → A1op) →ₗ[A1op] F2)
    (x : D4.ker) : f x = 0 := by
  have hx : (x : Fin 3 → A1op) ∈ D5.range := range_D5_eq_ker_D4.symm ▸ x.property
  obtain ⟨y, hy⟩ := hx
  rw [← hy]
  apply freeHom_kills_augmentation_kernel
  exact coordinate_differential_kills_augmentation (r := 4) (s := 3) d5 d5_augmentation_zero y

private theorem every_hom_P5_kills_kernel_D5 (f : (Fin 4 → A1op) →ₗ[A1op] F2)
    (x : D5.ker) : f x = 0 := by
  have hx : (x : Fin 4 → A1op) ∈ D6.range := D6_image_eq_D5_kernel.symm ▸ x.property
  obtain ⟨y, hy⟩ := hx
  rw [← hy]
  apply freeHom_kills_augmentation_kernel
  apply coordinate_differential_kills_augmentation (r := 4) (s := 4) d6 _ y
  simpa [Nat.mul_comm] using d6_augmentation_zero

private noncomputable def fifthProjection : (Fin 4 → A1op) →ₗ[A1op] D4.ker :=
  mapToKernel D5 D4 range_D5_eq_ker_D4

private theorem fifthProjection_surjective : Function.Surjective fifthProjection :=
  mapToKernel_surjective D5 D4 range_D5_eq_ker_D4

private theorem fifthProjection_kernel : fifthProjection.ker = D5.ker :=
  LinearMap.ker_codRestrict _ _ _

private theorem fifthProjection_precomp_bijective :
    Function.Bijective (LinearMap.lcomp F2 F2 fifthProjection) := by
  constructor
  · intro f g hfg
    ext y
    obtain ⟨x, rfl⟩ := fifthProjection_surjective y
    exact LinearMap.congr_fun hfg x
  · intro f
    have hk : fifthProjection.ker ≤ f.ker := by
      rw [fifthProjection_kernel]
      exact fun x hx => LinearMap.mem_ker.mpr (every_hom_P5_kills_kernel_D5 f ⟨x,hx⟩)
    let lift : D4.ker → F2 := fun y => f (Classical.choose (fifthProjection_surjective y))
    have hlift (x : Fin 4 → A1op) : lift (fifthProjection x) = f x := by
      let z := Classical.choose (fifthProjection_surjective (fifthProjection x))
      have hz : fifthProjection z = fifthProjection x :=
        Classical.choose_spec (fifthProjection_surjective (fifthProjection x))
      have hmem : z - x ∈ fifthProjection.ker := by
        rw [LinearMap.mem_ker, map_sub, hz, sub_self]
      have hz' := LinearMap.mem_ker.mp (hk hmem)
      rw [map_sub, sub_eq_zero] at hz'
      exact hz'
    let descend : D4.ker →ₗ[A1op] F2 :=
      { toFun := lift
        map_add' := by
          intro y₁ y₂
          obtain ⟨x₁, rfl⟩ := fifthProjection_surjective y₁
          obtain ⟨x₂, rfl⟩ := fifthProjection_surjective y₂
          rw [← fifthProjection.map_add, hlift, hlift, hlift, f.map_add]
        map_smul' := by
          intro a y
          obtain ⟨x, rfl⟩ := fifthProjection_surjective y
          rw [← fifthProjection.map_smul, hlift, hlift, f.map_smul]
          rfl }
    refine ⟨descend, ?_⟩
    rw [LinearMap.lcomp_apply']
    apply LinearMap.ext
    intro x
    change lift (fifthProjection x) = f x
    exact hlift x

private noncomputable def homD4KernelEquiv :
    (D4.ker →ₗ[A1op] F2) ≃ₗ[F2] ((Fin 4 → A1op) →ₗ[A1op] F2) :=
  LinearEquiv.ofBijective _ fifthProjection_precomp_bijective

private noncomputable def extOneOverFourthSyzygy :
    (ModuleCat.of A1op D4.ker ⟶ rightTrivialModule) ≃ₗ[F2] Ext (ModuleCat.of A1op D3.ker) rightTrivialModule 1 := by
  letI : Projective (kernelToKernelSequence D4 D3 range_D4_eq_ker_D3).X₂ :=
    (inferInstance : Projective (P 3))
  apply oppositeA1ExtFirst (kernelToKernelSequence_shortExact D4 D3 range_D4_eq_ker_D3) rightTrivialModule
  intro f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact every_hom_P4_kills_kernel_D4 f.hom x

/-- The actual derived Ext group of the trivial right A(1)-module has dimension four. -/
theorem a1op_derived_ext_five_finrank :
    Module.finrank F2 (CategoryTheory.Abelian.Ext rightTrivialModule rightTrivialModule 5) = 4 := by
  let h := a1ExtFiveShift.symm.trans (extOneOverFourthSyzygy.symm.trans
    (ModuleCat.homLinearEquiv.trans homD4KernelEquiv))
  exact h.finrank_eq.trans (finrank_hom_free 4)


/-! ## Degree five via a full projective resolution -/

namespace ProjectivePrepend

universe u v

open CategoryTheory.Limits

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (S : ShortComplex C) (Q : ProjectiveResolution S.X₁)

private def prependObject : ℕ → C
  | 0 => S.X₂
  | n + 1 => Q.complex.X n

private def prependDifferential :
    (n : ℕ) → prependObject S Q (n + 1) ⟶ prependObject S Q n
  | 0 => Q.π.f 0 ≫ S.f
  | n + 1 => Q.complex.d (n + 1) n

private theorem prependDifferential_sq (n : ℕ) :
    prependDifferential S Q (n + 1) ≫ prependDifferential S Q n = 0 := by
  cases n with
  | zero =>
    change Q.complex.d 1 0 ≫ Q.π.f 0 ≫ S.f = 0
    rw [← Category.assoc, Q.complex_d_comp_π_f_zero, zero_comp]
  | succ n => exact Q.complex.d_comp_d _ _ _

private def prependComplex : ChainComplex C ℕ :=
  ChainComplex.of (prependObject S Q) (prependDifferential S Q) (prependDifferential_sq S Q)

private theorem prependComplex_d_succ (n : ℕ) :
    (prependComplex S Q).d (n + 1) n = prependDifferential S Q n :=
  ChainComplex.of_d (prependObject S Q) (prependDifferential S Q) n

private theorem prepend_exact₀ (hS : S.ShortExact) :
    (ShortComplex.mk (Q.π.f 0 ≫ S.f) S.g (by simp [Category.assoc])).Exact := by
  let new := ShortComplex.mk (Q.π.f 0 ≫ S.f) S.g (by simp [Category.assoc])
  let compare : new ⟶ S :=
    ⟨Q.π.f 0, 𝟙 _, 𝟙 _, by simp [new], by simp [new]⟩
  haveI : Epi compare.τ₁ := by
    exact epi_of_isColimit_cofork Q.isColimitCokernelCofork
  haveI : IsIso compare.τ₂ := by dsimp [compare]; infer_instance
  haveI : Mono compare.τ₃ := by dsimp [compare]; infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono compare).mpr hS.exact

private theorem splice_exact_tail (hS : S.ShortExact) :
    (ShortComplex.mk (Q.complex.d 1 0) (Q.π.f 0 ≫ S.f)
      (by rw [← Category.assoc, Q.complex_d_comp_π_f_zero, zero_comp])).Exact := by
  let old := ShortComplex.mk (Q.complex.d 1 0) (Q.π.f 0) Q.complex_d_comp_π_f_zero
  let new := ShortComplex.mk (Q.complex.d 1 0) (Q.π.f 0 ≫ S.f)
    (by rw [← Category.assoc, Q.complex_d_comp_π_f_zero, zero_comp])
  let compare : old ⟶ new :=
    ⟨𝟙 _, 𝟙 _, S.f, by simp [old, new], by simp [old, new]⟩
  haveI : Epi compare.τ₁ := by dsimp [compare]; infer_instance
  haveI : IsIso compare.τ₂ := by dsimp [compare]; infer_instance
  haveI : Mono compare.τ₃ := hS.mono_f
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono compare).mp Q.exact₀

private theorem prependComplex_exactAt_succ (hS : S.ShortExact) (n : ℕ) :
    (prependComplex S Q).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  cases n with
  | zero =>
    simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
      prependComplex_d_succ S Q 1, prependComplex_d_succ S Q 0]
    simpa [prependComplex, prependDifferential, prependObject] using splice_exact_tail S Q hS
  | succ n =>
    have h := (HomologicalComplex.exactAt_iff' Q.complex (n + 1 + 1) (n + 1) n
      (by simp) (by simp)).mp (Q.complex_exactAt_succ n)
    simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
      prependComplex_d_succ S Q (n+2), prependComplex_d_succ S Q (n+1)]
    simpa [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', prependComplex, prependDifferential, prependObject] using h

private def spliceAugmentation :
    prependComplex S Q ⟶ (ChainComplex.single₀ C).obj S.X₃ :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨S.g, by
    rw [prependComplex_d_succ]
    change (Q.π.f 0 ≫ S.f) ≫ S.g = 0
    rw [Category.assoc, S.zero, comp_zero]⟩

/-- Prepend the projective middle term of a short exact sequence to a resolution
of its kernel, with the original epi as the augmentation. -/
private def prependResolution (hS : S.ShortExact) [Projective S.X₂] :
    ProjectiveResolution S.X₃ where
  complex := prependComplex S Q
  projective n := by
    cases n with
    | zero => exact inferInstanceAs (Projective S.X₂)
    | succ n => exact Q.projective n
  π := spliceAugmentation S Q
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · simp only [HomologicalComplex.shortComplexFunctor', prependComplex_d_succ S Q 0,
          spliceAugmentation, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
        simpa [prependComplex, prependDifferential, prependObject] using
          And.intro (prepend_exact₀ S Q hS) hS.epi_g
      all_goals rfl
    | succ n =>
      apply (quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)).mpr
      exact prependComplex_exactAt_succ S Q hS n⟩

@[simp] private theorem prependResolution_d_one_zero (hS : S.ShortExact) [Projective S.X₂] :
    (prependResolution S Q hS).complex.d 1 0 = Q.π.f 0 ≫ S.f :=
  prependComplex_d_succ S Q 0

@[simp] private theorem prependResolution_d_shifted (hS : S.ShortExact) [Projective S.X₂] (n : ℕ) :
    (prependResolution S Q hS).complex.d (n + 1 + 1) (n + 1) = Q.complex.d (n + 1) n :=
  prependComplex_d_succ S Q (n+1)

@[simp] private theorem prependResolution_π_zero (hS : S.ShortExact) [Projective S.X₂] :
    (prependResolution S Q hS).π.f 0 = S.g := by
  exact ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

end

end ProjectivePrepend

open CategoryTheory.Limits ProjectivePrepend

noncomputable section

private def prependA1KernelResolution {r s : Nat} {W : Type}
    [AddCommGroup W] [Module A1op W]
    (f : (Fin r → A1op) →ₗ[A1op] (Fin s → A1op)) (g : (Fin s → A1op) →ₗ[A1op] W)
    (h : LinearMap.range f = LinearMap.ker g)
    (Q : ProjectiveResolution (ModuleCat.of A1op f.ker)) :
    ProjectiveResolution (ModuleCat.of A1op g.ker) := by
  let S := kernelToKernelSequence f g h
  letI : Projective S.X₂ := (inferInstance : Projective (P r))
  exact prependResolution S Q (kernelToKernelSequence_shortExact f g h)

private def a1ResolutionP6 : ProjectiveResolution (ModuleCat.of A1op D5.ker) :=
  prependA1KernelResolution D6 D5 D6_image_eq_D5_kernel (ProjectiveResolution.of _)

private def a1ResolutionP5 : ProjectiveResolution (ModuleCat.of A1op D4.ker) :=
  prependA1KernelResolution D5 D4 range_D5_eq_ker_D4 a1ResolutionP6

private def a1ResolutionP4 : ProjectiveResolution (ModuleCat.of A1op D3.ker) :=
  prependA1KernelResolution D4 D3 range_D4_eq_ker_D3 a1ResolutionP5

private def a1ResolutionP3 : ProjectiveResolution (ModuleCat.of A1op D2.ker) :=
  prependA1KernelResolution D3 D2 range_D3_eq_ker_D2 a1ResolutionP4

private def a1ResolutionP2 : ProjectiveResolution (ModuleCat.of A1op D1.ker) :=
  prependA1KernelResolution D2 D1 range_D2_eq_ker_D1 a1ResolutionP3

private def a1ResolutionP1 : ProjectiveResolution (ModuleCat.of A1op augmentLinear.ker) :=
  prependA1KernelResolution D1 augmentLinear range_D1_eq_ker_augment a1ResolutionP2

/-- The projective resolution through the certified degree-six differential,
followed by a projective resolution of its kernel. -/
private def a1FullProjectiveResolution : ProjectiveResolution rightTrivialModule := by
  let S := kernelSequence augment
  letI : Projective S.X₂ := (inferInstance : Projective (P 1))
  exact prependResolution S a1ResolutionP1 (kernelSequence_shortExact augment augment_surjective)

private def legacySplicedYoneda : CochainComplex (ModuleCat F2) ℕ :=
  a1FullProjectiveResolution.complex.linearYonedaObj F2 rightTrivialModule

private theorem splice_diff_five_four :
    a1FullProjectiveResolution.complex.d 5 4 = ModuleCat.ofHom D5 := by
  simp [a1FullProjectiveResolution, a1ResolutionP1, a1ResolutionP2, a1ResolutionP3,
    a1ResolutionP4, a1ResolutionP5, prependA1KernelResolution]
  apply ModuleCat.hom_ext
  rfl

private theorem splice_diff_six_five :
    a1FullProjectiveResolution.complex.d 6 5 = ModuleCat.ofHom D6 := by
  simp [a1FullProjectiveResolution, a1ResolutionP1, a1ResolutionP2, a1ResolutionP3,
    a1ResolutionP4, a1ResolutionP5, a1ResolutionP6, prependA1KernelResolution]
  apply ModuleCat.hom_ext
  rfl

private theorem leftComp_D5_zero :
    Linear.leftComp F2 rightTrivialModule (ModuleCat.ofHom D5 : P 4 ⟶ P 3) = 0 := by
  apply LinearMap.ext
  intro f
  change (ModuleCat.ofHom D5 : P 4 ⟶ P 3) ≫ f = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change f.hom (D5 x) = 0
  have hx : D5 x ∈ D4.ker := range_D5_eq_ker_D4 ▸ LinearMap.mem_range_self D5 x
  exact every_hom_P4_kills_kernel_D4 f.hom ⟨D5 x, hx⟩

private theorem leftComp_D6_zero :
    Linear.leftComp F2 rightTrivialModule (ModuleCat.ofHom D6 : P 4 ⟶ P 4) = 0 := by
  apply LinearMap.ext
  intro f
  change (ModuleCat.ofHom D6 : P 4 ⟶ P 4) ≫ f = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change f.hom (D6 x) = 0
  have hx : D6 x ∈ D5.ker := D6_image_eq_D5_kernel ▸ LinearMap.mem_range_self D6 x
  exact every_hom_P5_kills_kernel_D5 f.hom ⟨D6 x, hx⟩

private theorem linearYoneda_d_zero (K : ChainComplex (ModuleCat A1op) ℕ) (i j : ℕ)
    (h : Linear.leftComp F2 rightTrivialModule (K.d j i) = 0) :
    (K.linearYonedaObj F2 rightTrivialModule).d i j = 0 := by
  rw [ChainComplex.linearYonedaObj_d, h]
  rfl

private theorem legacySplicedYoneda_incoming_zero :
    legacySplicedYoneda.d 4 5 = 0 := by
  exact linearYoneda_d_zero a1FullProjectiveResolution.complex 4 5
    ((congrArg (fun f : P 4 ⟶ P 3 => Linear.leftComp F2 rightTrivialModule f)
      splice_diff_five_four).trans leftComp_D5_zero)

private theorem legacySplicedYoneda_outgoing_zero :
    legacySplicedYoneda.d 5 6 = 0 := by
  exact linearYoneda_d_zero a1FullProjectiveResolution.complex 5 6
    ((congrArg (fun f : P 4 ⟶ P 4 => Linear.leftComp F2 rightTrivialModule f)
      splice_diff_six_five).trans leftComp_D6_zero)

private noncomputable def legacyExtFiveAsFreeHom :
    ((_root_.Ext F2 (ModuleCat A1op) 5).obj (Opposite.op rightTrivialModule)).obj rightTrivialModule ≅
      ModuleCat.of F2 (P 4 ⟶ rightTrivialModule) := by
  let Y := legacySplicedYoneda
  let S := Y.sc' 4 5 6
  have hf : S.f = 0 := legacySplicedYoneda_incoming_zero
  have hg : S.g = 0 := legacySplicedYoneda_outgoing_zero
  exact a1FullProjectiveResolution.isoExt 5 rightTrivialModule ≪≫
    Y.homologyIsoSc' 4 5 6 (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl) ≪≫
    (ShortComplex.HomologyData.ofZeros S hf hg).left.homologyIso

/-- The original left-derived Ext functor has dimension four in degree five.
The proof computes degree-five cohomology of the spliced resolution. -/
theorem a1op_legacy_ext_five_finrank :
    Module.finrank F2
      (((_root_.Ext F2 (ModuleCat A1op) 5).obj (Opposite.op rightTrivialModule)).obj
        rightTrivialModule : ModuleCat F2) = 4 := by
  let h := legacyExtFiveAsFreeHom.toLinearEquiv.trans
    (ModuleCat.homLinearEquiv : (P 4 ⟶ rightTrivialModule) ≃ₗ[F2]
      ((Fin 4 → A1op) →ₗ[A1op] F2))
  exact h.finrank_eq.trans (finrank_hom_free 4)

end

end SKEFTHawking.A1
