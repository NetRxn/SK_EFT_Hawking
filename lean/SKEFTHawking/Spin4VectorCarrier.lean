import SKEFTHawking.ADW.QuaternionSU2Sphere

/-!
# Central signs of the ADW Spin(4) carriers

The two central elements separate the off-diagonal vector action from the
Dirac action with trivial padding. The vector action occurs on matrix
coefficients under Dirac conjugation.
-/

namespace SKEFTHawking.ADW.Spin4VectorCarrier
open FiniteGrassmannCoframe Matrix

noncomputable section

abbrev Block := Matrix (Fin 2) (Fin 2) ℂ
abbrev Spinor := Fin 4 → ℂ

/-- Action on the upper right chiral block. -/
def vectorAction (U : Spin4) (X : Block) : Block :=
  U.1.val * X * U.2.valᴴ

private def doubleMinus : Spin4 := (minusIdentitySU2, minusIdentitySU2)

private theorem vectorAction_doubleMinus (X : Block) : vectorAction doubleMinus X = X := by
  change (-1 : Block) * X * (-1 : Block)ᴴ = X
  simp

private theorem vectorAction_specialSpin4 (X : Block) : vectorAction specialSpin4 X = -X := by
  change (-1 : Block) * X * (1 : Block)ᴴ = -X
  simp

private theorem dirac_doubleMinus : dirac doubleMinus = -1 := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ diracIndex
  change E (fromBlocks (-1 : Block) 0 0 (-1)) = -1
  have h := congrArg E (fromBlocks_neg (1 : Block) (0 : Block) (0 : Block) (1 : Block))
  simpa only [map_neg, fromBlocks_one, map_one, neg_zero] using h.symm

/-- Real-linear intertwiners into the ADW Dirac carrier with any trivial real
padding vanish. The domain can be any invariant real subspace of the chiral
block, and the action on the padding is the identity. -/
theorem intertwiner_eq_zero {P : Type*} [AddCommGroup P] [Module ℝ P]
    (W : Submodule ℝ Block)
    (stable : ∀ (U : Spin4) (X : W), vectorAction U X.val ∈ W)
    (f : W →ₗ[ℝ] Spinor × P)
    (equivariant : ∀ (U : Spin4) (X : W),
      f ⟨vectorAction U X.val, stable U X⟩ = ((dirac U) *ᵥ (f X).1, (f X).2)) :
    f = 0 := by
  ext X : 1
  change f X = (0, 0)
  have hFix : (⟨vectorAction doubleMinus X.val, stable doubleMinus X⟩ : W) = X :=
    Subtype.ext (vectorAction_doubleMinus X.val)
  have hNeg : (⟨vectorAction specialSpin4 X.val, stable specialSpin4 X⟩ : W) = -X :=
    Subtype.ext (vectorAction_specialSpin4 X.val)
  have hSpinor := congrArg Prod.fst (equivariant doubleMinus X)
  have hPadding := congrArg Prod.snd (equivariant specialSpin4 X)
  rw [hFix, dirac_doubleMinus] at hSpinor
  rw [hNeg, map_neg] at hPadding
  have : IsAddTorsionFree P := IsAddTorsionFree.of_isTorsionFree ℝ P
  refine Prod.ext (self_eq_neg.mp ?_) (neg_eq_self.mp hPadding)
  simpa [neg_mulVec] using hSpinor

open QuaternionSU2Sphere FiniteDiracQuaternionSpecialization

/-- The real-linear form of the executable quaternion block. -/
def quaternionBlockLinear : (Fin 4 → ℝ) →ₗ[ℝ] Block where
  toFun := realBlock
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionBlock] <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionBlock, Complex.real_smul] <;> ring

/-- The real carrier supplied by the executable quaternion block. -/
def quaternionBlocks : Submodule ℝ Block := LinearMap.range quaternionBlockLinear

/-- The executable block has four independent real coordinates. -/
theorem quaternionBlocks_finrank : Module.finrank ℝ quaternionBlocks = 4 := by
  have hi : Function.Injective quaternionBlockLinear := by
    intro x y h
    exact (coordinates_block x).symm.trans ((congrArg coordinates h).trans (coordinates_block y))
  calc
    Module.finrank ℝ quaternionBlocks = Module.finrank ℝ (Fin 4 → ℝ) :=
      (LinearEquiv.ofInjective quaternionBlockLinear hi).symm.finrank_eq
    _ = 4 := by simp

private theorem quaternionBlocks_dagger {X : Block} (hx : X ∈ quaternionBlocks) :
    Xᴴ ∈ quaternionBlocks := by
  obtain ⟨x, rfl⟩ := hx
  refine ⟨![x 0, -x 1, -x 2, -x 3], ?_⟩
  change realBlock _ = (realBlock x)ᴴ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionBlock, Matrix.conjTranspose_apply]

private theorem quaternionBlocks_left_mul (A : SU2) {X : Block} (hx : X ∈ quaternionBlocks) :
    A.val * X ∈ quaternionBlocks := by
  obtain ⟨x, rfl⟩ := hx
  exact ⟨(leftMap A (WithLp.toLp 2 x)).ofLp, block_leftMap A (WithLp.toLp 2 x)⟩

/-- The actual left-right action restricts to the executable real quaternion carrier. -/
theorem quaternionBlocks_stable (U : Spin4) (X : quaternionBlocks) :
    vectorAction U X.val ∈ quaternionBlocks := by
  have hL := quaternionBlocks_left_mul U.1 X.property
  have hR := quaternionBlocks_dagger (quaternionBlocks_left_mul U.2 (quaternionBlocks_dagger hL))
  simpa [vectorAction, Matrix.conjTranspose_mul] using hR

/-- The Hermitian off-diagonal block embedding uses the same chiral indices
and dagger as the source gamma matrices. -/
def offDiagonal : Block →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun X := Matrix.reindex diracIndex diracIndex (fromBlocks 0 X Xᴴ 0)
  map_add' X Y := by
    ext i j
    obtain ⟨i, rfl⟩ := diracIndex.surjective i
    obtain ⟨j, rfl⟩ := diracIndex.surjective j
    cases i <;> cases j <;> simp [Matrix.reindex_apply, Matrix.conjTranspose_add]
  map_smul' c X := by
    ext i j
    obtain ⟨i, rfl⟩ := diracIndex.surjective i
    obtain ⟨j, rfl⟩ := diracIndex.surjective j
    cases i <;> cases j <;> simp [Matrix.reindex_apply, Matrix.conjTranspose_smul]

theorem offDiagonal_injective : Function.Injective offDiagonal := by
  intro X Y h
  ext i j
  simpa [offDiagonal, Matrix.reindex_apply] using
    congrFun (congrFun h (diracIndex (Sum.inl i))) (diracIndex (Sum.inr j))

/-- Conjugation by the actual ADW Dirac matrix acts by the vector
representation on the embedded off-diagonal blocks. -/
theorem dirac_conjugation_offDiagonal (U : Spin4) (X : Block) :
    dirac U * offDiagonal X * (dirac U)ᴴ = offDiagonal (vectorAction U X) := by
  simp only [dirac, offDiagonal, Matrix.conjTranspose_reindex]
  let E := Matrix.reindexAlgEquiv ℂ ℂ diracIndex
  change E (fromBlocks U.1.val 0 0 U.2.val) * E (fromBlocks 0 X Xᴴ 0) *
    E (fromBlocks U.1.val 0 0 U.2.val)ᴴ =
    E (fromBlocks 0 (vectorAction U X) (vectorAction U X)ᴴ 0)
  rw [← map_mul, ← map_mul]
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.conjTranspose_zero, zero_mul, mul_zero, zero_add, add_zero]
  simp [vectorAction, Matrix.conjTranspose_mul, mul_assoc]

/-- Source order is minus the three imaginary axes, then the real unit. -/
def sourceAxis : Fin 4 → Fin 4 → ℝ :=
  ![![0,-1,0,0], ![0,0,-1,0], ![0,0,0,-1], ![1,0,0,0]]

theorem q_eq_realBlock (C : Fin 4) : q C = realBlock (sourceAxis C) := by
  have h2 (a b c d : ℝ) : ![a,b,c,d] 2 = c := rfl
  have h3 (a b c d : ℝ) : ![a,b,c,d] 3 = d := rfl
  ext i j
  fin_cases C <;> fin_cases i <;> fin_cases j <;>
    norm_num [q, σ_x, σ_y, σ_z, sourceAxis, quaternionBlock, Matrix.one_apply, h2, h3]

theorem q_mem (C : Fin 4) : q C ∈ quaternionBlocks :=
  ⟨sourceAxis C, (q_eq_realBlock C).symm⟩

/-- The ADW gamma matrices are the embedded source sigma-minus blocks. -/
theorem offDiagonal_q (C : Fin 4) : offDiagonal (q C) = gamma C := rfl

end
end SKEFTHawking.ADW.Spin4VectorCarrier
