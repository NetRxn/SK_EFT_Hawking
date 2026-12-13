import SKEFTHawking.ADW.FiniteGrassmannSourceAuxiliary
import SKEFTHawking.Spin4CurvatureGenerators
/-!
# The six chiral probes in the ordered ADW curvature coefficient

In the printed order γC γD γ5 the mixed pair (i,3) gives the same imaginary
quaternion in both chiral blocks. Its cyclic spatial partner gives opposite
signs. Half-difference and half-sum separate the two trace probes for any
matrix word F. This identifies independent test matrices, without requiring
the six probe values of a given F to be independent or even nonzero.

For the candidate four plus six action, the conjugation derivatives on the
six axes are two disjoint adjoint triples. The four vector columns already
come from the off-diagonal action. For this embedding the opposite product
vanishes. The exterior closure conclusion still requires containment and
stability. No step identifies external rotations with an internal matter
symmetry or selects this embedding over a doubled vector action.
-/

namespace SKEFTHawking.ADW.Spin4VectorCarrier
open FiniteGrassmannCoframe Matrix QuaternionSU2Sphere FiniteDiracQuaternionSpecialization
noncomputable section

abbrev Chiral := Matrix (Fin 4) (Fin 4) ℂ

def chiralDiag (A B : Block) : Chiral :=
  Matrix.reindex diracIndex diracIndex (fromBlocks A 0 0 B)

theorem curvature_diag (C D : Fin 4) :
    gamma C * gamma D * gamma5 = chiralDiag (q C * (q D)ᴴ) (-((q C)ᴴ * q D)) := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ diracIndex
  change E (fromBlocks 0 (q C) (q C)ᴴ 0) * E (fromBlocks 0 (q D) (q D)ᴴ 0) *
    E (fromBlocks 1 0 0 (-1)) =
    E (fromBlocks (q C * (q D)ᴴ) 0 0 (-((q C)ᴴ * q D)))
  rw [← map_mul, ← map_mul]
  simp [Matrix.fromBlocks_multiply]

private theorem spatial (i : Fin 3) :
    q i.castSucc = ![(-Complex.I) • σ_x, (-Complex.I) • σ_y, (-Complex.I) • σ_z] i := by
  fin_cases i <;> rfl

theorem q_skew (i : Fin 3) : (q i.castSucc)ᴴ = -q i.castSucc := by
  simp only [spatial]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [σ_x, σ_y, σ_z, Matrix.conjTranspose_apply]

theorem q_cyclic (i : Fin 3) : q (i+1).castSucc * q (i+2).castSucc = q i.castSucc := by
  simp only [spatial]
  have h1 (i : Fin 3) : i+1 = ![1,2,0] i := by decide +revert
  have h2 (i : Fin 3) : i+2 = ![2,0,1] i := by decide +revert
  have h3 (a b c : Block) : ![a,b,c] 2 = c := rfl
  rw [h1,h2]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [σ_x, σ_y, σ_z, Matrix.mul_apply, Fin.sum_univ_two, h3, Complex.I_mul_I]

theorem mixed_axis (i : Fin 3) :
    gamma i.castSucc * gamma 3 * gamma5 = chiralDiag (q i.castSucc) (q i.castSucc) := by
  have eq : q 3 = 1 := rfl
  simp [curvature_diag, q_skew, eq]

theorem spatial_axis (i : Fin 3) :
    gamma (i+1).castSucc * gamma (i+2).castSucc * gamma5 =
    chiralDiag (-q i.castSucc) (q i.castSucc) := by
  simp [curvature_diag, q_skew, q_cyclic]

theorem diag_mul (A B C D : Block) :
    chiralDiag A B * chiralDiag C D = chiralDiag (A * C) (B * D) := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ diracIndex
  change E (fromBlocks A 0 0 B) * E (fromBlocks C 0 0 D) =
    E (fromBlocks (A*C) 0 0 (B*D))
  rw [← map_mul]
  simp [Matrix.fromBlocks_multiply]

open FiniteGrassmannSourceAuxiliary

def probe (F : Curvature) (m n : Fin 4) (X : Chiral) : ℂ :=
  ∑ k, ∑ l, epsilon4 k l m n * trace (F k l * X)

theorem probe_add (F : Curvature) (m n : Fin 4) (X Y : Chiral) :
    probe F m n (X + Y) = probe F m n X + probe F m n Y := by
  simp [probe, mul_add, Matrix.trace_add, Finset.sum_add_distrib]

theorem probe_neg (F : Curvature) (m n : Fin 4) (X : Chiral) :
    probe F m n (-X) = -probe F m n X := by
  simp [probe, Finset.sum_neg_distrib]

def leftAxis (i : Fin 3) : Chiral := chiralDiag (q i.castSucc) 0
def rightAxis (i : Fin 3) : Chiral := chiralDiag 0 (q i.castSucc)

theorem mixed_decomp (i : Fin 3) :
    chiralDiag (q i.castSucc) (q i.castSucc) = leftAxis i + rightAxis i := by
  ext a b
  obtain ⟨a,rfl⟩ := diracIndex.surjective a
  obtain ⟨b,rfl⟩ := diracIndex.surjective b
  cases a <;> cases b <;> simp [leftAxis, rightAxis, chiralDiag, Matrix.reindex_apply]

theorem spatial_decomp (i : Fin 3) :
    chiralDiag (-q i.castSucc) (q i.castSucc) = -leftAxis i + rightAxis i := by
  ext a b
  obtain ⟨a,rfl⟩ := diracIndex.surjective a
  obtain ⟨b,rfl⟩ := diracIndex.surjective b
  cases a <;> cases b <;> simp [leftAxis, rightAxis, chiralDiag, Matrix.reindex_apply]

/-- Recover both probes from the ordered curvature coefficients before polynomial
collection. Matrix order fixes the chirality sign. No assumption about plaquette closure. -/
theorem probe_split (F : Curvature) (m n : Fin 4) (i : Fin 3) :
    let M := curvatureCoefficient F m n i.castSucc 3
    let S := curvatureCoefficient F m n (i+1).castSucc (i+2).castSucc
    (M - S) / 2 = probe F m n (leftAxis i) ∧
    (M + S) / 2 = probe F m n (rightAxis i) := by
  have eq (a b : Fin 4) :
      curvatureCoefficient F m n a b = probe F m n (gamma a * gamma b * gamma5) := by
    simp only [curvatureCoefficient, probe, mul_assoc]
  simp only [eq, mixed_axis, spatial_axis, mixed_decomp, spatial_decomp, probe_add, probe_neg]
  constructor <;> ring

theorem diag_conjugate (U : Spin4) (A B : Block) :
    dirac U * chiralDiag A B * (dirac U)ᴴ =
      chiralDiag (U.1.val * A * U.1.valᴴ) (U.2.val * B * U.2.valᴴ) := by
  have eq : (dirac U)ᴴ = chiralDiag U.1.valᴴ U.2.valᴴ := by
    simp only [dirac, chiralDiag, Matrix.conjTranspose_reindex,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]
  rw [eq]
  exact (congrArg (· * chiralDiag U.1.valᴴ U.2.valᴴ) (diag_mul U.1.val U.2.val A B)).trans
    (diag_mul _ _ _ _)

theorem left_fixes_right (U : SU2) (i : Fin 3) :
    dirac (U,1) * rightAxis i * (dirac (U,1))ᴴ = rightAxis i := by
  simp [rightAxis, diag_conjugate]

theorem right_fixes_left (U : SU2) (i : Fin 3) :
    dirac (1,U) * leftAxis i * (dirac (1,U))ᴴ = leftAxis i := by
  simp [leftAxis, diag_conjugate]

def adAxis (A X : Chiral) := A * X - X * A

theorem opposite_ad (i j : Fin 3) (A B : Block) :
    adAxis (leftAxis i) (adAxis (rightAxis j) (chiralDiag A B)) = 0 := by
  simp [adAxis, leftAxis, rightAxis, mul_sub, sub_mul, diag_mul]

def axisSum (x : Fin 3 → ℝ) : Block := sourceBlock ![0,x 0,x 1,x 2]

private theorem axisSum_zero : axisSum 0 = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [axisSum,sourceBlock,changeSigns,quaternionBlock]

theorem axisSum_inj : Function.Injective axisSum := by
  intro x y h
  have h' := congrArg coordinates h
  simp only [axisSum, sourceBlock, coordinates_block] at h'
  funext i
  fin_cases i
  · simpa [changeSigns] using congrFun h' 1
  · simpa [changeSigns] using congrFun h' 2
  · simpa [changeSigns] using congrFun h' 3

theorem diag_inj {A B C D : Block} (h : chiralDiag A B = chiralDiag C D) :
    A = C ∧ B = D := by
  constructor
  · ext i j
    simpa [chiralDiag, Matrix.reindex_apply] using congrFun (congrFun h (diracIndex (.inl i))) (diracIndex (.inl j))
  · ext i j
    simpa [chiralDiag, Matrix.reindex_apply] using congrFun (congrFun h (diracIndex (.inr i))) (diracIndex (.inr j))

/-- The two triples of imaginary quaternion coefficients are real. -/
def sixAxes (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) := chiralDiag (axisSum x.1) (axisSum x.2)
theorem sixAxes_inj : Function.Injective sixAxes := by
  intro x y h
  obtain ⟨l,r⟩ := diag_inj h
  exact Prod.ext (axisSum_inj l) (axisSum_inj r)

theorem sixAxes_basis (i : Fin 3) :
    sixAxes (Pi.single i 1,0) = leftAxis i ∧ sixAxes (0,Pi.single i 1) = rightAxis i := by
  have h : axisSum (Pi.single i 1) = q i.castSucc := by
    have block : axisSum (Pi.single i 1) = sourceBlock (Pi.single i.succ 1) := by
      unfold axisSum
      congr 1
      funext a
      fin_cases i <;> fin_cases a <;> simp
    rw [block, sourceBlock_basis]
    have eq : i.succ + 3 = i.castSucc := by fin_cases i <;> rfl
    rw [eq]
  simp [sixAxes, leftAxis, rightAxis, axisSum_zero, h]

open Spin10.Exterior

abbrev AxisOrder := (Fin 4 ⊕ (Fin 3 ⊕ Fin 3)) ≃ Axis

def vectorAxes (π : AxisOrder) : Fin 4 ↪ Axis := Function.Embedding.inl.trans π.toEmbedding

def readSix (π : AxisOrder) (x : Axis → ℝ) : Chiral :=
  sixAxes (fun i => x (π (.inr (.inl i))), fun i => x (π (.inr (.inr i))))

theorem readSix_inj (π : AxisOrder) {x y : Axis → ℝ} (h : readSix π x = readSix π y)
    (hv : ∀ i, x (vectorAxes π i) = y (vectorAxes π i)) : x = y := by
  obtain ⟨l,r⟩ := Prod.mk.inj (sixAxes_inj h)
  funext a
  obtain ⟨a,rfl⟩ := π.surjective a
  rcases a with i|i|i
  · exact hv i
  · exact congrFun l i
  · exact congrFun r i

theorem readSix_zero (π : AxisOrder) : readSix π 0 = 0 := by
  change chiralDiag (axisSum 0) (axisSum 0) = 0
  rw [axisSum_zero]
  ext i j
  obtain ⟨i,rfl⟩ := diracIndex.surjective i
  obtain ⟨j,rfl⟩ := diracIndex.surjective j
  cases i <;> cases j <;> simp [chiralDiag, Matrix.reindex_apply]

/-- Injectivity on the complement converts vanishing nested commutators into
a matrix product identity. Both readout equations are proved below. -/
theorem opposite_of_readout (π : AxisOrder) (B : Turn → Matrix Axis Axis ℝ)
    (h : CurvatureSupport (vectorAxes π) B)
    (hl : ∀ x, readSix π (B .leftI *ᵥ x) = adAxis (leftAxis 0) (readSix π x))
    (hr : ∀ x, readSix π (B .rightI *ᵥ x) = adAxis (rightAxis 0) (readSix π x)) :
    B .leftI * B .rightI = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  apply readSix_inj π
  · rw [hl,hr,readSix_zero]
    exact opposite_ad _ _ _ _
  · intro i
    simp [Matrix.mulVec, dotProduct, h.row]

def adI (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![0,-(2 * x 2),2 * x 1]

theorem axisSum_linear (x : Fin 3 → ℝ) :
    axisSum x = x 0 • q 0 + x 1 • q 1 + x 2 • q 2 := by
  have q2 : q 2 = (-Complex.I) • σ_z := rfl
  have q1 : q 1 = (-Complex.I) • σ_y := rfl
  have q0 : q 0 = (-Complex.I) • σ_x := rfl
  have c2 (a b c d : ℝ) : ![a,b,c,d] 2 = c := rfl
  have c3 (a b c d : ℝ) : ![a,b,c,d] 3 = d := rfl
  rw [q2,q1,q0]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [σ_x, σ_y, σ_z, axisSum, sourceBlock, changeSigns, quaternionBlock,
      Complex.real_smul, c2, c3] <;> ring

theorem calc_adI (x : Fin 3 → ℝ) :
    q 0 * axisSum x - axisSum x * q 0 = axisSum (adI x) := by
  have h01 : q 0 * q 1 = q 2 := q_cyclic 2
  have h20 : q 2 * q 0 = q 1 := q_cyclic 1
  have h0 : (q 0)ᴴ = -q 0 := q_skew 0
  have h1 : (q 1)ᴴ = -q 1 := q_skew 1
  have h2 : (q 2)ᴴ = -q 2 := q_skew 2
  have h10 := congrArg Matrix.conjTranspose h01
  have h02 := congrArg Matrix.conjTranspose h20
  simp only [Matrix.conjTranspose_mul, h0, h1, h2, neg_mul, mul_neg, neg_neg] at h10 h02
  simp only [axisSum_linear, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h01, h02, h10, h20]
  change _ = (0 : ℝ) • q 0 + (-(2 * x 2)) • q 1 + (2 * x 1) • q 2
  module

def adJ (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![2 * x 2,0,-(2 * x 0)]

theorem calc_adJ (x : Fin 3 → ℝ) :
    q 1 * axisSum x - axisSum x * q 1 = axisSum (adJ x) := by
  have h01 : q 0 * q 1 = q 2 := q_cyclic 2
  have h12 : q 1 * q 2 = q 0 := q_cyclic 0
  have h0 : (q 0)ᴴ = -q 0 := q_skew 0
  have h1 : (q 1)ᴴ = -q 1 := q_skew 1
  have h2 : (q 2)ᴴ = -q 2 := q_skew 2
  have h10 := congrArg Matrix.conjTranspose h01
  have h21 := congrArg Matrix.conjTranspose h12
  simp only [Matrix.conjTranspose_mul, h0, h1, h2, neg_mul, mul_neg, neg_neg] at h10 h21
  simp only [axisSum_linear, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h01, h21, h10, h12]
  change _ = (2 * x 2) • q 0 + (0 : ℝ) • q 1 + (-(2 * x 0)) • q 2
  module

theorem diag_sub (A B C D : Block) :
    chiralDiag A B - chiralDiag C D = chiralDiag (A-C) (B-D) := by
  ext a b
  obtain ⟨a,rfl⟩ := diracIndex.surjective a
  obtain ⟨b,rfl⟩ := diracIndex.surjective b
  cases a <;> cases b <;> simp [chiralDiag, Matrix.reindex_apply]

def leftIndex (π : AxisOrder) (i : Fin 3) := π (.inr (.inl i))
def rightIndex (π : AxisOrder) (i : Fin 3) := π (.inr (.inr i))

/-- Infinitesimal adjoint rotations in the ordered basis of the trace probes.
The factor two comes from the commutator, as checked in `curvature_deriv`. -/
def adjointRotation (π : AxisOrder) : Turn → Matrix Axis Axis ℝ
  | .leftI => (-2 : ℝ) • planeRotation (leftIndex π 1) (leftIndex π 2)
  | .rightI => (-2 : ℝ) • planeRotation (rightIndex π 1) (rightIndex π 2)
  | .leftJ => (-2 : ℝ) • planeRotation (leftIndex π 2) (leftIndex π 0)
  | .rightJ => (-2 : ℝ) • planeRotation (rightIndex π 2) (rightIndex π 0)

theorem adjoint_supported (π : AxisOrder) :
    CurvatureSupport (vectorAxes π) (adjointRotation π) := by
  constructor <;> intro r i x <;> cases r <;>
    simp [adjointRotation, planeRotation, leftIndex, rightIndex, vectorAxes]

theorem left_rotation (π : AxisOrder) (x : Axis → ℝ) :
    readSix π (adjointRotation π .leftI *ᵥ x) = adAxis (leftAxis 0) (readSix π x) := by
  have h : (fun i => (adjointRotation π .leftI *ᵥ x) (leftIndex π i)) =
      adI (fun i => x (leftIndex π i)) := by
    funext i
    fin_cases i <;> simp +decide [adjointRotation, planeRotation, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.single_mulVec, leftIndex, adI]
  have z : (fun i => (adjointRotation π .leftI *ᵥ x) (rightIndex π i)) = 0 := by
    funext i
    simp [adjointRotation, planeRotation, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.single_mulVec, leftIndex, rightIndex]
  unfold readSix sixAxes adAxis leftAxis
  unfold leftIndex at h
  unfold rightIndex at z
  dsimp only
  rw [h,z,diag_mul,diag_mul,diag_sub]
  simp only [axisSum_zero, zero_mul, mul_zero, sub_zero]
  exact congrArg (fun A => chiralDiag A 0) (calc_adI _).symm

theorem right_rotation (π : AxisOrder) (x : Axis → ℝ) :
    readSix π (adjointRotation π .rightI *ᵥ x) = adAxis (rightAxis 0) (readSix π x) := by
  have h : (fun i => (adjointRotation π .rightI *ᵥ x) (rightIndex π i)) =
      adI (fun i => x (rightIndex π i)) := by
    funext i
    fin_cases i <;> simp +decide [adjointRotation, planeRotation, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.single_mulVec, rightIndex, adI]
  have z : (fun i => (adjointRotation π .rightI *ᵥ x) (leftIndex π i)) = 0 := by
    funext i
    simp [adjointRotation, planeRotation, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.single_mulVec, rightIndex, leftIndex]
  unfold readSix sixAxes adAxis rightAxis
  unfold rightIndex at h
  unfold leftIndex at z
  dsimp only
  rw [z,h,diag_mul,diag_mul,diag_sub]
  simp only [axisSum_zero, zero_mul, mul_zero, sub_zero]
  exact congrArg (fun A => chiralDiag 0 A) (calc_adI _).symm

theorem left_rotation_J (π : AxisOrder) (x : Axis → ℝ) :
    readSix π (adjointRotation π .leftJ *ᵥ x) = adAxis (leftAxis 1) (readSix π x) := by
  have h : (fun i => (adjointRotation π .leftJ *ᵥ x) (leftIndex π i)) =
      adJ (fun i => x (leftIndex π i)) := by
    funext i
    fin_cases i <;> simp +decide [adjointRotation, planeRotation, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.single_mulVec, leftIndex, adJ]
  have z : (fun i => (adjointRotation π .leftJ *ᵥ x) (rightIndex π i)) = 0 := by
    funext i
    simp [adjointRotation, planeRotation, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.single_mulVec, leftIndex, rightIndex]
  unfold readSix sixAxes adAxis leftAxis
  unfold leftIndex at h
  unfold rightIndex at z
  dsimp only
  rw [h,z,diag_mul,diag_mul,diag_sub]
  simp only [axisSum_zero, zero_mul, mul_zero, sub_zero]
  exact congrArg (fun A => chiralDiag A 0) (calc_adJ _).symm

theorem right_rotation_J (π : AxisOrder) (x : Axis → ℝ) :
    readSix π (adjointRotation π .rightJ *ᵥ x) = adAxis (rightAxis 1) (readSix π x) := by
  have h : (fun i => (adjointRotation π .rightJ *ᵥ x) (rightIndex π i)) =
      adJ (fun i => x (rightIndex π i)) := by
    funext i
    fin_cases i <;> simp +decide [adjointRotation, planeRotation, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.single_mulVec, rightIndex, adJ]
  have z : (fun i => (adjointRotation π .rightJ *ᵥ x) (leftIndex π i)) = 0 := by
    funext i
    simp [adjointRotation, planeRotation, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.single_mulVec, rightIndex, leftIndex]
  unfold readSix sixAxes adAxis rightAxis
  unfold rightIndex at h
  unfold leftIndex at z
  dsimp only
  rw [z,h,diag_mul,diag_mul,diag_sub]
  simp only [axisSum_zero, zero_mul, mul_zero, sub_zero]
  exact congrArg (fun A => chiralDiag 0 A) (calc_adJ _).symm

/-- Conditional exterior closure for this choice of ten real axes and its
four generators. The additional operators must preserve the visible sector. -/
theorem top_of_source_axes (π : AxisOrder) {W : Submodule ℂ State} (hw : visible ≤ W)
    (T : Turn → Module.End ℂ State) (hT : ∀ r, ∀ v ∈ visible, T r v ∈ visible)
    (stable : ∀ r, ∀ v ∈ W, (T r + spinGenerator
      (combinedGenerator (vectorAxes π) (adjointRotation π) r)) v ∈ W) :
    W = ⊤ := by
  have h := adjoint_supported π
  have hop := opposite_of_readout π _ h (left_rotation π) (right_rotation π)
  refine top_of_curvature_generators _ _ h hop ?_ hw T hT stable
  intro r x y
  cases r <;> simp only [adjointRotation, Matrix.smul_apply, smul_eq_mul] <;>
    rw [planeRotation_skew _ _ x y, mul_neg]

open scoped Matrix.Norms.Operator

def chiralCLM : (Block × Block) →L[ℝ] Chiral :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Block × Block) (F' := Chiral) {
    toFun := fun p => chiralDiag p.1 p.2
    map_add' := by
      intro x y
      ext i j
      obtain ⟨i,rfl⟩ := diracIndex.surjective i
      obtain ⟨j,rfl⟩ := diracIndex.surjective j
      cases i <;> cases j <;> simp [chiralDiag, Matrix.reindex_apply]
    map_smul' := by
      intro a x
      ext i j
      obtain ⟨i,rfl⟩ := diracIndex.surjective i
      obtain ⟨j,rfl⟩ := diracIndex.surjective j
      cases i <;> cases j <;> simp [chiralDiag, Matrix.reindex_apply]
  }

/-- Spatial indices give unitary rotations. The fourth index gives a scalar curve.
The conjugation derivatives below use only indices zero and one. -/
def rotor (i : Fin 4) (t : ℝ) : Block :=
  Real.cos t • (1 : Block) + Real.sin t • q i

theorem rotor_I (t : ℝ) : (curve .leftI t).1.val = rotor 0 t := by
  have c2 (a b c d : ℝ) : ![a,b,c,d] 2 = c := rfl
  have c3 (a b c d : ℝ) : ![a,b,c,d] 3 = d := rfl
  change quaternionBlock Complex.I (fun i => (![Real.cos t, -Real.sin t, 0, 0] i : ℝ)) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quaternionBlock, rotor, q, σ_x, Matrix.one_apply, Complex.real_smul, c2, c3]

theorem rotor_J (t : ℝ) : (curve .leftJ t).1.val = rotor 1 t := by
  have c2 (a b c d : ℝ) : ![a,b,c,d] 2 = c := rfl
  have c3 (a b c d : ℝ) : ![a,b,c,d] 3 = d := rfl
  change quaternionBlock Complex.I (fun i => (![Real.cos t, 0, -Real.sin t, 0] i : ℝ)) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quaternionBlock, rotor, q, σ_y, Matrix.one_apply, Complex.real_smul, c2, c3]

theorem rotor_deriv (i : Fin 4) : HasDerivAt (rotor i) (q i) 0 := by
  simpa [rotor] using! ((Real.hasDerivAt_cos 0).smul_const (1 : Block)).add
    ((Real.hasDerivAt_sin 0).smul_const (q i))

def tangentMatrix : Turn → Chiral
  | .leftI => leftAxis 0
  | .rightI => rightAxis 0
  | .leftJ => leftAxis 1
  | .rightJ => rightAxis 1

theorem dirac_curve_deriv (r : Turn) :
    HasDerivAt (fun t => dirac (curve r t)) (tangentMatrix r) 0 := by
  have h (i : Fin 4) := chiralCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((rotor_deriv i).prodMk (hasDerivAt_const (0 : ℝ) (1 : Block)))
  have k (i : Fin 4) := chiralCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) (1 : Block)).prodMk (rotor_deriv i))
  cases r
  · change HasDerivAt (fun t => chiralDiag (curve .leftI t).1.val 1) _ _
    simp_rw [rotor_I]
    exact h 0
  · change HasDerivAt (fun t => chiralDiag 1 (curve .leftI t).1.val) _ _
    simp_rw [rotor_I]
    exact k 0
  · change HasDerivAt (fun t => chiralDiag (curve .leftJ t).1.val 1) _ _
    simp_rw [rotor_J]
    exact h 1
  · change HasDerivAt (fun t => chiralDiag 1 (curve .leftJ t).1.val) _ _
    simp_rw [rotor_J]
    exact k 1

theorem tangent_skew (r : Turn) : star (tangentMatrix r) = -tangentMatrix r := by
  have l (i : Fin 3) : star (leftAxis i) = -leftAxis i := by
    simp only [Matrix.star_eq_conjTranspose, leftAxis, chiralDiag,
      Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose, q_skew, Matrix.conjTranspose_zero]
    ext x y
    obtain ⟨x,rfl⟩ := diracIndex.surjective x
    obtain ⟨y,rfl⟩ := diracIndex.surjective y
    cases x <;> cases y <;> simp [Matrix.reindex_apply]
  have k (i : Fin 3) : star (rightAxis i) = -rightAxis i := by
    simp only [Matrix.star_eq_conjTranspose, rightAxis, chiralDiag,
      Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose, q_skew, Matrix.conjTranspose_zero]
    ext x y
    obtain ⟨x,rfl⟩ := diracIndex.surjective x
    obtain ⟨y,rfl⟩ := diracIndex.surjective y
    cases x <;> cases y <;> simp [Matrix.reindex_apply]
  cases r <;> simp only [tangentMatrix,l,k]

/-- The actual source Dirac matrix, differentiated on the same four circles
used for the vector generators, gives exactly the six-axis rotations. -/
theorem curvature_deriv (π : AxisOrder) (r : Turn) (x : Axis → ℝ) :
    HasDerivAt (fun t => dirac (curve r t) * readSix π x * (dirac (curve r t))ᴴ)
      (readSix π (adjointRotation π r *ᵥ x)) 0 := by
  have ha : readSix π (adjointRotation π r *ᵥ x) = adAxis (tangentMatrix r) (readSix π x) := by
    cases r
    · exact left_rotation π x
    · exact right_rotation π x
    · exact left_rotation_J π x
    · exact right_rotation_J π x
  rw [ha]
  let S : Chiral →ₗ[ℝ] Chiral := {
    toFun := star
    map_add' := star_add
    map_smul' := fun a x => by simp [star_smul] }
  have h := dirac_curve_deriv r
  have hs : HasDerivAt (fun t => star (dirac (curve r t))) (star (tangentMatrix r)) 0 :=
    S.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  simpa [curve_zero, dirac_identity, tangent_skew, adAxis, sub_eq_add_neg,
    ← Matrix.star_eq_conjTranspose] using! (h.mul_const (readSix π x)).mul hs

end
end SKEFTHawking.ADW.Spin4VectorCarrier
