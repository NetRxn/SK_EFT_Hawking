import Mathlib.LinearAlgebra.Matrix.Kronecker
import SKEFTHawking.QuantumNetwork.DiamondNorm
import SKEFTHawking.QuantumNetwork.HelstromDiscrimination

/-!
A linear map on a memory, acting beside a spectator system.

The joint index is `S × E`, system first. A linear map on the memory `E` lifts to the joint
matrices by acting on every block at a fixed pair of system indices. The lift acts on a
product through its memory factor, is functorial, commutes with left and right
multiplication by system matrices, and moves across a trace pairing to the lift of the
trace dual. The lift of a map in Kraus form is the Kraus map of the operators beside the
identity of the system, so it preserves positivity. The marginal is the partial trace over
the memory. A trace-preserving map keeps the marginal, and the lift of the map that resets
the memory to a fixed state is the marginal times that state. A projection on one factor
beside the identity of the other is an effect.
-/

noncomputable section
open Matrix SKEFTHawking.QuantumNetwork
open scoped Kronecker ComplexOrder

namespace SKEFTHawking.FiniteMemoryLift

variable {S E : Type*}

/-- The block of a joint matrix at a pair of system indices. -/
def block (Z : Matrix (S × E) (S × E) ℂ) (s t : S) : Matrix E E ℂ := fun e f => Z (s, e) (t, f)

/-- The entries of a block are the entries of the joint matrix at its system indices. -/
theorem block_apply (Z : Matrix (S × E) (S × E) ℂ) (s t : S) (e f : E) :
    block Z s t e f = Z (s, e) (t, f) := rfl

/-- A joint matrix is determined by its blocks. -/
theorem ext_block {Z W : Matrix (S × E) (S × E) ℂ} (h : ∀ s t, block Z s t = block W s t) :
    Z = W := by
  ext ⟨s, e⟩ ⟨t, f⟩
  exact congrFun (congrFun (h s t) e) f

/-- The blocks of a sum are the sums of the blocks. -/
theorem block_add (Z W : Matrix (S × E) (S × E) ℂ) (s t : S) :
    block (Z + W) s t = block Z s t + block W s t := rfl

/-- The blocks of a difference are the differences of the blocks. -/
theorem block_sub (Z W : Matrix (S × E) (S × E) ℂ) (s t : S) :
    block (Z - W) s t = block Z s t - block W s t := rfl

/-- The blocks of a multiple are the multiples of the blocks. -/
theorem block_smul (c : ℂ) (Z : Matrix (S × E) (S × E) ℂ) (s t : S) :
    block (c • Z) s t = c • block Z s t := rfl

/-- The blocks of the zero matrix are zero. -/
theorem block_zero (s t : S) : block (0 : Matrix (S × E) (S × E) ℂ) s t = 0 := rfl

/-- The blocks of a product are the multiples of its memory factor. -/
theorem block_kronecker (A : Matrix S S ℂ) (X : Matrix E E ℂ) (s t : S) :
    block (A ⊗ₖ X) s t = A s t • X := rfl

/-- The block of the adjoint at a pair of system indices is the adjoint of the block at
the swapped pair. -/
theorem block_conjTranspose (Z : Matrix (S × E) (S × E) ℂ) (s t : S) :
    block Zᴴ s t = (block Z t s)ᴴ := rfl

/-- A linear map on the memory, acting on every block of a joint matrix. -/
def lift (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ) :
    Matrix (S × E) (S × E) ℂ →ₗ[ℂ] Matrix (S × E) (S × E) ℂ where
  toFun Z := fun p q => Φ (block Z p.1 q.1) p.2 q.2
  map_add' Z W := by
    ext p q
    change Φ (block (Z + W) p.1 q.1) p.2 q.2 = _
    rw [block_add, map_add]
    rfl
  map_smul' c Z := by
    ext p q
    change Φ (block (c • Z) p.1 q.1) p.2 q.2 = _
    rw [block_smul, map_smul]
    rfl

/-- The blocks of a lifted map are the images of the blocks. -/
theorem block_lift (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ) (Z : Matrix (S × E) (S × E) ℂ)
    (s t : S) : block (lift Φ Z) s t = Φ (block Z s t) := rfl

/-- The lift acts on a product through its memory factor. -/
theorem lift_kronecker (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ) (A : Matrix S S ℂ)
    (X : Matrix E E ℂ) : lift Φ (A ⊗ₖ X) = A ⊗ₖ Φ X :=
  ext_block fun s t => by rw [block_lift, block_kronecker, block_kronecker, map_smul]

/-- The lift of the identity is the identity. -/
theorem lift_id : lift (S := S) (LinearMap.id : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ) =
    LinearMap.id :=
  LinearMap.ext fun _ => ext_block fun _ _ => rfl

/-- The lift of a composite is the composite of the lifts. -/
theorem lift_comp (Φ Ψ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ) :
    lift (S := S) (Φ ∘ₗ Ψ) = lift Φ ∘ₗ lift Ψ :=
  LinearMap.ext fun _ => ext_block fun _ _ => rfl

/-- The lift of a sum of maps is the sum of the lifts. -/
theorem lift_add (Φ Ψ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ) :
    lift (S := S) (Φ + Ψ) = lift Φ + lift Ψ :=
  LinearMap.ext fun _ => ext_block fun _ _ => rfl

/-- The lift of a difference of maps is the difference of the lifts. -/
theorem lift_sub (Φ Ψ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ) :
    lift (S := S) (Φ - Ψ) = lift Φ - lift Ψ :=
  LinearMap.ext fun _ => ext_block fun _ _ => rfl

/-- The lift of a unital map is unital. -/
theorem lift_one [DecidableEq S] [DecidableEq E] (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ)
    (h1 : Φ 1 = 1) : lift Φ (1 : Matrix (S × E) (S × E) ℂ) = 1 := by
  rw [← Matrix.one_kronecker_one (m := S) (n := E), lift_kronecker, h1]

/-- The lift of a multiple of a map is the multiple of the lift. -/
theorem lift_smul (c : ℂ) (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ) :
    lift (S := S) (c • Φ) = c • lift Φ :=
  LinearMap.ext fun _ => ext_block fun _ _ => rfl

/-- The lift of a map that commutes with the adjoint commutes with the adjoint. -/
theorem lift_conjTranspose (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ)
    (hΦ : ∀ X, Φ Xᴴ = (Φ X)ᴴ) (Z : Matrix (S × E) (S × E) ℂ) :
    lift Φ Zᴴ = (lift Φ Z)ᴴ :=
  ext_block fun s t => by
    rw [block_lift, block_conjTranspose, hΦ, block_conjTranspose, block_lift]

/-- The lift of a map that commutes with the adjoint preserves Hermitian matrices. -/
theorem lift_isHermitian (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ)
    (hΦ : ∀ X, Φ Xᴴ = (Φ X)ᴴ) {Z : Matrix (S × E) (S × E) ℂ} (hZ : Z.IsHermitian) :
    (lift Φ Z).IsHermitian := by
  rw [Matrix.IsHermitian, ← lift_conjTranspose Φ hΦ, hZ.eq]

section Fintype

variable [Fintype E]

/-- The marginal on the system: the partial trace over the memory, for any finite memory
and any system index type. -/
def marginal : Matrix (S × E) (S × E) ℂ →ₗ[ℂ] Matrix S S ℂ where
  toFun Z := fun s t => (block Z s t).trace
  map_add' Z W := by
    ext s t
    change (block (Z + W) s t).trace = _
    rw [block_add, Matrix.trace_add]
    rfl
  map_smul' c Z := by
    ext s t
    change (block (c • Z) s t).trace = _
    rw [block_smul, Matrix.trace_smul]
    rfl

/-- An entry of the marginal is the trace of the block at its indices. -/
theorem marginal_apply (Z : Matrix (S × E) (S × E) ℂ) (s t : S) :
    marginal Z s t = (block Z s t).trace := rfl

/-- On index types `Fin m × Fin k` the marginal is the partial trace over the second
factor. -/
theorem marginal_eq_partialTrace {m k : ℕ} (Z : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) :
    marginal Z = partialTrace Z := rfl

/-- The marginal of a product is the system factor times the trace of the memory factor. -/
theorem marginal_kronecker (A : Matrix S S ℂ) (X : Matrix E E ℂ) :
    marginal (A ⊗ₖ X) = X.trace • A := by
  ext s t
  rw [marginal_apply, block_kronecker, Matrix.trace_smul, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_comm]

/-- A trace-preserving map on the memory keeps the marginal. -/
theorem marginal_lift (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ)
    (htr : ∀ X, (Φ X).trace = X.trace) (Z : Matrix (S × E) (S × E) ℂ) :
    marginal (lift Φ Z) = marginal Z := by
  ext s t
  rw [marginal_apply, block_lift, htr, marginal_apply]

/-- The lift of the map that resets the memory to `ρ` is the marginal times `ρ`. -/
theorem lift_reset (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ) (ρ : Matrix E E ℂ)
    (hΦ : ∀ X, Φ X = X.trace • ρ) (Z : Matrix (S × E) (S × E) ℂ) :
    lift Φ Z = marginal Z ⊗ₖ ρ :=
  ext_block fun s t => by rw [block_lift, hΦ, block_kronecker, marginal_apply]

variable [Fintype S]

/-- The marginal keeps the trace. -/
theorem trace_marginal (Z : Matrix (S × E) (S × E) ℂ) : (marginal Z).trace = Z.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, marginal_apply, block_apply,
    Fintype.sum_prod_type]

/-- A trace-preserving map on the memory lifts to a trace-preserving map. -/
theorem trace_lift (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ)
    (htr : ∀ X, (Φ X).trace = X.trace) (Z : Matrix (S × E) (S × E) ℂ) :
    (lift Φ Z).trace = Z.trace := by
  rw [← trace_marginal, marginal_lift Φ htr, trace_marginal]

/-- The trace of a product of joint matrices, summed over pairs of blocks. -/
theorem trace_mul_eq_sum_block (Z W : Matrix (S × E) (S × E) ℂ) :
    (Z * W).trace = ∑ s, ∑ t, (block Z s t * block W t s).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, block_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Finset.sum_comm

/-- A trace pairing moves the lift of a state map `Φ` to the lift of its trace dual `Ψ`,
in the convention `tr (F * Φ X) = tr (Ψ F * X)` of a reversible pair. -/
theorem trace_mul_lift (Φ Ψ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ)
    (hdual : ∀ F X, (F * Φ X).trace = (Ψ F * X).trace) (W Z : Matrix (S × E) (S × E) ℂ) :
    (W * lift Φ Z).trace = (lift Ψ W * Z).trace := by
  simp only [trace_mul_eq_sum_block, block_lift, hdual]

variable [DecidableEq E]

/-- The blocks of a joint matrix multiplied on the left and on the right by system
matrices. -/
theorem block_local (L M : Matrix S S ℂ) (Z : Matrix (S × E) (S × E) ℂ) (s t : S) :
    block ((L ⊗ₖ (1 : Matrix E E ℂ)) * Z * (M ⊗ₖ (1 : Matrix E E ℂ))) s t =
      ∑ a, ∑ b, (L s a * M b t) • block Z a b := by
  ext e f
  simp only [block_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- A lifted map commutes with left and right multiplication by system matrices. -/
theorem lift_local (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ) (L M : Matrix S S ℂ)
    (Z : Matrix (S × E) (S × E) ℂ) :
    lift Φ ((L ⊗ₖ (1 : Matrix E E ℂ)) * Z * (M ⊗ₖ (1 : Matrix E E ℂ))) =
      (L ⊗ₖ (1 : Matrix E E ℂ)) * lift Φ Z * (M ⊗ₖ (1 : Matrix E E ℂ)) :=
  ext_block fun s t => by
    simp only [block_lift, block_local, map_sum, map_smul]

/-- The marginal of a joint matrix multiplied on the left and on the right by system
matrices. -/
theorem marginal_local (L M : Matrix S S ℂ) (Z : Matrix (S × E) (S × E) ℂ) :
    marginal ((L ⊗ₖ (1 : Matrix E E ℂ)) * Z * (M ⊗ₖ (1 : Matrix E E ℂ))) =
      L * marginal Z * M := by
  ext s t
  simp only [marginal_apply, block_local, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

variable [DecidableEq S]

omit [DecidableEq E] in
/-- The blocks of a joint matrix multiplied on the left and on the right by memory
matrices. -/
theorem block_memory (K L : Matrix E E ℂ) (Z : Matrix (S × E) (S × E) ℂ) (s t : S) :
    block (((1 : Matrix S S ℂ) ⊗ₖ K) * Z * ((1 : Matrix S S ℂ) ⊗ₖ L)) s t =
      K * block Z s t * L := by
  ext e f
  simp only [block_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

omit [DecidableEq E] in
/-- A map in Kraus form lifts to the Kraus map of the operators beside the identity of the
system. -/
theorem lift_krausMap {m : ℕ} (K : Fin m → Matrix E E ℂ) (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ)
    (hΦ : ∀ X, Φ X = krausMap K X) (Z : Matrix (S × E) (S × E) ℂ) :
    lift Φ Z = krausMap (fun k => (1 : Matrix S S ℂ) ⊗ₖ K k) Z :=
  ext_block fun s t => by
    have hsum :
        block (∑ k, ((1 : Matrix S S ℂ) ⊗ₖ K k) * Z * ((1 : Matrix S S ℂ) ⊗ₖ K k)ᴴ) s t =
          ∑ k, block (((1 : Matrix S S ℂ) ⊗ₖ K k) * Z * ((1 : Matrix S S ℂ) ⊗ₖ K k)ᴴ) s t := by
      ext e f
      simp [block_apply, Matrix.sum_apply]
    rw [block_lift, hΦ, krausMap, krausMap, hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, block_memory]

omit [Fintype S] [DecidableEq E] [DecidableEq S] in
/-- The lift of a map in Kraus form preserves positive semidefinite matrices, beside every
finite system. -/
theorem lift_posSemidef_of_kraus [Finite S] {m : ℕ} (K : Fin m → Matrix E E ℂ)
    (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ) (hΦ : ∀ X, Φ X = krausMap K X)
    {Z : Matrix (S × E) (S × E) ℂ} (hZ : Z.PosSemidef) : (lift Φ Z).PosSemidef := by
  classical
  have := Fintype.ofFinite S
  rw [lift_krausMap K Φ hΦ]
  exact krausMap_posSemidef _ hZ

omit [Fintype S] in
/-- A projection on the memory beside the identity of a finite system is an effect. -/
theorem isBinaryPOVM_one_kronecker [Finite S] {P : Matrix E E ℂ} (hP : P.IsHermitian)
    (hi : P * P = P) : IsBinaryPOVM ((1 : Matrix S S ℂ) ⊗ₖ P) := by
  have := Fintype.ofFinite S
  exact isBinaryPOVM_of_projection
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      hP.eq])
    (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hi])

omit [Fintype E] in
/-- A projection on the system beside the identity of a finite memory is an effect. -/
theorem isBinaryPOVM_kronecker_one [Finite E] {P : Matrix S S ℂ} (hP : P.IsHermitian)
    (hi : P * P = P) : IsBinaryPOVM (P ⊗ₖ (1 : Matrix E E ℂ)) := by
  have := Fintype.ofFinite E
  exact isBinaryPOVM_of_projection
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      hP.eq])
    (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hi])

/-- The matrix that places the system beside the memory basis state `e`. -/
def embed (e : E) : Matrix (S × E) S ℂ := fun p t => if p.1 = t ∧ p.2 = e then 1 else 0

/-- The placement beside a memory basis state is an isometry. -/
theorem conjTranspose_embed_mul_embed (e : E) :
    (embed e : Matrix (S × E) S ℂ)ᴴ * embed e = (1 : Matrix S S ℂ) := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embed, Fintype.sum_prod_type,
    Matrix.one_apply]
  rw [Finset.sum_eq_single s, Finset.sum_eq_single e] <;> simp +contextual [eq_comm]

/-- The compression to the memory basis state `e` reads the entries at `e`. -/
theorem conjTranspose_embed_mul_mul (e : E) (Z : Matrix (S × E) (S × E) ℂ) (s t : S) :
    ((embed e)ᴴ * Z * embed e : Matrix S S ℂ) s t = Z (s, e) (t, e) := by
  have h1 (p : S × E) : ((embed e)ᴴ * Z : Matrix S (S × E) ℂ) s p = Z (s, e) p := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embed, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s, Finset.sum_eq_single e] <;> simp +contextual
  rw [Matrix.mul_apply]
  simp only [h1, embed, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t, Finset.sum_eq_single e] <;> simp +contextual

/-- The marginal as a sum of compressions, one for each memory basis state. -/
theorem marginal_eq_sum (Z : Matrix (S × E) (S × E) ℂ) :
    marginal Z = ∑ e, (embed e)ᴴ * Z * embed e := by
  ext s t
  simp only [marginal_apply, Matrix.trace, Matrix.diag_apply, block_apply, Matrix.sum_apply,
    conjTranspose_embed_mul_mul]

omit [Fintype S] [DecidableEq E] [DecidableEq S] in
/-- The marginal of a positive semidefinite matrix is positive semidefinite. -/
theorem marginal_posSemidef [Finite S] {Z : Matrix (S × E) (S × E) ℂ} (hZ : Z.PosSemidef) :
    (marginal Z).PosSemidef := by
  classical
  have := Fintype.ofFinite S
  rw [marginal_eq_sum]
  exact Matrix.posSemidef_sum _ fun e _ => hZ.conjTranspose_mul_mul_same _

end Fintype

end SKEFTHawking.FiniteMemoryLift
