import SKEFTHawking.GappedWalls

/-!
# Stacking modular data

`stack D E` is the modular data of two decoupled theories: labels are pairs, `S` is the Kronecker
product, quantum dimensions, twists and fusion rules are products, and the central charges add. At
the level of modular data this is the Deligne product.

* `isBoundaryVector_stack_mirror_iff`: the solutions of the wall equations between `D` and `E` are
  the solutions of the boundary equations of `stack D (mirror E)` (folding).
* `double_boundary`: `stack D (mirror D)` always has the nonzero boundary vector `δ_ab`. So the
  doubles of Fibonacci, of Ising and of `SU(2)_k` have one, although for these theories (`k ≥ 1`)
  the single factor has none (`double_boundary_not_single`).
* `isBoundaryVector_stack_rankOne_iff`: stacking with the rank one datum of central charge `8 m`
  changes `c` by `8 m` and leaves the boundary equations unchanged.
* `stackPow_central_charge`: if `n` copies of `D` have a nonzero boundary vector, then
  `n c ∈ 8ℤ`.
* `ising_stackPow_boundary_iff`: `n` copies of Ising have a nonzero boundary vector exactly when
  `16 ∣ n`. The solution `isingBoundaryVector` is a sum of three product vectors.

As in `GappedWalls.lean` the boundary equations are necessary conditions for a gapped boundary and
are not sufficient. Everything here is standard.
-/

open Finset Matrix
open SKEFTHawking.SelfDualModularData SKEFTHawking.GappedWalls
open scoped Real Kronecker

namespace SKEFTHawking.ModularDataStack

/-! ## Kronecker products on `Fin (n * m)` -/

section Mat

variable {n m : ℕ}

/-- The Kronecker product with the pairs of labels numbered by `finProdFinEquiv`. -/
def stackMat (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (n * m)) (Fin (n * m)) ℂ :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- The entries of `stackMat A B` are products of entries of `A` and `B`. -/
theorem stackMat_apply (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin (n * m)) :
    stackMat A B i j = A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

/-- `stackMat` is multiplicative. -/
theorem stackMat_mul (A A' : Matrix (Fin n) (Fin n) ℂ) (B B' : Matrix (Fin m) (Fin m) ℂ) :
    stackMat A B * stackMat A' B' = stackMat (A * A') (B * B') := by
  rw [stackMat, stackMat, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
  rfl

/-- The stack of identity matrices is the identity. -/
theorem stackMat_one :
    stackMat (1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  rw [stackMat, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- Scalars of the two factors multiply. -/
theorem stackMat_smul (x y : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) :
    stackMat (x • A) (y • B) = (x * y) • stackMat A B := by
  ext i j
  simp only [stackMat_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The stack of diagonal matrices is the diagonal matrix of products. -/
theorem stackMat_diagonal (a : Fin n → ℂ) (b : Fin m → ℂ) :
    stackMat (diagonal a) (diagonal b) =
      diagonal fun i => a (finProdFinEquiv.symm i).1 * b (finProdFinEquiv.symm i).2 := by
  rw [stackMat, Matrix.diagonal_kronecker_diagonal, Matrix.submatrix_diagonal_equiv]
  rfl

/-- The action of `stackMat A B` on a vector, as a double sum over pairs of labels. -/
theorem stackMat_mulVec (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (z : Fin (n * m) → ℂ) (a : Fin n) (b : Fin m) :
    (stackMat A B *ᵥ z) (finProdFinEquiv (a, b)) =
      ∑ i, ∑ j, A a i * B b j * z (finProdFinEquiv (i, j)) := by
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [stackMat_apply, Equiv.symm_apply_apply]

/-- A sum over `Fin (n * m)` of a product of functions of the two labels. -/
theorem sum_stack (f : Fin n → ℂ) (g : Fin m → ℂ) :
    ∑ i : Fin (n * m), f (finProdFinEquiv.symm i).1 * g (finProdFinEquiv.symm i).2 =
      (∑ a, f a) * ∑ b, g b := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_mul_sum]
  simp only [Equiv.symm_apply_apply]

/-- The number 0 belongs to the pair `(0, 0)`. -/
theorem symm_zero (hn : n > 0) (hm : m > 0) (h : n * m > 0) :
    (finProdFinEquiv (m := n) (n := m)).symm ⟨0, h⟩ = (⟨0, hn⟩, ⟨0, hm⟩) := by
  rw [Equiv.symm_apply_eq]
  ext
  simp [finProdFinEquiv]

end Mat

/-! ## The stack of two data -/

section Stack

variable (D E : SelfDualModularData)

private theorem stack_orth : stackMat D.S E.S * (stackMat D.S E.S).transpose = 1 := by
  have h : (stackMat D.S E.S).transpose = stackMat D.S E.S := by
    ext i j
    rw [Matrix.transpose_apply, stackMat_apply, stackMat_apply, D.symm_apply, E.symm_apply]
  rw [h, stackMat_mul, D.S_sq, E.S_sq, stackMat_one]

/-- **The stack of two modular data**: pairs of labels, `S_D ⊗ S_E`, products of dimensions, twists
and fusion coefficients, and the sum of the central charges. The pair `(a, b)` has the number
`finProdFinEquiv (a, b)`. -/
noncomputable def stack : SelfDualModularData where
  n := D.n * E.n
  hn := Nat.mul_pos D.hn E.hn
  S := stackMat D.S E.S
  d i := D.d (finProdFinEquiv.symm i).1 * E.d (finProdFinEquiv.symm i).2
  N i j l := D.N (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm l).1 *
    E.N (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm l).2
  is_modular := by
    intro h
    have h2 := congrArg Matrix.det (stack_orth D E)
    change (stackMat D.S E.S).det = 0 at h
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h2
    exact zero_ne_one h2
  S_symm := by
    change (stackMat D.S E.S).transpose = stackMat D.S E.S
    ext i j
    rw [Matrix.transpose_apply, stackMat_apply, stackMat_apply, D.symm_apply, E.symm_apply]
  S_orth := stack_orth D E
  S_vacuum_pos := by
    have hD : (D.S D.vac D.vac).im = 0 := Complex.conj_eq_iff_im.mp (D.S_real _ _)
    rw [stackMat_apply, symm_zero D.hn E.hn]
    change 0 < (D.S D.vac D.vac * E.S E.vac E.vac).re
    rw [Complex.mul_re, hD, zero_mul, sub_zero]
    exact mul_pos D.S_vacuum_pos E.S_vacuum_pos
  S_vacuum_ne l := by
    rw [stackMat_apply, symm_zero D.hn E.hn]
    exact mul_ne_zero (D.S_vacuum_ne _) (E.S_vacuum_ne _)
  verlinde_eq := by
    intro i j l
    change ((D.N _ _ _ * E.N _ _ _ : ℕ) : ℂ) = ∑ p, stackMat D.S E.S i p * stackMat D.S E.S j p *
      stackMat D.S E.S l p / stackMat D.S E.S ⟨0, _⟩ p
    rw [Nat.cast_mul, D.verlinde_eq, E.verlinde_eq, ← sum_stack]
    refine sum_congr rfl fun p _ => ?_
    simp only [stackMat_apply]
    rw [symm_zero D.hn E.hn, div_mul_div_comm]
    congr 1
    ring
  d_eq i := by
    rw [stackMat_apply, stackMat_apply, symm_zero D.hn E.hn, D.d_eq, E.d_eq, div_mul_div_comm]
  θ i := D.θ (finProdFinEquiv.symm i).1 * E.θ (finProdFinEquiv.symm i).2
  θ_vacuum := by rw [symm_zero D.hn E.hn, D.θ_vacuum, E.θ_vacuum, one_mul]
  θ_unit i := by rw [norm_mul, D.θ_unit, E.θ_unit, one_mul]
  c := D.c + E.c
  modular_rel := by
    have hp : Complex.exp (2 * π * Complex.I * ((D.c + E.c : ℚ) : ℂ) / 8) =
        Complex.exp (2 * π * Complex.I * (D.c : ℂ) / 8) *
          Complex.exp (2 * π * Complex.I * (E.c : ℂ) / 8) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← stackMat_diagonal, hp, stackMat_mul, pow_three, stackMat_mul, stackMat_mul, ← pow_three,
      ← pow_three, D.modular_rel, E.modular_rel, stackMat_smul, pow_two, pow_two, pow_two,
      stackMat_mul]

/-- The central charges add. -/
theorem stack_c : (stack D E).c = D.c + E.c := rfl

/-- The vacuum of the stack is the pair of the vacua. -/
theorem stack_vac : (stack D E).vac = finProdFinEquiv (D.vac, E.vac) :=
  (Equiv.symm_apply_eq _).mp (symm_zero D.hn E.hn (Nat.mul_pos D.hn E.hn))

/-- The `S`-matrix of the stack on pairs of labels. -/
theorem stack_S (a a' : Fin D.n) (b b' : Fin E.n) :
    (stack D E).S (finProdFinEquiv (a, b)) (finProdFinEquiv (a', b')) = D.S a a' * E.S b b' := by
  change stackMat D.S E.S _ _ = _
  simp only [stackMat_apply, Equiv.symm_apply_apply]

/-- The twists of the stack on pairs of labels. -/
theorem stack_θ (a : Fin D.n) (b : Fin E.n) :
    (stack D E).θ (finProdFinEquiv (a, b)) = D.θ a * E.θ b := by
  change D.θ (finProdFinEquiv.symm _).1 * E.θ (finProdFinEquiv.symm _).2 = _
  rw [Equiv.symm_apply_apply]

/-- **The phase `exp(2πi c/8)`, that is the normalized Gauss sum, multiplies.** Here it is the Gauss
sum of the datum `stack D E`; `gaussPhase_stack` states it for the sum over pairs. -/
theorem gaussPhase_stack_eq : gaussPhase (stack D E) = gaussPhase D * gaussPhase E := by
  rw [gaussPhase_eq, gaussPhase_eq, gaussPhase_eq, ← Complex.exp_add, stack_c]
  congr 1
  push_cast
  ring

/-! ## Boundary vectors of a stack -/

variable {D E}

/-- The boundary equations of a stack, written with pairs of labels. -/
theorem isBoundaryVector_stack_iff (z : Fin (stack D E).n → ℂ) :
    IsBoundaryVector (stack D E) z ↔
      (∀ a b, ∑ i, ∑ j, D.S a i * E.S b j * z (finProdFinEquiv (i, j)) =
          z (finProdFinEquiv (a, b))) ∧
        ∀ a b, D.θ a * E.θ b * z (finProdFinEquiv (a, b)) = z (finProdFinEquiv (a, b)) := by
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · exact (stackMat_mulVec D.S E.S z a b).symm.trans (congrFun h.S_fix _)
    · rw [← stack_θ]
      exact h.θ_fix _
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun i => ?_, fun i => ?_⟩ <;>
      obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := D.n) (n := E.n)).surjective i
    · exact (stackMat_mulVec _ _ _ _ _).trans (h1 a b)
    · rw [stack_θ]
      exact h2 a b

/-- Boundary vectors multiply: a boundary of each factor gives a boundary of the stack. -/
theorem isBoundaryVector_stack {z : Fin D.n → ℂ} {w : Fin E.n → ℂ} (hz : IsBoundaryVector D z)
    (hw : IsBoundaryVector E w) :
    IsBoundaryVector (stack D E)
      (fun i => z (finProdFinEquiv.symm i).1 * w (finProdFinEquiv.symm i).2) := by
  rw [isBoundaryVector_stack_iff]
  simp only [Equiv.symm_apply_apply]
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have h1 : ∑ i, D.S a i * z i = z a := congrFun hz.S_fix a
    have h2 : ∑ j, E.S b j * w j = w b := congrFun hw.S_fix b
    rw [← h1, ← h2, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · rw [mul_mul_mul_comm, hz.θ_fix, hw.θ_fix]

/-- **Folding.** A vector on the labels of `stack D (mirror E)` solves the boundary equations
exactly when the matrix of its entries solves the wall equations between `D` and `E`. Nonzero
vectors correspond to nonzero matrices. Instance: `double_boundary`. -/
theorem isBoundaryVector_stack_mirror_iff (z : Fin (stack D (mirror E)).n → ℂ) :
    IsBoundaryVector (stack D (mirror E)) z ↔
      IsWall D E (Matrix.of fun a b => z (finProdFinEquiv (a, b))) := by
  rw [isBoundaryVector_stack_iff, isWall_iff_folded]
  refine and_congr ⟨fun h => funext fun p => ?_, fun h a (b : Fin E.n) => ?_⟩
    (forall₂_congr fun a b => ?_)
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, E.S_real, Matrix.of_apply]
    exact h p.1 p.2
  · have h1 := congrFun h (a, b)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h1
    simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, E.S_real, Matrix.of_apply] at h1
    exact h1
  · change D.θ a * (starRingEnd ℂ) (E.θ b) * z (finProdFinEquiv (a, b)) = _ ↔
      (z (finProdFinEquiv (a, b)) ≠ 0 → _)
    constructor
    · intro h h0
      exact mul_right_cancel₀ h0 (h.trans (one_mul _).symm)
    · intro h
      by_cases h0 : z (finProdFinEquiv (a, b)) = 0
      · rw [h0, mul_zero]
      · rw [h h0, one_mul]

/-- The vector of a wall: the matrix `W` read as a function on the labels of
`stack D (mirror E)`. -/
noncomputable def wallVector (W : Matrix (Fin D.n) (Fin E.n) ℂ) : Fin (stack D (mirror E)).n → ℂ :=
  fun i => W (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- **A wall from `D` to `E` is a boundary of `D` stacked with the mirror image of `E`.** -/
theorem isWall_iff_wallVector (W : Matrix (Fin D.n) (Fin E.n) ℂ) :
    IsWall D E W ↔ IsBoundaryVector (stack D (mirror E)) (wallVector W) := by
  have h : (Matrix.of fun a (b : Fin E.n) => wallVector W (finProdFinEquiv (a, b))) = W := by
    ext a b
    exact congrArg (fun p : Fin D.n × Fin E.n => W p.1 p.2)
      (finProdFinEquiv.symm_apply_apply (a, b))
  exact (iff_of_eq (congrArg (IsWall D E) h.symm)).trans (isBoundaryVector_stack_mirror_iff _).symm

/-- The vector of a wall is zero only for the zero matrix. -/
theorem wallVector_ne_zero {W : Matrix (Fin D.n) (Fin E.n) ℂ} (hW : W ≠ 0) : wallVector W ≠ 0 := by
  intro h
  refine hW (Matrix.ext fun a b => ?_)
  have h1 : W (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1
      (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2 = 0 := congrFun h (finProdFinEquiv (a, b))
  rw [Equiv.symm_apply_apply] at h1
  exact h1

/-! ## Doubles -/

variable (D)

/-- **Every double has a boundary vector.** For `stack D (mirror D)` the vector `δ_ab`, the image of
the transparent wall, is a nonzero solution with entries 0 and 1. -/
theorem double_boundary :
    IsBoundaryVector (stack D (mirror D)) (wallVector (1 : Matrix (Fin D.n) (Fin D.n) ℂ)) ∧
      wallVector (D := D) (E := D) 1 ≠ 0 := by
  refine ⟨(isWall_iff_wallVector _).mp (isWall_one D), wallVector_ne_zero fun h => ?_⟩
  have := congrFun (congrFun h D.vac) D.vac
  rw [Matrix.one_apply_eq] at this
  exact one_ne_zero this

end Stack

/-- **A double can have a boundary vector when the single theory has none.** For Fibonacci, Ising
and `SU(2)_k` with `k ≥ 1` the boundary equations of the theory have only the zero solution, and
those of its double have a nonzero one. -/
theorem double_boundary_not_single (D : SelfDualModularData)
    (hD : D = fibModular ∨ D = isingModular ∨ ∃ k, 1 ≤ k ∧ D = su2kModular k) :
    (∀ z, IsBoundaryVector D z → z = 0) ∧
      ∃ z, IsBoundaryVector (stack D (mirror D)) z ∧ z ≠ 0 := by
  refine ⟨?_, _, double_boundary D⟩
  rcases hD with rfl | rfl | ⟨k, hk, rfl⟩
  · exact fun _ h => fib_no_boundary h
  · exact fun _ h => ising_no_boundary h
  · exact fun _ h => su2k_no_boundary hk h

/-! ## Stacking with a rank one datum -/

/-- **The boundary equations do not see a rank one factor.** Stacking with `rankOneModular m` adds
`8 m` to the central charge and leaves the boundary equations unchanged, up to the numbering of the
labels. For `m = 0` this is the stack with the trivial theory. -/
theorem isBoundaryVector_stack_rankOne_iff (D : SelfDualModularData) (m : ℤ)
    (z : Fin (stack D (rankOneModular m)).n → ℂ) :
    IsBoundaryVector (stack D (rankOneModular m)) z ↔
      IsBoundaryVector D fun a => z (finProdFinEquiv (a, (rankOneModular m).vac)) := by
  have hS : ∀ b j : Fin (rankOneModular m).n, (rankOneModular m).S b j = 1 := by
    change ∀ b j : Fin 1, (((1 : Matrix (Fin 1) (Fin 1) ℝ) b j : ℝ) : ℂ) = 1
    intro b j
    rw [Subsingleton.elim b j, Matrix.one_apply_eq, Complex.ofReal_one]
  have hv : ∀ b : Fin (rankOneModular m).n, b = (rankOneModular m).vac :=
    fun b => Subsingleton.elim (α := Fin 1) _ _
  have hsum : ∀ f : Fin (rankOneModular m).n → ℂ, ∑ j, f j = f (rankOneModular m).vac :=
    fun f => Fintype.sum_eq_single _ fun j hj => absurd (hv j) hj
  have hθ : ∀ b, (rankOneModular m).θ b = 1 := fun _ => rfl
  rw [isBoundaryVector_stack_iff]
  simp only [hS, hθ, hsum, mul_one]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨funext fun a => h1 a _, fun a => h2 a _⟩
  · intro h
    refine ⟨fun a b => ?_, fun a b => ?_⟩ <;> rw [hv b]
    · exact congrFun h.S_fix a
    · exact h.θ_fix a

/-! ## Several copies -/

/-- `n` copies of `D`, starting from the trivial datum `rankOneModular 0`. -/
noncomputable def stackPow (D : SelfDualModularData) : ℕ → SelfDualModularData
  | 0 => rankOneModular 0
  | n + 1 => stack (stackPow D n) D

/-- The central charge of `n` copies is `n c`. -/
theorem stackPow_c (D : SelfDualModularData) (n : ℕ) : (stackPow D n).c = n * D.c := by
  induction n with
  | zero =>
    rw [stackPow, (rankOne_boundary 0).1]
    push_cast
    ring
  | succ n ih =>
    rw [stackPow, stack_c, ih]
    push_cast
    ring

/-- If `D` has a nonzero boundary vector, so have `n` copies of `D`, for every `n`. -/
theorem exists_boundaryVector_stackPow {D : SelfDualModularData} {z : Fin D.n → ℂ}
    (h : IsBoundaryVector D z) (hz : z ≠ 0) (n : ℕ) :
    ∃ w, IsBoundaryVector (stackPow D n) w ∧ w ≠ 0 := by
  induction n with
  | zero => exact ⟨_, (rankOne_boundary 0).2⟩
  | succ n ih =>
    obtain ⟨w, hw, hw0⟩ := ih
    refine ⟨_, isBoundaryVector_stack hw h, fun h0 => ?_⟩
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hw0
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hz
    have h1 := congrFun h0 (finProdFinEquiv (a, b))
    simp only [Equiv.symm_apply_apply] at h1
    exact mul_ne_zero ha hb h1

/-- If `n` copies of `D` have a nonzero boundary vector, then `n c ∈ 8ℤ`. Instance with
`c ≠ 0`: `n` copies of `rankOneModular 1`, by `exists_boundaryVector_stackPow` and
`rankOne_boundary`; there `n c = 8 n`. -/
theorem stackPow_central_charge {D : SelfDualModularData} {n : ℕ}
    {z : Fin (stackPow D n).n → ℂ} (h : IsBoundaryVector (stackPow D n) z) (hz : z ≠ 0) :
    ∃ m : ℤ, (n : ℚ) * D.c = 8 * m := by
  rw [← stackPow_c]
  exact h.central_charge hz

/-- **Copies of Ising.** If 16 does not divide `n`, the boundary equations of `n` copies of Ising
have only the zero solution. If 16 divides `n` they have a nonzero one, see
`ising_stackPow_boundary_iff`. -/
theorem ising_stackPow_no_boundary {n : ℕ} (hn : ¬ 16 ∣ n)
    {z : Fin (stackPow isingModular n).n → ℂ} (h : IsBoundaryVector (stackPow isingModular n) z) :
    z = 0 := by
  by_contra hz
  obtain ⟨m, hm⟩ := stackPow_central_charge h hz
  rw [ising_vs_su2k2.2.1] at hm
  have h1 : (n : ℚ) = 16 * m := by linarith
  have h2 : (n : ℤ) = 16 * m := by exact_mod_cast h1
  omega

/-! ## Product vectors and sixteen copies of Ising -/

/-- The product vector `v ⊗ ... ⊗ v` on the labels of `n` copies of `D`. -/
noncomputable def powVec (D : SelfDualModularData) (v : Fin D.n → ℂ) :
    (n : ℕ) → Fin (stackPow D n).n → ℂ
  | 0 => fun _ => 1
  | n + 1 => fun i => powVec D v n (finProdFinEquiv.symm i).1 * v (finProdFinEquiv.symm i).2

/-- The entries of a product vector on pairs of labels. -/
theorem powVec_succ (D : SelfDualModularData) (v : Fin D.n → ℂ) (n : ℕ)
    (a : Fin (stackPow D n).n) (b : Fin D.n) :
    powVec D v (n + 1) (finProdFinEquiv (a, b)) = powVec D v n a * v b := by
  simp only [powVec, Equiv.symm_apply_apply]

/-- If `S v = c w`, then the `S`-matrix of `n` copies maps `v ⊗ ... ⊗ v` to
`cⁿ w ⊗ ... ⊗ w`. -/
theorem stackPow_S_mulVec_powVec (D : SelfDualModularData) {v w : Fin D.n → ℂ} {c : ℂ}
    (h : D.S *ᵥ v = c • w) (n : ℕ) :
    (stackPow D n).S *ᵥ powVec D v n = c ^ n • powVec D w n := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    exact (rankOne_boundary 0).2.1.S_fix
  | succ n ih =>
    funext i
    obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := (stackPow D n).n) (n := D.n)).surjective i
    have h1 : ∑ i, (stackPow D n).S a i * powVec D v n i = c ^ n * powVec D w n a := congrFun ih a
    have h2 : ∑ j, D.S b j * v j = c * w b := congrFun h b
    have hR : (c ^ (n + 1) • powVec D w (n + 1)) (finProdFinEquiv (a, b)) =
        c ^ (n + 1) * (powVec D w n a * w b) :=
      congrArg (c ^ (n + 1) * ·) (powVec_succ D w n a b)
    refine (stackMat_mulVec (stackPow D n).S D.S (powVec D v (n + 1)) a b).trans
      (Eq.trans ?_ hR.symm)
    rw [pow_succ, mul_mul_mul_comm, ← h1, ← h2, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    exact (congrArg _ (powVec_succ D v n i j)).trans (mul_mul_mul_comm _ _ _ _)

/-- If `θ v = c w`, then the twists of `n` copies map `v ⊗ ... ⊗ v` to `cⁿ w ⊗ ... ⊗ w`. -/
theorem stackPow_θ_mul_powVec (D : SelfDualModularData) {v w : Fin D.n → ℂ} {c : ℂ}
    (h : ∀ a, D.θ a * v a = c * w a) (n : ℕ) (i : Fin (stackPow D n).n) :
    (stackPow D n).θ i * powVec D v n i = c ^ n * powVec D w n i := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact (rankOne_boundary 0).2.1.θ_fix i
  | succ n ih =>
    obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := (stackPow D n).n) (n := D.n)).surjective i
    have h1 : (stackPow D (n + 1)).θ (finProdFinEquiv (a, b)) = (stackPow D n).θ a * D.θ b :=
      stack_θ _ _ a b
    simp only [powVec, Equiv.symm_apply_apply]
    rw [h1, pow_succ, mul_mul_mul_comm, ih, h, mul_mul_mul_comm]

/-- The vacuum entry of a product vector. -/
theorem powVec_vac (D : SelfDualModularData) (v : Fin D.n → ℂ) (n : ℕ) :
    powVec D v n (stackPow D n).vac = v D.vac ^ n := by
  induction n with
  | zero => rw [pow_zero, powVec]
  | succ n ih =>
    have h : (stackPow D (n + 1)).vac = finProdFinEquiv ((stackPow D n).vac, D.vac) :=
      stack_vac _ _
    simp only [h, powVec, Equiv.symm_apply_apply]
    rw [ih, pow_succ]

/-- The vectors `1 + ψ`, `1 - ψ` and `σ` on the labels `1, σ, ψ` of Ising. -/
private noncomputable def isingVec : Fin 3 → Fin isingModular.n → ℂ :=
  ![(![1, 0, 1] : Fin 3 → ℂ), (![1, 0, -1] : Fin 3 → ℂ), (![0, 1, 0] : Fin 3 → ℂ)]

private theorem sqrt_two_sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]

private theorem sqrt_two_inv : ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ) / 2 := by
  have h := sqrt_two_sq
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := fun h1 => by
    rw [h1] at h
    norm_num at h
  field_simp
  exact h.symm

private theorem ising_S_vec :
    isingModular.S *ᵥ isingVec 0 = (1 : ℂ) • isingVec 0 ∧
      isingModular.S *ᵥ isingVec 1 = ((√2 : ℝ) : ℂ) • isingVec 2 ∧
        isingModular.S *ᵥ isingVec 2 = (((√2 : ℝ) : ℂ) / 2) • isingVec 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change toC S_k2 *ᵥ (![1, 0, 1] : Fin 3 → ℂ) = (1 : ℂ) • (![1, 0, 1] : Fin 3 → ℂ)
    ext a
    fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, toC, S_k2] <;> ring
  · change toC S_k2 *ᵥ (![1, 0, -1] : Fin 3 → ℂ) = ((√2 : ℝ) : ℂ) • (![0, 1, 0] : Fin 3 → ℂ)
    ext a
    fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, toC, S_k2, sqrt_two_inv]
  · change toC S_k2 *ᵥ (![0, 1, 0] : Fin 3 → ℂ) =
      (((√2 : ℝ) : ℂ) / 2) • (![1, 0, -1] : Fin 3 → ℂ)
    ext a
    fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, toC, S_k2, sqrt_two_inv]

private theorem ising_θ_vec :
    (∀ a, isingModular.θ a * isingVec 0 a = 1 * isingVec 1 a) ∧
      (∀ a, isingModular.θ a * isingVec 1 a = 1 * isingVec 0 a) ∧
        ∀ a, isingModular.θ a * isingVec 2 a = isingTheta 1 * isingVec 2 a := by
  refine ⟨?_, ?_, ?_⟩
  · change ∀ a : Fin 3, isingTheta a * (![1, 0, 1] : Fin 3 → ℂ) a = 1 * (![1, 0, -1] : Fin 3 → ℂ) a
    intro a
    fin_cases a <;> simp [isingTheta]
  · change ∀ a : Fin 3, isingTheta a * (![1, 0, -1] : Fin 3 → ℂ) a = 1 * (![1, 0, 1] : Fin 3 → ℂ) a
    intro a
    fin_cases a <;> simp [isingTheta]
  · change ∀ a : Fin 3, isingTheta a * (![0, 1, 0] : Fin 3 → ℂ) a =
      isingTheta 1 * (![0, 1, 0] : Fin 3 → ℂ) a
    intro a
    fin_cases a <;> simp

private theorem isingTheta_pow_sixteen : isingTheta 1 ^ 16 = 1 := by
  rw [ising_vs_su2k2.2.2.2.1, ← Complex.exp_natCast_mul, ← Complex.exp_two_pi_mul_I]
  congr 1
  push_cast
  ring

/-- The vector `((1 + ψ)^(⊗16m) + (1 - ψ)^(⊗16m)) / 2 + 2^(8m - 1) σ^(⊗16m)` on the labels of `16 m`
copies of Ising. For `m = 1` it is 1 on the labels with an even number of `ψ` and no `σ`, it is 128
on `(σ, ..., σ)`, and it is 0 on all other labels. This is the decomposition of the `E₈` level 1
character into products of 16 Ising characters. -/
noncomputable def isingBoundaryVector (m : ℕ) : Fin (stackPow isingModular (16 * m)).n → ℂ :=
  (1 / 2 : ℂ) • (powVec isingModular (isingVec 0) (16 * m) +
    powVec isingModular (isingVec 1) (16 * m) +
      (2 : ℂ) ^ (8 * m) • powVec isingModular (isingVec 2) (16 * m))

/-- `isingBoundaryVector m` solves the boundary equations of `16 m` copies of Ising: `S` fixes the
first product and exchanges the other two, and the twists exchange the first two products and fix
the third. -/
theorem isBoundaryVector_isingBoundaryVector (m : ℕ) :
    IsBoundaryVector (stackPow isingModular (16 * m)) (isingBoundaryVector m) where
  S_fix := by
    have h0 := stackPow_S_mulVec_powVec isingModular ising_S_vec.1 (16 * m)
    have h1 := stackPow_S_mulVec_powVec isingModular ising_S_vec.2.1 (16 * m)
    have h2 := stackPow_S_mulVec_powVec isingModular ising_S_vec.2.2 (16 * m)
    have e1 : ((√2 : ℝ) : ℂ) ^ (16 * m) = 2 ^ (8 * m) := by
      rw [show 16 * m = 2 * (8 * m) by ring, pow_mul, sqrt_two_sq]
    have e2 : (2 : ℂ) ^ (8 * m) * (((√2 : ℝ) : ℂ) / 2) ^ (16 * m) = 1 := by
      rw [div_pow, e1, show 16 * m = 8 * m + 8 * m by ring, pow_add]
      have : (2 : ℂ) ^ (8 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp
    rw [isingBoundaryVector, mulVec_smul, mulVec_add, mulVec_add, mulVec_smul, h0, h1, h2, e1,
      smul_smul, e2, one_pow, one_smul, one_smul]
    congr 1
    abel
  θ_fix i := by
    have h0 := stackPow_θ_mul_powVec isingModular ising_θ_vec.1 (16 * m) i
    have h1 := stackPow_θ_mul_powVec isingModular ising_θ_vec.2.1 (16 * m) i
    have h2 := stackPow_θ_mul_powVec isingModular ising_θ_vec.2.2 (16 * m) i
    rw [pow_mul (isingTheta 1), isingTheta_pow_sixteen, one_pow] at h2
    rw [one_pow] at h0 h1
    simp only [isingBoundaryVector, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * h1 + (1 / 2 * 2 ^ (8 * m) : ℂ) * h2

/-- The vacuum entry of `isingBoundaryVector m` is 1 for `m ≥ 1`. -/
theorem isingBoundaryVector_vac {m : ℕ} (hm : 1 ≤ m) :
    isingBoundaryVector m (stackPow isingModular (16 * m)).vac = 1 := by
  have v0 : isingVec 0 isingModular.vac = 1 := rfl
  have v1 : isingVec 1 isingModular.vac = 1 := rfl
  have v2 : isingVec 2 isingModular.vac = 0 := rfl
  simp only [isingBoundaryVector, Pi.smul_apply, Pi.add_apply, powVec_vac, v0, v1, v2, smul_eq_mul]
  rw [zero_pow (by omega)]
  norm_num

/-- **Copies of Ising.** The boundary equations of `n` copies of Ising have a nonzero solution
exactly when 16 divides `n`. This is a statement about the equations. For `n = 16 m` with `m ≥ 1`
the central charge is `8 m ≠ 0`, so the theory has a chiral edge and no gapped boundary. The
solution for `m = 1` comes from the extension of 16 copies of Ising to the `E₈` level 1 theory,
which has no anyons and `c = 8`. -/
theorem ising_stackPow_boundary_iff (n : ℕ) :
    (∃ z, IsBoundaryVector (stackPow isingModular n) z ∧ z ≠ 0) ↔ 16 ∣ n := by
  constructor
  · rintro ⟨z, hz, h0⟩
    by_contra hn
    exact h0 (ising_stackPow_no_boundary hn hz)
  · rintro ⟨m, rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨_, (rankOne_boundary 0).2⟩
    · refine ⟨_, isBoundaryVector_isingBoundaryVector m, fun h => ?_⟩
      have h1 := isingBoundaryVector_vac hm
      rw [h] at h1
      exact zero_ne_one h1

end SKEFTHawking.ModularDataStack
