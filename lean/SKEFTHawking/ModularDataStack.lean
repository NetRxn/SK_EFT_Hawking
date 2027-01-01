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
  `n c ∈ 8ℤ`. For Ising this needs `16 ∣ n`.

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
theorem IsBoundaryVector.stack {z : Fin D.n → ℂ} {w : Fin E.n → ℂ} (hz : IsBoundaryVector D z)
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
    refine ⟨_, IsBoundaryVector.stack hw h, fun h0 => ?_⟩
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hw0
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hz
    have h1 := congrFun h0 (finProdFinEquiv (a, b))
    simp only [Equiv.symm_apply_apply] at h1
    exact mul_ne_zero ha hb h1

/-- If `n` copies of `D` have a nonzero boundary vector, then `n c ∈ 8ℤ`. Instance: the toric code
for every `n`, by `exists_boundaryVector_stackPow` and `toric_boundary`. -/
theorem stackPow_central_charge {D : SelfDualModularData} {n : ℕ}
    {z : Fin (stackPow D n).n → ℂ} (h : IsBoundaryVector (stackPow D n) z) (hz : z ≠ 0) :
    ∃ m : ℤ, (n : ℚ) * D.c = 8 * m := by
  rw [← stackPow_c]
  exact h.central_charge hz

/-- **Copies of Ising.** If 16 does not divide `n`, the boundary equations of `n` copies of Ising
have only the zero solution. At `n = 16` the central charge is 8 and this argument gives nothing:
whether the equations have a nonzero solution there is not decided here. -/
theorem ising_stackPow_no_boundary {n : ℕ} (hn : ¬ 16 ∣ n)
    {z : Fin (stackPow isingModular n).n → ℂ} (h : IsBoundaryVector (stackPow isingModular n) z) :
    z = 0 := by
  by_contra hz
  obtain ⟨m, hm⟩ := stackPow_central_charge h hz
  rw [ising_vs_su2k2.2.1] at hm
  have h1 : (n : ℚ) = 16 * m := by linarith
  have h2 : (n : ℤ) = 16 * m := by exact_mod_cast h1
  omega

end SKEFTHawking.ModularDataStack
