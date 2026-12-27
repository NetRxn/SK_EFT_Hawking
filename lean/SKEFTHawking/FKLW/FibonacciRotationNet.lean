/-
Copyright (c) 2026 John Roehm. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Roehm

# A checkable cover of `SU(2)` by Fibonacci braid words

Two lists of words in the braid generators `σ₁, σ₂` of `B₃` give a cover of `SU(2)` through the
Fibonacci representation `fibWordRep`. Every `U` has the form `D(α) m D(γ)` with `D` diagonal and
`m` any element whose first column has entries of the same absolute values as that of `U`. So it is
enough to approximate

* the diagonal matrices in one window of angles (`σ₁` is diagonal and its powers move the angle by
  multiples of `π/10`), tested by `chkD`;
* every pair of absolute values `(cos η, sin η)`, `0 ≤ η ≤ π/2`, tested by `chkM`.

`covers_of_chk` turns two lists that pass, with errors `1/e` and `1/f` and word lengths at most `L`
and `K`, into a cover of radius `2/e + 1/f` by words of at most `2 L + K + 15` letters.

The words are multiplied out exactly in `ℤ[e^{iπ/5}]`, with the factor `φ^{-1/2}` taken out of the
lower left entry. Inequalities are tested with rational bounds for `√5`, `sin (π/5)` and
their product.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib
import SKEFTHawking.FKLW.CliffordTRotationNet
import SKEFTHawking.FKLW.FibonacciBraidWordLength

set_option autoImplicit false

namespace SKEFTHawking.FKLW.FibonacciNet

open Matrix SolovayKitaevExplicit CliffordTNet FibonacciBraidWordLength
open scoped Matrix.Norms.L2Operator

local notation "SU2" => specialUnitaryGroup (Fin 2) ℂ

/-! ## Phases -/

/-- `e^{i r π/10}`. -/
noncomputable def W (r : ℤ) : ℂ := Complex.exp ((r * (Real.pi / 10) : ℝ) * Complex.I)

theorem W_add (a b : ℤ) : W (a + b) = W a * W b := by
  rw [W, W, W, ← Complex.exp_add]; congr 1; push_cast; ring

@[simp] theorem W_zero : W 0 = 1 := by simp [W]

theorem W_five : W 5 = Complex.I := by
  rw [W, show ((5 : ℤ) : ℝ) * (Real.pi / 10) = Real.pi / 2 by push_cast; ring]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem W_ten : W 10 = -1 := by
  rw [show (10 : ℤ) = 5 + 5 by norm_num, W_add, W_five, Complex.I_mul_I]

theorem W_twenty_mul (n : ℤ) : W (20 * n) = 1 := by
  rw [W, Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

theorem W_neg_mul (n : ℤ) : W (-n) * W n = 1 := by rw [← W_add]; simp

/-- `sin (π/5)`. -/
noncomputable def sn : ℝ := Real.sin (Real.pi / 5)

theorem sq_sqrt_five : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)

theorem sn_pos : 0 < sn := Real.sin_pos_of_pos_of_lt_pi (by positivity)
  (by linarith [Real.pi_pos])

theorem sn_sq : sn * sn = (5 - Real.sqrt 5) / 8 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [Real.cos_pi_div_five] at h
  have h5 := sq_sqrt_five
  rw [sn]; linear_combination h - h5 / 16

theorem sqrt_five_C : ((Real.sqrt 5 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) = 5 := by
  exact_mod_cast sq_sqrt_five

theorem sn_C : (sn : ℂ) * (sn : ℂ) = (5 - ((Real.sqrt 5 : ℝ) : ℂ)) / 8 := by exact_mod_cast sn_sq

theorem W_two : W 2 = (1 + ((Real.sqrt 5 : ℝ) : ℂ)) / 4 + sn * Complex.I := by
  rw [W, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show ((2 : ℤ) : ℝ) * (Real.pi / 10) = Real.pi / 5 by push_cast; ring, Real.cos_pi_div_five, sn]
  push_cast; ring

theorem W_four : W 4 = (((Real.sqrt 5 : ℝ) : ℂ) - 1) / 4 +
    sn * (1 + ((Real.sqrt 5 : ℝ) : ℂ)) / 2 * Complex.I := by
  rw [show (4 : ℤ) = 2 + 2 by norm_num, W_add, W_two]
  linear_combination (sn : ℂ) * sn * Complex.I_mul_I - sn_C + sqrt_five_C / 16

theorem W_six : W 6 = (1 - ((Real.sqrt 5 : ℝ) : ℂ)) / 4 +
    sn * (1 + ((Real.sqrt 5 : ℝ) : ℂ)) / 2 * Complex.I := by
  rw [show (6 : ℤ) = 2 + 4 by norm_num, W_add, W_two, W_four]
  linear_combination (sn : ℂ) * sn * (1 + ((Real.sqrt 5 : ℝ) : ℂ)) / 2 * Complex.I_mul_I -
    (1 + ((Real.sqrt 5 : ℝ) : ℂ)) / 2 * sn_C + (1 / 8 + (sn : ℂ) * Complex.I / 8) * sqrt_five_C

theorem W_eight : W 8 = W 6 - W 4 + W 2 - 1 := by
  rw [show (8 : ℤ) = 4 + 4 by norm_num, W_add, W_six, W_two, W_four]
  have h := sn_C
  have h5 := sqrt_five_C
  have hI := Complex.I_mul_I
  linear_combination (sn : ℂ) * sn * (1 + ((Real.sqrt 5 : ℝ) : ℂ)) ^ 2 / 4 * hI -
    (1 + ((Real.sqrt 5 : ℝ) : ℂ)) ^ 2 / 4 * h +
    (((Real.sqrt 5 : ℝ) : ℂ) / 32 - 1 / 32 + (sn : ℂ) * Complex.I / 4) * h5

/-! ## Exact arithmetic in `ℤ[e^{iπ/5}]` -/

/-- `a + b ζ + c ζ² + d ζ³` with `ζ = e^{iπ/5}`. -/
structure Z10 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Z10

def add (x y : Z10) : Z10 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def sub (x y : Z10) : Z10 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

/-- Multiplication by `ζ ^ k`. -/
def rot : ℕ → Z10 → Z10
  | 0, x => x
  | k + 1, x => rot k ⟨-x.d, x.a + x.d, x.b - x.d, x.c + x.d⟩

/-- Multiplication by `1/φ = ζ² - ζ³`. -/
def mulInvPhi (x : Z10) : Z10 :=
  ⟨x.b - x.d, x.c + x.d - x.b, x.a + x.b - x.c, x.c - x.a⟩

noncomputable def val (x : Z10) : ℂ := x.a + x.b * W 2 + x.c * W 4 + x.d * W 6

theorem val_add (x y : Z10) : (x.add y).val = x.val + y.val := by
  simp only [val, add]; push_cast; ring

theorem val_sub (x y : Z10) : (x.sub y).val = x.val - y.val := by
  simp only [val, sub]; push_cast; ring

theorem val_rot (k : ℕ) (x : Z10) : (rot k x).val = W (2 * k) * x.val := by
  induction k generalizing x with
  | zero => simp [rot]
  | succ k ih =>
    have h1 : (⟨-x.d, x.a + x.d, x.b - x.d, x.c + x.d⟩ : Z10).val = W 2 * x.val := by
      have e4 : W 4 = W 2 * W 2 := W_add 2 2
      have e6 : W 6 = W 2 * W 4 := W_add 2 4
      have e8 : W 8 = W 2 * W 6 := W_add 2 6
      have h8 := W_eight
      simp only [val]
      push_cast
      linear_combination (x.d : ℂ) * (e8 - h8) + (x.b : ℂ) * e4 + (x.c : ℂ) * e6
    rw [rot, ih, h1, ← mul_assoc, ← W_add]
    congr 2

/-- `φ⁻¹ = ζ² - ζ³`. -/
theorem invPhi_eq : φInv_C = W 4 - W 6 := by
  rw [W_four, W_six, φInv_C, Real.inv_goldenRatio, Real.goldenConj]
  push_cast; ring

theorem val_mulInvPhi (x : Z10) : x.mulInvPhi.val = φInv_C * x.val := by
  have e4 : W 4 = W 2 * W 2 := W_add 2 2
  have e6 : W 6 = W 2 * W 4 := W_add 2 4
  have e8 : W 8 = W 2 * W 6 := W_add 2 6
  have h8 := W_eight
  have h2 : W 2 ^ 4 = W 2 ^ 3 - W 2 ^ 2 + W 2 - 1 := by
    rw [e8, e6, e4] at h8; linear_combination h8
  rw [invPhi_eq]
  simp only [val, mulInvPhi]
  rw [e6, e4]
  push_cast
  linear_combination ((x.d : ℂ) * W 2 ^ 2 + x.c * W 2 + (x.b - x.d)) * h2

end Z10

/-! ## The generators -/

theorem conj_invPhi : (starRingEnd ℂ) φInv_C = φInv_C := Complex.conj_ofReal _
theorem conj_invSqrt : (starRingEnd ℂ) φInvSqrt_C = φInvSqrt_C := Complex.conj_ofReal _

/-- `i F`, an element of `SU(2)` that conjugates `σ₁` to `σ₂`. -/
noncomputable def J : SU2 :=
  ⟨CliffordTNet.col (Complex.I * φInv_C) (Complex.I * φInvSqrt_C), col_mem (by
  have h1 := φInvSqrt_C_sq
  have h2 := φInv_C_sq_add_self
  have h3 : ((Complex.normSq (Complex.I * φInv_C) + Complex.normSq (Complex.I * φInvSqrt_C) : ℝ) :
      ℂ) = 1 := by
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, map_mul, map_mul,
      conj_invPhi, conj_invSqrt, Complex.conj_I]
    linear_combination (-(φInv_C ^ 2 + φInvSqrt_C ^ 2)) * Complex.I_mul_I + h1 + h2
  exact_mod_cast h3)⟩

theorem J_coe : (J : Matrix (Fin 2) (Fin 2) ℂ) = Complex.I • F_C := by
  change CliffordTNet.col _ _ = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CliffordTNet.col, F_C, conj_invPhi, conj_invSqrt]

theorem J_mul_zero (V : SU2) : ((J * V : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
    Complex.I * (φInv_C * (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
      φInvSqrt_C * (V : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  rw [Submonoid.coe_mul, J_coe, Matrix.mul_apply, Fin.sum_univ_two]
  simp [F_C]; ring

theorem J_mul_one (V : SU2) : ((J * V : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
    Complex.I * (φInvSqrt_C * (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0 -
      φInv_C * (V : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  rw [Submonoid.coe_mul, J_coe, Matrix.mul_apply, Fin.sum_univ_two]
  simp [F_C]; ring

theorem s1_eq : σ_Fib_1_SU = D (-(7 * (Real.pi / 10))) := by
  apply CliffordTNet.ext_col
  · change ω_Fib_C * R1_C = _
    rw [D_zero_zero, ω_Fib_C, R1_C, ← Complex.exp_add]
    congr 1; push_cast; ring
  · change σ_Fib_1_SU_mat 1 0 = _
    simp [σ_Fib_1_SU_mat, σ_Fib_1]

theorem s1_zpow (n : ℤ) : σ_Fib_1_SU ^ n = D (-(7 * n * (Real.pi / 10))) := by
  have := map_zpow Dhom (Multiplicative.ofAdd (-(7 * (Real.pi / 10)))) n
  change D _ = D _ ^ n at this
  rw [toAdd_ofAdd] at this
  rw [s1_eq, ← this, toAdd_zpow, toAdd_ofAdd]
  congr 1
  simp only [zsmul_eq_mul]; ring

theorem s2_eq : σ_Fib_2_SU = J * σ_Fib_1_SU * J⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, J_coe]
  change (ω_Fib_C • (F_C * σ_Fib_1 * F_C)) * (Complex.I • F_C) =
    (Complex.I • F_C) * (ω_Fib_C • σ_Fib_1)
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_assoc, F_C_sq, mul_one, mul_comm Complex.I]

/-- Left multiplication by a power of `σ₁`. -/
theorem s1_mul_zero (n : ℤ) (V : SU2) :
    ((σ_Fib_1_SU ^ n * V : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      W (-(7 * n)) * (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  rw [mul_zero_zero, s1_zpow, D_zero_zero, D_one_zero, map_zero, zero_mul, sub_zero, W]
  congr 2; push_cast; ring

theorem s1_mul_one (n : ℤ) (V : SU2) :
    ((σ_Fib_1_SU ^ n * V : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      W (7 * n) * (V : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
  rw [mul_one_zero, s1_zpow, D_zero_zero, D_one_zero, zero_mul, zero_add, conj_exp, W]
  congr 2; push_cast; ring

theorem J_inv_mul_zero (V : SU2) : ((J⁻¹ * V : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
    -Complex.I * (φInv_C * (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
      φInvSqrt_C * (V : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  obtain ⟨U, rfl⟩ : ∃ U, V = J * U := ⟨J⁻¹ * V, by group⟩
  have h1 := φInvSqrt_C_sq
  have h2 := φInv_C_sq_add_self
  rw [inv_mul_cancel_left, J_mul_zero, J_mul_one]
  linear_combination (φInv_C ^ 2 + φInvSqrt_C ^ 2) *
    (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * Complex.I_mul_I - (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
      (h1 + h2)

theorem J_inv_mul_one (V : SU2) : ((J⁻¹ * V : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
    -Complex.I * (φInvSqrt_C * (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0 -
      φInv_C * (V : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  obtain ⟨U, rfl⟩ : ∃ U, V = J * U := ⟨J⁻¹ * V, by group⟩
  have h1 := φInvSqrt_C_sq
  have h2 := φInv_C_sq_add_self
  rw [inv_mul_cancel_left, J_mul_zero, J_mul_one]
  linear_combination (φInv_C ^ 2 + φInvSqrt_C ^ 2) *
    (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * Complex.I_mul_I - (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
      (h1 + h2)

/-! ## Words -/

/-- The word `σ₁^{j₁} σ₂^{k₁} σ₁^{j₂} σ₂^{k₂} ⋯`. -/
def word : List (ℤ × ℤ) → BraidWord3
  | [] => 1
  | (j, k) :: t => FreeGroup.of 0 ^ j * FreeGroup.of 1 ^ k * word t

/-- Letters of `word` before cancellation, an upper bound for its reduced length. -/
def cost : List (ℤ × ℤ) → ℕ
  | [] => 0
  | (j, k) :: t => j.natAbs + k.natAbs + cost t

theorem norm_word_le (l : List (ℤ × ℤ)) : (word l).norm ≤ cost l := by
  induction l with
  | nil => simp [word, cost]
  | cons a t ih =>
    obtain ⟨j, k⟩ := a
    have h1 := FreeGroup.norm_mul_le
      (FreeGroup.of (0 : Fin (3 - 1)) ^ j * FreeGroup.of 1 ^ k) (word t)
    have h2 := FreeGroup.norm_mul_le (FreeGroup.of (0 : Fin (3 - 1)) ^ j) (FreeGroup.of 1 ^ k)
    rw [FreeGroup.norm_of_zpow, FreeGroup.norm_of_zpow] at h2
    simp only [word, cost]; omega

theorem rep_zero : fibWordRep (FreeGroup.of 0) = σ_Fib_1_SU := ρ_Fib_SU2_apply_σ0
theorem rep_one : fibWordRep (FreeGroup.of 1) = σ_Fib_2_SU := ρ_Fib_SU2_apply_σ1

theorem rep_word_cons (j k : ℤ) (t : List (ℤ × ℤ)) : fibWordRep (word ((j, k) :: t)) =
    σ_Fib_1_SU ^ j * (J * (σ_Fib_1_SU ^ k * (J⁻¹ * fibWordRep (word t)))) := by
  rw [word, map_mul, map_mul, map_zpow, map_zpow, rep_zero, rep_one, s2_eq, conj_zpow]
  simp only [mul_assoc]

/-- The matrix `F` followed by a rotation: one half step of the exact evaluation. -/
def half (k : ℤ) (p : Z10 × Z10) : Z10 × Z10 :=
  ((p.1.add p.2).mulInvPhi, (p.1.sub p.2.mulInvPhi).rot (7 * k % 10).toNat)

/-- The first column of the word as exact integers and a power of `e^{iπ/10}`. The lower entry is
divided by `φ^{-1/2}`. -/
def ev : List (ℤ × ℤ) → (Z10 × Z10) × ℤ
  | [] => ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩), 0)
  | (j, k) :: t =>
    match ev t with
    | (p, r) => (half j (half k p), r - 7 * (j + k))

theorem half_spec (k : ℤ) (p : Z10 × Z10) :
    φInv_C * p.1.val + φInvSqrt_C * (φInvSqrt_C * p.2.val) = (half k p).1.val ∧
    W (14 * k) * (φInvSqrt_C * p.1.val - φInv_C * (φInvSqrt_C * p.2.val)) =
      φInvSqrt_C * (half k p).2.val := by
  have h1 := φInvSqrt_C_sq
  have hr : W (2 * ((7 * k % 10).toNat : ℤ)) = W (14 * k) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    conv_rhs => rw [show 14 * k = 2 * (7 * k % 10) + 20 * (7 * k / 10) by omega, W_add,
      W_twenty_mul, mul_one]
  constructor
  · rw [half, Z10.val_mulInvPhi, Z10.val_add]; linear_combination p.2.val * h1
  · rw [half, Z10.val_rot, Z10.val_sub, Z10.val_mulInvPhi, hr]; ring

theorem ev_spec (l : List (ℤ × ℤ)) :
    ((fibWordRep (word l) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = W (ev l).2 * (ev l).1.1.val ∧
    ((fibWordRep (word l) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      W (ev l).2 * (φInvSqrt_C * (ev l).1.2.val) := by
  induction l with
  | nil => simp [word, ev, Z10.val]
  | cons a t ih =>
    obtain ⟨j, k⟩ := a
    obtain ⟨h0, h1⟩ := ih
    obtain ⟨a0, a1⟩ := half_spec k (ev t).1
    obtain ⟨b0, b1⟩ := half_spec j (half k (ev t).1)
    have e1 : W (7 * k) = W (-(7 * k)) * W (14 * k) := by rw [← W_add]; congr 1; ring
    have e2 : W (7 * j) = W (-(7 * j)) * W (14 * j) := by rw [← W_add]; congr 1; ring
    have e3 : W ((ev t).2 - 7 * (j + k)) = W (ev t).2 * W (-(7 * j)) * W (-(7 * k)) := by
      rw [← W_add, ← W_add]; congr 1; ring
    have hI := Complex.I_mul_I
    rw [rep_word_cons, s1_mul_zero, s1_mul_one, J_mul_zero, J_mul_one, s1_mul_zero, s1_mul_one,
      J_inv_mul_zero, J_inv_mul_one, h0, h1]
    simp only [ev]
    rw [e3, ← b0, ← b1, ← a0, ← a1, e1, e2]
    generalize (ev t).1.1.val = x
    generalize (ev t).1.2.val = y
    constructor
    · linear_combination (-(W (-(7 * j)) * W (-(7 * k)) * W (ev t).2 * (φInv_C * (φInv_C * x +
        φInvSqrt_C * (φInvSqrt_C * y)) + φInvSqrt_C * (W (14 * k) * (φInvSqrt_C * x - φInv_C *
        (φInvSqrt_C * y)))))) * hI
    · linear_combination (-(W (-(7 * j)) * W (14 * j) * W (-(7 * k)) * W (ev t).2 * (φInvSqrt_C *
        (φInv_C * x + φInvSqrt_C * (φInvSqrt_C * y)) - φInv_C * (W (14 * k) * (φInvSqrt_C * x -
        φInv_C * (φInvSqrt_C * y)))))) * hI

/-! ## Inequalities with `√5` and `sin (π/5)` -/

/-- A sufficient test for `0 ≤ A + B √5 + C sin (π/5) + E √5 sin (π/5)`. -/
def nonneg (A B C E : ℤ) : Bool :=
  decide (0 ≤ A * 1000000000000000000000000000000 +
    B * (if 0 ≤ B then 2236067977499789696409173668731 else 2236067977499789696409173668732) +
    C * (if 0 ≤ C then 587785252292473129168705954638 else 587785252292473129168705954640) +
    E * (if 0 ≤ E then 1314327780297834015064172712117 else 1314327780297834015064172712123))

theorem mul_bound {B : ℤ} {t : ℝ} {l h : ℤ} (hl : (l : ℝ) / 10 ^ 30 ≤ t)
    (hh : t ≤ (h : ℝ) / 10 ^ 30) :
    ((B * (if 0 ≤ B then l else h) : ℤ) : ℝ) / 10 ^ 30 ≤ B * t := by
  split_ifs with hB
  · have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
    push_cast
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hl hB'
  · have hB' : (B : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hB).le
    push_cast
    rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hh hB'

theorem sqrt_five_bounds : ((2236067977499789696409173668731 : ℤ) : ℝ) / 10 ^ 30 ≤ Real.sqrt 5 ∧
    Real.sqrt 5 ≤ ((2236067977499789696409173668732 : ℤ) : ℝ) / 10 ^ 30 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

theorem sn_bounds : ((587785252292473129168705954638 : ℤ) : ℝ) / 10 ^ 30 ≤ sn ∧
    sn ≤ ((587785252292473129168705954640 : ℤ) : ℝ) / 10 ^ 30 := by
  obtain ⟨h1, h2⟩ := sqrt_five_bounds
  have h := sn_sq
  constructor
  · refine le_of_sq_le_sq ?_ sn_pos.le
    rw [sq sn, h]; push_cast at h2 ⊢; linarith
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq sn, h]; push_cast at h1 ⊢; linarith

theorem sn_sqrt_bounds : ((1314327780297834015064172712117 : ℤ) : ℝ) / 10 ^ 30 ≤ Real.sqrt 5 * sn ∧
    Real.sqrt 5 * sn ≤ ((1314327780297834015064172712123 : ℤ) : ℝ) / 10 ^ 30 := by
  obtain ⟨h1, h2⟩ := sqrt_five_bounds
  obtain ⟨h3, h4⟩ := sn_bounds
  constructor
  · refine le_trans ?_ (mul_le_mul h1 h3 (by positivity) (by positivity))
    norm_num
  · refine (mul_le_mul h2 h4 sn_pos.le (by positivity)).trans ?_
    norm_num

theorem nonneg_sound {A B C E : ℤ} (h : nonneg A B C E = true) :
    (0 : ℝ) ≤ A + B * Real.sqrt 5 + C * sn + E * (Real.sqrt 5 * sn) := by
  rw [nonneg, decide_eq_true_eq] at h
  have b1 := mul_bound (B := B) sqrt_five_bounds.1 sqrt_five_bounds.2
  have b2 := mul_bound (B := C) sn_bounds.1 sn_bounds.2
  have b3 := mul_bound (B := E) sn_sqrt_bounds.1 sn_sqrt_bounds.2
  have h' := div_nonneg (Int.cast_nonneg (R := ℝ) h) (by positivity : (0 : ℝ) ≤ 10 ^ 30)
  rw [Int.cast_add, Int.cast_add, Int.cast_add, add_div, add_div, add_div] at h'
  have h0 : ((A * 1000000000000000000000000000000 : ℤ) : ℝ) / 10 ^ 30 = A := by
    push_cast; norm_num
  rw [h0] at h'
  linarith

/-! ## Real and imaginary parts, absolute values -/

/-- `4 Re x = R1 + R2 √5`, `4 Im x = (I1 + I2 √5) sin (π/5)`. -/
def R1 (x : Z10) : ℤ := 4 * x.a + x.b - x.c + x.d
def R2 (x : Z10) : ℤ := x.b + x.c - x.d
def I1 (x : Z10) : ℤ := 2 * (2 * x.b + x.c + x.d)
def I2 (x : Z10) : ℤ := 2 * (x.c + x.d)

theorem val_eq (x : Z10) : x.val = (((R1 x + R2 x * Real.sqrt 5) / 4 : ℝ) : ℂ) +
    (((I1 x * sn + I2 x * (Real.sqrt 5 * sn)) / 4 : ℝ) : ℂ) * Complex.I := by
  rw [Z10.val, W_two, W_four, W_six, R1, R2, I1, I2]
  push_cast; ring

/-- `2 |x|² = N1 + N2 √5`. -/
def N1 (x : Z10) : ℤ := 2 * (x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2) +
  (x.a * x.b + x.b * x.c + x.c * x.d) - (x.a * x.c + x.b * x.d - x.a * x.d)
def N2 (x : Z10) : ℤ := (x.a * x.b + x.b * x.c + x.c * x.d) + (x.a * x.c + x.b * x.d - x.a * x.d)

theorem normSq_val (x : Z10) : Complex.normSq x.val = (N1 x + N2 x * Real.sqrt 5) / 2 := by
  rw [val_eq, Complex.normSq_add_mul_I, R1, R2, I1, I2, N1, N2]
  have h := sn_sq
  have h5 := sq_sqrt_five
  push_cast
  linear_combination ((2 * (2 * (x.b : ℝ) + x.c + x.d) + 2 * (x.c + x.d) * Real.sqrt 5) / 4) ^ 2 *
      h +
    (((x.b : ℝ) + x.c - x.d) ^ 2 / 16 + ((x.c : ℝ) + x.d) ^ 2 * (5 - Real.sqrt 5) / 32 -
      ((x.c : ℝ) + x.d) * (2 * x.b + x.c + x.d) / 16) * h5

theorem normSq_low (y : Z10) : Complex.normSq (φInvSqrt_C * y.val) =
    ((5 * N2 y - N1 y) + (N1 y - N2 y) * Real.sqrt 5) / 4 := by
  have h1 : Complex.normSq φInvSqrt_C = (Real.sqrt 5 - 1) / 2 := by
    have h2 : ((Complex.normSq φInvSqrt_C : ℝ) : ℂ) = (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self, conj_invSqrt, ← sq, φInvSqrt_C_sq, φInv_C,
        Real.inv_goldenRatio, Real.goldenConj]
      push_cast; ring
    exact_mod_cast h2
  rw [Complex.normSq_mul, h1, normSq_val]
  linear_combination ((N2 y : ℝ) / 4) * sq_sqrt_five

/-! ## The tests -/

/-- `(1 + s²)` times (projection of `(P, Q)` on the direction with half-angle tangent `s`, minus
`1 - 1/(2e²)`). -/
noncomputable def gap (e : ℕ) (P Q s : ℝ) : ℝ :=
  P * (1 - s ^ 2) + 2 * Q * s - (1 - 1 / (2 * e ^ 2)) * (1 + s ^ 2)

theorem gap_between {e : ℕ} {P Q s₀ s₁ s : ℝ} (he : 0 < e) (hP : 0 ≤ P)
    (h0 : 0 ≤ gap e P Q s₀) (h1 : 0 ≤ gap e P Q s₁) (hs0 : s₀ ≤ s) (hs1 : s ≤ s₁) :
    0 ≤ gap e P Q s := by
  rcases hs0.eq_or_lt with rfl | hlt
  · exact h0
  have hpos : 0 < s₁ - s₀ := by linarith
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hk : 0 ≤ 1 - 1 / (2 * (e : ℝ) ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  refine nonneg_of_mul_nonneg_right (a := s₁ - s₀) ?_ hpos
  have key : (s₁ - s₀) * gap e P Q s = (s₁ - s) * gap e P Q s₀ + (s - s₀) * gap e P Q s₁ +
      (P + (1 - 1 / (2 * (e : ℝ) ^ 2))) * ((s - s₀) * (s₁ - s) * (s₁ - s₀)) := by
    simp only [gap]; ring
  rw [key]
  have := sub_nonneg.mpr hs0
  have := sub_nonneg.mpr hs1
  positivity

/-- The exponent `c = turn k` for which multiplication by `e^{i c π/10}` is multiplication by
`ζ ^ (k / 2)`, and also by `i` when `k` is odd. -/
def turn (k : ℕ) : ℤ := 2 * (k / 2 : ℕ) + 5 * (k % 2 : ℕ)

noncomputable def re (k : ℕ) (x : Z10) : ℝ := (W (turn k) * x.val).re
noncomputable def im (k : ℕ) (x : Z10) : ℝ := (W (turn k) * x.val).im

/-- A sufficient test for `0 ≤ gap e (re k x) (im k x) (m / 2^20)` and `0 ≤ re k x`. -/
def goodD (e k : ℕ) (x : Z10) (m : ℤ) : Bool :=
  let y := x.rot (k / 2)
  let E : ℤ := 2 * e ^ 2
  let u : ℤ := (1048576 ^ 2 - m ^ 2) * E
  let v : ℤ := 2 * m * 1048576 * E
  let C : ℤ := 4 * (E - 1) * (1048576 ^ 2 + m ^ 2)
  if k % 2 = 0 then
    nonneg (R1 y) (R2 y) 0 0 && nonneg (R1 y * u - C) (R2 y * u) (I1 y * v) (I2 y * v)
  else
    nonneg 0 0 (-I1 y) (-I2 y) && nonneg (R1 y * v - C) (R2 y * v) (-I1 y * u) (-I2 y * u)

theorem goodD_sound {e k : ℕ} {x : Z10} {m : ℤ} (he : 0 < e) (hg : goodD e k x m = true) :
    0 ≤ re k x ∧ 0 ≤ gap e (re k x) (im k x) (m / 1048576) := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hp : (0 : ℝ) < 4 * (2 * e ^ 2) * 1048576 ^ 2 := by positivity
  have hrot := Z10.val_rot (k / 2) x
  have hv := val_eq (x.rot (k / 2))
  have hexp : ∀ P Q : ℝ, 4 * (2 * (e : ℝ) ^ 2) * 1048576 ^ 2 * gap e P Q (m / 1048576) =
      4 * P * ((1048576 ^ 2 - (m : ℝ) ^ 2) * (2 * e ^ 2)) +
      4 * Q * (2 * m * 1048576 * (2 * e ^ 2)) -
      4 * (2 * e ^ 2 - 1) * (1048576 ^ 2 + (m : ℝ) ^ 2) := by
    intro P Q; rw [gap]; field_simp
  simp only [goodD] at hg
  split_ifs at hg with h0
  · rw [Bool.and_eq_true] at hg
    have g1 := nonneg_sound hg.1
    have g2 := nonneg_sound hg.2
    push_cast at g1 g2
    have ht : W (turn k) * x.val = (x.rot (k / 2)).val := by
      rw [hrot, turn, h0]; simp
    have hr : re k x = (R1 (x.rot (k / 2)) + R2 (x.rot (k / 2)) * Real.sqrt 5) / 4 := by
      rw [re, ht, hv]; simp
    have hi : im k x = (I1 (x.rot (k / 2)) * sn + I2 (x.rot (k / 2)) * (Real.sqrt 5 * sn)) / 4 := by
      rw [im, ht, hv]; simp
    refine ⟨by rw [hr]; linarith, nonneg_of_mul_nonneg_right ?_ hp⟩
    rw [hexp, hr, hi]; linarith
  · rw [Bool.and_eq_true] at hg
    have g1 := nonneg_sound hg.1
    have g2 := nonneg_sound hg.2
    push_cast at g1 g2
    have h1 : k % 2 = 1 := by omega
    have ht : W (turn k) * x.val = Complex.I * (x.rot (k / 2)).val := by
      rw [hrot, turn, h1, W_add, show (5 : ℤ) * ((1 : ℕ) : ℤ) = 5 by norm_num, W_five]; ring
    have hr : re k x =
        -(I1 (x.rot (k / 2)) * sn + I2 (x.rot (k / 2)) * (Real.sqrt 5 * sn)) / 4 := by
      rw [re, ht, hv]; simp; ring
    have hi : im k x = (R1 (x.rot (k / 2)) + R2 (x.rot (k / 2)) * Real.sqrt 5) / 4 := by
      rw [im, ht, hv]; simp
    refine ⟨by rw [hr]; linarith, nonneg_of_mul_nonneg_right ?_ hp⟩
    rw [hexp, hr, hi]; linarith

/-- The test of the diagonal list: words with a rotation and the right end of their interval. The
intervals start at `s` and must reach `0.08`. -/
def chkD (e L : ℕ) : ℤ → List (List (ℤ × ℤ) × ℕ × ℤ) → Bool
  | s, [] => decide (83887 ≤ s)
  | s, (w, k, m) :: t =>
    let x := (ev w).1.1
    goodD e k x s && goodD e k x m && decide (cost w ≤ L) && chkD e L m t

theorem chkD_sound {e L : ℕ} (he : 0 < e) (l : List (List (ℤ × ℤ) × ℕ × ℤ)) (s : ℤ)
    (h : chkD e L s l = true) (t : ℝ) (h0 : s / 1048576 ≤ t) (h1 : t ≤ 8 / 100) :
    ∃ (w : List (ℤ × ℤ)) (k : ℕ), cost w ≤ L ∧ 0 ≤ gap e (re k (ev w).1.1) (im k (ev w).1.1) t := by
  induction l generalizing s with
  | nil =>
    have h' : (83887 : ℝ) ≤ s := by exact_mod_cast of_decide_eq_true h
    exfalso; linarith
  | cons a l ih =>
    obtain ⟨w, k, m⟩ := a
    simp only [chkD, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨g0, g1⟩, hc⟩, hl⟩ := h
    rcases le_total t (m / 1048576) with ht | ht
    · obtain ⟨hP, g0'⟩ := goodD_sound he g0
      exact ⟨w, k, hc, gap_between he hP g0' (goodD_sound he g1).2 h0 ht⟩
    · exact ih m hl ht

/-- `p / 2^40` and `q / 2^40` are lower bounds for the absolute values of the first column. -/
def low (p q : ℕ) (x : Z10 × Z10) : Bool :=
  nonneg (N1 x.1 * 1208925819614629174706176 - 2 * p ^ 2)
    (N2 x.1 * 1208925819614629174706176) 0 0 &&
  nonneg ((5 * N2 x.2 - N1 x.2) * 1208925819614629174706176 - 4 * q ^ 2)
    ((N1 x.2 - N2 x.2) * 1208925819614629174706176) 0 0

theorem low_sound {p q : ℕ} {x : Z10 × Z10} (h : low p q x = true) :
    (p : ℝ) / 2 ^ 40 ≤ ‖x.1.val‖ ∧ (q : ℝ) / 2 ^ 40 ≤ ‖φInvSqrt_C * x.2.val‖ := by
  rw [low, Bool.and_eq_true] at h
  have g1 := nonneg_sound h.1
  have g2 := nonneg_sound h.2
  push_cast at g1 g2
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, normSq_val, div_pow, div_le_iff₀ (by positivity)]
    norm_num
    linarith
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, normSq_low, div_pow, div_le_iff₀ (by positivity)]
    norm_num
    linarith

/-- Exact test of `0 ≤ gap f (p / 2^40) (q / 2^40) (m / 2^20)`. -/
def goodM (f p q : ℕ) (m : ℤ) : Bool :=
  decide ((2 * f ^ 2 - 1) * (1048576 ^ 2 + m ^ 2) * 1099511627776 ≤
    (p * (1048576 ^ 2 - m ^ 2) + 2 * q * m * 1048576) * (2 * f ^ 2 : ℤ))

theorem goodM_sound {f p q : ℕ} {m : ℤ} (hf : 0 < f) (h : goodM f p q m = true) :
    0 ≤ gap f (p / 2 ^ 40) (q / 2 ^ 40) (m / 1048576) := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have h' : ((2 * f ^ 2 - 1) * (1048576 ^ 2 + m ^ 2) * 1099511627776 : ℝ) ≤
    (p * (1048576 ^ 2 - m ^ 2) + 2 * q * m * 1048576) * (2 * f ^ 2) := by
    exact_mod_cast of_decide_eq_true h
  have hp : (0 : ℝ) < 2 * f ^ 2 * 1048576 ^ 2 * 1099511627776 := by positivity
  refine nonneg_of_mul_nonneg_right (a := 2 * (f : ℝ) ^ 2 * 1048576 ^ 2 * 1099511627776) ?_ hp
  have hexp : 2 * (f : ℝ) ^ 2 * 1048576 ^ 2 * 1099511627776 *
      gap f (p / 2 ^ 40) (q / 2 ^ 40) (m / 1048576) =
      (p * (1048576 ^ 2 - m ^ 2) + 2 * q * m * 1048576) * (2 * f ^ 2) -
      (2 * f ^ 2 - 1) * (1048576 ^ 2 + m ^ 2) * 1099511627776 := by
    rw [gap]; field_simp; ring
  rw [hexp]; linarith

/-- The test of the middle list: words with lower bounds for the two absolute values and the right
end of their interval. The intervals start at `s` and must pass `1`. -/
def chkM (f K : ℕ) : ℤ → List (List (ℤ × ℤ) × ℕ × ℕ × ℤ) → Bool
  | s, [] => decide (1048576 < s)
  | s, (w, p, q, m) :: t =>
    low p q (ev w).1 && goodM f p q s && goodM f p q m && decide (cost w ≤ K) && chkM f K m t

theorem chkM_sound {f K : ℕ} (hf : 0 < f) (l : List (List (ℤ × ℤ) × ℕ × ℕ × ℤ)) (s : ℤ)
    (h : chkM f K s l = true) (t : ℝ) (h0 : s / 1048576 ≤ t) (h1 : t ≤ 1) :
    ∃ (w : List (ℤ × ℤ)) (p q : ℕ), cost w ≤ K ∧ low p q (ev w).1 = true ∧
      0 ≤ gap f (p / 2 ^ 40) (q / 2 ^ 40) t := by
  induction l generalizing s with
  | nil =>
    have h' : (1048576 : ℝ) < s := by exact_mod_cast of_decide_eq_true h
    exfalso; linarith
  | cons a l ih =>
    obtain ⟨w, p, q, m⟩ := a
    simp only [chkM, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨g, g0⟩, g1⟩, hc⟩, hl⟩ := h
    rcases le_total t (m / 1048576) with ht | ht
    · exact ⟨w, p, q, hc, g, gap_between hf (by positivity) (goodM_sound hf g0)
        (goodM_sound hf g1) h0 ht⟩
    · exact ih m hl ht

/-! ## Packed lists -/

/-- Reads the digits of `n` in base 100, least significant first; the digit `10 a + b` stands for
the pair of exponents `(a - 4, b - 4)`, and the leading digit 1 marks the end. The first argument
bounds the number of digits. -/
def pairs : ℕ → ℕ → List (ℤ × ℤ)
  | 0, _ => []
  | k + 1, n => if n ≤ 1 then [] else
      ((n % 100 / 10 : ℕ) - 4, (n % 10 : ℕ) - 4) :: pairs k (n / 100)

/-- An entry of the diagonal list in one number: the right end (in units of `2^-20`) plus
83887 in the lowest 18 bits,
the rotation in the next 5, then the word. The packing needs no correctness proof: `chkD` tests what
comes out. -/
def unpackD (n : ℕ) : List (ℤ × ℤ) × ℕ × ℤ :=
  (pairs 40 (n / 2 ^ 23), n / 2 ^ 18 % 2 ^ 5, ((n % 2 ^ 18 : ℕ) - 83887 : ℤ))

/-- An entry of the middle list in one number: the right end (in units of `2^-20`) in
the lowest 21 bits, `q` and `p` (in units of `2^-40`) in the next 41 each, then the word. -/
def unpackM (n : ℕ) : List (ℤ × ℤ) × ℕ × ℕ × ℤ :=
  (pairs 40 (n / 2 ^ 103), n / 2 ^ 62 % 2 ^ 41, n / 2 ^ 21 % 2 ^ 41, ((n % 2 ^ 21 : ℕ) : ℤ))

/-! ## Diagonal matrices -/

/-- Reduction of an angle to the window `[-π/20, π/20]`, with the tangent of the half angle. -/
theorem exists_window (θ : ℝ) : ∃ (n : ℤ) (s : ℝ), |s| ≤ 8 / 100 ∧
    Complex.exp (-(θ * Complex.I)) * (1 + s ^ 2 : ℝ) =
      W (-n) * ((1 - s ^ 2 : ℝ) - (2 * s : ℝ) * Complex.I) := by
  have hπ := Real.pi_pos
  set n : ℤ := round (θ / (Real.pi / 10)) with hn
  set t : ℝ := θ - n * (Real.pi / 10) with ht
  have hb : |t| ≤ Real.pi / 20 := by
    have h := abs_sub_round (θ / (Real.pi / 10))
    have : t = (θ / (Real.pi / 10) - n) * (Real.pi / 10) := by rw [ht]; field_simp
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 10)]
    calc _ ≤ 1 / 2 * (Real.pi / 10) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have hb' : |t| ≤ 0.1571 := hb.trans (by linarith [Real.pi_lt_d4])
  have hc : 0.987 ≤ Real.cos t := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    have h2 : t ^ 2 ≤ 0.1571 ^ 2 := by rw [← sq_abs]; gcongr
    norm_num at h2 ⊢; linarith
  have hc1 : 0 < 1 + Real.cos t := by linarith
  have hsc := Real.sin_sq_add_cos_sq t
  set s := Real.sin t / (1 + Real.cos t) with hs
  have hmul : s * (1 + Real.cos t) = Real.sin t := by rw [hs]; field_simp
  have hs2 : s ^ 2 * (1 + Real.cos t) = 1 - Real.cos t := by
    have : s ^ 2 * (1 + Real.cos t) * (1 + Real.cos t) = (1 - Real.cos t) * (1 + Real.cos t) := by
      calc _ = (s * (1 + Real.cos t)) ^ 2 := by ring
        _ = _ := by rw [hmul]; linarith
    exact mul_right_cancel₀ hc1.ne' this
  have hcos : Real.cos t * (1 + s ^ 2) = 1 - s ^ 2 := by linarith
  have hsin : Real.sin t * (1 + s ^ 2) = 2 * s := by
    rw [← hmul]; linear_combination s * hs2
  refine ⟨n, s, ?_, ?_⟩
  · rw [hs, abs_div, abs_of_pos hc1, div_le_iff₀ hc1]
    have := (Real.abs_sin_le_abs (x := t)).trans hb'
    linarith
  · have h1 : Complex.exp (-(θ * Complex.I)) = W (-n) * Complex.exp (-(t * Complex.I)) := by
      rw [W, ← Complex.exp_add]; congr 1; rw [ht]; push_cast; ring
    have h2 : Complex.exp (-(t * Complex.I)) = (Real.cos t : ℂ) - Real.sin t * Complex.I := by
      rw [← conj_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, map_add,
        map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hcos' : (Real.cos t : ℂ) * (1 + (s : ℂ) ^ 2) = 1 - (s : ℂ) ^ 2 := by exact_mod_cast hcos
    have hsin' : (Real.sin t : ℂ) * (1 + (s : ℂ) ^ 2) = 2 * s := by exact_mod_cast hsin
    rw [h1, h2]
    push_cast at hcos' hsin' ⊢
    linear_combination W (-n) * hcos' - W (-n) * Complex.I * hsin'

/-- For every angle there are a listed word and an integer `m` such that the word times `σ₁^n` is
within `1/e` of `D(θ + u)` whenever `(m - 7 n) π/10 = u` modulo `2π`. -/
theorem exists_near {e L : ℕ} (he : 0 < e) {l : List (List (ℤ × ℤ) × ℕ × ℤ)}
    (h : chkD e L (-83887) l = true) (θ : ℝ) : ∃ (w : List (ℤ × ℤ)) (m : ℤ), cost w ≤ L ∧
    ∀ (n : ℤ) (u : ℝ), W (m - 7 * n) = Complex.exp (u * Complex.I) →
      ‖((fibWordRep (word w * FreeGroup.of 0 ^ n) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) - D (θ + u)‖ ≤
        1 / e := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨c, s, hs, hθ⟩ := exists_window θ
  obtain ⟨hs0, hs1⟩ := abs_le.mp hs
  obtain ⟨w, k, hcost, hg⟩ := chkD_sound he l _ h s (by push_cast; linarith) hs1
  refine ⟨w, (ev w).2 - turn k - c, hcost, fun n u hu => ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  have hz : W (-(7 * n)) = Complex.exp (((-(7 * n * (Real.pi / 10)) : ℝ) : ℂ) * Complex.I) := by
    rw [W]; congr 2; push_cast; ring
  rw [norm_sub_D_sq, map_mul, map_zpow, rep_zero, mul_zero_zero, s1_zpow, D_zero_zero, D_one_zero,
    mul_zero, sub_zero, ← hz, (ev_spec w).1]
  set x := (ev w).1.1
  set r := (ev w).2
  have hu' : Complex.exp (-(((θ + u : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(θ * Complex.I)) * W (-(r - turn k - c - 7 * n)) := by
    have h1 : Complex.exp (-(u * Complex.I)) = W (-(r - turn k - c - 7 * n)) := by
      rw [← conj_exp, ← hu, W, conj_exp, W]; congr 1; push_cast; ring
    rw [← h1, ← Complex.exp_add]; congr 1; push_cast; ring
  have hW : W r * W (-(7 * n)) * W (-(r - turn k - c - 7 * n)) * W (-c) = W (turn k) := by
    rw [← W_add, ← W_add, ← W_add]; congr 1; ring
  set y : ℂ := W r * x.val * W (-(7 * n)) * Complex.exp (-(((θ + u : ℝ) : ℂ) * Complex.I)) with hy
  have hprod : y * ((1 + s ^ 2 : ℝ) : ℂ) =
      ((re k x * (1 - s ^ 2) + 2 * im k x * s : ℝ) : ℂ) +
        ((im k x * (1 - s ^ 2) - 2 * re k x * s : ℝ) : ℂ) * Complex.I := by
    have e1 : y * ((1 + s ^ 2 : ℝ) : ℂ) =
        (W (turn k) * x.val) * ((1 - s ^ 2 : ℝ) - (2 * s : ℝ) * Complex.I) := by
      rw [hy, hu', ← hW]
      linear_combination W r * x.val * W (-(7 * n)) * W (-(r - turn k - c - 7 * n)) * hθ
    have e2 : W (turn k) * x.val = (re k x : ℂ) + (im k x : ℂ) * Complex.I :=
      (Complex.re_add_im _).symm
    rw [e1, e2]
    push_cast
    linear_combination (-(2 * (im k x : ℂ) * s)) * Complex.I_mul_I
  have hre : y.re * (1 + s ^ 2) = re k x * (1 - s ^ 2) + 2 * im k x * s := by
    have := congrArg Complex.re hprod
    rwa [Complex.re_mul_ofReal, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.I_re, mul_zero, add_zero] at this
  have hfin : (1 - 1 / (2 * (e : ℝ) ^ 2)) * (1 + s ^ 2) ≤ y.re * (1 + s ^ 2) := by
    rw [hre]; rw [gap] at hg; linarith
  have := le_of_mul_le_mul_right hfin (by positivity)
  have e2 : 1 / (2 * (e : ℝ) ^ 2) * 2 = (1 / e) ^ 2 := by field_simp
  linarith

/-- Words near a diagonal matrix, with the exact sign. -/
theorem exists_word_near_D {e L : ℕ} (he : 0 < e) {l : List (List (ℤ × ℤ) × ℕ × ℤ)}
    (h : chkD e L (-83887) l = true) (θ : ℝ) : ∃ w : BraidWord3,
    ‖((fibWordRep w : SU2) : Matrix (Fin 2) (Fin 2) ℂ) - D θ‖ ≤ 1 / e ∧ w.norm ≤ L + 10 := by
  obtain ⟨w, m, hc, hw⟩ := exists_near he h θ
  obtain ⟨n, q, hn, hq⟩ : ∃ n q : ℤ, n.natAbs ≤ 10 ∧ m - 7 * n = 20 * q :=
    ⟨(3 * m + 10) % 20 - 10, (m - 7 * ((3 * m + 10) % 20 - 10)) / 20, by omega, by omega⟩
  refine ⟨word w * FreeGroup.of 0 ^ n, ?_, ?_⟩
  · have := hw n 0 (by rw [hq, W_twenty_mul]; simp)
    rwa [add_zero] at this
  · have h1 := FreeGroup.norm_mul_le (word w) (FreeGroup.of 0 ^ n)
    have h2 := norm_word_le w
    rw [FreeGroup.norm_of_zpow] at h1
    omega

/-- Words near a diagonal matrix up to sign, five letters shorter. -/
theorem exists_word_near_D_sign {e L : ℕ} (he : 0 < e) {l : List (List (ℤ × ℤ) × ℕ × ℤ)}
    (h : chkD e L (-83887) l = true) (θ : ℝ) : ∃ (w : BraidWord3) (u : ℝ), (u = 0 ∨ u = Real.pi) ∧
    ‖((fibWordRep w : SU2) : Matrix (Fin 2) (Fin 2) ℂ) - D (θ + u)‖ ≤ 1 / e ∧ w.norm ≤ L + 5 := by
  obtain ⟨w, m, hc, hw⟩ := exists_near he h θ
  obtain ⟨n, q, hn, hq⟩ : ∃ n q : ℤ, n.natAbs ≤ 5 ∧
      (m - 7 * n = 20 * q ∨ m - 7 * n = 20 * q + 10) :=
    ⟨(3 * m + 5) % 10 - 5, (m - 7 * ((3 * m + 5) % 10 - 5)) / 20, by omega, by omega⟩
  have hnorm : (word w * FreeGroup.of 0 ^ n).norm ≤ L + 5 := by
    have h1 := FreeGroup.norm_mul_le (word w) (FreeGroup.of 0 ^ n)
    have h2 := norm_word_le w
    rw [FreeGroup.norm_of_zpow] at h1
    omega
  rcases hq with hq | hq
  · exact ⟨word w * FreeGroup.of 0 ^ n, 0, Or.inl rfl,
      hw n 0 (by rw [hq, W_twenty_mul]; simp), hnorm⟩
  · refine ⟨word w * FreeGroup.of 0 ^ n, Real.pi, Or.inr rfl, hw n Real.pi ?_, hnorm⟩
    rw [hq, W_add, W_twenty_mul, W_ten, Complex.exp_pi_mul_I]; norm_num

/-! ## The middle factor -/

theorem exists_middle {f K : ℕ} (hf : 0 < f) {l : List (List (ℤ × ℤ) × ℕ × ℕ × ℤ)}
    (h : chkM f K 0 l = true) (U : SU2) : ∃ (w : BraidWord3) (α γ : ℝ), w.norm ≤ K ∧
    ‖((D α * fibWordRep w * D γ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) - U‖ ≤ 1 / f := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  set x := (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 with hx
  set y := (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 with hy
  have h1 : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; exact normSq_col U
  -- the half-angle tangent of `(‖x‖, ‖y‖)`
  have hpos : 0 < 1 + ‖x‖ := by positivity
  set s := ‖y‖ / (1 + ‖x‖) with hs
  have hs0 : 0 ≤ s := by positivity
  have hmul : s * (1 + ‖x‖) = ‖y‖ := by rw [hs]; field_simp
  have hs2 : s ^ 2 * (1 + ‖x‖) = 1 - ‖x‖ := by
    have : s ^ 2 * (1 + ‖x‖) * (1 + ‖x‖) = (1 - ‖x‖) * (1 + ‖x‖) := by
      calc _ = (s * (1 + ‖x‖)) ^ 2 := by ring
        _ = _ := by rw [hmul]; linarith
    exact mul_right_cancel₀ hpos.ne' this
  have hcos : ‖x‖ * (1 + s ^ 2) = 1 - s ^ 2 := by linarith
  have hsin : ‖y‖ * (1 + s ^ 2) = 2 * s := by rw [← hmul]; linear_combination s * hs2
  have hs1 : s ≤ 1 := by
    have h2 : 0 ≤ 1 - s ^ 2 := by rw [← hcos]; positivity
    nlinarith
  obtain ⟨w, p, q, hcost, hlow, hg⟩ : ∃ (w : List (ℤ × ℤ)) (p q : ℕ), cost w ≤ K ∧
      low p q (ev w).1 = true ∧ 0 ≤ gap f (p / 2 ^ 40) (q / 2 ^ 40) s :=
    chkM_sound hf l 0 h s (by simpa using hs0) hs1
  obtain ⟨e0, e1⟩ := ev_spec w
  obtain ⟨hp, hq⟩ := low_sound hlow
  have hWn : ∀ r, ‖W r‖ = 1 := fun r => Complex.norm_exp_ofReal_mul_I _
  set V : SU2 := fibWordRep (word w) with hV
  set a := (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0 with ha
  set b := (V : Matrix (Fin 2) (Fin 2) ℂ) 1 0 with hb
  have hp' : (p : ℝ) / 2 ^ 40 ≤ ‖a‖ := by rw [e0, norm_mul, hWn, one_mul]; exact hp
  have hq' : (q : ℝ) / 2 ^ 40 ≤ ‖b‖ := by rw [e1, norm_mul, hWn, one_mul]; exact hq
  have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; exact normSq_col V
  have hdot : 1 - 1 / (2 * (f : ℝ) ^ 2) ≤ ‖a‖ * ‖x‖ + ‖b‖ * ‖y‖ := by
    have h3 : (1 - 1 / (2 * (f : ℝ) ^ 2)) * (1 + s ^ 2) ≤
        (p / 2 ^ 40 * ‖x‖ + q / 2 ^ 40 * ‖y‖) * (1 + s ^ 2) := by
      have h4 : (p / 2 ^ 40 * ‖x‖ + q / 2 ^ 40 * ‖y‖) * (1 + s ^ 2) =
          p / 2 ^ 40 * (1 - s ^ 2) + 2 * (q / 2 ^ 40) * s := by
        rw [← hcos]; linear_combination (q / 2 ^ 40 : ℝ) * hsin
      rw [h4]; rw [gap] at hg; linarith
    refine (le_of_mul_le_mul_right h3 (by positivity)).trans ?_
    gcongr
  refine ⟨word w, ((x.arg - a.arg) - (y.arg - b.arg)) / 2,
    ((x.arg - a.arg) + (y.arg - b.arg)) / 2, (norm_word_le w).trans hcost, ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  have hx' := Complex.norm_mul_exp_arg_mul_I x
  have hy' := Complex.norm_mul_exp_arg_mul_I y
  have ha' := Complex.norm_mul_exp_arg_mul_I a
  have hb' := Complex.norm_mul_exp_arg_mul_I b
  set α := ((x.arg - a.arg) - (y.arg - b.arg)) / 2 with hα
  set γ := ((x.arg - a.arg) + (y.arg - b.arg)) / 2 with hγ
  have c0 : ((D α * V * D γ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      ‖a‖ * Complex.exp ((x.arg : ℂ) * Complex.I) := by
    rw [mul_zero_zero, mul_zero_zero (D α) V, D_zero_zero, D_zero_zero, D_one_zero, D_one_zero,
      map_zero, zero_mul, sub_zero, mul_zero, sub_zero, ← ha]
    conv_lhs => rw [← ha']
    have : Complex.exp ((x.arg : ℂ) * Complex.I) = Complex.exp (α * Complex.I) *
        Complex.exp ((a.arg : ℂ) * Complex.I) * Complex.exp (γ * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hα, hγ]; push_cast; ring
    rw [this]; ring
  have c1 : ((D α * V * D γ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      ‖b‖ * Complex.exp ((y.arg : ℂ) * Complex.I) := by
    rw [mul_one_zero, mul_one_zero (D α) V, D_zero_zero, D_zero_zero, D_one_zero, D_one_zero,
      zero_mul, zero_add, mul_zero, add_zero, conj_exp, ← hb]
    conv_lhs => rw [← hb']
    have : Complex.exp ((y.arg : ℂ) * Complex.I) = Complex.exp (-(α * Complex.I)) *
        Complex.exp ((b.arg : ℂ) * Complex.I) * Complex.exp (γ * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hα, hγ]; push_cast; ring
    rw [this]; ring
  have hd : ((D α * V * D γ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) - U =
      CliffordTNet.col (((‖a‖ - ‖x‖ : ℝ) : ℂ) * Complex.exp ((x.arg : ℂ) * Complex.I))
        (((‖b‖ - ‖y‖ : ℝ) : ℂ) * Complex.exp ((y.arg : ℂ) * Complex.I)) := by
    have d0 : ((‖a‖ - ‖x‖ : ℝ) : ℂ) * Complex.exp ((x.arg : ℂ) * Complex.I) =
        ((D α * V * D γ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - x := by
      rw [c0]; push_cast; linear_combination -hx'
    have d1 : ((‖b‖ - ‖y‖ : ℝ) : ℂ) * Complex.exp ((y.arg : ℂ) * Complex.I) =
        ((D α * V * D γ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 - y := by
      rw [c1]; push_cast; linear_combination -hy'
    rw [d0, d1]
    conv_lhs => rw [coe_eq_col (D α * V * D γ), coe_eq_col U]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CliffordTNet.col, hx, hy]; ring
  rw [hd, norm_col_sq, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
  have e2 : 1 / (2 * (f : ℝ) ^ 2) * 2 = (1 / f) ^ 2 := by field_simp
  nlinarith

/-! ## The cover -/

/-- Two lists that pass the tests give a cover of `SU(2)` by braid words. -/
theorem covers_of_chk {e f L K : ℕ} (he : 0 < e) (hf : 0 < f)
    {l : List (List (ℤ × ℤ) × ℕ × ℤ)} {l' : List (List (ℤ × ℤ) × ℕ × ℕ × ℤ)}
    (h : chkD e L (-83887) l = true) (h' : chkM f K 0 l' = true) :
    Covers fibWordRep FreeGroup.norm (2 / e + 1 / f) (2 * L + K + 15) := by
  intro U
  obtain ⟨m, α, γ, nm, hm⟩ := exists_middle hf h' U
  obtain ⟨w₁, u, hu, h₁, n₁⟩ := exists_word_near_D_sign he h α
  obtain ⟨w₂, h₂, n₂⟩ := exists_word_near_D he h (γ - u)
  have hun : ∀ V : SU2, (V : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    fun V => (mem_specialUnitaryGroup_iff.mp V.2).1
  -- a diagonal sign commutes with everything
  have hsign : D (α + u) * fibWordRep m * D (γ - u) = D α * fibWordRep m * D γ := by
    rcases hu with rfl | rfl
    · simp
    · have e1 : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
      have e2 : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
        rw [show ((-Real.pi : ℝ) : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_neg, e1]; norm_num
      have c1 : ∀ V : SU2, D Real.pi * V * D (-Real.pi) = V := by
        intro V
        apply CliffordTNet.ext_col
        · rw [mul_zero_zero, mul_zero_zero (D _), D_zero_zero, D_zero_zero, D_one_zero, D_one_zero,
            e1, e2]; simp
        · rw [mul_one_zero, mul_one_zero (D _), D_zero_zero, D_zero_zero, D_one_zero, D_one_zero,
            e1, e2]; simp
      rw [D_add, sub_eq_add_neg, add_comm γ, D_add]
      calc _ = D α * (D Real.pi * fibWordRep m * D (-Real.pi)) * D γ := by simp only [mul_assoc]
        _ = _ := by rw [c1]
  have hmul : ∀ A B A' B' : SU2, ‖((A * B : SU2) : Matrix (Fin 2) (Fin 2) ℂ) - (A' * B' : SU2)‖ ≤
      ‖(A : Matrix (Fin 2) (Fin 2) ℂ) - A'‖ + ‖(B : Matrix (Fin 2) (Fin 2) ℂ) - B'‖ := by
    intro A B A' B'
    have e1 : ((A * B : SU2) : Matrix (Fin 2) (Fin 2) ℂ) - (A' * B' : SU2) =
        ((A : Matrix (Fin 2) (Fin 2) ℂ) - A') * B + A' * ((B : Matrix (Fin 2) (Fin 2) ℂ) - B') := by
      rw [Submonoid.coe_mul, Submonoid.coe_mul]; noncomm_ring
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [CStarRing.norm_mul_mem_unitary _ (hun B)]
    · rw [CStarRing.norm_mem_unitary_mul _ (hun A')]
  refine ⟨w₁ * m * w₂, ?_, ?_⟩
  · rw [map_mul, map_mul]
    have b1 := hmul (fibWordRep w₁ * fibWordRep m) (fibWordRep w₂) (D (α + u) * fibWordRep m)
      (D (γ - u))
    have b2 := hmul (fibWordRep w₁) (fibWordRep m) (D (α + u)) (fibWordRep m)
    rw [sub_self, norm_zero, add_zero] at b2
    rw [hsign] at b1
    have b3 := norm_sub_le_norm_sub_add_norm_sub
      ((fibWordRep w₁ * fibWordRep m * fibWordRep w₂ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)
      ((D α * fibWordRep m * D γ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    have : (2 : ℝ) / e = 1 / e + 1 / e := by ring
    linarith
  · have c1 := FreeGroup.norm_mul_le (w₁ * m) w₂
    have c2 := FreeGroup.norm_mul_le w₁ m
    omega

end SKEFTHawking.FKLW.FibonacciNet
