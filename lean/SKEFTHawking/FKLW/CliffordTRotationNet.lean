/-
Copyright (c) 2026 John Roehm. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Roehm

# A checkable cover of `SU(2)` by Clifford+T words

A list of words in `H` and `T` whose matrices are close to diagonal gives a cover of `SU(2)`: every
element is `D(α) H D(β) H D(γ)` with `D` diagonal, multiplying by a power of `T` moves the angle by
a multiple of `π/8`, and so approximating the diagonal matrices in one window of angles is enough.

* `chk`: a Boolean test in integer arithmetic. Each word is multiplied out exactly over the integers
  of the eighth cyclotomic field, and closeness is tested at the two ends of an interval of angles.
* `covers_of_chk`: a list that passes gives `Covers ρ_CliffT FreeGroup.norm (3/e) (3 (L + 6) + 2)`,
  where `1/e` is the error of each diagonal approximation and `L` bounds the length of the listed
  words.

Closeness at the two ends is enough because, in the variable `s = tan (θ/2)`, the condition is that
a quadratic polynomial with negative leading coefficient is nonnegative (`gap_between`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib
import SKEFTHawking.FKLW.CliffordTGeneratingSet
import SKEFTHawking.FKLW.SolovayKitaevExplicit

set_option autoImplicit false

namespace SKEFTHawking.FKLW.CliffordTNet

open Matrix GenericSU2 SolovayKitaevExplicit
open scoped Matrix.Norms.L2Operator

local notation "SU2" => specialUnitaryGroup (Fin 2) ℂ

/-! ## Matrices of `SU(2)` by their first column -/

/-- The matrix with first column `(x, y)` and the second column that `SU(2)` prescribes. -/
def col (x y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![x, -(starRingEnd ℂ) y; y, (starRingEnd ℂ) x]

theorem norm_col_sq (x y : ℂ) : ‖col x y‖ ^ 2 = Complex.normSq x + Complex.normSq y := by
  have h : star (col x y) * col x y =
      ((Complex.normSq x + Complex.normSq y : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [col, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self] <;> ring
  rw [sq, ← CStarRing.norm_star_mul_self, h, norm_smul, norm_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]

theorem coe_eq_col (U : SU2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) = col ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
      ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.mp U.2
  have h1 : star (U : Matrix (Fin 2) (Fin 2) ℂ) * U = 1 := mem_unitaryGroup_iff'.mp hu
  have h2 : star (U : Matrix (Fin 2) (Fin 2) ℂ) = adjugate (U : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h3 := mul_adjugate (U : Matrix (Fin 2) (Fin 2) ℂ)
    rw [hd, one_smul] at h3
    rw [← mul_one (star _), ← h3, ← mul_assoc, h1, one_mul]
  rw [adjugate_fin_two] at h2
  have h00 := congrFun (congrFun h2 0) 0
  have h01 := congrFun (congrFun h2 0) 1
  simp only [star_apply, RCLike.star_def, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one] at h00 h01
  ext i j
  fin_cases i <;> fin_cases j <;> simp [col, h00, h01]

theorem normSq_col (U : SU2) : Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
    Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 := by
  rw [← norm_col_sq, ← coe_eq_col, sq, ← CStarRing.norm_star_mul_self,
    mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp U.2).1, norm_one]

theorem ext_col {U V : SU2}
    (h0 : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    (h1 : (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (V : Matrix (Fin 2) (Fin 2) ℂ) 1 0) : U = V := by
  apply Subtype.ext
  rw [coe_eq_col U, coe_eq_col V, h0, h1]

theorem col_mem {x y : ℂ} (h : Complex.normSq x + Complex.normSq y = 1) : col x y ∈ SU2 := by
  have h' : (starRingEnd ℂ) x * x + (starRingEnd ℂ) y * y = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast h
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [col, Matrix.mul_apply, Fin.sum_univ_two]
    · exact h'
    · ring
    · ring
    · linear_combination h'
  · rw [det_fin_two]
    simp only [col, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    linear_combination h'

/-! ## Diagonal matrices -/

/-- `diag(e^{iθ}, e^{-iθ})`. -/
noncomputable def D (θ : ℝ) : SU2 :=
  ⟨col (Complex.exp (θ * Complex.I)) 0, col_mem (by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; simp)⟩

@[simp] theorem D_zero_zero (θ : ℝ) :
    (D θ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.exp (θ * Complex.I) := rfl

@[simp] theorem D_one_zero (θ : ℝ) : (D θ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := rfl

theorem mul_zero_zero (U V : SU2) : ((U * V : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
    (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0 -
    (starRingEnd ℂ) ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
      (V : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
  rw [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  conv_lhs => rw [coe_eq_col U]
  simp [col]; ring

theorem mul_one_zero (U V : SU2) : ((U * V : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
    (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
    (starRingEnd ℂ) ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) *
      (V : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
  rw [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  conv_lhs => rw [coe_eq_col U]
  simp [col]

theorem conj_exp (θ : ℝ) : (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) =
    Complex.exp (-(θ * Complex.I)) := by
  rw [← Complex.exp_conj]; simp

theorem D_add (a b : ℝ) : D (a + b) = D a * D b := by
  apply ext_col
  · rw [mul_zero_zero]; simp [add_mul, Complex.exp_add]
  · rw [mul_one_zero]; simp

/-- `D` as a homomorphism. -/
noncomputable def Dhom : Multiplicative ℝ →* SU2 :=
  MonoidHom.mk' (fun θ => D θ.toAdd) (fun _ _ => D_add _ _)

theorem T_eq : T_SU = D (-(Real.pi / 8)) := by
  apply ext_col
  · change T_SU_mat 0 0 = _
    simp only [T_SU_mat, D_zero_zero, of_apply, cons_val', cons_val_zero, cons_val_fin_one]
    congr 1; push_cast; ring
  · change T_SU_mat 1 0 = _
    simp [T_SU_mat]

theorem T_zpow (n : ℤ) : T_SU ^ n = D (-(n * (Real.pi / 8))) := by
  have := map_zpow Dhom (Multiplicative.ofAdd (-(Real.pi / 8))) n
  change D _ = D _ ^ n at this
  rw [toAdd_ofAdd] at this
  rw [T_eq, ← this, toAdd_zpow, toAdd_ofAdd]
  congr 1
  simp [zsmul_eq_mul]

/-- `e^{i r π/8}`. -/
noncomputable def z (r : ℤ) : ℂ := Complex.exp ((r * (Real.pi / 8) : ℝ) * Complex.I)

theorem z_add (a b : ℤ) : z (a + b) = z a * z b := by
  rw [z, z, z, ← Complex.exp_add]; congr 1; push_cast; ring

@[simp] theorem z_zero : z 0 = 1 := by simp [z]

theorem z_four : z 4 = Complex.I := by
  rw [z, show ((4 : ℤ) : ℝ) * (Real.pi / 8) = Real.pi / 2 by push_cast; ring]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem z_eight : z 8 = -1 := by
  rw [show (8 : ℤ) = 4 + 4 by norm_num, z_add, z_four, Complex.I_mul_I]

theorem z_sixteen_mul (n : ℤ) : z (16 * n) = 1 := by
  rw [z, Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

theorem conj_z (r : ℤ) : (starRingEnd ℂ) (z r) = z (-r) := by
  rw [z, conj_exp, z]; congr 1; push_cast; ring

theorem H_zero_zero : (H_SU : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.I / Real.sqrt 2 := by
  change H_SU_mat 0 0 = _
  simp [H_SU_mat]

theorem H_one_zero : (H_SU : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = Complex.I / Real.sqrt 2 := by
  change H_SU_mat 1 0 = _
  simp [H_SU_mat]

theorem sqrt_two_mul : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem sqrt_two_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

/-- `T^j H U` in terms of the first column of `U`. -/
theorem step_zero (j : ℤ) (U : SU2) :
    ((T_SU ^ j * H_SU * U : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * Real.sqrt 2 =
      z (4 - j) * ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  have hz : Complex.exp (((-(j * (Real.pi / 8)) : ℝ) : ℂ) * Complex.I) = z (-j) := by
    rw [z]; congr 1; push_cast; ring
  rw [mul_assoc, mul_zero_zero, mul_zero_zero, T_zpow, D_zero_zero, D_one_zero, H_zero_zero,
    H_one_zero, hz, show 4 - j = 4 + -j by ring, z_add 4 (-j), z_four]
  have := sqrt_two_ne
  simp only [map_zero, zero_mul, sub_zero, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  field_simp
  ring

theorem step_one (j : ℤ) (U : SU2) :
    ((T_SU ^ j * H_SU * U : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * Real.sqrt 2 =
      z (4 - j) * z (2 * j) *
        ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  have hz : (starRingEnd ℂ) (Complex.exp (((-(j * (Real.pi / 8)) : ℝ) : ℂ) * Complex.I)) = z j := by
    rw [conj_exp, z]; congr 1; push_cast; ring
  rw [mul_assoc, mul_one_zero, mul_one_zero, T_zpow, D_zero_zero, D_one_zero, H_zero_zero,
    H_one_zero, hz, ← z_add, show 4 - j + 2 * j = 4 + j by ring, z_add, z_four]
  have := sqrt_two_ne
  simp only [zero_mul, zero_add, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  field_simp
  ring

/-! ## Exact arithmetic -/

/-- `a ω³ + b ω² + c ω + d` with `ω = e^{iπ/4}`. -/
structure Z8 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Z8

def add (x y : Z8) : Z8 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def sub (x y : Z8) : Z8 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

/-- Multiplication by `ω ^ k`. -/
def rot : ℕ → Z8 → Z8
  | 0, x => x
  | k + 1, x => rot k ⟨x.b, x.c, x.d, -x.a⟩

noncomputable def val (x : Z8) : ℂ := x.a * z 6 + x.b * z 4 + x.c * z 2 + x.d

theorem val_add (x y : Z8) : (x.add y).val = x.val + y.val := by
  simp only [val, add]; push_cast; ring

theorem val_sub (x y : Z8) : (x.sub y).val = x.val - y.val := by
  simp only [val, sub]; push_cast; ring

theorem val_rot (k : ℕ) (x : Z8) : (rot k x).val = z (2 * k) * x.val := by
  induction k generalizing x with
  | zero => simp [rot]
  | succ k ih =>
    have h1 : (⟨x.b, x.c, x.d, -x.a⟩ : Z8).val = z 2 * x.val := by
      have e4 : z 4 = z 2 * z 2 := z_add 2 2
      have e6 : z 6 = z 2 * z 4 := z_add 2 4
      have e8 : z 2 * z 6 = -1 := by rw [← z_add]; exact z_eight
      simp only [val]
      push_cast
      linear_combination (-(x.a : ℂ)) * e8 + (x.b : ℂ) * e6 + (x.c : ℂ) * e4
    rw [rot, ih, h1, ← mul_assoc, ← z_add]
    congr 2

end Z8

/-- The first column of the word, times `√2` to the number of `H`, as exact integers and a power of
`e^{iπ/8}`. -/
def ev : List ℤ → Z8 × Z8 × ℤ
  | [] => (⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩, 0)
  | j :: js =>
    match ev js with
    | (x, y, r) => (x.add y, (x.sub y).rot (j % 8).toNat, r + (4 - j))

/-- The word `T^{j₁} H T^{j₂} H ⋯ T^{jₘ} H`. -/
def word : List ℤ → FreeGroup (Fin 2)
  | [] => 1
  | j :: js => FreeGroup.of 1 ^ j * FreeGroup.of 0 * word js

/-- Letters of `word`. -/
def cost : List ℤ → ℕ
  | [] => 0
  | j :: js => j.natAbs + 1 + cost js

theorem ρ_word_cons (j : ℤ) (js : List ℤ) :
    ρ_CliffT (word (j :: js)) = T_SU ^ j * H_SU * ρ_CliffT (word js) := by
  rw [word, map_mul, map_mul, map_zpow]
  exact congrArg₂ _ (congrArg₂ _ (congrArg (· ^ j) ρ_CliffT_of_1) ρ_CliffT_of_0) rfl

theorem ev_spec (js : List ℤ) :
    ((ρ_CliffT (word js) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (Real.sqrt 2 : ℂ) ^ js.length =
        z (ev js).2.2 * (ev js).1.val ∧
    ((ρ_CliffT (word js) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (Real.sqrt 2 : ℂ) ^ js.length =
        z (ev js).2.2 * (ev js).2.1.val := by
  induction js with
  | nil => simp [word, ev, Z8.val]
  | cons j js ih =>
    obtain ⟨h0, h1⟩ := ih
    have hr : z (2 * ((j % 8).toNat : ℤ)) = z (2 * j) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
      conv_rhs => rw [← Int.emod_add_mul_ediv j 8, mul_add, z_add,
        show 2 * (8 * (j / 8)) = 16 * (j / 8) by ring, z_sixteen_mul, mul_one]
    rw [ρ_word_cons, List.length_cons, pow_succ']
    simp only [ev, Z8.val_add, Z8.val_rot, Z8.val_sub, z_add]
    rw [hr, ← mul_assoc, ← mul_assoc, step_zero, step_one]
    constructor
    · linear_combination z (4 - j) * h0 + z (4 - j) * h1
    · linear_combination z (4 - j) * z (2 * j) * h0 - z (4 - j) * z (2 * j) * h1

theorem norm_zpow_le (i : Fin 2) (j : ℤ) : (FreeGroup.of i ^ j).norm ≤ j.natAbs :=
  (FreeGroup.norm_of_zpow i j).le

theorem norm_word_le (js : List ℤ) : (word js).norm ≤ cost js := by
  induction js with
  | nil => simp [word, cost]
  | cons j js ih =>
    have h1 := FreeGroup.norm_mul_le (FreeGroup.of (1 : Fin 2) ^ j * FreeGroup.of 0) (word js)
    have h2 := FreeGroup.norm_mul_le (FreeGroup.of (1 : Fin 2) ^ j) (FreeGroup.of 0)
    have h3 := norm_zpow_le 1 j
    rw [FreeGroup.norm_of] at h2
    simp only [word, cost]; omega

theorem H_sq : H_SU ^ 2 = T_SU ^ (8 : ℤ) := by
  have hI := Complex.I_mul_I
  have h2 := sqrt_two_mul
  have hne := sqrt_two_ne
  have hz : Complex.exp (((-(((8 : ℤ) : ℝ) * (Real.pi / 8)) : ℝ) : ℂ) * Complex.I) = -1 := by
    have : z (-8) = -1 := by rw [← conj_z, z_eight]; simp
    rw [← this, z]; congr 1; push_cast; ring
  rw [sq, T_zpow]
  apply ext_col
  · rw [mul_zero_zero, H_zero_zero, H_one_zero, D_zero_zero, hz]
    simp only [map_div₀, Complex.conj_I, Complex.conj_ofReal]
    field_simp
    linear_combination 2 * hI + h2
  · rw [mul_one_zero, H_zero_zero, H_one_zero, D_one_zero]
    simp only [map_div₀, Complex.conj_I, Complex.conj_ofReal]
    ring

theorem exists_residue (n : ℤ) : ∃ q m ε : ℤ, n = 16 * q + 8 * ε + m ∧ m.natAbs ≤ 4 ∧
    (ε = 0 ∨ ε = 1) :=
  ⟨((n + 4) / 8) / 2, (n + 4) % 8 - 4, ((n + 4) / 8) % 2, by omega, by omega, by omega⟩

theorem D_eq_one {θ : ℝ} (h : Complex.exp (θ * Complex.I) = 1) : D θ = 1 := by
  apply ext_col
  · rw [D_zero_zero, h]; simp
  · rw [D_one_zero]; simp

theorem T_zpow_sixteen : T_SU ^ (16 : ℤ) = 1 := by
  rw [T_zpow]
  apply D_eq_one
  rw [← z_sixteen_mul (-1), z]
  congr 1
  push_cast
  ring

/-- Every power of `T` is a word of at most six letters, since `T^8 = H²` and `T^16 = 1`. -/
theorem exists_short_T_pow (n : ℤ) : ∃ w : FreeGroup (Fin 2), w.norm ≤ 6 ∧
    ρ_CliffT w = T_SU ^ n := by
  have h16 := T_zpow_sixteen
  obtain ⟨q, m, ε, hn, hm, hε⟩ := exists_residue n
  have hT : ρ_CliffT (FreeGroup.of 1 ^ m) = T_SU ^ m := by
    rw [map_zpow]; exact congrArg (· ^ m) ρ_CliffT_of_1
  have hH : ρ_CliffT (FreeGroup.of 0) = H_SU := ρ_CliffT_of_0
  have key : T_SU ^ n = T_SU ^ (8 * ε) * T_SU ^ m := by
    rw [hn, _root_.zpow_add, _root_.zpow_add, _root_.zpow_mul, h16, _root_.one_zpow, one_mul]
  have h3 := norm_zpow_le 1 m
  rcases hε with rfl | rfl
  · exact ⟨FreeGroup.of 1 ^ m, by omega, by rw [key, hT]; simp⟩
  · refine ⟨FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 1 ^ m, ?_, ?_⟩
    · have h1 := FreeGroup.norm_mul_le (FreeGroup.of (0 : Fin 2) * FreeGroup.of 0)
        (FreeGroup.of 1 ^ m)
      have h2 := FreeGroup.norm_mul_le (FreeGroup.of (0 : Fin 2)) (FreeGroup.of 0)
      rw [FreeGroup.norm_of] at h2; omega
    · rw [key, map_mul, map_mul, hT, hH, ← sq, H_sq]; simp

/-! ## The test -/

/-- A sufficient test for `0 ≤ A + B √2`. -/
def nonneg (A B : ℤ) : Bool :=
  decide (0 ≤ A * 1000000000000 + B * (if 0 ≤ B then 1414213562373 else 1414213562374))

theorem nonneg_sound {A B : ℤ} (h : nonneg A B = true) : (0 : ℝ) ≤ A + B * Real.sqrt 2 := by
  have h1 : (1414213562373 / 1000000000000 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 2 ≤ (1414213562374 / 1000000000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [nonneg, decide_eq_true_eq] at h
  split_ifs at h with hB
  · have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
    have h' : (0 : ℝ) ≤ A * 1000000000000 + B * 1414213562373 := by exact_mod_cast h
    nlinarith
  · have hB' : (B : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hB).le
    have h' : (0 : ℝ) ≤ A * 1000000000000 + B * 1414213562374 := by exact_mod_cast h
    nlinarith

/-- Real part of `Z8.val`. -/
noncomputable def P (x : Z8) : ℝ := x.d + (x.c - x.a) * (Real.sqrt 2 / 2)

/-- Imaginary part of `Z8.val`. -/
noncomputable def Q (x : Z8) : ℝ := x.b + (x.c + x.a) * (Real.sqrt 2 / 2)

theorem z_two : z 2 = (Real.sqrt 2 / 2 : ℝ) + (Real.sqrt 2 / 2 : ℝ) * Complex.I := by
  rw [z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show ((2 : ℤ) : ℝ) * (Real.pi / 8) = Real.pi / 4 by push_cast; ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]

theorem val_eq (x : Z8) : x.val = P x + Q x * Complex.I := by
  have h6 : z 6 = z 2 * z 4 := z_add 2 4
  rw [Z8.val, h6, z_four, z_two, P, Q]
  push_cast
  linear_combination (x.a : ℂ) * (Real.sqrt 2 / 2 : ℂ) * Complex.I_mul_I

/-- `(1 + s²)` times (projection of `x` on the direction with half-angle tangent `s`, minus
`(1 - 1/(2e²)) √2^h`). -/
noncomputable def gap (e h : ℕ) (x : Z8) (s : ℝ) : ℝ :=
  P x * (1 - s ^ 2) + 2 * Q x * s - (1 - 1 / (2 * e ^ 2)) * Real.sqrt 2 ^ h * (1 + s ^ 2)

/-- A sufficient test, in integer arithmetic, for `0 ≤ gap e h x (m / 65536)` and `0 ≤ P x`. -/
def good (e h : ℕ) (x : Z8) (m : ℤ) : Bool :=
  let E : ℤ := 2 * e ^ 2
  let u : ℤ := 65536 ^ 2 - m ^ 2
  let v : ℤ := m * 65536
  let C : ℤ := 2 * (65536 ^ 2 + m ^ 2) * (E - 1) * 2 ^ (h / 2)
  let A : ℤ := 2 * x.d * u * E + 4 * x.b * v * E
  let B : ℤ := (x.c - x.a) * u * E + 2 * (x.c + x.a) * v * E
  nonneg (2 * x.d) (x.c - x.a) &&
    (if h % 2 = 0 then nonneg (A - C) B else nonneg A (B - C))

theorem good_sound {e h : ℕ} {x : Z8} {m : ℤ} (he : 0 < e) (hg : good e h x m = true) :
    0 ≤ P x ∧ 0 ≤ gap e h x (m / 65536) := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [good, Bool.and_eq_true] at hg
  obtain ⟨h1, h2⟩ := hg
  have h1' := nonneg_sound h1
  push_cast at h1'
  refine ⟨by rw [P]; linarith, ?_⟩
  have hp : (0 : ℝ) < 2 * (2 * e ^ 2) * 65536 ^ 2 := by positivity
  refine nonneg_of_mul_nonneg_right (a := 2 * (2 * (e : ℝ) ^ 2) * 65536 ^ 2) ?_ hp
  have hpow : Real.sqrt 2 ^ h = if h % 2 = 0 then (2 : ℝ) ^ (h / 2)
      else 2 ^ (h / 2) * Real.sqrt 2 := by
    conv_lhs => rw [← Nat.div_add_mod h 2, pow_add, pow_mul, sq, hs]
    rcases Nat.mod_two_eq_zero_or_one h with h0 | h0 <;> simp [h0]
  have hexp : 2 * (2 * (e : ℝ) ^ 2) * 65536 ^ 2 * gap e h x (m / 65536) =
      (2 * x.d + (x.c - x.a) * Real.sqrt 2) * (65536 ^ 2 - (m : ℝ) ^ 2) * (2 * e ^ 2) +
      2 * (2 * x.b + (x.c + x.a) * Real.sqrt 2) * (m * 65536) * (2 * e ^ 2) -
      2 * (65536 ^ 2 + (m : ℝ) ^ 2) * (2 * e ^ 2 - 1) * Real.sqrt 2 ^ h := by
    rw [gap, P, Q]; field_simp
  rw [hexp, hpow]
  split_ifs at h2 ⊢ with h0
  · have := nonneg_sound h2
    push_cast at this
    linarith
  · have := nonneg_sound h2
    push_cast at this
    linarith

/-- The gap is nonnegative between two points where it is. -/
theorem gap_between {e h : ℕ} {x : Z8} {s₀ s₁ s : ℝ} (he : 0 < e) (hP : 0 ≤ P x)
    (h0 : 0 ≤ gap e h x s₀) (h1 : 0 ≤ gap e h x s₁) (hs0 : s₀ ≤ s) (hs1 : s ≤ s₁) :
    0 ≤ gap e h x s := by
  rcases hs0.eq_or_lt with rfl | hlt
  · exact h0
  have hpos : 0 < s₁ - s₀ := by linarith
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hk : 0 ≤ (1 - 1 / (2 * (e : ℝ) ^ 2)) * Real.sqrt 2 ^ h := by
    refine mul_nonneg ?_ (by positivity)
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  refine nonneg_of_mul_nonneg_right (a := s₁ - s₀) ?_ hpos
  have key : (s₁ - s₀) * gap e h x s = (s₁ - s) * gap e h x s₀ + (s - s₀) * gap e h x s₁ +
      (P x + (1 - 1 / (2 * (e : ℝ) ^ 2)) * Real.sqrt 2 ^ h) *
        ((s - s₀) * (s₁ - s) * (s₁ - s₀)) := by
    simp only [gap]; ring
  rw [key]
  have := sub_nonneg.mpr hs0
  have := sub_nonneg.mpr hs1
  positivity

/-- The test of a list of words with their intervals, starting at the left end `s`. An entry is
a word, a power of `ω` that turns it into the window, and the right end of its interval. -/
def chk (e L : ℕ) : ℤ → List (List ℤ × ℕ × ℤ) → Bool
  | s, [] => decide (6554 ≤ s)
  | s, (js, k, m) :: t =>
    let x := (ev js).1.rot k
    good e js.length x s && good e js.length x m && decide (cost js ≤ L) && chk e L m t

/-- Reads the digits of `n` in base 8, least significant first, as exponents shifted by 3; the
leading digit 1 marks the end. The first argument bounds the number of digits. -/
def digits : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k + 1, n => if n ≤ 1 then [] else ((n % 8 : ℕ) - 3 : ℤ) :: digits k (n / 8)

/-- A list entry packed in one number: the right end plus 6554 in the lowest 14 bits, the power of
`ω` in the next 3, then the word. The packing needs no correctness proof: `chk` tests what comes
out. -/
def unpack (n : ℕ) : List ℤ × ℕ × ℤ :=
  (digits 80 (n / 131072), n / 16384 % 8, ((n % 16384 : ℕ) - 6554 : ℤ))

theorem chk_sound {e L : ℕ} (he : 0 < e) (l : List (List ℤ × ℕ × ℤ)) (s : ℤ)
    (h : chk e L s l = true) (t : ℝ) (h0 : s / 65536 ≤ t) (h1 : t ≤ 1 / 10) :
    ∃ (js : List ℤ) (k : ℕ), cost js ≤ L ∧ 0 ≤ gap e js.length ((ev js).1.rot k) t := by
  induction l generalizing s with
  | nil =>
    have h' : (6554 : ℝ) ≤ s := by exact_mod_cast of_decide_eq_true h
    exfalso; linarith
  | cons a l ih =>
    obtain ⟨js, k, m⟩ := a
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨g0, g1⟩, hc⟩, hl⟩ := h
    rcases le_total t (m / 65536) with ht | ht
    · obtain ⟨hP, g0'⟩ := good_sound he g0
      exact ⟨js, k, hc, gap_between he hP g0' (good_sound he g1).2 h0 ht⟩
    · exact ih m hl ht

/-! ## From the test to a cover -/

theorem norm_sub_D_sq (U : SU2) (θ : ℝ) : ‖(U : Matrix (Fin 2) (Fin 2) ℂ) - D θ‖ ^ 2 =
    2 - 2 * ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * Complex.exp (-(θ * Complex.I))).re := by
  have h1 : (U : Matrix (Fin 2) (Fin 2) ℂ) - D θ =
      col ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - Complex.exp (θ * Complex.I))
        ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
    conv_lhs => rw [coe_eq_col U, coe_eq_col (D θ)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [col]
  have h2 := normSq_col U
  rw [h1, norm_col_sq, Complex.normSq_sub, conj_exp]
  have h3 : Complex.normSq (Complex.exp (θ * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  linarith

/-- Reduction of an angle to the window `[-π/16, π/16]`, with the tangent of the half angle. -/
theorem exists_window (θ : ℝ) : ∃ (n : ℤ) (s : ℝ), |s| ≤ 1 / 10 ∧
    Complex.exp (-(θ * Complex.I)) * (1 + s ^ 2 : ℝ) =
      z (-n) * ((1 - s ^ 2 : ℝ) - (2 * s : ℝ) * Complex.I) := by
  have hπ := Real.pi_pos
  set n : ℤ := round (θ / (Real.pi / 8)) with hn
  set t : ℝ := θ - n * (Real.pi / 8) with ht
  have hb : |t| ≤ Real.pi / 16 := by
    have h := abs_sub_round (θ / (Real.pi / 8))
    have : t = (θ / (Real.pi / 8) - n) * (Real.pi / 8) := by rw [ht]; field_simp
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 8)]
    calc _ ≤ 1 / 2 * (Real.pi / 8) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have hb' : |t| ≤ 0.1964 := hb.trans (by linarith [Real.pi_lt_d4])
  have hc : 0.98 ≤ Real.cos t := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    have h2 : t ^ 2 ≤ 0.1964 ^ 2 := by rw [← sq_abs]; gcongr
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
  · have h1 : Complex.exp (-(θ * Complex.I)) = z (-n) * Complex.exp (-(t * Complex.I)) := by
      rw [z, ← Complex.exp_add]; congr 1; rw [ht]; push_cast; ring
    have h2 : Complex.exp (-(t * Complex.I)) = (Real.cos t : ℂ) - Real.sin t * Complex.I := by
      rw [← conj_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, map_add,
        map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hcos' : (Real.cos t : ℂ) * (1 + (s : ℂ) ^ 2) = 1 - (s : ℂ) ^ 2 := by exact_mod_cast hcos
    have hsin' : (Real.sin t : ℂ) * (1 + (s : ℂ) ^ 2) = 2 * s := by exact_mod_cast hsin
    rw [h1, h2]
    push_cast at hcos' hsin' ⊢
    linear_combination z (-n) * hcos' - z (-n) * Complex.I * hsin'

/-- A list that passes the test approximates every diagonal matrix within `1/e`. -/
theorem exists_word_near_D {e L : ℕ} (he : 0 < e) {l : List (List ℤ × ℕ × ℤ)}
    (h : chk e L (-6554) l = true) (θ : ℝ) : ∃ w : FreeGroup (Fin 2),
    ‖((ρ_CliffT w : SU2) : Matrix (Fin 2) (Fin 2) ℂ) - D θ‖ ≤ 1 / e ∧ w.norm ≤ L + 6 := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨n, s, hs, hθ⟩ := exists_window θ
  obtain ⟨hs0, hs1⟩ := abs_le.mp hs
  obtain ⟨js, k, hc, hg⟩ := chk_sound he l _ h s (by push_cast; linarith) hs1
  obtain ⟨w', hw', hρ'⟩ := exists_short_T_pow ((ev js).2.2 - 2 * k - n)
  refine ⟨word js * w', ?_, ?_⟩
  swap
  · have := FreeGroup.norm_mul_le (word js) w'
    have := norm_word_le js
    omega
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sub_D_sq, map_mul, hρ', mul_zero_zero, T_zpow, D_zero_zero, D_one_zero, mul_zero,
    sub_zero]
  obtain ⟨h0, -⟩ := ev_spec js
  set x := ((ρ_CliffT (word js) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set X := (ev js).1.rot k with hX
  set S : ℝ := Real.sqrt 2 ^ js.length with hS
  have hSpos : 0 < S := by positivity
  have hv : X.val = z (2 * k) * (ev js).1.val := Z8.val_rot _ _
  have hexp : Complex.exp (((-(((ev js).2.2 - 2 * k - n : ℤ) * (Real.pi / 8)) : ℝ) : ℂ) *
      Complex.I) = z (-(ev js).2.2) * z (2 * k) * z n := by
    rw [← z_add, ← z_add, z]; congr 1; push_cast; ring
  have hz1 : z (-(ev js).2.2) * z (ev js).2.2 = 1 := by rw [← z_add]; simp
  have hz2 : z n * z (-n) = 1 := by rw [← z_add]; simp
  have hSc : ((Real.sqrt 2 : ℝ) : ℂ) ^ js.length = (S : ℂ) := by rw [hS]; push_cast; rfl
  rw [hSc] at h0
  rw [hexp]
  set y : ℂ := x * (z (-(ev js).2.2) * z (2 * k) * z n) * Complex.exp (-(θ * Complex.I)) with hy
  have hprod : y * ((S * (1 + s ^ 2) : ℝ) : ℂ) =
      ((P X * (1 - s ^ 2) + 2 * Q X * s : ℝ) : ℂ) +
        ((Q X * (1 - s ^ 2) - 2 * P X * s : ℝ) : ℂ) * Complex.I := by
    have e1 : y * ((S * (1 + s ^ 2) : ℝ) : ℂ) =
        X.val * ((1 - s ^ 2 : ℝ) - (2 * s : ℝ) * Complex.I) := by
      calc y * ((S * (1 + s ^ 2) : ℝ) : ℂ)
          = (x * S) * (z (-(ev js).2.2) * z (2 * k) * z n) *
              (Complex.exp (-(θ * Complex.I)) * (1 + s ^ 2 : ℝ)) := by
            rw [hy]; push_cast; ring
        _ = (z (-(ev js).2.2) * z (ev js).2.2) * (z n * z (-n)) *
              ((z (2 * k) * (ev js).1.val) * ((1 - s ^ 2 : ℝ) - (2 * s : ℝ) * Complex.I)) := by
            rw [h0, hθ]; ring
        _ = _ := by rw [hz1, hz2, ← hv]; ring
    rw [e1, val_eq]
    push_cast
    linear_combination (-(2 * Q X * s : ℂ)) * Complex.I_mul_I
  have hre : y.re * (S * (1 + s ^ 2)) = P X * (1 - s ^ 2) + 2 * Q X * s := by
    have := congrArg Complex.re hprod
    rwa [Complex.re_mul_ofReal, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.I_re, mul_zero, add_zero] at this
  have hfin : (1 - 1 / (2 * (e : ℝ) ^ 2)) * (S * (1 + s ^ 2)) ≤ y.re * (S * (1 + s ^ 2)) := by
    rw [hre]; rw [gap] at hg; linarith
  have := le_of_mul_le_mul_right hfin (by positivity)
  have e2 : 1 / (2 * (e : ℝ) ^ 2) * 2 = (1 / e) ^ 2 := by field_simp
  linarith

/-- Every element of `SU(2)` is `D(α) H D(β) H D(γ)`. -/
theorem exists_euler (U : SU2) : ∃ α β γ : ℝ, U = D α * H_SU * D β * H_SU * D γ := by
  set x := (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 with hx
  set y := (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 with hy
  have h1 : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; exact normSq_col U
  obtain ⟨β, hβc, hβs⟩ : ∃ β : ℝ, Real.cos β = -‖x‖ ∧ Real.sin β = ‖y‖ := by
    refine ⟨Real.arccos (-‖x‖), Real.cos_arccos ?_ ?_, ?_⟩
    · nlinarith [norm_nonneg x, norm_nonneg y]
    · linarith [norm_nonneg x]
    · rw [Real.sin_arccos, neg_sq, ← Real.sqrt_sq (norm_nonneg y)]; congr 1; linarith
  -- `x = -cos β e^{i(α+γ)}` and `y = -i sin β e^{i(γ-α)}`
  set p := x.arg
  set q := y.arg + Real.pi / 2
  refine ⟨(p - q) / 2, β, (p + q) / 2, ?_⟩
  have hI := Complex.I_mul_I
  have h2 := sqrt_two_mul
  have hne := sqrt_two_ne
  have hE : Complex.exp ((β : ℂ) * Complex.I) = Real.cos β + Real.sin β * Complex.I := by
    rw [Complex.exp_mul_I]; push_cast; ring
  have hE' : Complex.exp (-((β : ℂ) * Complex.I)) = Real.cos β - Real.sin β * Complex.I := by
    rw [← conj_exp, hE, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hq : Complex.exp ((((p + q) / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-((((p - q) / 2 : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((y.arg : ℂ) * Complex.I) * Complex.I := by
    have h3 : ((((p + q) / 2 : ℝ) : ℂ) * Complex.I) + -((((p - q) / 2 : ℝ) : ℂ) * Complex.I) =
        (y.arg : ℂ) * Complex.I + (Real.pi : ℂ) / 2 * Complex.I := by
      simp only [q]; push_cast; ring
    rw [← Complex.exp_add, h3, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have hp : Complex.exp ((((p + q) / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((((p - q) / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x.arg : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hhh : Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) * (Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) =
      -(1 / 2) := by
    rw [div_mul_div_comm, hI, h2]; norm_num
  have hx' := Complex.norm_mul_exp_arg_mul_I x
  have hy' := Complex.norm_mul_exp_arg_mul_I y
  have hc : (starRingEnd ℂ) (Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) =
      -(Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) := by
    rw [map_div₀, Complex.conj_I, Complex.conj_ofReal, neg_div]
  rw [mul_assoc, mul_assoc, mul_assoc]
  apply ext_col
  · rw [← hx, mul_zero_zero (D _), mul_zero_zero H_SU, mul_zero_zero (D _), mul_one_zero (D _),
      mul_zero_zero H_SU, mul_one_zero H_SU]
    simp only [D_zero_zero, D_one_zero, H_zero_zero, H_one_zero, hc, map_zero, mul_zero, zero_mul,
      sub_zero, add_zero, zero_add]
    rw [conj_exp, hE, hE', hβc, Complex.ofReal_neg]
    conv_lhs => rw [← hx', ← hp]
    linear_combination (2 * (‖x‖ : ℂ) * Complex.exp ((((p + q) / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((((p - q) / 2 : ℝ) : ℂ) * Complex.I)) * hhh
  · rw [← hy, mul_one_zero (D _), mul_one_zero H_SU, mul_zero_zero (D _), mul_one_zero (D _),
      mul_zero_zero H_SU, mul_one_zero H_SU,
      mul_zero_zero H_SU (D ((p + q) / 2))]
    simp only [D_zero_zero, D_one_zero, H_zero_zero, H_one_zero, hc, map_zero, mul_zero, zero_mul,
      sub_zero, add_zero, zero_add]
    rw [conj_exp, conj_exp, hE, hE', hβs]
    conv_lhs => rw [← hy']
    linear_combination (‖y‖ : ℂ) * Complex.exp ((y.arg : ℂ) * Complex.I) * hI +
      Complex.I * (‖y‖ : ℂ) * hq - (2 * Complex.I * (‖y‖ : ℂ) *
        Complex.exp ((((p + q) / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((((p - q) / 2 : ℝ) : ℂ) * Complex.I))) * hhh

/-- A list that passes the test gives a cover of `SU(2)`. -/
theorem covers_of_chk {e L : ℕ} (he : 0 < e) {l : List (List ℤ × ℕ × ℤ)}
    (h : chk e L (-6554) l = true) :
    Covers ρ_CliffT FreeGroup.norm (3 / e) (3 * (L + 6) + 2) := by
  intro U
  obtain ⟨α, β, γ, hU⟩ := exists_euler U
  obtain ⟨w₁, h₁, n₁⟩ := exists_word_near_D he h α
  obtain ⟨w₂, h₂, n₂⟩ := exists_word_near_D he h β
  obtain ⟨w₃, h₃, n₃⟩ := exists_word_near_D he h γ
  have hH : ρ_CliffT (FreeGroup.of 0) = H_SU := ρ_CliffT_of_0
  have hu : ∀ V : SU2, (V : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    fun V => (mem_specialUnitaryGroup_iff.mp V.2).1
  have hmul : ∀ A B A' B' : SU2, ‖((A * B : SU2) : Matrix (Fin 2) (Fin 2) ℂ) - (A' * B' : SU2)‖ ≤
      ‖(A : Matrix (Fin 2) (Fin 2) ℂ) - A'‖ + ‖(B : Matrix (Fin 2) (Fin 2) ℂ) - B'‖ := by
    intro A B A' B'
    have e1 : ((A * B : SU2) : Matrix (Fin 2) (Fin 2) ℂ) - (A' * B' : SU2) =
        ((A : Matrix (Fin 2) (Fin 2) ℂ) - A') * B + A' * ((B : Matrix (Fin 2) (Fin 2) ℂ) - B') := by
      rw [Submonoid.coe_mul, Submonoid.coe_mul]; noncomm_ring
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [CStarRing.norm_mul_mem_unitary _ (hu B)]
    · rw [CStarRing.norm_mem_unitary_mul _ (hu A')]
  refine ⟨w₁ * FreeGroup.of 0 * w₂ * FreeGroup.of 0 * w₃, ?_, ?_⟩
  · rw [hU]
    simp only [map_mul, hH]
    have b1 := hmul (ρ_CliffT w₁ * H_SU * ρ_CliffT w₂ * H_SU) (ρ_CliffT w₃)
      (D α * H_SU * D β * H_SU) (D γ)
    have b2 := hmul (ρ_CliffT w₁ * H_SU * ρ_CliffT w₂) H_SU (D α * H_SU * D β) H_SU
    have b3 := hmul (ρ_CliffT w₁ * H_SU) (ρ_CliffT w₂) (D α * H_SU) (D β)
    have b4 := hmul (ρ_CliffT w₁) H_SU (D α) H_SU
    rw [sub_self, norm_zero, add_zero] at b2 b4
    have : (3 : ℝ) / e = 1 / e + 1 / e + 1 / e := by ring
    linarith
  · have c1 := FreeGroup.norm_mul_le (w₁ * FreeGroup.of 0 * w₂ * FreeGroup.of 0) w₃
    have c2 := FreeGroup.norm_mul_le (w₁ * FreeGroup.of 0 * w₂) (FreeGroup.of 0)
    have c3 := FreeGroup.norm_mul_le (w₁ * FreeGroup.of 0) w₂
    have c4 := FreeGroup.norm_mul_le w₁ (FreeGroup.of 0)
    rw [FreeGroup.norm_of] at c2 c4
    omega

end SKEFTHawking.FKLW.CliffordTNet
