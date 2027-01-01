import Mathlib
import SKEFTHawking.InducedNewtonConstant

/-!
# The conical surface coefficient on cones of angle `2π/N`

## Overview

On the plane divided by the rotations through `2πk/N`, the heat kernel of a free field is the
sum over images of the plane heat kernel, each image weighted by the trace of the rotation on
the field components. The identity image gives the bulk term. The `N - 1` nontrivial images
give a term localised at the tip, with no dependence on proper time, whose value is a finite
trigonometric sum. This module evaluates that sum for scalar, spinor and vector weights.

* `sum_inv_sin_sq`: `∑_{0<k<N} 1/sin²(πk/N) = (N² - 1)/3`.
* `sum_cos_div_sin_sq`: the same sum with a character `cos(2πmk/N)`, for `m ≤ N`.
* `sum_signed_cos_div_sin_sq`: the spinor sum `-(N² - 1)/6`, for odd `N`.
* `rotationTrace_eq`: a rotation through `θ` contributes `1/(4 sin²(θ/2))`.
* `scalarSurface_eq`, `spinorSurface_eq`, `vectorSurface_eq`, `maxwellSurface_eq`: the surface
  coefficients.
* `conicalOp_scalar`, `conicalOp_spinor`, `conicalOp_vector`, `conicalOp_maxwell`: the operator
  `1 - n d/dn` at `n = 1` applied to any function that equals a closed form near `n = 1`.
* `conicalOp_scalarClosed`, `conicalOp_spinorClosed`, `conicalOp_vectorClosed`: the same numbers
  for the closed forms themselves, without a hypothesis.
* `conicalOp_scalarClosed_eq_kOneScalar`, `conicalOp_spinorClosed_eq_kOneSpinorComponent`: the
  scalar and spinor numbers equal the coefficients of `R` in `InducedNewtonConstant`.
* `samples_do_not_determine`: for the scalar coefficient, the values at `n = 1/N` do not
  determine that number.

## Scope

The cones are those of angle `2π/N` with `N` a positive integer (odd `N` for spinors), and the
fields are free and minimally coupled. For even `N` the spinor lift used here does not close.
The Maxwell count, the vector less two scalar ghosts, assumes covariant Feynman gauge.

The method of images is standard, and the vector contact term is that of D. Kabat,
hep-th/9503016. That term belongs to the conical entropy and not to the entanglement entropy, so
the Maxwell value must not be read as an entanglement entropy. No novelty is claimed. The image
form of the heat kernel on the cone is the definition used here (`surfaceCoeff`); it is not
derived from an operator on the cone.

The continuation from `n = 1/N` to `n` near `1` is an assumption here; derivations at general
angle exist in the literature and are not formalized. The operator statements take as
hypothesis that the function of `n` equals the closed form near `n = 1`, and
`samples_do_not_determine` shows that the integer cones do not supply this hypothesis, even for
real-analytic functions. The agreement with the coefficients of `InducedNewtonConstant` is an
equality of numbers only. Nothing here identifies an entropy or a Newton constant.
-/

noncomputable section

namespace SKEFTHawking.ConicalSurface

open Real Finset MeasureTheory Filter Topology

/-! ## Finite trigonometric sums -/

private theorem sin_pos_of_mem {N k : ℕ} (hk : k ∈ Ico 1 N) : 0 < sin (π * k / N) := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h1
  have hkN : (k : ℝ) < N := by exact_mod_cast h2
  have hN : (0 : ℝ) < N := hk0.trans hkN
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ hN]
  exact mul_lt_mul_of_pos_left hkN pi_pos

private theorem sum_range_cos {N k : ℕ} (hk : k ∈ Ico 1 N) :
    ∑ m ∈ range N, cos (2 * π * m * k / N) = 0 := by
  have hs := sin_pos_of_mem hk
  have hN : (N : ℝ) ≠ 0 := by
    have := Finset.mem_Ico.mp hk
    exact_mod_cast (by omega : N ≠ 0)
  have h := sin_mul_sum_cos N (2 * π * k / N) 0
  have e1 : 2 * π * k / N / 2 = π * k / N := by ring
  have e2 : (N : ℝ) * (2 * π * k / N) / 2 = k * π := by field_simp
  rw [e1, e2, sin_nat_mul_pi, zero_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h hs.ne'
  · rw [← h]
    refine sum_congr rfl fun m _ => ?_
    congr 1; ring

private theorem sum_Ico_cos {N m : ℕ} (hm : m ∈ Ico 1 N) :
    ∑ k ∈ Ico 1 N, cos (2 * π * m * k / N) = -1 := by
  have h := sum_range_cos hm
  have hN : 0 < N := by have := Finset.mem_Ico.mp hm; omega
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hN] at h
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, cos_zero, zero_add] at h
  have e : ∑ k ∈ Ico 1 N, cos (2 * π * m * k / N) = ∑ k ∈ Ico 1 N, cos (2 * π * k * m / N) :=
    sum_congr rfl fun k _ => by congr 1; ring
  rw [e]; linarith

/-- The cosecant-square sum over the nontrivial `N`-th roots of unity, twisted by the
character of index `m`. -/
def twistedSum (N m : ℕ) : ℝ :=
  ∑ k ∈ Ico 1 N, cos (2 * π * m * k / N) / sin (π * k / N) ^ 2

private theorem twistedSum_one {N : ℕ} (hN : 1 ≤ N) :
    twistedSum N 1 = twistedSum N 0 - 2 * (N - 1) := by
  have h : ∀ k ∈ Ico 1 N, cos (2 * π * (1 : ℕ) * k / N) / sin (π * k / N) ^ 2 =
      cos (2 * π * (0 : ℕ) * k / N) / sin (π * k / N) ^ 2 - 2 := by
    intro k hk
    have hs := (sin_pos_of_mem hk).ne'
    have e : 2 * π * (1 : ℕ) * k / N = 2 * (π * k / N) := by push_cast; ring
    rw [e, cos_two_mul, cos_sq']
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, cos_zero]
    field_simp
    ring
  unfold twistedSum
  rw [sum_congr rfl h, sum_sub_distrib]
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
  push_cast [Nat.cast_sub hN]
  ring

private theorem twistedSum_step {N m : ℕ} (hm : m + 1 < N) :
    twistedSum N (m + 2) = 2 * twistedSum N (m + 1) - twistedSum N m + 4 := by
  have hc := sum_Ico_cos (N := N) (m := m + 1) (Finset.mem_Ico.mpr ⟨by omega, hm⟩)
  have h : ∀ k ∈ Ico 1 N, cos (2 * π * (m + 2 : ℕ) * k / N) / sin (π * k / N) ^ 2 =
      2 * (cos (2 * π * (m + 1 : ℕ) * k / N) / sin (π * k / N) ^ 2) -
        cos (2 * π * m * k / N) / sin (π * k / N) ^ 2 -
        4 * cos (2 * π * (m + 1 : ℕ) * k / N) := by
    intro k hk
    have hs := (sin_pos_of_mem hk).ne'
    have e2 : 2 * π * (m + 2 : ℕ) * k / N =
        2 * π * (m + 1 : ℕ) * k / N + 2 * (π * k / N) := by push_cast; ring
    have e0 : 2 * π * m * k / N =
        2 * π * (m + 1 : ℕ) * k / N - 2 * (π * k / N) := by push_cast; ring
    rw [e2, e0, cos_add, cos_sub, cos_two_mul, cos_sq']
    field_simp
    ring
  unfold twistedSum
  rw [sum_congr rfl h, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hc]
  ring

private theorem twistedSum_eq_zero_index {N m : ℕ} (hm : m ≤ N) (hN : 1 ≤ N) :
    twistedSum N m = twistedSum N 0 - 2 * m * (N - m) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => rw [twistedSum_one hN]; push_cast; ring
  | more m ih0 ih1 =>
    rw [twistedSum_step (by omega), ih0 (by omega), ih1 (by omega)]
    push_cast; ring

private theorem sum_quadratic (c : ℝ) (n : ℕ) :
    ∑ m ∈ range n, 2 * (m : ℝ) * (c - m) =
      c * n * (n - 1) - n * (n - 1) * (2 * n - 1) / 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The twisted cosecant-square sum: for `m ≤ N`,
`∑_{0<k<N} cos(2πmk/N)/sin²(πk/N) = (N² - 1)/3 - 2m(N - m)`. -/
theorem sum_cos_div_sin_sq {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    ∑ k ∈ Ico 1 N, cos (2 * π * m * k / N) / sin (π * k / N) ^ 2 =
      ((N : ℝ) ^ 2 - 1) / 3 - 2 * m * (N - m) := by
  have htot : ∑ j ∈ range N, twistedSum N j = 0 := by
    unfold twistedSum
    rw [sum_comm]
    refine sum_eq_zero fun k hk => ?_
    rw [← sum_div, sum_range_cos hk, zero_div]
  have hrec : ∑ j ∈ range N, twistedSum N j =
      ∑ j ∈ range N, (twistedSum N 0 - 2 * (j : ℝ) * (N - j)) :=
    sum_congr rfl fun j hj => twistedSum_eq_zero_index (Finset.mem_range.mp hj).le hN
  rw [htot, sum_sub_distrib, sum_quadratic] at hrec
  simp only [sum_const, card_range, nsmul_eq_mul] at hrec
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h0 : twistedSum N 0 = ((N : ℝ) ^ 2 - 1) / 3 := by
    apply mul_left_cancel₀ hN0
    linarith
  rw [← h0]
  exact twistedSum_eq_zero_index hm hN

/-- The cosecant-square sum: `∑_{0<k<N} 1/sin²(πk/N) = (N² - 1)/3`. -/
theorem sum_inv_sin_sq {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Ico 1 N, 1 / sin (π * k / N) ^ 2 = ((N : ℝ) ^ 2 - 1) / 3 := by
  simpa using sum_cos_div_sin_sq (m := 0) hN (Nat.zero_le N)

/-- The spinor sum on odd cones:
`∑_{0<k<N} (-1)^k cos(πk/N)/sin²(πk/N) = -(N² - 1)/6`. -/
theorem sum_signed_cos_div_sin_sq {N : ℕ} (hN : Odd N) :
    ∑ k ∈ Ico 1 N, (-1) ^ k * cos (π * k / N) / sin (π * k / N) ^ 2 =
      -((N : ℝ) ^ 2 - 1) / 6 := by
  obtain ⟨r, rfl⟩ := hN
  have h := sum_cos_div_sin_sq (N := 2 * r + 1) (m := r + 1) (by omega) (by omega)
  have hN0 : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have e : ∀ k ∈ Ico 1 (2 * r + 1),
      (-1) ^ k * cos (π * k / (2 * r + 1 : ℕ)) / sin (π * k / (2 * r + 1 : ℕ)) ^ 2 =
        cos (2 * π * (r + 1 : ℕ) * k / (2 * r + 1 : ℕ)) /
          sin (π * k / (2 * r + 1 : ℕ)) ^ 2 := by
    intro k _
    have : 2 * π * (r + 1 : ℕ) * k / (2 * r + 1 : ℕ) =
        π * k / (2 * r + 1 : ℕ) + k * π := by
      field_simp; push_cast; ring
    rw [this, cos_add_nat_mul_pi]
  rw [sum_congr rfl e, h]
  push_cast; ring

/-- On even cones the signed sum vanishes, so oddness is needed in
`sum_signed_cos_div_sin_sq`: the images `k` and `N - k` cancel. -/
theorem sum_signed_cos_div_sin_sq_even {N : ℕ} (hN : Even N) :
    ∑ k ∈ Ico 1 N, (-1) ^ k * cos (π * k / N) / sin (π * k / N) ^ 2 = 0 := by
  have key : ∑ k ∈ Ico 1 N, (-1) ^ k * cos (π * k / N) / sin (π * k / N) ^ 2 =
      ∑ k ∈ Ico 1 N, -((-1) ^ k * cos (π * k / N) / sin (π * k / N) ^ 2) := by
    refine sum_bij' (fun k _ => N - k) (fun k _ => N - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have e : π * (N - k : ℕ) / N = π - π * k / N := by
        rw [Nat.cast_sub hk.2.le]; field_simp
      have hp : (-1 : ℝ) ^ (N - k) = (-1) ^ k := by
        apply neg_one_pow_congr
        rw [Nat.even_sub hk.2.le]
        simp [hN]
      rw [e, cos_pi_sub, sin_pi_sub, hp]
      ring
  rw [sum_neg_distrib] at key
  linarith

/-- Control values, computed term by term and not from the general formulas: the empty sum
at `N = 1`, both sums at `N = 3`, and the signed sum at `N = 2`, which is `0` and not the
odd-cone value `-1/2`. -/
theorem sums_control :
    ∑ k ∈ Ico (1 : ℕ) 1, 1 / sin (π * k / 1) ^ 2 = 0 ∧
      ∑ k ∈ Ico (1 : ℕ) 3, 1 / sin (π * k / 3) ^ 2 = 8 / 3 ∧
      ∑ k ∈ Ico (1 : ℕ) 3, (-1) ^ k * cos (π * k / 3) / sin (π * k / 3) ^ 2 = -4 / 3 ∧
      ∑ k ∈ Ico (1 : ℕ) 2, (-1) ^ k * cos (π * k / 2) / sin (π * k / 2) ^ 2 = 0 := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  have e : π * 2 / 3 = π - π / 3 := by ring
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [sum_Ico_succ_top (by norm_num), sum_Ico_succ_top (by norm_num)]
    simp only [Ico_self, sum_empty, Nat.cast_one, mul_one, Nat.cast_ofNat, e, sin_pi_sub,
      sin_pi_div_three, div_pow, h3]
    norm_num
  · rw [sum_Ico_succ_top (by norm_num), sum_Ico_succ_top (by norm_num)]
    simp only [Ico_self, sum_empty, Nat.cast_one, mul_one, Nat.cast_ofNat, e, sin_pi_sub,
      cos_pi_sub, sin_pi_div_three, cos_pi_div_three, div_pow, h3]
    norm_num
  · simp

/-! ## The trace of one rotation -/

/-- The heat kernel of the plane at proper time `s`. -/
def planeHeatKernel (s : ℝ) (x y : ℂ) : ℝ :=
  (4 * π * s)⁻¹ * exp (-‖x - y‖ ^ 2 / (4 * s))

/-- The rotation of the plane through `θ`. -/
def rotate (θ : ℝ) (x : ℂ) : ℂ := Complex.exp (θ * Complex.I) * x

/-- A rotation through `θ` moves `x` by the chord `2 |sin(θ/2)| |x|`. -/
theorem norm_sub_rotate_sq (θ : ℝ) (x : ℂ) :
    ‖x - rotate θ x‖ ^ 2 = 4 * sin (θ / 2) ^ 2 * ‖x‖ ^ 2 := by
  have h : ‖1 - Complex.exp (θ * Complex.I)‖ ^ 2 = 4 * sin (θ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
      Complex.one_im, Complex.exp_ofReal_mul_I_im]
    have h1 : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
      have := cos_two_mul (θ / 2)
      rw [cos_sq', show 2 * (θ / 2) = θ by ring] at this
      linarith
    nlinarith [sin_sq_add_cos_sq θ]
  have e : x - rotate θ x = (1 - Complex.exp (θ * Complex.I)) * x := by
    unfold rotate; ring
  rw [e, norm_mul, mul_pow, h]

/-- The plane heat kernel between `x` and its image under the rotation through `θ`,
integrated over the plane. -/
def rotationTrace (s θ : ℝ) : ℝ := ∫ x : ℂ, planeHeatKernel s x (rotate θ x)

/-- A nontrivial rotation contributes `1/(4 sin²(θ/2))`, for every proper time. -/
theorem rotationTrace_eq {s θ : ℝ} (hs : 0 < s) (hθ : sin (θ / 2) ≠ 0) :
    rotationTrace s θ = 1 / (4 * sin (θ / 2) ^ 2) := by
  have hb : 0 < sin (θ / 2) ^ 2 / s := by positivity
  have e : ∀ x : ℂ, planeHeatKernel s x (rotate θ x) =
      (4 * π * s)⁻¹ * exp (-(sin (θ / 2) ^ 2 / s) * ‖x‖ ^ 2) := by
    intro x
    unfold planeHeatKernel
    rw [norm_sub_rotate_sq]
    congr 2
    field_simp
  unfold rotationTrace
  simp_rw [e]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb,
    Complex.finrank_real_complex]
  have hπ := pi_ne_zero
  norm_num
  field_simp

/-! ## Spin traces -/

/-- The rotation through `θ` in one plane of a space with `d` further directions. -/
def vectorRotation (d : ℕ) (θ : ℝ) : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks !![cos θ, -sin θ; sin θ, cos θ] 0 0 1

/-- The vector trace of the rotation in `D = d + 2` dimensions is `(D - 2) + 2 cos θ`. -/
theorem trace_vectorRotation (d : ℕ) (θ : ℝ) :
    (vectorRotation d θ).trace = d + 2 * cos θ := by
  unfold vectorRotation
  rw [Matrix.trace_fromBlocks, Matrix.trace_fin_two, Matrix.trace_one]
  simp
  ring

/-- The lift `L` to a two-component spinor of the rotation through `2π/N` (odd `N` for spinors),
with the sign for which `L` satisfies `L ^ N = 1` when `N` is odd (`spinorLift_pow_self`). For
even `N ≠ 0` the lift does not close: `L ^ N = -1` (`spinorLift_pow_self_even`). -/
def spinorLift (N : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![-Complex.exp ((π / N : ℝ) * Complex.I),
    -Complex.exp ((-(π / N) : ℝ) * Complex.I)]

private theorem neg_exp_pow (x : ℝ) (k : ℕ) :
    (-Complex.exp (x * Complex.I)) ^ k = (-1) ^ k * Complex.exp ((k * x : ℝ) * Complex.I) := by
  rw [neg_pow, ← Complex.exp_natCast_mul]
  congr 2
  push_cast; ring

/-- For odd `N` the signed lift represents the cyclic group of order `N`. -/
theorem spinorLift_pow_self {N : ℕ} (hN : Odd N) : spinorLift N ^ N = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.pos.ne'
  have e1 : (N : ℝ) * (π / N) = π := by field_simp
  have e2 : (N : ℝ) * -(π / N) = -π := by field_simp
  unfold spinorLift
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · simp only [Pi.pow_apply, Fin.zero_eta, Matrix.cons_val_zero]
    rw [neg_exp_pow, e1, hN.neg_one_pow, Complex.exp_pi_mul_I]; norm_num
  · simp only [Pi.pow_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [neg_exp_pow, e2, hN.neg_one_pow]
    rw [show ((-π : ℝ) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- For even `N ≠ 0` the lift does not close: its `N`-th power is `-1`. -/
theorem spinorLift_pow_self_even {N : ℕ} (hN : Even N) (h0 : N ≠ 0) : spinorLift N ^ N = -1 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast h0
  have e1 : (N : ℝ) * (π / N) = π := by field_simp
  have e2 : (N : ℝ) * -(π / N) = -π := by field_simp
  unfold spinorLift
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_one, Matrix.diagonal_neg]
  congr 1
  funext i
  fin_cases i
  · simp only [Pi.pow_apply, Fin.zero_eta, Matrix.cons_val_zero]
    rw [neg_exp_pow, e1, hN.neg_one_pow, Complex.exp_pi_mul_I, one_mul]
  · simp only [Pi.pow_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [neg_exp_pow, e2, hN.neg_one_pow]
    rw [show ((-π : ℝ) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The spinor trace of the `k`-th image, per component, is `(-1)^k cos(πk/N)`. -/
theorem trace_spinorLift_pow (N k : ℕ) :
    (spinorLift N ^ k).trace / 2 = (((-1) ^ k * cos (π * k / N) : ℝ) : ℂ) := by
  unfold spinorLift
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp only [Pi.pow_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [neg_exp_pow, neg_exp_pow]
  have e : (k : ℝ) * (π / N) = π * k / N := by ring
  rw [mul_neg, e]
  push_cast
  rw [Complex.cos]
  ring

/-! ## Surface coefficients on the integer cones -/

/-- The surface coefficient on the cone of angle `2π/N`: the sum over the nontrivial images of
the rotation trace at `2πk/N`, weighted by the spin trace `w k` of the image, divided by the
order `N` of the group. -/
def surfaceCoeff (w : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  (∑ k ∈ Ico 1 N, w k * rotationTrace s (2 * π * k / N)) / N

/-- Scalar surface coefficient: unit weights. -/
def scalarSurface (N : ℕ) (s : ℝ) : ℝ := surfaceCoeff (fun _ => 1) N s

/-- Spinor surface coefficient per component, with the weights of `trace_spinorLift_pow`. It
describes a spinor on the cone for odd `N` only, since for even `N` the lift does not close. -/
def spinorSurface (N : ℕ) (s : ℝ) : ℝ :=
  surfaceCoeff (fun k => (-1) ^ k * cos (π * k / N)) N s

/-- Vector surface coefficient in `D = d + 2` dimensions, with the weights of
`trace_vectorRotation`. -/
def vectorSurface (d N : ℕ) (s : ℝ) : ℝ :=
  surfaceCoeff (fun k => (vectorRotation d (2 * π * k / N)).trace) N s

/-- Maxwell surface coefficient in four dimensions: the vector less two scalar ghosts, the count
in covariant Feynman gauge. -/
def maxwellSurface (N : ℕ) (s : ℝ) : ℝ := vectorSurface 2 N s - 2 * scalarSurface N s

/-- The surface coefficient as a finite trigonometric sum. -/
theorem surfaceCoeff_eq (w : ℕ → ℝ) (N : ℕ) {s : ℝ} (hs : 0 < s) :
    surfaceCoeff w N s = (∑ k ∈ Ico 1 N, w k / sin (π * k / N) ^ 2) / (4 * N) := by
  have h : ∀ k ∈ Ico 1 N, w k * rotationTrace s (2 * π * k / N) =
      w k / sin (π * k / N) ^ 2 / 4 := by
    intro k hk
    have e : 2 * π * k / N / 2 = π * k / N := by ring
    have hsin := (sin_pos_of_mem hk).ne'
    rw [rotationTrace_eq hs (by rwa [e]), e]
    field_simp
  unfold surfaceCoeff
  rw [sum_congr rfl h, ← sum_div, div_div]

/-- Scalar: `c(N) = (N² - 1)/(12 N)`. -/
theorem scalarSurface_eq {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    scalarSurface N s = ((N : ℝ) ^ 2 - 1) / (12 * N) := by
  unfold scalarSurface
  rw [surfaceCoeff_eq _ _ hs, sum_inv_sin_sq hN, div_div]
  congr 1; ring

/-- Spinor, per component, on odd cones: `-(N² - 1)/(24 N)`. -/
theorem spinorSurface_eq {N : ℕ} (hN : Odd N) {s : ℝ} (hs : 0 < s) :
    spinorSurface N s = -((N : ℝ) ^ 2 - 1) / (24 * N) := by
  unfold spinorSurface
  rw [surfaceCoeff_eq _ _ hs, sum_signed_cos_div_sin_sq hN, div_div]
  congr 1; ring

/-- Vector in `D = d + 2` dimensions: `D c(N) - (N - 1)/N`. The second term is the contact
term, and does not grow with `D`. -/
theorem vectorSurface_eq (d : ℕ) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    vectorSurface d N s =
      ((d + 2 : ℕ) : ℝ) * scalarSurface N s - ((N : ℝ) - 1) / N := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h : ∀ k ∈ Ico 1 N,
      (vectorRotation d (2 * π * k / N)).trace / sin (π * k / N) ^ 2 =
        (d + 2) * (1 / sin (π * k / N) ^ 2) - 4 := by
    intro k hk
    have hsin := (sin_pos_of_mem hk).ne'
    have e : 2 * π * k / N = 2 * (π * k / N) := by ring
    rw [trace_vectorRotation, e, cos_two_mul, cos_sq']
    field_simp
    ring
  rw [scalarSurface_eq hN hs]
  unfold vectorSurface
  rw [surfaceCoeff_eq _ _ hs, sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_inv_sin_sq hN]
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
  push_cast [Nat.cast_sub hN]
  field_simp
  ring

/-- Maxwell in four dimensions: `2 c(N) - (N - 1)/N`. -/
theorem maxwellSurface_eq {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    maxwellSurface N s = 2 * scalarSurface N s - ((N : ℝ) - 1) / N := by
  unfold maxwellSurface
  rw [vectorSurface_eq 2 hN hs]
  push_cast; ring

/-! ## The closed forms as functions of the cone parameter -/

/-- The closed form `(1/n - n)/12` in the cone parameter `n`, with angle `2πn`. -/
def scalarClosed (n : ℝ) : ℝ := (1 / n - n) / 12

/-- The closed form `D (1/n - n)/12 - (1 - n)`. The Maxwell case is `D = 2`, the four vector
components less two ghosts. -/
def vectorClosed (D n : ℝ) : ℝ := D * scalarClosed n - (1 - n)

/-- At `n = 1/N` the closed forms are the surface coefficients. -/
theorem closed_at_integer_cones (d : ℕ) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    scalarClosed (1 / N) = scalarSurface N s ∧
      vectorClosed ((d + 2 : ℕ) : ℝ) (1 / N) = vectorSurface d N s ∧
      vectorClosed 2 (1 / N) = maxwellSurface N s := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h : scalarClosed (1 / N) = scalarSurface N s := by
    rw [scalarSurface_eq hN hs]; unfold scalarClosed; field_simp
  have e : (1 : ℝ) - 1 / N = (N - 1) / N := by field_simp
  refine ⟨h, ?_, ?_⟩
  · rw [vectorSurface_eq d hN hs, vectorClosed, h, e]
  · rw [maxwellSurface_eq hN hs, vectorClosed, h, e]

/-- At `n = 1/N` with `N` odd, `-(1/2)` times the scalar closed form is the spinor surface
coefficient per component. -/
theorem spinor_closed_at_odd_cones {N : ℕ} (hN : Odd N) {s : ℝ} (hs : 0 < s) :
    -(1 / 2) * scalarClosed (1 / N) = spinorSurface N s := by
  rw [(closed_at_integer_cones 0 hN.pos hs).1, scalarSurface_eq hN.pos hs,
    spinorSurface_eq hN hs]
  ring

/-- The operator `1 - n d/dn` applied to `c`, evaluated at `n`. -/
def conicalOp (c : ℝ → ℝ) (n : ℝ) : ℝ := c n - n * deriv c n

private theorem hasDerivAt_scalarClosed : HasDerivAt scalarClosed (-(1 / 6)) 1 := by
  have h := (((hasDerivAt_inv (one_ne_zero (α := ℝ))).sub (hasDerivAt_id (1 : ℝ))).div_const 12)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun n => ?_)).congr_deriv (by norm_num)
  simp [scalarClosed]

private theorem hasDerivAt_vectorClosed (D : ℝ) :
    HasDerivAt (vectorClosed D) (1 - D / 6) 1 := by
  have h := (hasDerivAt_scalarClosed.const_mul D).sub ((hasDerivAt_id (1 : ℝ)).const_sub 1)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun n => ?_)).congr_deriv (by ring)
  simp [vectorClosed]

private theorem conicalOp_of_hasDerivAt {c f : ℝ → ℝ} {f' : ℝ} (h : c =ᶠ[𝓝 1] f)
    (hf : HasDerivAt f f' 1) : conicalOp c 1 = f 1 - f' := by
  rw [conicalOp, h.deriv_eq, hf.deriv, h.eq_of_nhds, one_mul]

/-- If `c` equals `(1/n - n)/12` near `n = 1`, then `(1 - n d/dn) c = 1/6` at `n = 1`. This is a
fact about that closed form. The hypothesis is the continuation in `n`, which the integer cones
do not supply (`samples_do_not_determine`). -/
theorem conicalOp_scalar {c : ℝ → ℝ} (h : c =ᶠ[𝓝 1] scalarClosed) : conicalOp c 1 = 1 / 6 := by
  rw [conicalOp_of_hasDerivAt h hasDerivAt_scalarClosed]
  norm_num [scalarClosed]

/-- The spinor counterpart, per component and without the fermion sign: `-1/12`. -/
theorem conicalOp_spinor {c : ℝ → ℝ} (h : c =ᶠ[𝓝 1] fun n => -(1 / 2) * scalarClosed n) :
    conicalOp c 1 = -(1 / 12) := by
  rw [conicalOp_of_hasDerivAt h (hasDerivAt_scalarClosed.const_mul _)]
  norm_num [scalarClosed]

/-- The vector counterpart: if `c` equals `D (1/n - n)/12 - (1 - n)` near `n = 1`, then
`(1 - n d/dn) c = D/6 - 1` at `n = 1`. The `-1` is the contact term. -/
theorem conicalOp_vector (D : ℝ) {c : ℝ → ℝ} (h : c =ᶠ[𝓝 1] vectorClosed D) :
    conicalOp c 1 = D / 6 - 1 := by
  rw [conicalOp_of_hasDerivAt h (hasDerivAt_vectorClosed D)]
  norm_num [vectorClosed, scalarClosed]

/-- The four-dimensional Maxwell closed form gives `-2/3`. -/
theorem conicalOp_maxwell {c : ℝ → ℝ} (h : c =ᶠ[𝓝 1] vectorClosed 2) :
    conicalOp c 1 = -(2 / 3) := by
  rw [conicalOp_vector 2 h]; norm_num

/-- The scalar closed form itself gives `1/6`. -/
theorem conicalOp_scalarClosed : conicalOp scalarClosed 1 = 1 / 6 :=
  conicalOp_scalar .rfl

/-- The spinor closed form itself gives `-1/12` per component. -/
theorem conicalOp_spinorClosed : conicalOp (fun n => -(1 / 2) * scalarClosed n) 1 = -(1 / 12) :=
  conicalOp_spinor .rfl

/-- The vector closed form itself gives `D/6 - 1`, and so `-2/3` in the Maxwell case `D = 2`. -/
theorem conicalOp_vectorClosed (D : ℝ) : conicalOp (vectorClosed D) 1 = D / 6 - 1 :=
  conicalOp_vector D .rfl

/-- Two numbers are equal: the scalar conical number and the coefficient `kOneScalar` of `R` in
the heat kernel of a minimal scalar. No relation between the two calculations is proved. -/
theorem conicalOp_scalarClosed_eq_kOneScalar :
    conicalOp scalarClosed 1 = InducedNewtonConstant.kOneScalar := by
  rw [conicalOp_scalarClosed, InducedNewtonConstant.kOneScalar]

/-- Two numbers are equal: the spinor conical number per component, without the fermion sign, and
the coefficient `kOneSpinorComponent` of `R` for the squared Dirac operator. No relation between
the two calculations is proved. -/
theorem conicalOp_spinorClosed_eq_kOneSpinorComponent :
    conicalOp (fun n => -(1 / 2) * scalarClosed n) 1 =
      InducedNewtonConstant.kOneSpinorComponent := by
  rw [conicalOp_spinorClosed, InducedNewtonConstant.kOneSpinorComponent]
  norm_num

/-- **The integer cones do not determine the number.** For every real `t` there is a function,
real-analytic on `n > 0` (the exponent `⊤` of `ContDiffOn` is `ω`), that equals the scalar
surface coefficient at every `n = 1/N` and for which `(1 - n d/dn) c = t` at `n = 1`. It adds a
multiple of `sin(π/n)` to the closed form. -/
theorem samples_do_not_determine (t : ℝ) :
    ∃ c : ℝ → ℝ, ContDiffOn ℝ ⊤ c (Set.Ioi 0) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ s : ℝ, 0 < s → c (1 / N) = scalarSurface N s) ∧
      conicalOp c 1 = t := by
  refine ⟨fun n => scalarClosed n + (1 / 6 - t) / π * sin (π * n⁻¹), ?_, ?_, ?_⟩
  · have hinv : ContDiffOn ℝ ⊤ (fun n : ℝ => n⁻¹) (Set.Ioi 0) :=
      contDiffOn_id.inv fun n hn => (Set.mem_Ioi.mp hn).ne'
    have h1 : ContDiffOn ℝ ⊤ scalarClosed (Set.Ioi 0) := by
      unfold scalarClosed
      simp only [one_div]
      exact (hinv.sub contDiffOn_id).div_const 12
    exact h1.add (contDiffOn_const.mul (contDiffOn_const.mul hinv).sin)
  · intro N hN s hs
    have e : π * ((1 : ℝ) / N)⁻¹ = N * π := by rw [one_div, inv_inv, mul_comm]
    simp only [e, sin_nat_mul_pi, mul_zero, add_zero]
    exact (closed_at_integer_cones 0 hN hs).1
  · have h : HasDerivAt (fun n => scalarClosed n + (1 / 6 - t) / π * sin (π * n⁻¹)) _ 1 :=
      hasDerivAt_scalarClosed.add
        ((((hasDerivAt_inv (one_ne_zero (α := ℝ))).const_mul π).sin).const_mul ((1 / 6 - t) / π))
    rw [conicalOp_of_hasDerivAt (EventuallyEq.refl _ _) h]
    have hπ := pi_ne_zero
    simp only [scalarClosed, inv_one, mul_one, sin_pi, cos_pi]
    field_simp
    ring

end SKEFTHawking.ConicalSurface

end
