import SKEFTHawking.QuantumNetwork.TraceNormCauchySchwarz
import SKEFTHawking.QuantumNetwork.TraceNormCongruence
import SKEFTHawking.QuantumNetwork.UnitaryDiamond
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The exact error of a misaligned two-outcome measurement

Two projective measurements on a two-dimensional sector whose axes differ by a Bloch angle `2α`
produce unnormalized branch states that differ, summed over the outcomes and maximized over the
input, by exactly `2 √(1 - cos⁴ α)` in trace norm. Outside the sector both measurements apply the
same operators, which map the complement to itself. The input may be correlated with any finite
reference.

The upper bound is a Cauchy and Schwarz estimate of the Fuchs and van de Graaf type: if
`∑ (Kₐᴴ Lₐ + Lₐᴴ Kₐ) ≥ 2κ`, then `∑ ‖Kₐ Y Kₐᴴ - Lₐ Y Lₐᴴ‖₁ ≤ 2 √(1 - κ²) tr Y`.
For two axes at Bloch angle `2α` the optimal `κ` is `cos² α`. When `sin α ≠ 0`, the bound is
attained by a state of the sector alone, `(1 + (P - Q) / |sin α|) / 2` for the two axis projectors
`P` and `Q` (`worstState`, `worstState_attains`). Its Bloch vector lies in the plane of the two axes
and is perpendicular to their bisector. A reference therefore does not increase the error. A state
of the sector that is maximally entangled with a reference attains the bound too (a remark, not
proved here), so a reference is not needed but does no harm.

These facts are elementary and no novelty is claimed. The model contains a pure axis error (or a
pure timing error that turns the axis) and no other noise.
-/

noncomputable section
open Matrix
open scoped ComplexOrder Kronecker

namespace SKEFTHawking.QuantumNetwork.MisalignedMeasurement

/-! ### Two nearby Kraus families -/

section Families
variable {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o]

private theorem traceNorm_half_smul (Z : Matrix m m ℂ) :
    traceNorm ((1 / 2 : ℂ) • Z) = 1 / 2 * traceNorm Z := by
  simp only [traceNorm_eq_physlib, Matrix.traceNorm_smul]
  norm_num

private theorem sandwich_sub_eq (K L Y : Matrix m m ℂ) :
    K * Y * Kᴴ - L * Y * Lᴴ =
      (1 / 2 : ℂ) • ((K + L) * Y * (K - L)ᴴ + (K - L) * Y * (K + L)ᴴ) := by
  have h : (K + L) * Y * (K - L)ᴴ + (K - L) * Y * (K + L)ᴴ =
      (2 : ℂ) • (K * Y * Kᴴ - L * Y * Lᴴ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, two_smul]
    noncomm_ring
  rw [h, smul_smul]
  norm_num

private theorem exists_gram {Y : Matrix m m ℂ} (hY : Y.PosSemidef) :
    ∃ C : Matrix m m ℂ, Y = Cᴴ * C :=
  ⟨psdSqrt hY, by rw [(psdSqrt_isHermitian hY).eq, psdSqrt_mul_self]⟩

private theorem trace_mul_re_nonneg {A Y : Matrix m m ℂ} (hA : A.PosSemidef)
    (hY : Y.PosSemidef) : 0 ≤ (A * Y).trace.re := by
  obtain ⟨C, rfl⟩ := exists_gram hY
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.le_def.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1

private theorem traceNorm_sandwich_sub_le (K L : Matrix m m ℂ) {Y : Matrix m m ℂ}
    (hY : Y.PosSemidef) :
    traceNorm (K * Y * Kᴴ - L * Y * Lᴴ) ≤
      Real.sqrt (((K + L)ᴴ * (K + L) * Y).trace.re) *
        Real.sqrt (((K - L)ᴴ * (K - L) * Y).trace.re) := by
  have hYh : Yᴴ = Y := hY.isHermitian
  have hswap : (K - L) * Y * (K + L)ᴴ = ((K + L) * Y * (K - L)ᴴ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hYh, Matrix.mul_assoc]
  have hcs : traceNorm ((K + L) * Y * (K - L)ᴴ) ≤
      Real.sqrt (((K + L)ᴴ * (K + L) * Y).trace.re) *
        Real.sqrt (((K - L)ᴴ * (K - L) * Y).trace.re) := by
    obtain ⟨C, rfl⟩ := exists_gram hY
    have h := traceNorm_mul_le ((K + L) * Cᴴ) (C * (K - L)ᴴ)
    have h1 : (((K + L) * Cᴴ)ᴴ * ((K + L) * Cᴴ)).trace =
        ((K + L)ᴴ * (K + L) * (Cᴴ * C)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h2 : ((C * (K - L)ᴴ)ᴴ * (C * (K - L)ᴴ)).trace =
        ((K - L)ᴴ * (K - L) * (Cᴴ * C)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        Matrix.mul_assoc, Matrix.trace_mul_comm (K - L)ᴴ]
      simp only [Matrix.mul_assoc]
    rw [h1, h2] at h
    simpa only [Matrix.mul_assoc] using h
  rw [sandwich_sub_eq, traceNorm_half_smul]
  have ht := traceNorm_triangle ((K + L) * Y * (K - L)ᴴ) ((K - L) * Y * (K + L)ᴴ)
  rw [hswap, traceNorm_conjTranspose, ← hswap] at ht
  linarith

/-- If two normalized Kraus families overlap by at least `κ`, in the sense that
`∑ (Kₐᴴ Lₐ + Lₐᴴ Kₐ) ≥ 2κ`, then their branch states differ by at most `2 √(1 - κ²)` in summed
trace norm, for an input of unit trace. -/
theorem sum_traceNorm_sandwich_sub_le {K L : o → Matrix m m ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (hL : ∑ a, (L a)ᴴ * L a = 1)
    (h : ((∑ a, ((K a)ᴴ * L a + (L a)ᴴ * K a)) - ((2 * κ : ℝ) : ℂ) • 1).PosSemidef)
    {Y : Matrix m m ℂ} (hY : Y.PosSemidef) :
    ∑ a, traceNorm (K a * Y * (K a)ᴴ - L a * Y * (L a)ᴴ) ≤
      2 * Real.sqrt (1 - κ ^ 2) * Y.trace.re := by
  set M : Matrix m m ℂ := ∑ a, ((K a)ᴴ * L a + (L a)ᴴ * K a) with hM
  let x (a : o) : ℝ := ((K a + L a)ᴴ * (K a + L a) * Y).trace.re
  let y (a : o) : ℝ := ((K a - L a)ᴴ * (K a - L a) * Y).trace.re
  have hx (a : o) : 0 ≤ x a :=
    trace_mul_re_nonneg (Matrix.posSemidef_conjTranspose_mul_self _) hY
  have hy (a : o) : 0 ≤ y a :=
    trace_mul_re_nonneg (Matrix.posSemidef_conjTranspose_mul_self _) hY
  have hsum (F : o → Matrix m m ℂ) :
      ∑ a, (F a * Y).trace.re = ((∑ a, F a) * Y).trace.re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hsx : ∑ a, x a = 2 * Y.trace.re + (M * Y).trace.re := by
    have he : (∑ a, (K a + L a)ᴴ * (K a + L a)) = (1 + 1) + M := by
      nth_rewrite 1 [← hK]
      rw [← hL, hM, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_add]
      noncomm_ring
    rw [hsum, he]
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, Complex.add_re]
    ring
  have hsy : ∑ a, y a = 2 * Y.trace.re - (M * Y).trace.re := by
    have he : (∑ a, (K a - L a)ᴴ * (K a - L a)) = (1 + 1) - M := by
      nth_rewrite 1 [← hK]
      rw [← hL, hM, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_sub]
      noncomm_ring
    rw [hsum, he]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_add, Complex.sub_re, Complex.add_re]
    ring
  have hT : 0 ≤ Y.trace.re := (Complex.le_def.mp hY.trace_nonneg).1
  have hX : 2 * κ * Y.trace.re ≤ (M * Y).trace.re := by
    have hn := trace_mul_re_nonneg h hY
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hn
    linarith
  calc
    _ ≤ ∑ a, Real.sqrt (x a) * Real.sqrt (y a) :=
      Finset.sum_le_sum fun a _ => traceNorm_sandwich_sub_le (K a) (L a) hY
    _ ≤ Real.sqrt (∑ a, x a) * Real.sqrt (∑ a, y a) :=
      Real.sum_sqrt_mul_sqrt_le _ (fun a => hx a) (fun a => hy a)
    _ = Real.sqrt ((∑ a, x a) * ∑ a, y a) :=
      (Real.sqrt_mul (Finset.sum_nonneg fun a _ => hx a) _).symm
    _ ≤ Real.sqrt ((2 * Y.trace.re) ^ 2 * (1 - κ ^ 2)) := by
      apply Real.sqrt_le_sqrt
      rw [hsx, hsy]
      have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 2 * κ * Y.trace.re) hX
      nlinarith
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring

/-- Summed trace-norm distance of the branch states of two measurements, with a reference `ν`
on which neither of them acts. -/
def branchError {ν : Type*} [Fintype ν] [DecidableEq ν] (K L : o → Matrix m m ℂ)
    (Y : Matrix (m × ν) (m × ν) ℂ) : ℝ :=
  ∑ a, traceNorm ((K a ⊗ₖ (1 : Matrix ν ν ℂ)) * Y * (K a ⊗ₖ (1 : Matrix ν ν ℂ))ᴴ -
    (L a ⊗ₖ (1 : Matrix ν ν ℂ)) * Y * (L a ⊗ₖ (1 : Matrix ν ν ℂ))ᴴ)

/-- Summed distance of the outcome probabilities alone, without the states after the
measurement. -/
def outcomeError {ν : Type*} [Fintype ν] [DecidableEq ν] (K L : o → Matrix m m ℂ)
    (Y : Matrix (m × ν) (m × ν) ℂ) : ℝ :=
  ∑ a, |((K a ⊗ₖ (1 : Matrix ν ν ℂ)) * Y * (K a ⊗ₖ (1 : Matrix ν ν ℂ))ᴴ).trace.re -
    ((L a ⊗ₖ (1 : Matrix ν ν ℂ)) * Y * (L a ⊗ₖ (1 : Matrix ν ν ℂ))ᴴ).trace.re|

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

omit [DecidableEq m] in
private theorem lift_gram (A B : Matrix m m ℂ) :
    (A ⊗ₖ (1 : Matrix ν ν ℂ))ᴴ * (B ⊗ₖ (1 : Matrix ν ν ℂ)) =
      (Aᴴ * B) ⊗ₖ (1 : Matrix ν ν ℂ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

omit [Fintype m] [DecidableEq m] [Fintype ν] in
private theorem sum_lift (F : o → Matrix m m ℂ) :
    (∑ a, F a ⊗ₖ (1 : Matrix ν ν ℂ)) = (∑ a, F a) ⊗ₖ (1 : Matrix ν ν ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-- The overlap bound does not degrade when the input is correlated with a reference. -/
theorem branchError_le_of_overlap {K L : o → Matrix m m ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (hL : ∑ a, (L a)ᴴ * L a = 1)
    (h : ((∑ a, ((K a)ᴴ * L a + (L a)ᴴ * K a)) - ((2 * κ : ℝ) : ℂ) • 1).PosSemidef)
    {Y : Matrix (m × ν) (m × ν) ℂ} (hY : Y.PosSemidef) :
    branchError K L Y ≤ 2 * Real.sqrt (1 - κ ^ 2) * Y.trace.re := by
  refine sum_traceNorm_sandwich_sub_le hκ ?_ ?_ ?_ hY
  · simp only [lift_gram, sum_lift, hK, Matrix.one_kronecker_one]
  · simp only [lift_gram, sum_lift, hL, Matrix.one_kronecker_one]
  · have hk := h.kronecker (Matrix.PosSemidef.one (n := ν) (R := ℂ))
    convert hk using 1
    simp only [lift_gram]
    rw [Finset.sum_add_distrib, sum_lift, sum_lift, Finset.sum_add_distrib]
    ext i j
    by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
      simp [Matrix.one_apply, Prod.ext_iff, h1, h2]

private theorem lift_effect_trace_le {E : Matrix m m ℂ} {s : ℝ}
    (hE : ((s : ℂ) • 1 - E).PosSemidef) {Y : Matrix (m × ν) (m × ν) ℂ} (hY : Y.PosSemidef) :
    ((E ⊗ₖ (1 : Matrix ν ν ℂ)) * Y).trace.re ≤ s * Y.trace.re := by
  have h := trace_mul_re_nonneg (hE.kronecker (Matrix.PosSemidef.one (n := ν) (R := ℂ))) hY
  have he : ((s : ℂ) • (1 : Matrix m m ℂ) - E) ⊗ₖ (1 : Matrix ν ν ℂ) =
      (s : ℂ) • 1 - E ⊗ₖ (1 : Matrix ν ν ℂ) := by
    rw [← Matrix.one_kronecker_one (m := m) (n := ν)]
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [he, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h
  linarith

end Families

/-! ### Two axes at a fixed angle -/

/-- The exact worst-case error `2 √(1 - cos⁴ α)` of a two-outcome measurement whose axis is off
by the Bloch angle `2α`. -/
def misalignedError (α : ℝ) : ℝ := 2 * Real.sqrt (1 - Real.cos α ^ 4)

/-- The error factors as the worst-case error `2 |sin α|` of the outcome probabilities times
`√(1 + cos² α)`, which is the cost of keeping the state after the measurement. -/
theorem misalignedError_eq (α : ℝ) :
    misalignedError α = 2 * |Real.sin α| * Real.sqrt (1 + Real.cos α ^ 2) := by
  have h : 1 - Real.cos α ^ 4 = Real.sin α ^ 2 * (1 + Real.cos α ^ 2) := by
    rw [Real.sin_sq]
    ring
  rw [misalignedError, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_assoc]

/-- The exact error is nonnegative. -/
theorem misalignedError_nonneg (α : ℝ) : 0 ≤ misalignedError α :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- The exact error is at most `2` for every angle. -/
theorem misalignedError_le_two (α : ℝ) : misalignedError α ≤ 2 := by
  have h : Real.sqrt (1 - Real.cos α ^ 4) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith [pow_nonneg (sq_nonneg (Real.cos α)) 2,
      show (Real.cos α ^ 2) ^ 2 = Real.cos α ^ 4 by ring])
  unfold misalignedError
  linarith

/-- At `α = π / 2` the two measurements exchange their outcomes and the error is maximal, by
`misalignedError_le_two`. -/
theorem misalignedError_pi_div_two : misalignedError (Real.pi / 2) = 2 := by
  simp [misalignedError]

/-- The exact error is at most `2 √2 |sin α|`, a factor `√2` below the allowance `4 |sin α|` of
`clockProjectorAllowance_eq_sine` in `StoppingRetainedClockTimeShift`. -/
theorem misalignedError_le_sin (α : ℝ) :
    misalignedError α ≤ 2 * Real.sqrt 2 * |Real.sin α| := by
  have h : Real.sqrt (1 + Real.cos α ^ 2) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by linarith [Real.cos_sq_le_one α])
  rw [misalignedError_eq]
  calc
    _ ≤ 2 * |Real.sin α| * Real.sqrt 2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The exact error is at most linear in the angle, with slope at most `2 √2`. -/
theorem misalignedError_le_abs (α : ℝ) : misalignedError α ≤ 2 * Real.sqrt 2 * |α| :=
  (misalignedError_le_sin α).trans
    (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity))

/-- Up to a quarter turn a smaller angle gives a smaller exact error. -/
theorem misalignedError_mono {x y : ℝ} (hxy : |x| ≤ y) (hy : y ≤ Real.pi / 2) :
    misalignedError x ≤ misalignedError y := by
  have h0 : 0 ≤ y := (abs_nonneg x).trans hxy
  have hc : Real.cos y ≤ Real.cos x := by
    rw [← Real.cos_abs x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_pos]) hxy
  have hn : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hy⟩
  have h4 := pow_le_pow_left₀ hn hc 4
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)

/-- The orthogonal projector on one direction of a two-dimensional space. It is one outcome of a
projective measurement along an axis, and its complement is the other. -/
structure IsAxisProjector (P : Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  hermitian : P.IsHermitian
  idempotent : P * P = P
  trace_one : P.trace = 1

/-- The projector on the positive direction of a Bloch axis. -/
def blochProjector (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + n 2) / 2, (n 0 - n 1 * Complex.I) / 2; (n 0 + n 1 * Complex.I) / 2, (1 - n 2) / 2]

/-- A unit Bloch vector gives an axis projector. -/
theorem blochProjector_isAxis {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    IsAxisProjector (blochProjector n) := by
  have h : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
    have h' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hn
    exact_mod_cast h'
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [blochProjector, Matrix.conjTranspose_apply]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochProjector, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (1 / 4 : ℂ) * h - (n 1 : ℂ) ^ 2 / 4 * Complex.I_sq
    · ring
    · ring
    · linear_combination (1 / 4 : ℂ) * h - (n 1 : ℂ) ^ 2 / 4 * Complex.I_sq
  · simp [blochProjector, Matrix.trace, Fin.sum_univ_two]
    ring

/-- Axes at Bloch angle `2α` have projector overlap `cos² α`. -/
theorem blochProjector_overlap {n n' : Fin 3 → ℝ} {α : ℝ} (h : n ⬝ᵥ n' = Real.cos (2 * α)) :
    (blochProjector n * blochProjector n').trace = ((Real.cos α ^ 2 : ℝ) : ℂ) := by
  have h1 : Real.cos α ^ 2 = (1 + (n 0 * n' 0 + n 1 * n' 1 + n 2 * n' 2)) / 2 := by
    have h' : n 0 * n' 0 + n 1 * n' 1 + n 2 * n' 2 = Real.cos (2 * α) := by
      simpa [dotProduct, Fin.sum_univ_three] using h
    rw [h', Real.cos_two_mul]
    ring
  rw [h1]
  simp [blochProjector, Matrix.trace, Fin.sum_univ_two]
  linear_combination -(n 1 * n' 1 : ℂ) / 2 * Complex.I_sq

namespace IsAxisProjector
variable {P Q : Matrix (Fin 2) (Fin 2) ℂ}

/-- The other outcome of an axis measurement is an axis projector too. -/
theorem complement (hP : IsAxisProjector P) : IsAxisProjector (1 - P) where
  hermitian := Matrix.isHermitian_one.sub hP.hermitian
  idempotent := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP.idempotent]
    simp
  trace_one := by
    rw [Matrix.trace_sub, hP.trace_one, Matrix.trace_one]
    norm_num

private theorem anticomm (hP : IsAxisProjector P) (hQ : IsAxisProjector Q) {α : ℝ}
    (h : (P * Q).trace = ((Real.cos α ^ 2 : ℝ) : ℂ)) :
    P * Q + Q * P = P + Q - ((Real.sin α ^ 2 : ℝ) : ℂ) • 1 := by
  have hs : ((Real.sin α ^ 2 : ℝ) : ℂ) = 1 - (P * Q).trace := by
    rw [h, Real.sin_sq]
    push_cast
    ring
  rw [hs]
  have hp := hP.trace_one
  have hq := hQ.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hp hq
  have hp1 : P 1 1 = 1 - P 0 0 := by linear_combination hp
  have hq1 : Q 1 1 = 1 - Q 0 0 := by linear_combination hq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hp1, hq1] <;> ring

private theorem complement_overlap (hP : IsAxisProjector P) (hQ : IsAxisProjector Q) :
    ((1 - P) * (1 - Q)).trace = (P * Q).trace := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hP.trace_one,
    hQ.trace_one, Matrix.trace_one]
  norm_num

private theorem diff_sq (hP : IsAxisProjector P) (hQ : IsAxisProjector Q) {α : ℝ}
    (h : (P * Q).trace = ((Real.cos α ^ 2 : ℝ) : ℂ)) :
    (P - Q) * (P - Q) = ((|Real.sin α| ^ 2 : ℝ) : ℂ) • 1 := by
  have he : (P - Q) * (P - Q) = P * P + Q * Q - (P * Q + Q * P) := by noncomm_ring
  rw [he, hP.idempotent, hQ.idempotent, hP.anticomm hQ h, sq_abs]
  abel

private theorem sandwich_diff (hP : IsAxisProjector P) (hQ : IsAxisProjector Q) {α : ℝ}
    (h : (P * Q).trace = ((Real.cos α ^ 2 : ℝ) : ℂ)) :
    P * (P - Q) * P = ((|Real.sin α| ^ 2 : ℝ) : ℂ) • P := by
  have h1 := congrArg (fun Z => P * Z) (hP.anticomm hQ h)
  simp only [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, hP.idempotent, Matrix.mul_smul,
    Matrix.mul_one] at h1
  rw [sq_abs, Matrix.mul_sub, Matrix.sub_mul, hP.idempotent, hP.idempotent]
  have h2 : P * Q * P = P - ((Real.sin α ^ 2 : ℝ) : ℂ) • P := by
    have h3 := congrArg (fun Z => Z - P * Q) h1
    simp only [add_sub_cancel_left] at h3
    rw [h3]
    abel
  rw [h2]
  abel

end IsAxisProjector

private theorem smul_one_add_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {T : Matrix n n ℂ} {s : ℝ} (hT : T.IsHermitian) (hs : 0 ≤ s)
    (h : T * T = ((s ^ 2 : ℝ) : ℂ) • 1) : ((s : ℂ) • 1 + T).PosSemidef := by
  rcases hs.eq_or_lt with h0 | h0
  · subst h0
    have hz : Tᴴ * T = 0 := by
      rw [hT.eq, h]
      simp
    rw [Matrix.conjTranspose_mul_self_eq_zero.mp hz]
    simpa using (Matrix.PosSemidef.zero : (0 : Matrix n n ℂ).PosSemidef)
  · have hH : ((s : ℂ) • (1 : Matrix n n ℂ) + T)ᴴ = (s : ℂ) • 1 + T := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hT.eq]
      simp
    have hp := (Matrix.posSemidef_conjTranspose_mul_self ((s : ℂ) • (1 : Matrix n n ℂ) + T)).smul
      (Complex.zero_le_real.mpr (by positivity : 0 ≤ 1 / (2 * s)))
    convert hp using 1
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
    rw [hH, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    push_cast
    match_scalars <;> field_simp <;> ring

/-- The trace norm of one branch difference in the worst-case state, from below. -/
private theorem branch_norm_ge {P Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsAxisProjector P) (hQ : IsAxisProjector Q) {α : ℝ}
    (h : (P * Q).trace = ((Real.cos α ^ 2 : ℝ) : ℂ)) (hs : 0 < |Real.sin α|) :
    misalignedError α / 2 ≤ traceNorm ((((1 + |Real.sin α|) / 2 : ℝ) : ℂ) • P -
      (((1 - |Real.sin α|) / 2 : ℝ) : ℂ) • Q) := by
  set s := |Real.sin α| with hsdef
  have hs2 : s ^ 2 = Real.sin α ^ 2 := sq_abs _
  set g := misalignedError α / 2 with hg
  have hgs : g = s * Real.sqrt (1 + Real.cos α ^ 2) := by
    rw [hg, misalignedError_eq]
    ring
  have hg0 : 0 < g := by
    rw [hgs]
    positivity
  have hg2 : g ^ 2 = s ^ 2 * (2 - s ^ 2) := by
    rw [hgs, mul_pow, Real.sq_sqrt (by positivity), hs2, Real.sin_sq]
    ring
  set D : Matrix (Fin 2) (Fin 2) ℂ :=
    (((1 + s) / 2 : ℝ) : ℂ) • P - (((1 - s) / 2 : ℝ) : ℂ) • Q with hD
  have hDh : D.IsHermitian := by
    rw [hD, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hP.hermitian.eq, hQ.hermitian.eq]
    simp
  have hDt : D.trace = (s : ℂ) := by
    rw [hD, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hP.trace_one, hQ.trace_one]
    push_cast
    simp only [smul_eq_mul]
    ring
  have hDD : D * D = (s : ℂ) • D + ((s ^ 2 * (1 - s ^ 2) / 4 : ℝ) : ℂ) • 1 := by
    have he : D * D = ((((1 + s) / 2 : ℝ) : ℂ) ^ 2) • (P * P) +
        ((((1 - s) / 2 : ℝ) : ℂ) ^ 2) • (Q * Q) -
        ((((1 + s) / 2 : ℝ) : ℂ) * (((1 - s) / 2 : ℝ) : ℂ)) • (P * Q + Q * P) := by
      rw [hD, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
      module
    rw [he, hP.idempotent, hQ.idempotent, hP.anticomm hQ h, hD, ← hs2]
    push_cast
    match_scalars <;> ring
  set W : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • D - (s : ℂ) • 1 with hW
  have hWh : W.IsHermitian := by
    rw [hW, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hDh.eq, Matrix.conjTranspose_one]
    simp
  have hWW : W * W = ((g ^ 2 : ℝ) : ℂ) • 1 := by
    have he : W * W = (4 : ℂ) • (D * D) - (4 * s : ℂ) • D + ((s : ℂ) ^ 2) • 1 := by
      rw [hW, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      module
    rw [he, hDD, hg2]
    push_cast
    match_scalars <;> ring
  have hWn : (-W) * (-W) = ((g ^ 2 : ℝ) : ℂ) • 1 := by rw [neg_mul_neg, hWW]
  have hi : (0 : ℂ) ≤ ((g⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr hg0.le)
  have hgC : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0.ne'
  have h1 : (1 - ((g⁻¹ : ℝ) : ℂ) • W).PosSemidef := by
    convert (smul_one_add_posSemidef hWh.neg hg0.le hWn).smul hi using 1
    rw [smul_add, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hgC, one_smul, smul_neg,
      sub_eq_add_neg]
  have h2 : (1 + ((g⁻¹ : ℝ) : ℂ) • W).PosSemidef := by
    convert (smul_one_add_posSemidef hWh hg0.le hWW).smul hi using 1
    rw [smul_add, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hgC, one_smul]
  have hb := re_trace_mul_le_traceNorm_hermitian hDh h1 h2
  have ht : (D * (((g⁻¹ : ℝ) : ℂ) • W)).trace = (g : ℂ) := by
    have h3 : (D * W).trace = ((g ^ 2 : ℝ) : ℂ) := by
      rw [hW, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hDD,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, hDt, hg2]
      push_cast
      simp only [smul_eq_mul, Fintype.card_fin]
      push_cast
      ring
    rw [Matrix.mul_smul, Matrix.trace_smul, h3, smul_eq_mul]
    push_cast
    field_simp
  rw [ht, Complex.ofReal_re] at hb
  exact hb

/-- The state `(1 + (P - Q) / |sin α|) / 2`, written as `(|sin α| + (P - Q)) / (2 |sin α|)`. For
two axis projectors `P` and `Q` at Bloch angle `2α` with `sin α ≠ 0` it is the input on which the
two measurements differ the most (`worstState_attains`). -/
def worstState (P Q : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / (2 * |Real.sin α|) : ℝ) : ℂ) • (((|Real.sin α| : ℝ) : ℂ) • 1 + (P - Q))

/-- The branches of the worst state are multiples of the axis projectors with weights
`(1 ± |sin α|) / 2`. -/
private theorem worstState_spec {P Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsAxisProjector P) (hQ : IsAxisProjector Q) {α : ℝ}
    (h : (P * Q).trace = ((Real.cos α ^ 2 : ℝ) : ℂ)) (hs : 0 < |Real.sin α|) :
    IsDensityOperator (worstState P Q α) ∧
      P * worstState P Q α * P = (((1 + |Real.sin α|) / 2 : ℝ) : ℂ) • P ∧
      Q * worstState P Q α * Q = (((1 - |Real.sin α|) / 2 : ℝ) : ℂ) • Q ∧
      (1 - P) * worstState P Q α * (1 - P) =
        (((1 - |Real.sin α|) / 2 : ℝ) : ℂ) • (1 - P) ∧
      (1 - Q) * worstState P Q α * (1 - Q) =
        (((1 + |Real.sin α|) / 2 : ℝ) : ℂ) • (1 - Q) := by
  unfold worstState
  have hQP : (Q * P).trace = ((Real.cos α ^ 2 : ℝ) : ℂ) := by rw [Matrix.trace_mul_comm, h]
  have hP' := hP.complement
  have hQ' := hQ.complement
  have h' := (hP.complement_overlap hQ).trans h
  have hQP' := (hQ.complement_overlap hP).trans hQP
  have t1 := hP.sandwich_diff hQ h
  have t2 := hQ.sandwich_diff hP hQP
  have t3 := hP'.sandwich_diff hQ' h'
  have t4 := hQ'.sandwich_diff hP' hQP'
  have hsq := hP.diff_sq hQ h
  set s := |Real.sin α| with hsdef
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hT : (P - Q).IsHermitian := hP.hermitian.sub hQ.hermitian
  have hpsd := smul_one_add_posSemidef hT hs.le hsq
  have hc : (0 : ℂ) ≤ ((1 / (2 * s) : ℝ) : ℂ) := Complex.zero_le_real.mpr (by positivity)
  have key {R : Matrix (Fin 2) (Fin 2) ℂ} (hR : R * R = R) (ε : ℂ)
      (ht : R * (P - Q) * R = (ε * (s : ℂ) ^ 2) • R) :
      R * (((1 / (2 * s) : ℝ) : ℂ) • ((s : ℂ) • 1 + (P - Q))) * R =
        ((1 + ε * s) / 2) • R := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, ht, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hR]
    push_cast
    match_scalars
    field_simp
  refine ⟨⟨hpsd.smul hc, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, hP.trace_one,
      hQ.trace_one, Matrix.trace_one]
    push_cast
    simp only [smul_eq_mul, Fintype.card_fin]
    push_cast
    field_simp
    ring
  · rw [key hP.idempotent 1 (by rw [t1]; push_cast; ring_nf)]
    push_cast
    ring_nf
  · rw [key hQ.idempotent (-1) (by
      rw [← neg_sub Q P, Matrix.mul_neg, Matrix.neg_mul, t2, ← neg_smul]; push_cast; ring_nf)]
    push_cast
    ring_nf
  · rw [key hP'.idempotent (-1) (by
      rw [show P - Q = -(1 - P - (1 - Q)) by abel, Matrix.mul_neg, Matrix.neg_mul, t3,
        ← neg_smul]; push_cast; ring_nf)]
    push_cast
    ring_nf
  · rw [key hQ'.idempotent 1 (by
      rw [show P - Q = 1 - Q - (1 - P) by abel, t4]; push_cast; ring_nf)]
    push_cast
    ring_nf

/-- The worst state is a density operator if the two axes are not parallel. -/
theorem worstState_isDensityOperator {P Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsAxisProjector P) (hQ : IsAxisProjector Q) {α : ℝ}
    (h : (P * Q).trace = ((Real.cos α ^ 2 : ℝ) : ℂ)) (hs : Real.sin α ≠ 0) :
    IsDensityOperator (worstState P Q α) :=
  (worstState_spec hP hQ h (abs_pos.mpr hs)).1

/-! ### A two-dimensional sector of a larger space -/

section Sector
variable {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]

/-- The two outcomes of an axis measurement, placed at the labels `i₀` and `i₁`. -/
def axisOutcome (i₀ i₁ : o) (P : Matrix (Fin 2) (Fin 2) ℂ) (a : o) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if a = i₀ then P else if a = i₁ then 1 - P else 0

/-- A measurement that reads the axis `P` in the two-dimensional sector embedded by `V` and
applies the operators `N` outside the sector. -/
def sectorReadout (V : Matrix m (Fin 2) ℂ) (N : o → Matrix m m ℂ) (i₀ i₁ : o)
    (P : Matrix (Fin 2) (Fin 2) ℂ) (a : o) : Matrix m m ℂ :=
  V * axisOutcome i₀ i₁ P a * Vᴴ + N a

/-- `V` embeds a two-dimensional sector and the operators `N` form a normalized measurement of
its orthogonal complement. -/
structure IsSector (V : Matrix m (Fin 2) ℂ) (N : o → Matrix m m ℂ) : Prop where
  isometry : Vᴴ * V = 1
  range_zero : ∀ a, Vᴴ * N a = 0
  support_zero : ∀ a, N a * V = 0
  complete : V * Vᴴ + ∑ a, (N a)ᴴ * N a = 1

variable {V : Matrix m (Fin 2) ℂ} {N : o → Matrix m m ℂ} {i₀ i₁ : o}
  {P Q : Matrix (Fin 2) (Fin 2) ℂ}

omit [Fintype m] [DecidableEq m] in
private theorem sum_axis {E : Type*} [AddCommMonoid E] (hi : i₀ ≠ i₁)
    (F : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ → E) (h0 : F 0 0 = 0) :
    ∑ a, F (axisOutcome i₀ i₁ P a) (axisOutcome i₀ i₁ Q a) = F P Q + F (1 - P) (1 - Q) := by
  rw [Fintype.sum_eq_add i₀ i₁ hi]
  · simp [axisOutcome, hi.symm]
  · rintro a ⟨h1, h2⟩
    simp [axisOutcome, h1, h2, h0]

omit [Fintype o] in
private theorem axisOutcome_adjoint (hP : IsAxisProjector P) (a : o) :
    (axisOutcome i₀ i₁ P a)ᴴ = axisOutcome i₀ i₁ P a := by
  unfold axisOutcome
  split_ifs
  · exact hP.hermitian
  · exact hP.complement.hermitian
  · exact Matrix.conjTranspose_zero

omit [DecidableEq o] in
private theorem sector_gram (hN : IsSector V N) (p q : Matrix (Fin 2) (Fin 2) ℂ) (a : o) :
    (V * p * Vᴴ + N a)ᴴ * (V * q * Vᴴ + N a) = V * (pᴴ * q) * Vᴴ + (N a)ᴴ * N a := by
  have h1 : (N a)ᴴ * V = 0 := by
    have h := congrArg Matrix.conjTranspose (hN.range_zero a)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using h
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
    hN.range_zero, Matrix.mul_zero]
  rw [← Matrix.mul_assoc (N a)ᴴ V, h1, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc Vᴴ V,
    hN.isometry, Matrix.one_mul, add_zero]

/-- The sector readout is a normalized measurement. -/
theorem sectorReadout_normalized (hN : IsSector V N) (hi : i₀ ≠ i₁) (hP : IsAxisProjector P) :
    ∑ a, (sectorReadout V N i₀ i₁ P a)ᴴ * sectorReadout V N i₀ i₁ P a = 1 := by
  simp only [sectorReadout, sector_gram hN, Finset.sum_add_distrib]
  rw [sum_axis (P := P) (Q := P) hi (fun p q => V * (pᴴ * q) * Vᴴ) (by simp),
    hP.hermitian.eq, hP.complement.hermitian.eq, hP.idempotent, hP.complement.idempotent,
    ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one, hN.complete]

private theorem sectorReadout_overlap (hN : IsSector V N) (hi : i₀ ≠ i₁)
    (hP : IsAxisProjector P) (hQ : IsAxisProjector Q) {α : ℝ}
    (h : (P * Q).trace = ((Real.cos α ^ 2 : ℝ) : ℂ)) :
    ((∑ a, ((sectorReadout V N i₀ i₁ P a)ᴴ * sectorReadout V N i₀ i₁ Q a +
      (sectorReadout V N i₀ i₁ Q a)ᴴ * sectorReadout V N i₀ i₁ P a)) -
        ((2 * Real.cos α ^ 2 : ℝ) : ℂ) • 1).PosSemidef := by
  have hM : (∑ a, ((sectorReadout V N i₀ i₁ P a)ᴴ * sectorReadout V N i₀ i₁ Q a +
      (sectorReadout V N i₀ i₁ Q a)ᴴ * sectorReadout V N i₀ i₁ P a)) =
      ((2 * Real.cos α ^ 2 : ℝ) : ℂ) • (V * Vᴴ) + (2 : ℂ) • ∑ a, (N a)ᴴ * N a := by
    simp only [sectorReadout, sector_gram hN, Finset.sum_add_distrib]
    rw [sum_axis (P := P) (Q := Q) hi (fun p q => V * (pᴴ * q) * Vᴴ) (by simp),
      sum_axis (P := Q) (Q := P) hi (fun p q => V * (pᴴ * q) * Vᴴ) (by simp),
      hP.hermitian.eq, hP.complement.hermitian.eq, hQ.hermitian.eq, hQ.complement.hermitian.eq]
    have he : P * Q + (1 - P) * (1 - Q) + (Q * P + (1 - Q) * (1 - P)) =
        ((2 * Real.cos α ^ 2 : ℝ) : ℂ) • 1 := by
      have h1 : P * Q + (1 - P) * (1 - Q) + (Q * P + (1 - Q) * (1 - P)) =
          (2 : ℂ) • (P * Q + Q * P) + (2 : ℂ) • (1 - P - Q) := by
        rw [two_smul, two_smul]
        noncomm_ring
      rw [h1, hP.anticomm hQ h, Real.sin_sq]
      push_cast
      module
    have hv : V * (P * Q) * Vᴴ + V * ((1 - P) * (1 - Q)) * Vᴴ +
        (V * (Q * P) * Vᴴ + V * ((1 - Q) * (1 - P)) * Vᴴ) =
        ((2 * Real.cos α ^ 2 : ℝ) : ℂ) • (V * Vᴴ) := by
      rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add,
        ← Matrix.mul_add, ← Matrix.mul_add, he, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [← hv, two_smul]
    abel
  have hp : (∑ a, (N a)ᴴ * N a).PosSemidef :=
    Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_conjTranspose_mul_self (N a)
  have hc : (0 : ℂ) ≤ ((2 * Real.sin α ^ 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by positivity)
  convert hp.smul hc using 1
  rw [hM]
  rw [← hN.complete, Real.sin_sq]
  push_cast
  module

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- **Upper bound.** Two measurements that read axes at Bloch angle `2α` in a two-dimensional
sector and agree outside it have branch states within `2 √(1 - cos⁴ α)` of each other, for every
input and every finite reference. -/
theorem branchError_le (hN : IsSector V N) (hi : i₀ ≠ i₁) (hP : IsAxisProjector P)
    (hQ : IsAxisProjector Q) {α : ℝ} (h : (P * Q).trace = ((Real.cos α ^ 2 : ℝ) : ℂ))
    {Y : Matrix (m × ν) (m × ν) ℂ} (hY : Y.PosSemidef) :
    branchError (sectorReadout V N i₀ i₁ P) (sectorReadout V N i₀ i₁ Q) Y ≤
      misalignedError α * Y.trace.re := by
  have hb := branchError_le_of_overlap (sq_nonneg (Real.cos α))
    (sectorReadout_normalized hN hi hP) (sectorReadout_normalized hN hi hQ)
    (sectorReadout_overlap hN hi hP hQ h) hY
  rwa [← pow_mul] at hb

/-- The outcome probabilities alone differ by at most `2 |sin α|`, summed over the outcomes. -/
theorem outcomeError_le (hN : IsSector V N) (hi : i₀ ≠ i₁) (hP : IsAxisProjector P)
    (hQ : IsAxisProjector Q) {α : ℝ} (h : (P * Q).trace = ((Real.cos α ^ 2 : ℝ) : ℂ))
    {Y : Matrix (m × ν) (m × ν) ℂ} (hY : Y.PosSemidef) :
    outcomeError (sectorReadout V N i₀ i₁ P) (sectorReadout V N i₀ i₁ Q) Y ≤
      2 * |Real.sin α| * Y.trace.re := by
  have hp : (∑ a, (N a)ᴴ * N a).PosSemidef :=
    Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_conjTranspose_mul_self (N a)
  have heff {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.IsHermitian)
      (hTT : T * T = ((|Real.sin α| ^ 2 : ℝ) : ℂ) • 1) :
      (((V * T * Vᴴ) ⊗ₖ (1 : Matrix ν ν ℂ)) * Y).trace.re ≤ |Real.sin α| * Y.trace.re := by
    refine lift_effect_trace_le ?_ hY
    have h1 := (smul_one_add_posSemidef hT.neg (abs_nonneg (Real.sin α))
      (by rw [neg_mul_neg, hTT])).mul_mul_conjTranspose_same V
    convert h1.add (hp.smul (Complex.zero_le_real.mpr (abs_nonneg (Real.sin α)))) using 1
    nth_rewrite 1 [← hN.complete]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.neg_mul]
    module
  have hT := hP.hermitian.sub hQ.hermitian
  have hTT := hP.diff_sq hQ h
  have h1 := heff hT hTT
  have h2 := heff hT.neg (by rw [neg_mul_neg, hTT])
  let x : ℝ := (((V * (P - Q) * Vᴴ) ⊗ₖ (1 : Matrix ν ν ℂ)) * Y).trace.re
  have hneg : (((V * -(P - Q) * Vᴴ) ⊗ₖ (1 : Matrix ν ν ℂ)) * Y).trace.re = -x := by
    have he : (V * -(P - Q) * Vᴴ) ⊗ₖ (1 : Matrix ν ν ℂ) =
        -((V * (P - Q) * Vᴴ) ⊗ₖ (1 : Matrix ν ν ℂ)) := by
      rw [Matrix.mul_neg, Matrix.neg_mul]
      ext i j
      simp only [Matrix.kroneckerMap_apply, Matrix.neg_apply, neg_mul]
    rw [he, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  rw [hneg] at h2
  have hx : |x| ≤ |Real.sin α| * Y.trace.re := abs_le.mpr ⟨by linarith, h1⟩
  have hterm (a : o) :
      ((sectorReadout V N i₀ i₁ P a ⊗ₖ (1 : Matrix ν ν ℂ)) * Y *
        (sectorReadout V N i₀ i₁ P a ⊗ₖ (1 : Matrix ν ν ℂ))ᴴ).trace.re -
      ((sectorReadout V N i₀ i₁ Q a ⊗ₖ (1 : Matrix ν ν ℂ)) * Y *
        (sectorReadout V N i₀ i₁ Q a ⊗ₖ (1 : Matrix ν ν ℂ))ᴴ).trace.re =
      (((V * ((axisOutcome i₀ i₁ P a)ᴴ * axisOutcome i₀ i₁ P a -
        (axisOutcome i₀ i₁ Q a)ᴴ * axisOutcome i₀ i₁ Q a) * Vᴴ) ⊗ₖ
          (1 : Matrix ν ν ℂ)) * Y).trace.re := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle (sectorReadout V N i₀ i₁ Q a ⊗ₖ _),
      lift_gram, lift_gram, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul]
    congr 3
    ext i j
    simp only [sectorReadout, sector_gram hN, Matrix.sub_apply, Matrix.kroneckerMap_apply,
      Matrix.add_apply, Matrix.mul_sub, Matrix.sub_mul]
    ring
  unfold outcomeError
  simp_rw [hterm]
  rw [sum_axis (P := P) (Q := Q) hi (fun p q =>
    |(((V * (pᴴ * p - qᴴ * q) * Vᴴ) ⊗ₖ (1 : Matrix ν ν ℂ)) * Y).trace.re|) (by simp),
    hP.hermitian.eq, hP.complement.hermitian.eq, hQ.hermitian.eq, hQ.complement.hermitian.eq,
    hP.idempotent, hQ.idempotent, hP.complement.idempotent, hQ.complement.idempotent,
    show 1 - P - (1 - Q) = -(P - Q) by abel, hneg, abs_neg]
  change |x| + |x| ≤ _
  linarith

/-- Embed a matrix on the first factor next to one basis state of the reference. -/
private def atReference (k : ν) {n : Type*} (W : Matrix m n ℂ) : Matrix (m × ν) n ℂ :=
  Matrix.of fun x j => if x.2 = k then W x.1 j else 0

omit [DecidableEq m] in
private theorem lift_mul_atReference (k : ν) {n : Type*} (A : Matrix m m ℂ) (W : Matrix m n ℂ) :
    (A ⊗ₖ (1 : Matrix ν ν ℂ)) * atReference k W = atReference k (A * W) := by
  ext x j
  by_cases hx : x.2 = k <;>
    simp [atReference, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, hx]

omit [DecidableEq m] in
private theorem atReference_gram (k : ν) {n : Type*} (W : Matrix m n ℂ) :
    (atReference k W)ᴴ * atReference k W = Wᴴ * W := by
  ext i j
  simp [atReference, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply]

omit [Fintype m] [DecidableEq m] [Fintype ν] in
private theorem atReference_conj (k : ν) (W : Matrix m (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    atReference k W * ρ * (atReference k W)ᴴ = (W * ρ * Wᴴ) ⊗ₖ Matrix.single k k (1 : ℂ) := by
  ext ⟨x, x'⟩ ⟨y, y'⟩
  rcases eq_or_ne k x' with rfl | hx <;> rcases eq_or_ne k y' with rfl | hy <;>
    simp [atReference, Matrix.mul_apply, Matrix.conjTranspose_apply, *, Ne.symm]

omit [DecidableEq o] in
private theorem atReference_density (hN : IsSector V N) (k : ν) {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : IsDensityOperator ρ) :
    IsDensityOperator (atReference k V * ρ * (atReference k V)ᴴ) :=
  ⟨hρ.1.mul_mul_conjTranspose_same _, by
    rw [Matrix.trace_mul_cycle, atReference_gram, hN.isometry, Matrix.one_mul, hρ.2]⟩

/-- **The worst state attains both errors.** The state `worstState P Q α` of the sector, next to one
basis state `k` of the reference, is a density operator on which the branch states differ by
`2 √(1 - cos⁴ α)` and the outcome probabilities by `2 |sin α|`. It has no correlation with the
reference. -/
theorem worstState_attains (hN : IsSector V N) (hi : i₀ ≠ i₁) (hP : IsAxisProjector P)
    (hQ : IsAxisProjector Q) {α : ℝ} (h : (P * Q).trace = ((Real.cos α ^ 2 : ℝ) : ℂ))
    (hsin : Real.sin α ≠ 0) (k : ν) :
    IsDensityOperator ((V * worstState P Q α * Vᴴ) ⊗ₖ Matrix.single k k (1 : ℂ)) ∧
      branchError (sectorReadout V N i₀ i₁ P) (sectorReadout V N i₀ i₁ Q)
        ((V * worstState P Q α * Vᴴ) ⊗ₖ Matrix.single k k (1 : ℂ)) = misalignedError α ∧
      outcomeError (sectorReadout V N i₀ i₁ P) (sectorReadout V N i₀ i₁ Q)
        ((V * worstState P Q α * Vᴴ) ⊗ₖ Matrix.single k k (1 : ℂ)) = 2 * |Real.sin α| := by
  have hs := abs_pos.mpr hsin
  rw [← atReference_conj]
  set W : Matrix (m × ν) (Fin 2) ℂ := atReference k V with hWdef
  have hW : Wᴴ * W = 1 := (atReference_gram k V).trans hN.isometry
  obtain ⟨hρ, r1, r2, r3, r4⟩ := worstState_spec hP hQ h hs
  set ρ := worstState P Q α
  have hdens : IsDensityOperator (W * ρ * Wᴴ) := atReference_density hN k hρ
  have hbranch {R : Matrix (Fin 2) (Fin 2) ℂ} (hR : IsAxisProjector R) (a : o) :
      (sectorReadout V N i₀ i₁ R a ⊗ₖ (1 : Matrix ν ν ℂ)) * (W * ρ * Wᴴ) *
        (sectorReadout V N i₀ i₁ R a ⊗ₖ (1 : Matrix ν ν ℂ))ᴴ =
      W * (axisOutcome i₀ i₁ R a * ρ * axisOutcome i₀ i₁ R a) * Wᴴ := by
    have hKW : (sectorReadout V N i₀ i₁ R a ⊗ₖ (1 : Matrix ν ν ℂ)) * W =
        W * axisOutcome i₀ i₁ R a := by
      have hV : sectorReadout V N i₀ i₁ R a * V = V * axisOutcome i₀ i₁ R a := by
        rw [sectorReadout, Matrix.add_mul, hN.support_zero, add_zero, Matrix.mul_assoc,
          hN.isometry, Matrix.mul_one]
      have ha : atReference k (V * axisOutcome i₀ i₁ R a) =
          atReference k V * axisOutcome i₀ i₁ R a := by
        ext x j
        by_cases hx : x.2 = k <;> simp [atReference, Matrix.mul_apply, hx]
      rw [hWdef, lift_mul_atReference, hV, ha]
    have hKW' := congrArg Matrix.conjTranspose hKW
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, axisOutcome_adjoint hR] at hKW'
    calc
      _ = ((sectorReadout V N i₀ i₁ R a ⊗ₖ (1 : Matrix ν ν ℂ)) * W) * ρ *
          (Wᴴ * (sectorReadout V N i₀ i₁ R a ⊗ₖ (1 : Matrix ν ν ℂ))ᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hKW, hKW']
        simp only [Matrix.mul_assoc]
  refine ⟨hdens, le_antisymm ?_ ?_, ?_⟩
  · have hb := branchError_le (ν := ν) hN hi hP hQ h hdens.1
    rwa [hdens.2, Complex.one_re, mul_one] at hb
  · unfold branchError
    simp_rw [hbranch hP, hbranch hQ, ← Matrix.sub_mul, ← Matrix.mul_sub,
      traceNorm_isometry_conj hW]
    rw [sum_axis (P := P) (Q := Q) hi (fun p q => traceNorm (p * ρ * p - q * ρ * q)) (by
      simp [traceNorm_posSemidef Matrix.PosSemidef.zero]), r1, r2, r3, r4]
    have b1 := branch_norm_ge hP hQ h hs
    have b2 := branch_norm_ge hQ.complement hP.complement
      ((hQ.complement_overlap hP).trans ((Matrix.trace_mul_comm Q P).trans h)) hs
    rw [← traceNorm_neg, neg_sub] at b2
    linarith
  · have ht (Z : Matrix (Fin 2) (Fin 2) ℂ) : (W * Z * Wᴴ).trace = Z.trace := by
      rw [Matrix.trace_mul_cycle, hW, Matrix.one_mul]
    unfold outcomeError
    simp_rw [hbranch hP, hbranch hQ, ht]
    rw [sum_axis (P := P) (Q := Q) hi
      (fun p q => |(p * ρ * p).trace.re - (q * ρ * q).trace.re|) (by simp), r1, r2, r3, r4]
    simp only [Matrix.trace_smul, hP.trace_one, hQ.trace_one, hP.complement.trace_one,
      hQ.complement.trace_one, smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [show (1 + |Real.sin α|) / 2 - (1 - |Real.sin α|) / 2 = |Real.sin α| by ring,
      show (1 - |Real.sin α|) / 2 - (1 + |Real.sin α|) / 2 = -|Real.sin α| by ring, abs_neg,
      abs_abs]
    ring

/-- **Attainment.** One input attains both the exact branch-state error and the exact outcome
error, for every angle. For `sin α ≠ 0` it is the state of `worstState_attains`, and for
`sin α = 0` both errors vanish on every input. -/
theorem exists_attains [Nonempty ν] (hN : IsSector V N) (hi : i₀ ≠ i₁) (hP : IsAxisProjector P)
    (hQ : IsAxisProjector Q) {α : ℝ} (h : (P * Q).trace = ((Real.cos α ^ 2 : ℝ) : ℂ)) :
    ∃ Y : Matrix (m × ν) (m × ν) ℂ, IsDensityOperator Y ∧
      branchError (sectorReadout V N i₀ i₁ P) (sectorReadout V N i₀ i₁ Q) Y =
        misalignedError α ∧
      outcomeError (sectorReadout V N i₀ i₁ P) (sectorReadout V N i₀ i₁ Q) Y =
        2 * |Real.sin α| := by
  obtain ⟨k⟩ := ‹Nonempty ν›
  by_cases hsin : Real.sin α = 0
  · have h0 : |Real.sin α| = 0 := abs_eq_zero.mpr hsin
    have hρ : IsDensityOperator P := by
      refine ⟨?_, hP.trace_one⟩
      have hp := Matrix.posSemidef_conjTranspose_mul_self P
      rwa [hP.hermitian.eq, hP.idempotent] at hp
    have hY := atReference_density hN k hρ
    have he : misalignedError α = 0 := by rw [misalignedError_eq, h0]; ring
    have h1 := branchError_le (ν := ν) hN hi hP hQ h hY.1
    have h2 := outcomeError_le (ν := ν) hN hi hP hQ h hY.1
    rw [he, zero_mul] at h1
    rw [h0, mul_zero, zero_mul] at h2
    exact ⟨_, hY,
      (le_antisymm h1 (Finset.sum_nonneg fun _ _ => traceNorm_nonneg _)).trans he.symm,
      (le_antisymm h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans
        (by rw [h0, mul_zero])⟩
  · exact ⟨_, worstState_attains hN hi hP hQ h hsin k⟩

/-- **The exact error.** Over all states of the system and any nonempty finite reference, the
largest summed trace-norm distance between the branch states is `2 √(1 - cos⁴ α)`. -/
theorem branchError_isGreatest [Nonempty ν] (hN : IsSector V N) (hi : i₀ ≠ i₁)
    (hP : IsAxisProjector P) (hQ : IsAxisProjector Q) {α : ℝ}
    (h : (P * Q).trace = ((Real.cos α ^ 2 : ℝ) : ℂ)) :
    IsGreatest {e : ℝ | ∃ Y : Matrix (m × ν) (m × ν) ℂ, IsDensityOperator Y ∧
      branchError (sectorReadout V N i₀ i₁ P) (sectorReadout V N i₀ i₁ Q) Y = e}
      (misalignedError α) := by
  obtain ⟨Y, hY, h1, -⟩ := exists_attains (ν := ν) hN hi hP hQ h
  refine ⟨⟨Y, hY, h1⟩, ?_⟩
  rintro _ ⟨Z, hZ, rfl⟩
  have hb := branchError_le hN hi hP hQ h hZ.1
  rwa [hZ.2, Complex.one_re, mul_one] at hb

/-- The largest summed distance between the outcome probabilities is `2 |sin α|`. -/
theorem outcomeError_isGreatest [Nonempty ν] (hN : IsSector V N) (hi : i₀ ≠ i₁)
    (hP : IsAxisProjector P) (hQ : IsAxisProjector Q) {α : ℝ}
    (h : (P * Q).trace = ((Real.cos α ^ 2 : ℝ) : ℂ)) :
    IsGreatest {e : ℝ | ∃ Y : Matrix (m × ν) (m × ν) ℂ, IsDensityOperator Y ∧
      outcomeError (sectorReadout V N i₀ i₁ P) (sectorReadout V N i₀ i₁ Q) Y = e}
      (2 * |Real.sin α|) := by
  obtain ⟨Y, hY, -, h1⟩ := exists_attains (ν := ν) hN hi hP hQ h
  refine ⟨⟨Y, hY, h1⟩, ?_⟩
  rintro _ ⟨Z, hZ, rfl⟩
  have hb := outcomeError_le hN hi hP hQ h hZ.1
  rwa [hZ.2, Complex.one_re, mul_one] at hb

/-- **A misaligned parity check.** A two-outcome check reads the Bloch axis `n` instead of `n'`
in the two-dimensional code space embedded by `V`, and both checks act by the same operators `N`
outside the code space. If the axes are at Bloch angle `2α`, the worst-case error of the states
after the check is `2 √(1 - cos⁴ α)`. -/
theorem parityCheck_branchError_isGreatest [Nonempty ν] {N : Fin 2 → Matrix m m ℂ}
    (hN : IsSector V N) {n n' : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hn' : n' ⬝ᵥ n' = 1) {α : ℝ}
    (h : n ⬝ᵥ n' = Real.cos (2 * α)) :
    IsGreatest {e : ℝ | ∃ Y : Matrix (m × ν) (m × ν) ℂ, IsDensityOperator Y ∧
      branchError (sectorReadout V N 0 1 (blochProjector n))
        (sectorReadout V N 0 1 (blochProjector n')) Y = e} (misalignedError α) :=
  branchError_isGreatest hN (by decide) (blochProjector_isAxis hn) (blochProjector_isAxis hn')
    (blochProjector_overlap h)

/-- **The outcomes of a misaligned parity check.** In the setting of
`parityCheck_branchError_isGreatest` the worst-case error of the outcome probabilities is
`2 |sin α|`. -/
theorem parityCheck_outcomeError_isGreatest [Nonempty ν] {N : Fin 2 → Matrix m m ℂ}
    (hN : IsSector V N) {n n' : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hn' : n' ⬝ᵥ n' = 1) {α : ℝ}
    (h : n ⬝ᵥ n' = Real.cos (2 * α)) :
    IsGreatest {e : ℝ | ∃ Y : Matrix (m × ν) (m × ν) ℂ, IsDensityOperator Y ∧
      outcomeError (sectorReadout V N 0 1 (blochProjector n))
        (sectorReadout V N 0 1 (blochProjector n')) Y = e} (2 * |Real.sin α|) :=
  outcomeError_isGreatest hN (by decide) (blochProjector_isAxis hn) (blochProjector_isAxis hn')
    (blochProjector_overlap h)

/-- The code space of the two-qubit repetition code: `|0⟩ ↦ |00⟩` and `|1⟩ ↦ |11⟩`. -/
def repetitionEmbedding : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun x j => if x = (j, j) then 1 else 0

/-- Outside the code space, on the span of `|01⟩` and `|10⟩`, the check always gives the outcome
`0` and does not change the state. -/
def repetitionComplement (a : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if a = 0 then Matrix.diagonal fun x => if x.1 = x.2 then 0 else 1 else 0

/-- The code space of the two-qubit repetition code is a sector in the sense of `IsSector`, with a
complement that is not zero. -/
theorem repetition_isSector : IsSector repetitionEmbedding repetitionComplement where
  isometry := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [repetitionEmbedding, Matrix.mul_apply]
  range_zero a := by
    ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      simp [repetitionEmbedding, repetitionComplement, Matrix.mul_apply, Matrix.diagonal_apply]
  support_zero a := by
    ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      simp [repetitionEmbedding, repetitionComplement, Matrix.mul_apply, Matrix.diagonal_apply]
  complete := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [repetitionEmbedding, repetitionComplement, Matrix.mul_apply]

private theorem tilted_axis (α : ℝ) :
    (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 ∧
      (![Real.sin (2 * α), 0, Real.cos (2 * α)] : Fin 3 → ℝ) ⬝ᵥ
        ![Real.sin (2 * α), 0, Real.cos (2 * α)] = 1 ∧
      (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![Real.sin (2 * α), 0, Real.cos (2 * α)] =
        Real.cos (2 * α) := by
  refine ⟨by simp [dotProduct, Fin.sum_univ_three], ?_,
    by simp [dotProduct, Fin.sum_univ_three]⟩
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination Real.sin_sq_add_cos_sq (2 * α)

/-- **A misaligned check on two qubits, for every angle.** In the code space of the two-qubit
repetition code the check reads the axis `z`, or by mistake the axis tilted by `2α` in the `x`-`z`
plane. The exact errors of the states and of the outcome probabilities are `2 √(1 - cos⁴ α)` and
`2 |sin α|`, for every nonempty finite reference. -/
theorem repetition_error_isGreatest [Nonempty ν] (α : ℝ) :
    IsGreatest {e : ℝ | ∃ Y : Matrix ((Fin 2 × Fin 2) × ν) ((Fin 2 × Fin 2) × ν) ℂ,
      IsDensityOperator Y ∧
      branchError (sectorReadout repetitionEmbedding repetitionComplement 0 1
        (blochProjector ![0, 0, 1])) (sectorReadout repetitionEmbedding repetitionComplement 0 1
          (blochProjector ![Real.sin (2 * α), 0, Real.cos (2 * α)])) Y = e}
      (misalignedError α) ∧
    IsGreatest {e : ℝ | ∃ Y : Matrix ((Fin 2 × Fin 2) × ν) ((Fin 2 × Fin 2) × ν) ℂ,
      IsDensityOperator Y ∧
      outcomeError (sectorReadout repetitionEmbedding repetitionComplement 0 1
        (blochProjector ![0, 0, 1])) (sectorReadout repetitionEmbedding repetitionComplement 0 1
          (blochProjector ![Real.sin (2 * α), 0, Real.cos (2 * α)])) Y = e}
      (2 * |Real.sin α|) :=
  have ⟨h1, h2, h3⟩ := tilted_axis α
  ⟨parityCheck_branchError_isGreatest repetition_isSector h1 h2 h3,
    parityCheck_outcomeError_isGreatest repetition_isSector h1 h2 h3⟩

/-- A qubit without a complement is a sector of itself. -/
theorem qubit_isSector :
    IsSector (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ : Fin 2 => (0 : Matrix (Fin 2) (Fin 2) ℂ)) where
  isometry := by simp
  range_zero := by simp
  support_zero := by simp
  complete := by simp

/-- A concrete case for every angle: a qubit measured along `z` and along the axis tilted by
`2α` in the `x`-`z` plane, with no reference beyond the trivial one. -/
theorem qubit_branchError_isGreatest (α : ℝ) :
    IsGreatest {e : ℝ | ∃ Y : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ, IsDensityOperator Y ∧
      branchError (sectorReadout 1 (fun _ => 0) 0 1 (blochProjector ![0, 0, 1]))
        (sectorReadout 1 (fun _ => 0) (0 : Fin 2) 1
          (blochProjector ![Real.sin (2 * α), 0, Real.cos (2 * α)])) Y = e}
      (misalignedError α) :=
  parityCheck_branchError_isGreatest qubit_isSector (tilted_axis α).1 (tilted_axis α).2.1
    (tilted_axis α).2.2

end Sector

end SKEFTHawking.QuantumNetwork.MisalignedMeasurement
