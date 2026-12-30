import SKEFTHawking.FKLW.FibSU2Rep
import SKEFTHawking.FibonacciBraiding
import SKEFTHawking.FibonacciMTC
import SKEFTHawking.SelfDualModularData

/-!
# Fibonacci symbol data for the two braid generators

The basis of three τ with total charge τ is indexed by the intermediate charge
of the left pair, vacuum first. We evaluate the cyclotomic braiding data in ℂ
and compare the isotopy basis with the symmetric basis of `FibSU2Rep`.
The pentagon uses the nine labels of `FibonacciMTC.fib_pentagon`. Its proof
checks the original table directly by kernel reduction. These are equations
on symbols, without a construction of a braided category.
-/

noncomputable section

namespace SKEFTHawking.FKLW.FibSymbolGauge

open FibonacciMTC FibonacciBraiding QCyc5

/-! ## Evaluation at the fifth root of the chosen chirality -/

private def z : ℂ := R1_C ^ 2

private theorem z_cube : z ^ 3 = R1_C := by
  unfold z
  linear_combination R1_C * R1_C_pow_5

private theorem z_four : z ^ 4 = R1_C ^ 3 := by
  unfold z
  linear_combination R1_C ^ 3 * R1_C_pow_5

private theorem z_trace : z + z ^ 4 = φInv_C := by
  rw [z_four, z, R1_C_sq_add_cube_eq_φInv, φInv_C]
  push_cast
  rfl

private theorem z_relation : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
  have hz : z ≠ 1 := by
    intro h
    have hq := φInv_C_sq_add_self
    rw [← z_trace, h] at hq
    norm_num at hq
  apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
  have h5 : z ^ 5 = 1 := by rw [z, ← pow_mul, Nat.mul_comm, pow_mul, R1_C_pow_5, one_pow]
  linear_combination h5

private def eval (x : QCyc5) : ℂ := x.c0 + x.c1 * z + x.c2 * z ^ 2 + x.c3 * z ^ 3

section

attribute [local simp]
  mul_c0 mul_c1 mul_c2 mul_c3
  powerTable_0_0 powerTable_0_1 powerTable_0_2 powerTable_0_3
  powerTable_1_0 powerTable_1_1 powerTable_1_2 powerTable_1_3
  powerTable_2_0 powerTable_2_1 powerTable_2_2 powerTable_2_3
  powerTable_3_0 powerTable_3_1 powerTable_3_2 powerTable_3_3
  powerTable_4_0 powerTable_4_1 powerTable_4_2 powerTable_4_3
  powerTable_5_0 powerTable_5_1 powerTable_5_2 powerTable_5_3
  powerTable_6_0 powerTable_6_1 powerTable_6_2 powerTable_6_3

private theorem eval_mul (x y : QCyc5) : eval (x * y) = eval x * eval y := by
  unfold eval
  simp [PolyQuotQ.mulReduce_coeffs, QCyc5.toPoly, Fin.sum_univ_four]
  linear_combination
    -(x.c1 * (y.c3 : ℂ) + x.c2 * (y.c2 : ℂ) + x.c3 * (y.c1 : ℂ) +
      (z - 1) * (x.c2 * (y.c3 : ℂ) + x.c3 * (y.c2 : ℂ) +
        z * x.c3 * y.c3)) * z_relation

end

/-- Evaluation of the cubic representatives at ζ = exp(2πi/5). -/
def cyclotomic : QCyc5 →+* ℂ where
  toFun := eval
  map_zero' := by simp [eval]
  map_one' := by simp [eval]
  map_add' x y := by simp [eval]; ring
  map_mul' := eval_mul

theorem map_zeta : cyclotomic zeta = Complex.exp (2 * Real.pi * Complex.I / 5) := by
  change eval zeta = _
  simp [eval, zeta, z, R1_C, ← Complex.exp_natCast_mul]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-1, ?_⟩
  push_cast
  ring

theorem map_R1 : cyclotomic R1 = R1_C := by
  change eval R1 = _
  simp [eval, R1, z_cube]

theorem map_Rtau : cyclotomic Rtau = Rtau_C := by
  change eval Rtau = _
  simp [eval, Rtau, Rtau_C_eq_neg_R1_C_pow_3]
  linear_combination z_relation - z_four

theorem map_phi_inv : cyclotomic phi_inv = φInv_C := by
  change eval phi_inv = _
  simp [eval, phi_inv]
  linear_combination z_trace - z_relation

theorem map_R1_inv : cyclotomic R1_inv = R1_C⁻¹ := by
  have h := congrArg cyclotomic R1_mul_R1_inv
  rw [map_mul, map_R1, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem map_Rtau_inv : cyclotomic Rtau_inv = Rtau_C⁻¹ := by
  have h := congrArg cyclotomic Rtau_mul_Rtau_inv
  rw [map_mul, map_Rtau, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

/-- The modular-data twist agrees with the inverse vacuum-channel phase. -/
theorem twist_eq : fibTheta 1 = R1_C⁻¹ := by
  rw [fibTheta_one, R1_C, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-! ## The pentagon in the isotopy gauge -/

/-- The original nine-label equation, checked by kernel reduction. -/
theorem fib_pentagon_kernel :
    ∀ (a b c d e f g k l : Fin 2),
      fibF a b c g f 0 * fibF a 0 d e g k * fibF b c d k 0 l +
      fibF a b c g f 1 * fibF a 1 d e g k * fibF b c d k 1 l =
      fibF f c d e g l * fibF a b l e f k := by decide +kernel

/-- Evaluate the real subfield using the positive root √5 = 1 + 2/φ. -/
def realEmbedding (x : QSqrt5) : ℂ := x.a + x.b * (1 + 2 * φInv_C)

private theorem real_add (x y : QSqrt5) :
    realEmbedding (x + y) = realEmbedding x + realEmbedding y := by
  change realEmbedding ⟨x.a + y.a, x.b + y.b⟩ = _
  simp [realEmbedding]
  ring

private theorem real_mul (x y : QSqrt5) :
    realEmbedding (x * y) = realEmbedding x * realEmbedding y := by
  have h : x * y = QSqrt5.ofPoly
      (PolyQuotQ.mulReduce 2 QSqrt5.reduction x.toPoly y.toPoly) := rfl
  rw [h]
  simp [realEmbedding, QSqrt5.ofPoly, PolyQuotQ.mulReduce_coeffs, QSqrt5.toPoly,
    Fin.sum_univ_two,
    show ((PolyQuotQ.buildPowerTable QSqrt5.reduction)[0]!)[0]! = (1 : ℚ) by decide +kernel,
    show ((PolyQuotQ.buildPowerTable QSqrt5.reduction)[0]!)[1]! = (0 : ℚ) by decide +kernel,
    show ((PolyQuotQ.buildPowerTable QSqrt5.reduction)[1]!)[0]! = (0 : ℚ) by decide +kernel,
    show ((PolyQuotQ.buildPowerTable QSqrt5.reduction)[1]!)[1]! = (1 : ℚ) by decide +kernel,
    show ((PolyQuotQ.buildPowerTable QSqrt5.reduction)[2]!)[0]! = (5 : ℚ) by decide +kernel,
    show ((PolyQuotQ.buildPowerTable QSqrt5.reduction)[2]!)[1]! = (0 : ℚ) by decide +kernel]
  linear_combination -(4 * (x.b : ℂ) * y.b) * φInv_C_sq_add_self

/-- Both paths through the associators, with the same indices as `fibF`. -/
def Pentagon (A : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : Prop :=
  ∀ a b c d e f g k l,
    A a b c g f 0 * A a 0 d e g k * A b c d k 0 l +
    A a b c g f 1 * A a 1 d e g k * A b c d k 1 l =
    A f c d e g l * A a b l e f k

/-- The complex image of the entire isotopy table, including inadmissible zeros. -/
def isotopy (a b c d e f : Fin 2) : ℂ := realEmbedding (fibF a b c d e f)

theorem isotopy_pentagon : Pentagon isotopy := by
  intro a b c d e f g k l
  have h := congrArg realEmbedding (fib_pentagon_kernel a b c d e f g k l)
  simpa only [real_add, real_mul, isotopy] using h

/-! ## Vertex gauge and its action on both paths -/

/-- Rescale only the ττ → vacuum vertex. -/
def vertex (a b c : Fin 2) : ℂ :=
  if a = 1 ∧ b = 1 ∧ c = 0 then φInvSqrt_C⁻¹ else 1

private theorem nonzero : φInvSqrt_C ≠ 0 := by
  intro h
  have hq := φInv_C_sq_add_self
  rw [← φInvSqrt_C_sq, h] at hq
  norm_num at hq

private theorem vertex_ne (a b c : Fin 2) : vertex a b c ≠ 0 := by
  unfold vertex
  split <;> simp [nonzero]

/-- Ratio of the two fusion-tree scalings, left over right. -/
def symmetric (a b c d e f : Fin 2) : ℂ :=
  vertex a b e * vertex e c d / (vertex b c f * vertex a f d) * isotopy a b c d e f

theorem symmetric_pentagon : Pentagon symmetric := by
  intro a b c d e f g k l
  have h := isotopy_pentagon a b c d e f g k l
  unfold symmetric
  field_simp [vertex_ne]
  exact h

/-! ## Three τ with total charge τ -/

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- The isotopy block from the cyclotomic hexagon calculations. -/
def Fiso : Mat := !![cyclotomic F00, cyclotomic F01; cyclotomic F10, cyclotomic F11]

private theorem Fiso_entries : Fiso = !![φInv_C, φInv_C; 1, -φInv_C] := by
  simp [Fiso, F00, F01, F10, F11_eq, map_phi_inv]

/-- Both exact coefficient systems give the same isotopy block. -/
theorem isotopy_block : Matrix.of (isotopy 1 1 1 1) = Fiso := by
  rw [Fiso_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [isotopy, fibF, realEmbedding, QSqrt5.phi_inv, QSqrt5.neg_phi_inv,
      show (1 : QSqrt5).a = 1 by rfl, show (1 : QSqrt5).b = 0 by rfl] <;> ring

/-- The symmetric block is exactly the associator used for the density theorem. -/
theorem symmetric_block : Matrix.of (symmetric 1 1 1 1) = F_C := by
  have h (i j : Fin 2) : isotopy 1 1 1 1 i j = Fiso i j := congrFun (congrFun isotopy_block i) j
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetric, h, Fiso_entries, vertex, F_C, nonzero, ← φInvSqrt_C_sq]
  field_simp [nonzero]

/-- Three τ with total charge vacuum have just one admissible intermediate pair. -/
theorem symmetric_vacuum : symmetric 1 1 1 0 1 1 = 1 := by
  simp [symmetric, vertex, nonzero, isotopy, fibF, fibFusion, realEmbedding,
    show (1 : QSqrt5).a = 1 by rfl, show (1 : QSqrt5).b = 0 by rfl]

/-- The diagonal action of two phases in the intermediate-charge basis. -/
def phases (r s : ℂ) : Mat := !![r, 0; 0, s]

/-- The change of basis diag(1, √φ), from symmetric to isotopy matrices. -/
def D : Mat := phases 1 φInvSqrt_C⁻¹

theorem D_inv : D⁻¹ = phases 1 φInvSqrt_C := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, phases, Matrix.mul_apply, Fin.sum_univ_two, nonzero]

private theorem inv_D : D⁻¹ * D = 1 := by
  rw [D_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, phases, Matrix.mul_apply, Fin.sum_univ_two, nonzero]

private theorem gauge_mul (X Y : Mat) :
    D * (X * Y) * D⁻¹ = D * X * D⁻¹ * (D * Y * D⁻¹) := by
  simp only [mul_assoc, ← mul_assoc D⁻¹ D, inv_D, one_mul]

private theorem gauge_phases (r s : ℂ) : D * phases r s * D⁻¹ = phases r s := by
  rw [D_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, phases, Matrix.mul_apply, Fin.sum_univ_two, nonzero, mul_assoc, mul_left_comm]

theorem gauge_F : D * F_C * D⁻¹ = Fiso := by
  rw [D_inv, Fiso_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [F_C, D, phases, Matrix.mul_apply, Fin.sum_univ_two, nonzero,
      ← φInvSqrt_C_sq, ← sq]
  field_simp [nonzero]

theorem braid_one : σ_Fib_1 = phases (cyclotomic R1) (cyclotomic Rtau) := by
  rw [map_R1, map_Rtau]
  rfl

theorem gauge_braids :
    D * σ_Fib_1 * D⁻¹ = phases (cyclotomic R1) (cyclotomic Rtau) ∧
    D * σ_Fib_2 * D⁻¹ = Fiso * phases (cyclotomic R1) (cyclotomic Rtau) * Fiso := by
  rw [σ_Fib_2, braid_one, gauge_mul, gauge_mul, gauge_phases, gauge_F]
  exact ⟨rfl, rfl⟩

/-- In particular the second braid agrees entrywise with the four
cyclotomic expressions for braiding the right pair. -/
theorem gauge_braid_two_entries :
    D * σ_Fib_2 * D⁻¹ =
      !![cyclotomic sigma2_00, cyclotomic sigma2_01;
         cyclotomic sigma2_10, cyclotomic sigma2_11] := by
  rw [gauge_braids.2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fiso, phases, Matrix.mul_apply, Fin.sum_univ_two,
      sigma2_00, sigma2_01, sigma2_10, sigma2_11]

/-! ## Hexagons in both orientations -/

/-- The total-τ matrix equation and the total-vacuum scalar equation.
The intermediate vacuum in the right-hand matrix product braids trivially. -/
def Hexagon (F : Mat) (r s : ℂ) : Prop :=
  phases r s * F * phases r s = F * phases 1 s * F ∧ s * s = r

private theorem hexagon_transport (r s : ℂ) (h : Hexagon Fiso r s) :
    Hexagon F_C r s := by
  refine ⟨?_, h.2⟩
  have inj (X Y : Mat) (he : D * X * D⁻¹ = D * Y * D⁻¹) : X = Y := by
    have he' := congrArg (fun M => D⁻¹ * M * D) he
    simpa only [← mul_assoc, inv_D, one_mul, mul_assoc (D⁻¹ * D),
      mul_assoc X D⁻¹ D, mul_assoc Y D⁻¹ D, mul_one] using he'
  apply inj
  simp only [gauge_mul, gauge_phases, gauge_F]
  exact h.1

/-- The forward braiding hexagon, including the vacuum sector. -/
theorem hexagon_R : Hexagon F_C R1_C Rtau_C := by
  apply hexagon_transport
  rw [← map_R1, ← map_Rtau]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j
    · simpa [phases, Fiso, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg cyclotomic fib_hexagon_R_00
    · simpa [phases, Fiso, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg cyclotomic fib_hexagon_R_01
    · simpa [phases, Fiso, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg cyclotomic fib_hexagon_R_10
    · simpa [phases, Fiso, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg cyclotomic fib_hexagon_R_11
  · simpa using congrArg cyclotomic fib_hexagon_R_vacuum

/-- The inverse braiding hexagon, including the vacuum sector. -/
theorem hexagon_Rinv : Hexagon F_C R1_C⁻¹ Rtau_C⁻¹ := by
  apply hexagon_transport
  rw [← map_R1_inv, ← map_Rtau_inv]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j
    · simpa [phases, Fiso, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg cyclotomic fib_hexagon_Rinv_00
    · simpa [phases, Fiso, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg cyclotomic fib_hexagon_Rinv_01
    · simpa [phases, Fiso, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg cyclotomic fib_hexagon_Rinv_10
    · simpa [phases, Fiso, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg cyclotomic fib_hexagon_Rinv_11
  · simpa using congrArg cyclotomic fib_hexagon_Rinv_vacuum

/-- The matrices in the braid density theorem use the symmetric Fibonacci
symbols for three τ of total charge τ. The associator extends to a full pentagon
table, and the two braid orientations also obey the vacuum-sector hexagons. -/
theorem symbol_identification :
    Matrix.of (symmetric 1 1 1 1) = F_C ∧ symmetric 1 1 1 0 1 1 = 1 ∧
    Pentagon symmetric ∧ Hexagon F_C R1_C Rtau_C ∧ Hexagon F_C R1_C⁻¹ Rtau_C⁻¹ :=
  ⟨symmetric_block, symmetric_vacuum, symmetric_pentagon, hexagon_R, hexagon_Rinv⟩

end SKEFTHawking.FKLW.FibSymbolGauge
