import SKEFTHawking.QuantumNetwork.DiamondSDPDuality
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Certified two-sided bounds on the diamond distance from exact witnesses

A checker that turns exact witnesses for the diamond-distance semidefinite program into a
kernel-checked enclosure `lower ≤ diamondDist K₁ K₂ ≤ upper`.

All witness data are matrices over the Gaussian integers `GaussianInt` (`ℤ[i]`) together with
natural-number denominators, so the validity of a certificate is a decidable statement about
integer matrices. Nothing is assumed about how the witnesses were found; a numerical solver
followed by rounding is enough, because only feasibility is checked and feasibility alone gives a
bound.

Scope. `diamondDist` is half the diamond norm of the difference, for two channels on the same
`n`-dimensional system (`n ≥ 1`) given with the same number of Kraus operators, with an ancilla
of dimension `n`. The general bounds take trace preservation of the two Kraus families and the
identity `N • (J(Φ₁) − J(Φ₂)) = C` as hypotheses over `ℂ`; they apply whenever the Choi difference
is Gaussian-rational. For Gaussian-rational Kraus operators those hypotheses become integer
identities as well (`diamondDist_ratKraus_mem_Icc`), and then every hypothesis is decidable.

* `PSDCert` is a positive-semidefiniteness certificate `c • M = Bᴴ * diag(d) * B` with `c > 0` and
  `d ≥ 0`; an exact `LDLᴴ` factorization cleared of denominators is one way to produce it, and
  no triangular shape is required. `PSDCert.posSemidef` turns it
  into `Matrix.PosSemidef` of the complex matrix.
* `DualCert` holds a dual point `W / w` and the bound `a / b`. Its validity says
  `W ⪰ 0`, `W / w ⪰ C / N` and `Tr₂ (W / w) ⪯ (a / b) • 1`, where `C / N` is the difference of
  the two Choi matrices. `DualCert.diamondDist_le` gives `diamondDist K₁ K₂ ≤ a / b`.
* `PrimalCert` holds a primal pair `(X / x, S / s)`. Its validity says `X ⪰ 0`, `tr S = s` and
  `X / x ⪯ (S / s) ⊗ 1`; positivity of `S` follows. `PrimalCert.le_diamondDist` gives
  `Re tr(C X) / (N x) ≤ diamondDist K₁ K₂`.
* `diamondDist_mem_Icc_of_certs` combines the two.

The Choi difference enters through one hypothesis, `N • (J(Φ₁) − J(Φ₂)) = C` with `C` over `GaussianInt`.
For channels whose Kraus operators are Gaussian rationals, `ratKraus d K = K / d`, that hypothesis
and the trace-preservation condition are themselves integer identities:
`choiMatrix_krausMap_ratKraus`, `isKrausChannel_ratKraus` and `choiDiff_ratKraus`. A channel with
irrational Kraus operators and a rational Choi matrix is covered by the general form.

The upper bound is weak duality (`diamondDist_le_dual_witness`). The lower bound is the primal
reduction `re_trace_choiDiff_mul_le_diamondDist`. Neither depends on the strong-duality theorem
`diamondDist_eq_choiSDP`.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker

/-! ## Gaussian-integer matrices as complex matrices -/

section Cast

variable {ι κ μ : Type*}

/-- A Gaussian-integer matrix read as a complex matrix, entry by entry. -/
def gaussCast (M : Matrix ι κ GaussianInt) : Matrix ι κ ℂ :=
  M.map GaussianInt.toComplex

@[simp] theorem gaussCast_apply (M : Matrix ι κ GaussianInt) (i : ι) (j : κ) :
    gaussCast M i j = (M i j : ℂ) := rfl

theorem gaussCast_add (M N : Matrix ι κ GaussianInt) : gaussCast (M + N) = gaussCast M + gaussCast N := by
  ext i j; simp

theorem gaussCast_sub (M N : Matrix ι κ GaussianInt) : gaussCast (M - N) = gaussCast M - gaussCast N := by
  ext i j; simp

/-- A natural number as a Gaussian integer, built from the constructor so that the kernel
evaluates it without unfolding a cast. -/
def gaussNat (k : ℕ) : GaussianInt := ⟨(k : ℤ), 0⟩

@[simp] theorem gaussNat_toComplex (k : ℕ) : ((gaussNat k : GaussianInt) : ℂ) = (k : ℂ) := by
  simp [gaussNat, GaussianInt.toComplex_def]

theorem gaussCast_gaussNat_smul (c : ℕ) (M : Matrix ι κ GaussianInt) :
    gaussCast (gaussNat c • M) = (c : ℂ) • gaussCast M := by
  ext i j; simp

theorem gaussCast_mul [Fintype κ] (M : Matrix ι κ GaussianInt) (N : Matrix κ μ GaussianInt) :
    gaussCast (M * N) = gaussCast M * gaussCast N :=
  Matrix.map_mul

theorem gaussCast_conjTranspose (M : Matrix ι κ GaussianInt) : gaussCast Mᴴ = (gaussCast M)ᴴ :=
  Matrix.conjTranspose_map _ fun x => by simp

theorem gaussCast_one [DecidableEq ι] : gaussCast (1 : Matrix ι ι GaussianInt) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem gaussCast_diagonal_natCast [DecidableEq ι] (d : ι → ℕ) :
    gaussCast (diagonal fun i => gaussNat (d i)) = diagonal fun i => ((d i : ℝ) : ℂ) := by
  ext i j; by_cases h : i = j <;> simp [h]

theorem gaussCast_trace [Fintype ι] (M : Matrix ι ι GaussianInt) :
    (gaussCast M).trace = ((M.trace : GaussianInt) : ℂ) := by
  simp [Matrix.trace]

theorem gaussCast_kronecker_one {n : ℕ} (S : Matrix (Fin n) (Fin n) GaussianInt) :
    gaussCast (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) GaussianInt))
      = gaussCast S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases h : x = y <;> simp [Matrix.kroneckerMap_apply, h]

/-- The real part of a Gaussian integer, read in `ℂ`, is its integer real part. -/
theorem gaussInt_toComplex_re (z : GaussianInt) : ((z : ℂ)).re = (z.re : ℝ) := by
  simp

end Cast

/-! ## Exact positive-semidefiniteness certificates -/

/-- An exact certificate that a Gaussian-integer matrix is positive semidefinite: a factor `B`,
nonnegative integer weights `d` and a positive scale `c`, to be checked against
`c • M = Bᴴ * diag(d) * B`. -/
structure PSDCert (ι : Type*) where
  /-- The positive scale clearing denominators. -/
  scale : ℕ
  /-- The factor. -/
  factor : Matrix ι ι GaussianInt
  /-- The nonnegative diagonal weights. -/
  weight : ι → ℕ

namespace PSDCert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The certificate checks against `M`: `0 < c` and `c • M = Bᴴ * diag(d) * B`. -/
def Checks (P : PSDCert ι) (M : Matrix ι ι GaussianInt) : Prop :=
  0 < P.scale ∧
    gaussNat P.scale • M = P.factorᴴ * diagonal (fun i => gaussNat (P.weight i)) * P.factor

instance (P : PSDCert ι) (M : Matrix ι ι GaussianInt) : Decidable (P.Checks M) := by
  unfold Checks; infer_instance

/-- **A checked certificate proves positive semidefiniteness** of the complex matrix. -/
theorem posSemidef {P : PSDCert ι} {M : Matrix ι ι GaussianInt} (h : P.Checks M) :
    (gaussCast M).PosSemidef := by
  obtain ⟨hc, hM⟩ := h
  have hcR : (0 : ℝ) < P.scale := by exact_mod_cast hc
  have hD : (diagonal fun i => ((P.weight i : ℝ) : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => by
      show (0 : ℂ) ≤ ((P.weight i : ℝ) : ℂ)
      exact Complex.zero_le_real.mpr (Nat.cast_nonneg _)
  have hfac : ((gaussCast P.factor)ᴴ * (diagonal fun i => ((P.weight i : ℝ) : ℂ))
      * gaussCast P.factor).PosSemidef := hD.conjTranspose_mul_mul_same _
  have hEq : (P.scale : ℂ) • gaussCast M = (gaussCast P.factor)ᴴ
      * (diagonal fun i => ((P.weight i : ℝ) : ℂ)) * gaussCast P.factor := by
    rw [← gaussCast_gaussNat_smul, hM, gaussCast_mul, gaussCast_mul, gaussCast_conjTranspose,
      gaussCast_diagonal_natCast]
  have hM' : gaussCast M = (((P.scale : ℝ)⁻¹ : ℝ) : ℂ) • ((gaussCast P.factor)ᴴ
      * (diagonal fun i => ((P.weight i : ℝ) : ℂ)) * gaussCast P.factor) := by
    rw [← hEq, smul_smul]
    have : (((P.scale : ℝ)⁻¹ : ℝ) : ℂ) * (P.scale : ℂ) = 1 := by
      rw [show (P.scale : ℂ) = ((P.scale : ℝ) : ℂ) by simp, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hcR.ne', Complex.ofReal_one]
    rw [this, one_smul]
  rw [hM']
  exact hfac.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hcR.le))

end PSDCert

/-- Positive semidefiniteness is unchanged by a positive real factor. -/
theorem posSemidef_of_pos_smul {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} {r : ℝ} (hr : 0 < r)
    (h : ((r : ℂ) • M).PosSemidef) : M.PosSemidef := by
  have hM : M = ((r⁻¹ : ℝ) : ℂ) • ((r : ℂ) • M) := by
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  rw [hM]
  exact h.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hr.le))

/-! ## The partial trace over integer matrices -/

variable {m n : ℕ}

/-- The partial trace over the second factor of a Gaussian-integer matrix. -/
def ptrace2Int (W : Matrix (Fin n × Fin n) (Fin n × Fin n) GaussianInt) : Matrix (Fin n) (Fin n) GaussianInt :=
  fun a b => ∑ x, W (a, x) (b, x)

theorem gaussCast_ptrace2Int (W : Matrix (Fin n × Fin n) (Fin n × Fin n) GaussianInt) :
    gaussCast (ptrace2Int W) = ptrace2 (gaussCast W) := by
  ext a b; simp [ptrace2Int, ptrace2]

/-- A matrix on the doubled index, written as a flat `n² × n²` array in row-major order:
the pair `(i, k)` (input index `i`, output index `k`) is row `i * n + k`. -/
def ofFlat {R : Type*} (A : Matrix (Fin (n * n)) (Fin (n * n)) R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  A.submatrix finProdFinEquiv finProdFinEquiv

open scoped Kronecker in
/-- Tracing the second factor out of `σ ⊗ 1` leaves `n • σ`. -/
theorem ptrace2_kronecker_one (σ : Matrix (Fin n) (Fin n) ℂ) :
    ptrace2 (σ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = ((n : ℝ) : ℂ) • σ := by
  ext a b
  simp [ptrace2, Matrix.kroneckerMap_apply, mul_comm]

/-! ## The dual certificate: an upper bound -/

/-- Exact data for an upper bound on the diamond distance. The dual point is `witness / den`
and the claimed bound is `boundNum / boundDen`. -/
structure DualCert (n : ℕ) where
  /-- Numerator of the dual point `W`. -/
  witness : Matrix (Fin n × Fin n) (Fin n × Fin n) GaussianInt
  /-- Denominator of the dual point. -/
  den : ℕ
  /-- Numerator of the claimed upper bound. -/
  boundNum : ℕ
  /-- Denominator of the claimed upper bound. -/
  boundDen : ℕ
  /-- Certificate for `W ⪰ 0`. -/
  psdWitness : PSDCert (Fin n × Fin n)
  /-- Certificate for `W / den ⪰ C / N`. -/
  psdDominates : PSDCert (Fin n × Fin n)
  /-- Certificate for `Tr₂ (W / den) ⪯ (boundNum / boundDen) • 1`. -/
  psdBound : PSDCert (Fin n)

namespace DualCert

/-- The claimed upper bound, as a rational number. -/
def upper (D : DualCert n) : ℚ := (D.boundNum : ℚ) / D.boundDen

/-- Validity against the scaled Choi difference `C / N`: positive denominators, `W ⪰ 0`,
`N • W − den • C ⪰ 0` and `(boundNum * den) • 1 − boundDen • Tr₂ W ⪰ 0`. Every clause is an
identity between Gaussian-integer matrices or an inequality between naturals. -/
def Valid (D : DualCert n) (N : ℕ) (C : Matrix (Fin n × Fin n) (Fin n × Fin n) GaussianInt) : Prop :=
  0 < D.den ∧ 0 < D.boundDen ∧
    D.psdWitness.Checks D.witness ∧
    D.psdDominates.Checks (gaussNat N • D.witness - gaussNat D.den • C) ∧
    D.psdBound.Checks (gaussNat (D.boundNum * D.den) • (1 : Matrix (Fin n) (Fin n) GaussianInt)
      - gaussNat D.boundDen • ptrace2Int D.witness)

instance (D : DualCert n) (N : ℕ) (C : Matrix (Fin n × Fin n) (Fin n × Fin n) GaussianInt) :
    Decidable (D.Valid N C) := by
  unfold Valid; infer_instance

open scoped Matrix.Norms.L2Operator in
/-- **Certified upper bound.** If `N • (J(Φ₁) − J(Φ₂)) = C` and the dual certificate is valid
against `(N, C)`, then `diamondDist K₁ K₂ ≤ boundNum / boundDen`. Weak duality only. -/
theorem diamondDist_le [NeZero n] {K₁ K₂ : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hK₁ : IsKrausChannel K₁) (hK₂ : IsKrausChannel K₂)
    {N : ℕ} (hN : 0 < N) {C : Matrix (Fin n × Fin n) (Fin n × Fin n) GaussianInt}
    (hC : (N : ℂ) • (choiMatrix (krausMap K₁) - choiMatrix (krausMap K₂)) = gaussCast C)
    {D : DualCert n} (hD : D.Valid N C) :
    diamondDist K₁ K₂ ≤ (D.upper : ℝ) := by
  obtain ⟨hden, hbden, hW, hdom, hbd⟩ := hD
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have hdenR : (0 : ℝ) < D.den := by exact_mod_cast hden
  have hbdenR : (0 : ℝ) < D.boundDen := by exact_mod_cast hbden
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set Wc : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
    (((D.den : ℝ)⁻¹ : ℝ) : ℂ) • gaussCast D.witness with hWc
  have hWpsd : Wc.PosSemidef :=
    (PSDCert.posSemidef hW).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hdenR.le))
  have hdenC : ((D.den : ℝ) : ℂ) * (((D.den : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hdenR.ne', Complex.ofReal_one]
  -- `Wc − (J₁ − J₂) ⪰ 0`
  have hdomC : (Wc - (choiMatrix (krausMap K₁) - choiMatrix (krausMap K₂))).PosSemidef := by
    apply posSemidef_of_pos_smul (mul_pos hNR hdenR)
    have hEq : (((N : ℝ) * (D.den : ℝ) : ℝ) : ℂ)
        • (Wc - (choiMatrix (krausMap K₁) - choiMatrix (krausMap K₂)))
        = gaussCast (gaussNat N • D.witness - gaussNat D.den • C) := by
      rw [gaussCast_sub, gaussCast_gaussNat_smul, gaussCast_gaussNat_smul, ← hC, smul_sub, hWc, smul_smul,
        smul_smul]
      congr 1
      · congr 1
        push_cast
        rw [mul_assoc, show ((D.den : ℂ)) * ((D.den : ℂ))⁻¹ = 1 by
          simpa using hdenC, mul_one]
      · congr 1
        push_cast; ring
    rw [hEq]
    exact (PSDCert.posSemidef hdom)
  have hub := diamondDist_le_dual_witness hK₁ hK₂ hWpsd hdomC
  -- `‖Tr₂ Wc‖ ≤ boundNum / boundDen`
  have hupper : (D.upper : ℝ) = (D.boundNum : ℝ) / D.boundDen := by
    simp [upper]
  have hu0 : (0 : ℝ) ≤ (D.boundNum : ℝ) / D.boundDen := by positivity
  have hnorm : ‖ptrace2 Wc‖ ≤ (D.boundNum : ℝ) / D.boundDen := by
    apply l2opNorm_le_of_loewner hu0 (ptrace2_posSemidef hWpsd)
    apply posSemidef_of_pos_smul (mul_pos hbdenR hdenR)
    have hEq : (((D.boundDen : ℝ) * (D.den : ℝ) : ℝ) : ℂ)
        • ((((D.boundNum : ℝ) / D.boundDen : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
          - ptrace2 Wc)
        = gaussCast (gaussNat (D.boundNum * D.den) • (1 : Matrix (Fin n) (Fin n) GaussianInt)
          - gaussNat D.boundDen • ptrace2Int D.witness) := by
      rw [gaussCast_sub, gaussCast_gaussNat_smul, gaussCast_gaussNat_smul, gaussCast_one, gaussCast_ptrace2Int,
        hWc, ptrace2_smul, smul_sub, smul_smul, smul_smul]
      congr 1
      · congr 1
        push_cast
        field_simp
      · congr 1
        push_cast
        rw [mul_assoc, show ((D.den : ℂ)) * ((D.den : ℂ))⁻¹ = 1 by
          simpa using hdenC, mul_one]
    rw [hEq]
    exact (PSDCert.posSemidef hbd)
  rw [hupper]
  exact hub.trans hnorm

end DualCert

/-! ## The primal certificate: a lower bound -/

/-- Exact data for a lower bound on the diamond distance. The primal pair is
`(point / pointDen, state / stateDen)`. -/
structure PrimalCert (n : ℕ) where
  /-- Numerator of the primal operator `X`. -/
  point : Matrix (Fin n × Fin n) (Fin n × Fin n) GaussianInt
  /-- Denominator of `X`. -/
  pointDen : ℕ
  /-- Numerator of the state `σ`. -/
  state : Matrix (Fin n) (Fin n) GaussianInt
  /-- Denominator of `σ`; validity requires it to equal the trace of the numerator. -/
  stateDen : ℕ
  /-- Certificate for `X ⪰ 0`. -/
  psdPoint : PSDCert (Fin n × Fin n)
  /-- Certificate for `X / pointDen ⪯ (σ / stateDen) ⊗ 1`. -/
  psdSlack : PSDCert (Fin n × Fin n)

namespace PrimalCert

/-- Validity: positive denominators, `tr S = stateDen`, `X ⪰ 0` and
`pointDen • (S ⊗ 1) − stateDen • X ⪰ 0`. Every clause is decidable integer arithmetic.
Positivity of `S` is not a clause: it follows from the other two by a partial trace. -/
def Valid (P : PrimalCert n) : Prop :=
  0 < P.pointDen ∧ 0 < P.stateDen ∧ P.state.trace = gaussNat P.stateDen ∧
    P.psdPoint.Checks P.point ∧
    P.psdSlack.Checks (gaussNat P.pointDen • (P.state ⊗ₖ (1 : Matrix (Fin n) (Fin n) GaussianInt))
      - gaussNat P.stateDen • P.point)

instance (P : PrimalCert n) : Decidable P.Valid := by
  unfold Valid; infer_instance

/-- The lower bound the certificate proves against the scaled Choi difference `C / N`:
`Re tr(C X) / (N * pointDen)`, a rational number computed from integers. -/
def lower (P : PrimalCert n) (N : ℕ) (C : Matrix (Fin n × Fin n) (Fin n × Fin n) GaussianInt) : ℚ :=
  ((C * P.point).trace.re : ℚ) / ((N : ℚ) * P.pointDen)

/-- **Certified lower bound.** If `N • (J(Φ₁) − J(Φ₂)) = C` and the primal certificate is valid,
then `Re tr(C X) / (N * pointDen) ≤ diamondDist K₁ K₂`. -/
theorem le_diamondDist [NeZero n] {K₁ K₂ : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hK₁ : IsKrausChannel K₁) (hK₂ : IsKrausChannel K₂)
    {N : ℕ} (hN : 0 < N) {C : Matrix (Fin n × Fin n) (Fin n × Fin n) GaussianInt}
    (hC : (N : ℂ) • (choiMatrix (krausMap K₁) - choiMatrix (krausMap K₂)) = gaussCast C)
    {P : PrimalCert n} (hP : P.Valid) :
    (P.lower N C : ℝ) ≤ diamondDist K₁ K₂ := by
  obtain ⟨hx, hs, htr, hX, hslack⟩ := hP
  have hxR : (0 : ℝ) < P.pointDen := by exact_mod_cast hx
  have hsR : (0 : ℝ) < P.stateDen := by exact_mod_cast hs
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set Xc : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
    (((P.pointDen : ℝ)⁻¹ : ℝ) : ℂ) • gaussCast P.point with hXc
  set σc : Matrix (Fin n) (Fin n) ℂ :=
    (((P.stateDen : ℝ)⁻¹ : ℝ) : ℂ) • gaussCast P.state with hσc
  have hXpsd : Xc.PosSemidef :=
    (PSDCert.posSemidef hX).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hxR.le))
  have hσtr : σc.trace = 1 := by
    rw [hσc, Matrix.trace_smul, gaussCast_trace, htr, smul_eq_mul]
    have hsC : (P.stateDen : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [gaussNat_toComplex]
    push_cast
    exact inv_mul_cancel₀ hsC
  have hle : (σc ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - Xc).PosSemidef := by
    apply posSemidef_of_pos_smul (mul_pos hxR hsR)
    have hEq : (((P.pointDen : ℝ) * (P.stateDen : ℝ) : ℝ) : ℂ)
        • (σc ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - Xc)
        = gaussCast (gaussNat P.pointDen • (P.state ⊗ₖ (1 : Matrix (Fin n) (Fin n) GaussianInt))
          - gaussNat P.stateDen • P.point) := by
      rw [gaussCast_sub, gaussCast_gaussNat_smul, gaussCast_gaussNat_smul, gaussCast_kronecker_one, hσc, hXc,
        Matrix.smul_kronecker, smul_sub, smul_smul, smul_smul]
      congr 1
      · congr 1
        push_cast
        field_simp
      · congr 1
        push_cast
        field_simp
    rw [hEq]
    exact (PSDCert.posSemidef hslack)
  have hσpsd : σc.PosSemidef := by
    have hkron : (σc ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
      have := hle.add hXpsd
      rwa [sub_add_cancel] at this
    have hpt := ptrace2_posSemidef hkron
    rw [ptrace2_kronecker_one] at hpt
    exact posSemidef_of_pos_smul (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)) hpt
  have hσ : IsDensityOperator σc := ⟨hσpsd, hσtr⟩
  have hmain := re_trace_choiDiff_mul_le_diamondDist hK₁ hK₂ hσ hXpsd hle
  have hval : (P.lower N C : ℝ)
      = ((choiMatrix (krausMap K₁) - choiMatrix (krausMap K₂)) * Xc).trace.re := by
    have hCinv : choiMatrix (krausMap K₁) - choiMatrix (krausMap K₂)
        = (((N : ℝ)⁻¹ : ℝ) : ℂ) • gaussCast C := by
      rw [← hC, smul_smul]
      have : (((N : ℝ)⁻¹ : ℝ) : ℂ) * (N : ℂ) = 1 := by
        push_cast
        exact inv_mul_cancel₀ (by exact_mod_cast hN.ne')
      rw [this, one_smul]
    rw [hCinv, hXc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← gaussCast_mul,
      Matrix.trace_smul, gaussCast_trace, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, gaussInt_toComplex_re]
    simp only [lower]
    push_cast
    field_simp
  rw [hval]
  exact hmain

end PrimalCert

/-- **Certified enclosure.** A valid dual certificate and a valid primal certificate against the
same scaled Choi difference enclose the diamond distance between two exact rational numbers. -/
theorem diamondDist_mem_Icc_of_certs [NeZero n] {K₁ K₂ : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hK₁ : IsKrausChannel K₁) (hK₂ : IsKrausChannel K₂)
    {N : ℕ} (hN : 0 < N) {C : Matrix (Fin n × Fin n) (Fin n × Fin n) GaussianInt}
    (hC : (N : ℂ) • (choiMatrix (krausMap K₁) - choiMatrix (krausMap K₂)) = gaussCast C)
    {P : PrimalCert n} (hP : P.Valid) {D : DualCert n} (hD : D.Valid N C) :
    diamondDist K₁ K₂ ∈ Set.Icc (P.lower N C : ℝ) (D.upper : ℝ) :=
  ⟨P.le_diamondDist hK₁ hK₂ hN hC hP, D.diamondDist_le hK₁ hK₂ hN hC hD⟩

/-! ## Channels with Gaussian-rational Kraus operators -/

/-- The Kraus family `K / d` with `K` over the Gaussian integers. -/
noncomputable def ratKraus (d : ℕ) (K : Fin m → Matrix (Fin n) (Fin n) GaussianInt) :
    Fin m → Matrix (Fin n) (Fin n) ℂ :=
  fun a => (((d : ℝ)⁻¹ : ℝ) : ℂ) • gaussCast (K a)

/-- The Choi matrix of the completely positive map with integer Kraus operators `K`, as an
integer matrix: `J (i,k) (j,l) = ∑ₐ Kₐ k i * conj (Kₐ l j)`. -/
def choiInt (K : Fin m → Matrix (Fin n) (Fin n) GaussianInt) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) GaussianInt :=
  fun p q => ∑ a, K a p.2 p.1 * star (K a q.2 q.1)

/-- **The Choi matrix of a Gaussian-rational Kraus family is an integer matrix over `d²`.** -/
theorem choiMatrix_krausMap_ratKraus (d : ℕ) (K : Fin m → Matrix (Fin n) (Fin n) GaussianInt) :
    choiMatrix (krausMap (ratKraus d K))
      = ((((d : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • gaussCast (choiInt K) := by
  ext p q
  rw [choiMatrix_krausMap_apply, Matrix.smul_apply, gaussCast_apply, smul_eq_mul]
  simp only [ratKraus, choiInt, Matrix.smul_apply, gaussCast_apply, smul_eq_mul, map_sum, map_mul,
    GaussianInt.toComplex_star, Complex.conj_ofReal]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  ring

/-- **Trace preservation of a Gaussian-rational Kraus family is an integer identity:**
`∑ₐ Kₐᴴ Kₐ = d² • 1` over `GaussianInt`, with `d > 0`. -/
theorem isKrausChannel_ratKraus {d : ℕ} (hd : 0 < d) {K : Fin m → Matrix (Fin n) (Fin n) GaussianInt}
    (h : ∑ a, (K a)ᴴ * K a = gaussNat (d ^ 2) • (1 : Matrix (Fin n) (Fin n) GaussianInt)) :
    IsKrausChannel (ratKraus d K) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold IsKrausChannel ratKraus
  have hstep : ∀ a, ((((d : ℝ)⁻¹ : ℝ) : ℂ) • gaussCast (K a))ᴴ
      * ((((d : ℝ)⁻¹ : ℝ) : ℂ) • gaussCast (K a))
      = ((((d : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • gaussCast ((K a)ᴴ * K a) := by
    intro a
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, gaussCast_mul,
      gaussCast_conjTranspose, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 2
    rw [← mul_inv, sq]
  simp_rw [hstep]
  rw [← Finset.smul_sum]
  have hsum : ∑ a, gaussCast ((K a)ᴴ * K a) = gaussCast (∑ a, (K a)ᴴ * K a) := by
    ext i j
    simp [Matrix.sum_apply]
  rw [hsum, h, gaussCast_gaussNat_smul, gaussCast_one, smul_smul]
  have : ((((d : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ((d ^ 2 : ℕ) : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast (pow_pos hd 2).ne')
  rw [this, one_smul]

/-- **The scaled Choi difference of two Gaussian-rational Kraus families is an integer matrix:**
`(d₁² d₂²) • (J(K₁/d₁) − J(K₂/d₂)) = d₂² • J(K₁) − d₁² • J(K₂)`. -/
theorem choiDiff_ratKraus {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) {m₁ m₂ : ℕ}
    (K₁ : Fin m₁ → Matrix (Fin n) (Fin n) GaussianInt) (K₂ : Fin m₂ → Matrix (Fin n) (Fin n) GaussianInt) :
    ((d₁ ^ 2 * d₂ ^ 2 : ℕ) : ℂ)
        • (choiMatrix (krausMap (ratKraus d₁ K₁)) - choiMatrix (krausMap (ratKraus d₂ K₂)))
      = gaussCast (gaussNat (d₂ ^ 2) • choiInt K₁ - gaussNat (d₁ ^ 2) • choiInt K₂) := by
  have h₁ : (d₁ : ℂ) ≠ 0 := by exact_mod_cast hd₁.ne'
  have h₂ : (d₂ : ℂ) ≠ 0 := by exact_mod_cast hd₂.ne'
  rw [choiMatrix_krausMap_ratKraus, choiMatrix_krausMap_ratKraus, gaussCast_sub, gaussCast_gaussNat_smul,
    gaussCast_gaussNat_smul, smul_sub, smul_smul, smul_smul]
  congr 1
  · congr 1
    push_cast
    field_simp
  · congr 1
    push_cast
    field_simp

/-- **Certified enclosure for Gaussian-rational channels.** Every hypothesis is a decidable
statement about integer matrices: the two trace-preservation identities and the validity of the
two certificates against the integer Choi difference `d₂² • J(K₁) − d₁² • J(K₂)` with scale
`d₁² d₂²`. -/
theorem diamondDist_ratKraus_mem_Icc [NeZero n] {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {K₁ K₂ : Fin m → Matrix (Fin n) (Fin n) GaussianInt}
    (hK₁ : ∑ a, (K₁ a)ᴴ * K₁ a = gaussNat (d₁ ^ 2) • (1 : Matrix (Fin n) (Fin n) GaussianInt))
    (hK₂ : ∑ a, (K₂ a)ᴴ * K₂ a = gaussNat (d₂ ^ 2) • (1 : Matrix (Fin n) (Fin n) GaussianInt))
    {P : PrimalCert n} (hP : P.Valid) {D : DualCert n}
    (hD : D.Valid (d₁ ^ 2 * d₂ ^ 2)
      (gaussNat (d₂ ^ 2) • choiInt K₁ - gaussNat (d₁ ^ 2) • choiInt K₂)) :
    diamondDist (ratKraus d₁ K₁) (ratKraus d₂ K₂)
      ∈ Set.Icc (P.lower (d₁ ^ 2 * d₂ ^ 2)
          (gaussNat (d₂ ^ 2) • choiInt K₁ - gaussNat (d₁ ^ 2) • choiInt K₂) : ℝ) (D.upper : ℝ) :=
  diamondDist_mem_Icc_of_certs (isKrausChannel_ratKraus hd₁ hK₁) (isKrausChannel_ratKraus hd₂ hK₂)
    (Nat.mul_pos (pow_pos hd₁ 2) (pow_pos hd₂ 2)) (choiDiff_ratKraus hd₁ hd₂ K₁ K₂) hP hD

end SKEFTHawking.QuantumNetwork
