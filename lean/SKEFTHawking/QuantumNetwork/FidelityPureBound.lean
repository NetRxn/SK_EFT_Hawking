import SKEFTHawking.QuantumNetwork.RBCertificate
import SKEFTHawking.Detection.ShotNoise
import SKEFTHawking.BlochBundle

/-!
# The lower Fuchs and van de Graaf bound with the squared fidelity

The library proves `1 - √F(ρ, σ) ≤ D(ρ, σ)` for all density operators
(`one_sub_sqrtFidelity_le_traceDist`), where `√F = sqrtFidelity` is the root fidelity
`tr √(√ρ σ √ρ)` and `F = fidelity` is its square. Since `0 ≤ √F ≤ 1`, the inequality
`1 - F ≤ D` is stronger. It is proved here in two cases and fails in general for two mixed states.

* One state is pure, in any dimension: `F(ρ, |ψ⟩⟨ψ|) = ⟨ψ|ρ|ψ⟩` (`fidelity_vecMulVec`) and the
  projector on `ψ` is a test for the trace distance (`one_sub_fidelity_le_traceDist_of_pure`).
* Both states are qubit states (`one_sub_fidelity_le_traceDist_qubit`), by the formulas in terms
  of Bloch vectors (`fidelity_blochState`, `traceDist_blochState`).
* For mixed states of a three-level system it fails: `diag(1 - e, e, 0)` and `diag(1 - e, 0, e)`
  have `D = e` and `1 - F = 2 e - e²` (`traceDist_qutritPair`, `one_sub_fidelity_qutritPair`,
  `exists_qutrit_traceDist_lt_one_sub_fidelity`).

As a consequence, the lower bound on the diamond distance to the identity from the average gate
fidelity is `(n + 1)(1 - F_avg) / n` (`avgGateInfidelity_le_diamondDist`), in place of the
bound with a square root in `avgGateFidelity_diamondDist_bound`.

These are textbook facts (C. A. Fuchs and J. van de Graaf, IEEE Trans. Inf. Theory 45, 1216
(1999); M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Section
9.2; both cited from memory). No novelty is claimed.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder

/-! ## A pure state -/

section Pure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem vecMulVec_proj {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    vecMulVec ψ (star ψ) * vecMulVec ψ (star ψ) = vecMulVec ψ (star ψ) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, hψ, one_smul]

omit [DecidableEq ι] in
private theorem trace_vecMulVec_star {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    (vecMulVec ψ (star ψ)).trace = 1 := by
  rw [Matrix.trace_vecMulVec, dotProduct_comm, hψ]

omit [DecidableEq ι] in
/-- A unit vector gives a pure density operator `|ψ⟩⟨ψ|`. -/
theorem isDensityOperator_vecMulVec {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    IsDensityOperator (vecMulVec ψ (star ψ)) :=
  ⟨Matrix.posSemidef_vecMulVec_self_star ψ, trace_vecMulVec_star hψ⟩

private theorem psdSqrt_vecMulVec {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    psdSqrt (Matrix.posSemidef_vecMulVec_self_star ψ) = vecMulVec ψ (star ψ) :=
  posSemidef_eq_of_mul_self_eq (psdSqrt_posSemidef _) (Matrix.posSemidef_vecMulVec_self_star ψ)
    (by rw [psdSqrt_mul_self, vecMulVec_proj hψ])

/-- The fidelity with a pure state is the overlap, `F(ρ, |ψ⟩⟨ψ|) = ⟨ψ|ρ|ψ⟩`, for the squared
fidelity of the library and any positive semidefinite `ρ`. -/
theorem fidelity_vecMulVec {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) {ψ : ι → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    fidelity hρ (Matrix.posSemidef_vecMulVec_self_star ψ) = (star ψ ⬝ᵥ ρ *ᵥ ψ).re := by
  set u : Matrix ι (Fin 1) ℂ := Matrix.of fun i _ => ψ i with hu
  have huu : (uᴴ * u) 0 0 = 1 := by
    rw [← hψ]
    simp [hu, Matrix.mul_apply, dotProduct]
  have hσ : vecMulVec ψ (star ψ) = u * uᴴ := by
    ext i j
    simp [hu, Matrix.mul_apply, vecMulVec_apply]
  have hq : ((psdSqrt hρ * u)ᴴ * (psdSqrt hρ * u)) 0 0 = star ψ ⬝ᵥ ρ *ᵥ ψ := by
    rw [Matrix.conjTranspose_mul, (psdSqrt_isHermitian hρ).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (psdSqrt hρ), psdSqrt_mul_self hρ]
    simp [hu, Matrix.mul_apply, dotProduct, Matrix.mulVec]
  have hprod : psdSqrt (Matrix.posSemidef_vecMulVec_self_star ψ) * psdSqrt hρ
      = u * (psdSqrt hρ * u)ᴴ := by
    rw [psdSqrt_vecMulVec hψ, hσ, Matrix.conjTranspose_mul, (psdSqrt_isHermitian hρ).eq,
      Matrix.mul_assoc]
  have hnn := self_inner_nonneg (psdSqrt hρ * u)
  rw [hq] at hnn
  rw [fidelity, sqrtFidelity, hprod, traceNorm_outer, huu, hq, Complex.one_re, Real.sqrt_one,
    one_mul, Real.sq_sqrt hnn]

/-- **Lower Fuchs and van de Graaf bound with the squared fidelity, pure case.** For a density
operator `ρ` and a unit vector `ψ`, in any dimension, `1 - F(ρ, |ψ⟩⟨ψ|) ≤ D(ρ, |ψ⟩⟨ψ|)`. The
projector on `ψ` is the test: it accepts `|ψ⟩⟨ψ|` with probability `1` and `ρ` with probability
`⟨ψ|ρ|ψ⟩ = F`. -/
theorem one_sub_fidelity_le_traceDist_of_pure {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ)
    {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    1 - fidelity hρ.1 (Matrix.posSemidef_vecMulVec_self_star ψ)
      ≤ traceDist ρ (vecMulVec ψ (star ψ)) := by
  have hσ := isDensityOperator_vecMulVec hψ
  have h := re_trace_proj_mul_le_eigPosSum (hσ.1.isHermitian.sub hρ.1.isHermitian)
    hσ.1.isHermitian (vecMulVec_proj hψ)
  rw [traceDist_comm, traceDist_eq_eigPosSum hσ.1 hρ.1 hσ.2 hρ.2, fidelity_vecMulVec hρ.1 hψ]
  refine le_trans (le_of_eq ?_) h
  rw [Matrix.mul_sub, vecMulVec_proj hψ, Matrix.trace_sub, hσ.2, Complex.sub_re, Complex.one_re,
    Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm ψ, ← Matrix.dotProduct_mulVec]

end Pure

/-! ## Two qubit states -/

section Qubit

open SKEFTHawking.Topological

/-- For a `2 × 2` matrix the squared trace norm is `tr(Aᴴ A) + 2 |det A|`, since the trace norm
is the sum of two singular values with product `|det A|`. -/
theorem traceNorm_sq_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    traceNorm A ^ 2 = (Aᴴ * A).trace.re + 2 * ‖A.det‖ := by
  have hP := Matrix.posSemidef_conjTranspose_mul_self A
  have h0 := hP.eigenvalues_nonneg 0
  have h1 := hP.eigenvalues_nonneg 1
  have htr : (Aᴴ * A).trace.re = hP.isHermitian.eigenvalues 0 + hP.isHermitian.eigenvalues 1 := by
    rw [hP.isHermitian.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
    simp
  have hdet : ‖A.det‖ ^ 2 = hP.isHermitian.eigenvalues 0 * hP.isHermitian.eigenvalues 1 := by
    have h := hP.isHermitian.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Fin.prod_univ_two, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul]
    exact h
  have hs : √(hP.isHermitian.eigenvalues 0) * √(hP.isHermitian.eigenvalues 1) = ‖A.det‖ := by
    rw [← Real.sqrt_mul h0, ← hdet, Real.sqrt_sq (norm_nonneg _)]
  have hn : traceNorm A = √(hP.isHermitian.eigenvalues 0) + √(hP.isHermitian.eigenvalues 1) := by
    rw [traceNorm, traceNormOf, Fin.sum_univ_two]
  rw [hn, htr, ← hs]
  linear_combination Real.sq_sqrt h0 + Real.sq_sqrt h1

private theorem norm_det_psdSqrt_sq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosSemidef) :
    ‖(psdSqrt hM).det‖ ^ 2 = M.det.re := by
  have h := congrArg Matrix.det (psdSqrt_mul_self hM)
  rw [Matrix.det_mul] at h
  rw [sq, ← norm_mul, h, ← Complex.re_eq_norm.mpr hM.det_nonneg]

/-- **Fidelity of `2 × 2` positive semidefinite matrices**:
`F(ρ, σ) = tr(ρ σ) + 2 √(det ρ det σ)`. -/
theorem fidelity_fin_two {ρ σ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    fidelity hρ hσ = (ρ * σ).trace.re + 2 * √(ρ.det.re * σ.det.re) := by
  have ht : (psdSqrt hρ * σ * psdSqrt hρ).trace = (ρ * σ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, psdSqrt_mul_self hρ]
  have hd : ‖(psdSqrt hσ * psdSqrt hρ).det‖ = √(ρ.det.re * σ.det.re) := by
    rw [Matrix.det_mul, norm_mul, ← norm_det_psdSqrt_sq hρ, ← norm_det_psdSqrt_sq hσ, ← mul_pow,
      Real.sqrt_sq (by positivity), mul_comm]
  rw [fidelity, sqrtFidelity, traceNorm_sq_fin_two, conjTranspose_mul_self_sqrtFidelity, ht, hd]

/-- The `2 × 2` matrix `½ (1 + a · σ)` with Bloch vector `a`. It is a density operator exactly
when `|a| ≤ 1` (`isDensityOperator_blochState_iff`). -/
noncomputable def blochState (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + blochPauli a)

private theorem blochState_eq (a : Fin 3 → ℝ) :
    blochState a = !![((1 : ℂ) + a 2) / 2, (a 0 - Complex.I * a 1) / 2;
      (a 0 + Complex.I * a 1) / 2, (1 - a 2) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochState, blochPauli] <;> ring

private theorem det_blochState (a : Fin 3 → ℝ) :
    (blochState a).det = (((1 - dNormSq a) / 4 : ℝ) : ℂ) := by
  rw [blochState_eq, Matrix.det_fin_two_of, dNormSq]
  push_cast
  linear_combination ((a 1 : ℂ) ^ 2 / 4) * Complex.I_sq

private theorem trace_blochState (a : Fin 3 → ℝ) : (blochState a).trace = 1 := by
  rw [blochState_eq, Matrix.trace_fin_two_of]
  ring

private theorem blochState_isHermitian (a : Fin 3 → ℝ) : (blochState a).IsHermitian := by
  have h := (Matrix.isHermitian_one.add (blochPauli_isHermitian a)).eq
  rw [Matrix.IsHermitian, blochState, Matrix.conjTranspose_smul, h]
  norm_num

/-- `½ (1 + a · σ)` is a density operator exactly when `|a|² ≤ 1`. -/
theorem isDensityOperator_blochState_iff (a : Fin 3 → ℝ) :
    IsDensityOperator (blochState a) ↔ dNormSq a ≤ 1 := by
  constructor
  · intro h
    have hd := h.1.det_nonneg
    rw [det_blochState, Complex.zero_le_real] at hd
    linarith
  · intro h
    refine ⟨?_, trace_blochState a⟩
    have hsplit : blochState a = (blochState a)ᴴ * blochState a
        + (((1 - dNormSq a) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [(blochState_isHermitian a).eq, blochState_eq, dNormSq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination ((a 1 : ℂ) ^ 2 / 4) * Complex.I_sq
      · ring
      · ring
      · linear_combination ((a 1 : ℂ) ^ 2 / 4) * Complex.I_sq
    rw [hsplit]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith)))

/-- Every qubit state has a Bloch vector in the unit ball. -/
theorem exists_eq_blochState {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : IsDensityOperator ρ) :
    ∃ a : Fin 3 → ℝ, dNormSq a ≤ 1 ∧ ρ = blochState a := by
  have hH := hρ.1.isHermitian
  have h00 : (ρ 0 0).im = 0 := by
    have := congrArg Complex.im (hH.apply 0 0)
    simp at this
    linarith
  have h11 : (ρ 1 1).im = 0 := by
    have := congrArg Complex.im (hH.apply 1 1)
    simp at this
    linarith
  have h10re : (star (ρ 0 1)).re = (ρ 1 0).re := congrArg Complex.re (hH.apply 1 0)
  have h10im : (star (ρ 0 1)).im = (ρ 1 0).im := congrArg Complex.im (hH.apply 1 0)
  rw [Complex.star_def, Complex.conj_re] at h10re
  rw [Complex.star_def, Complex.conj_im] at h10im
  have htr : (ρ 0 0).re + (ρ 1 1).re = 1 := by
    have := congrArg Complex.re hρ.2
    rwa [Matrix.trace_fin_two, Complex.add_re, Complex.one_re] at this
  have he : ρ = blochState ![2 * (ρ 0 1).re, -2 * (ρ 0 1).im, (ρ 0 0).re - (ρ 1 1).re] := by
    rw [blochState_eq]
    ext i j
    fin_cases i <;> fin_cases j
    · apply Complex.ext <;> simp [h00]
      linarith
    · apply Complex.ext <;> simp
    · apply Complex.ext <;> simp <;> linarith
    · apply Complex.ext <;> simp [h11]
      linarith
  exact ⟨_, (isDensityOperator_blochState_iff _).mp (he ▸ hρ), he⟩

/-- **Fidelity of two qubit states** in terms of their Bloch vectors:
`F = ½ (1 + a · b + √((1 - |a|²)(1 - |b|²)))`. -/
theorem fidelity_blochState {a b : Fin 3 → ℝ} (ha : (blochState a).PosSemidef)
    (hb : (blochState b).PosSemidef) :
    fidelity ha hb = (1 + a ⬝ᵥ b + √((1 - dNormSq a) * (1 - dNormSq b))) / 2 := by
  have ht : (blochState a * blochState b).trace = (((1 + a ⬝ᵥ b) / 2 : ℝ) : ℂ) := by
    rw [blochState_eq, blochState_eq, Matrix.trace_fin_two, dotProduct, Fin.sum_univ_three]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(a 1 : ℂ) * b 1 / 2) * Complex.I_sq
  rw [fidelity_fin_two, ht, det_blochState, det_blochState, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_re, show (1 - dNormSq a) / 4 * ((1 - dNormSq b) / 4)
      = (1 - dNormSq a) * (1 - dNormSq b) / 4 ^ 2 by ring,
    Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- **Trace distance of two qubit states** in terms of their Bloch vectors: `D = ½ |a - b|`. -/
theorem traceDist_blochState (a b : Fin 3 → ℝ) :
    traceDist (blochState a) (blochState b) = √(dNormSq (a - b)) / 2 := by
  have hdiff : blochState a - blochState b = (1 / 2 : ℂ) • blochPauli (a - b) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blochState, blochPauli] <;> ring
  have hH : ((1 / 2 : ℂ) • blochPauli (a - b)).IsHermitian := by
    rw [← hdiff]
    exact (blochState_isHermitian a).sub (blochState_isHermitian b)
  have hsq : ((1 / 2 : ℂ) • blochPauli (a - b))ᴴ * ((1 / 2 : ℂ) • blochPauli (a - b))
      = ((dNormSq (a - b) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hH.eq, Matrix.smul_mul, Matrix.mul_smul, blochPauli_sq, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hdet : ((1 / 2 : ℂ) • blochPauli (a - b)).det = ((-(dNormSq (a - b) / 4) : ℝ) : ℂ) := by
    have h := blochPauli_secular_det (a - b) 0
    rw [zero_smul, sub_zero] at h
    rw [Matrix.det_smul, h, Fintype.card_fin]
    push_cast
    ring
  have h0 := dNormSq_nonneg (a - b)
  have hn : traceNorm (blochState a - blochState b) ^ 2 = dNormSq (a - b) := by
    rw [hdiff, traceNorm_sq_fin_two, hsq, hdet, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by linarith), Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp
    ring
  rw [traceDist, ← hn, Real.sqrt_sq (traceNorm_nonneg _)]
  ring

/-- The identity behind the qubit bound, with `x = 1 - a · b`:
`x² - (1 - |a|²)(1 - |b|²) = |a - b|² - |a × b|²`. -/
theorem bloch_cross_identity (a b : Fin 3 → ℝ) :
    (1 - a ⬝ᵥ b) ^ 2 - (1 - dNormSq a) * (1 - dNormSq b)
      = dNormSq (a - b) - dNormSq (crossProduct a b) := by
  simp only [dNormSq, cross_apply, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Lower Fuchs and van de Graaf bound with the squared fidelity, qubit case.** For any two
qubit states, pure or mixed, `1 - F(ρ, σ) ≤ D(ρ, σ)`. The statement fails for three-level
systems (`exists_qutrit_traceDist_lt_one_sub_fidelity`). -/
theorem one_sub_fidelity_le_traceDist_qubit {ρ σ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    1 - fidelity hρ.1 hσ.1 ≤ traceDist ρ σ := by
  obtain ⟨a, ha, rfl⟩ := exists_eq_blochState hρ
  obtain ⟨b, hb, rfl⟩ := exists_eq_blochState hσ
  rw [fidelity_blochState, traceDist_blochState]
  have hid := bloch_cross_identity a b
  have hc := dNormSq_nonneg (crossProduct a b)
  have hs := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
  have hs0 := Real.sqrt_nonneg ((1 - dNormSq a) * (1 - dNormSq b))
  set s := √((1 - dNormSq a) * (1 - dNormSq b))
  have hkey : 1 - a ⬝ᵥ b - s ≤ √(dNormSq (a - b)) := by
    rcases le_total (1 - a ⬝ᵥ b - s) 0 with h | h
    · exact h.trans (Real.sqrt_nonneg _)
    · exact Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg h hs0])
  linarith

end Qubit

/-! ## Failure for mixed states of a three-level system -/

section Qutrit

open SKEFTHawking.Detection

private theorem qutrit_nonneg {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    (∀ i, 0 ≤ (![1 - e, e, 0] : Fin 3 → ℝ) i) ∧ ∀ i, 0 ≤ (![1 - e, 0, e] : Fin 3 → ℝ) i := by
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

/-- `diag(1 - e, e, 0)` and `diag(1 - e, 0, e)` are density operators for `0 ≤ e ≤ 1`. -/
theorem isDensityOperator_qutritPair {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    IsDensityOperator (diagonal fun i => (((![1 - e, e, 0] : Fin 3 → ℝ) i : ℝ) : ℂ))
      ∧ IsDensityOperator (diagonal fun i => (((![1 - e, 0, e] : Fin 3 → ℝ) i : ℝ) : ℂ)) := by
  refine ⟨⟨diagonalPSD (qutrit_nonneg h0 h1).1, ?_⟩, ⟨diagonalPSD (qutrit_nonneg h0 h1).2, ?_⟩⟩ <;>
    simp [Matrix.trace_diagonal, Fin.sum_univ_three]

private theorem traceNorm_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    traceNorm (diagonal fun i => (c i : ℂ)) = ∑ i, |c i| := by
  have h : absOp (diagonal fun i => (c i : ℂ)) = diagonal fun i => ((|c i| : ℝ) : ℂ) := by
    refine posSemidef_eq_of_mul_self_eq (absOp_posSemidef _)
      (diagonalPSD fun i => abs_nonneg (c i)) ?_
    rw [absOp_mul_self, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, abs_mul_abs_self]
    simp
  rw [traceNorm_eq_trace_absOp, h, Matrix.trace_diagonal, Complex.re_sum]
  rfl

/-- `D(diag(1 - e, e, 0), diag(1 - e, 0, e)) = e` for `e ≥ 0`. -/
theorem traceDist_qutritPair {e : ℝ} (h0 : 0 ≤ e) :
    traceDist (diagonal fun i => (((![1 - e, e, 0] : Fin 3 → ℝ) i : ℝ) : ℂ))
      (diagonal fun i => (((![1 - e, 0, e] : Fin 3 → ℝ) i : ℝ) : ℂ)) = e := by
  have h : (diagonal fun i => (((![1 - e, e, 0] : Fin 3 → ℝ) i : ℝ) : ℂ))
      - (diagonal fun i => (((![1 - e, 0, e] : Fin 3 → ℝ) i : ℝ) : ℂ))
      = diagonal fun i => (((![0, e, -e] : Fin 3 → ℝ) i : ℝ) : ℂ) := by
    rw [diagonal_sub]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [traceDist, h, traceNorm_diagonal_ofReal, Fin.sum_univ_three]
  simp [abs_of_nonneg h0]
  ring

/-- `1 - F(diag(1 - e, e, 0), diag(1 - e, 0, e)) = 2 e - e²` for `0 ≤ e ≤ 1`. -/
theorem one_sub_fidelity_qutritPair {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    1 - fidelity (isDensityOperator_qutritPair h0 h1).1.1 (isDensityOperator_qutritPair h0 h1).2.1
      = 2 * e - e ^ 2 := by
  have h := diagonalState_sqrtFidelity_eq_affinity (qutrit_nonneg h0 h1).1 (qutrit_nonneg h0 h1).2
  rw [fidelity, h, Fin.sum_univ_three]
  simp [Real.sqrt_mul_self (sub_nonneg.mpr h1)]
  ring

/-- **The bound `1 - F ≤ D` fails for mixed states of a three-level system.** For every `e` with
`0 < e < 1` there are density operators with trace distance `e` and `1 - F = 2 e - e² > e`. -/
theorem exists_qutrit_traceDist_lt_one_sub_fidelity {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ∃ (ρ σ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ),
      traceDist ρ σ = e ∧ 1 - fidelity hρ.1 hσ.1 = 2 * e - e ^ 2
        ∧ traceDist ρ σ < 1 - fidelity hρ.1 hσ.1 := by
  refine ⟨_, _, (isDensityOperator_qutritPair h0.le h1.le).1,
    (isDensityOperator_qutritPair h0.le h1.le).2, traceDist_qutritPair h0.le,
    one_sub_fidelity_qutritPair h0.le h1.le, ?_⟩
  rw [traceDist_qutritPair h0.le, one_sub_fidelity_qutritPair h0.le h1.le]
  nlinarith

end Qutrit

/-! ## Consequence for the entanglement fidelity and the diamond distance -/

section Channel

variable {m n : ℕ}

private theorem exists_maxEntangled_eq_vecMulVec (n : ℕ) [NeZero n] :
    ∃ ψ : Fin n × Fin n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ maxEntangled n = vecMulVec ψ (star ψ) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hs : ((√(n : ℝ) : ℝ) : ℂ)⁻¹ * ((√(n : ℝ) : ℝ) : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hn.le, Complex.ofReal_natCast]
  have he : maxEntangled n = vecMulVec (fun p => ((√(n : ℝ) : ℝ) : ℂ)⁻¹ * omegaVec n p 0)
      (star fun p => ((√(n : ℝ) : ℝ) : ℂ)⁻¹ * omegaVec n p 0) := by
    ext p q
    rw [maxEntangled, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one, vecMulVec_apply,
      smul_eq_mul, ← hs, Pi.star_apply, star_mul', Matrix.conjTranspose_apply]
    simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    ring
  refine ⟨_, ?_, he⟩
  have ht := (isDensityOperator_maxEntangled (n := n)).2
  rw [he, Matrix.trace_vecMulVec, dotProduct_comm] at ht
  exact ht

/-- **Entanglement fidelity and distance of the Choi states.** For a channel with Kraus operators
`K` and the maximally entangled state `Ω`, `1 - F_e ≤ D((Φ ⊗ id) Ω, Ω)`. This is sharper than the
lower half `1 - √F_e ≤ D` of `entanglementDistinguishability_fvdg_bracket`, because `0 ≤ F_e ≤ 1`
and the target state is pure. -/
theorem one_sub_entanglementFidelity_le_traceDist {K : Fin m → Matrix (Fin n) (Fin n) ℂ}
    [NeZero n] (hK : IsKrausChannel K) :
    1 - entanglementFidelity K
      ≤ traceDist (krausMap (tensorKraus K) (maxEntangled n)) (maxEntangled n) := by
  have hout := krausMap_isDensityOperator (isKrausChannel_tensorKraus hK)
    (isDensityOperator_maxEntangled (n := n))
  have hFe : (0 : ℝ) ≤ entanglementFidelity K :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _)
  obtain ⟨ψ, hψ, he⟩ := exists_maxEntangled_eq_vecMulVec n
  have h := one_sub_fidelity_le_traceDist_of_pure hout hψ
  rw [fidelity, ← sqrtFidelity_congr hout.1 (isDensityOperator_maxEntangled).1 _ he,
    sqrtFidelity_output_eq hK, Real.sq_sqrt hFe] at h
  exact h.trans_eq (congrArg _ he.symm)

/-- **Average gate fidelity and diamond distance to the identity.** For a channel on an
`n`-dimensional system, `(n + 1)(1 - F_avg) / n ≤ diamondDist(Φ, id)`. The left side is `1 - F_e`.
It is at least the value `1 - √F_e` of `avgGateFidelity_diamondDist_bound`, since
`0 ≤ F_e ≤ 1`. -/
theorem avgGateInfidelity_le_diamondDist [NeZero n]
    {K : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ} (hK : IsKrausChannel K) :
    (n + 1) * (1 - avgGateFidelity K) / n ≤ diamondDist K (idKrausPad m n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have he : (n + 1) * (1 - avgGateFidelity K) / n = 1 - entanglementFidelity K := by
    have h := avgGateFidelity_eq K hK
    field_simp at h ⊢
    linarith
  rw [he]
  exact (one_sub_entanglementFidelity_le_traceDist hK).trans
    (avgGateFidelity_diamondDist_two_sided hK).2.2

end Channel

end SKEFTHawking.QuantumNetwork
