import SKEFTHawking.QuantumNetwork.UnitaryDiamond
import SKEFTHawking.QuantumNetwork.FidelityUpperBound
import SKEFTHawking.QuantumNetwork.FidelityDataProcessing
import SKEFTHawking.QuantumNetwork.DiamondSDPDuality
import SKEFTHawking.QuantumNetwork.DiamondSDPAttainment

/-!
# Exact diamond distance between two unitary channels

Formalization of a known result. For unitaries `U, V` on `ℂⁿ` and `W = Vᴴ U`,

`diamondDist Φ_U Φ_V = √(1 − δ²)`,  `δ = inf { |tr(σ W)| : σ a density operator on ℂⁿ }`,

where `δ` is the distance from the origin to the set `{tr(σ W)}`, the numerical range of `W`. In the norm convention without the one half this is `‖Φ_U − Φ_V‖_◇ = 2√(1 − δ²)`.

Source. Johnston, Kribs, Paulsen, arXiv:0711.3636, Theorem 26: for `Φ(X) = U X Uᴴ − X` the
diamond norm is the diameter of the smallest closed disc containing the eigenvalues of `U`. For
eigenvalues on the unit circle that diameter is `2√(1 − δ²)` with `δ` the distance from the origin
to their convex hull, which for a normal matrix is the set above. The source notes that the result
also follows from a theorem of Herrero and is stated without proof by Aharonov, Kitaev and Nisan.
The theorem here is equivalent to the source's through unitary invariance (`W = Vᴴ U`) and the two
steps listed under Scope.

Scope. The theorem here is stated with the infimum over density operators. The identification of
that set with the convex hull of the eigenvalues is proved for diagonal `W`
(`unitaryOverlap_diagonal`); the reduction of a general unitary to a diagonal one (spectral
theorem for normal matrices) is not formalized, and neither is the plane-geometry identity between
the disc diameter and `2√(1 − δ²)` used above to compare with the source. Whether an input on the system alone attains the
value is not addressed: the lower bound here uses the purification of `σ` on system and ancilla.

Proof. Upper bound: Fuchs–van de Graaf, `D ≤ √(1 − F²)`, with `F = ‖√ρ (W ⊗ 1) √ρ‖₁ ≥
|tr((W ⊗ 1) ρ)| = |tr(σ W)|` for the two outputs, for `σ` the reduced state of `ρ`. Lower bound: on the purification of `σ`
both outputs are pure with overlap `tr(σ W)`, and two pure states with overlap `c` are at trace
distance `√(1 − |c|²)`.

* `traceNorm_pure_sub` : `‖u uᴴ − v vᴴ‖₁ = 2√(1 − |vᴴ u|²)` for unit vectors.
* `norm_trace_le_traceNorm` : `|tr A| ≤ ‖A‖₁` for every square matrix.
* `unitaryOverlap` : the infimum `δ`.
* `diamondDist_unitaryKraus_eq` : the equality.
* `sqrt_one_sub_le_diamondDist_unitaryKraus`, `diamondDist_unitaryKraus_eq_one` : the lower bound
  from one density operator, and perfect distinguishability when some `tr(σ W)` vanishes.
* `unitaryOverlap_diagonal` : for diagonal `W` the infimum runs over the convex hull of the
  eigenvalues.
* `diamondDist_phaseGate_id` : the phase gate `diag(1, w)` against the identity,
  `√((1 − Re w)/2)`, half of what the operator-norm bound gives.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Trace-norm facts -/

/-- Left multiplication by a unitary preserves the trace norm. -/
theorem traceNorm_unitary_mul {P A : Matrix ι ι ℂ} (hP : Pᴴ * P = 1) :
    traceNorm (P * A) = traceNorm A := by
  unfold traceNorm
  refine traceNormOf_congr _ _ ?_
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP, Matrix.one_mul]

/-- Right multiplication by a unitary preserves the trace norm. -/
theorem traceNorm_mul_unitary {Q A : Matrix ι ι ℂ} (hQ : Q * Qᴴ = 1) :
    traceNorm (A * Q) = traceNorm A := by
  rw [← traceNorm_conjTranspose (A * Q), ← traceNorm_conjTranspose A, Matrix.conjTranspose_mul]
  exact traceNorm_unitary_mul (by rw [Matrix.conjTranspose_conjTranspose]; exact hQ)

/-- Multiplication by a unit complex number preserves the trace norm. -/
theorem traceNorm_smul_unit {c : ℂ} (hc : star c * c = 1) (A : Matrix ι ι ℂ) :
    traceNorm (c • A) = traceNorm A := by
  unfold traceNorm
  refine traceNormOf_congr _ _ ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]

/-- **`|tr A| ≤ ‖A‖₁`** for every square matrix. -/
theorem norm_trace_le_traceNorm (A : Matrix ι ι ℂ) : ‖A.trace‖ ≤ traceNorm A := by
  by_cases hz : A.trace = 0
  · rw [hz, norm_zero]; exact traceNorm_nonneg A
  have hn : (‖A.trace‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.mpr hz).ne'
  set c : ℂ := star A.trace / (‖A.trace‖ : ℂ) with hcdef
  have hc : star c * c = 1 := by
    rw [hcdef, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  have htr : (c • A).trace = (‖A.trace‖ : ℂ) := by
    rw [Matrix.trace_smul, smul_eq_mul, hcdef, div_mul_eq_mul_div, Complex.star_def,
      mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  have h := re_trace_le_traceNorm (c • A)
  rwa [htr, Complex.ofReal_re, traceNorm_smul_unit hc] at h

/-! ## Two pure states -/

/-- **Trace norm of the difference of two pure states:** `‖u uᴴ − v vᴴ‖₁ = 2√(1 − |vᴴ u|²)` for
unit vectors `u, v`. -/
theorem traceNorm_pure_sub {u v : Matrix ι (Fin 1) ℂ} (hu : uᴴ * u = 1) (hv : vᴴ * v = 1) :
    traceNorm (u * uᴴ - v * vᴴ) = 2 * Real.sqrt (1 - Complex.normSq ((vᴴ * u) 0 0)) := by
  set c : ℂ := (vᴴ * u) 0 0 with hcdef
  have hvu : vᴴ * u = c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [hcdef]
  have huv : uᴴ * v = star c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have h := congrArg Matrix.conjTranspose hvu
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one] at h
    exact h
  set T : Matrix ι ι ℂ := u * uᴴ - v * vᴴ with hT
  have hTh : Tᴴ = T := by
    rw [hT, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hTu : T * u = u - c • v := by
    rw [hT, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hu, hvu, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_one]
  have hTv : T * v = star c • u - v := by
    rw [hT, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hv, huv, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_one]
  set μ : ℂ := 1 - c * star c with hμ
  have hTTu : T * (T * u) = μ • u := by
    rw [hTu, Matrix.mul_sub, Matrix.mul_smul, hTu, hTv, hμ]
    module
  have hTTv : T * (T * v) = μ • v := by
    rw [hTv, Matrix.mul_sub, Matrix.mul_smul, hTu, hTv, hμ]
    module
  have hcube : T * T * T = μ • T := by
    conv_lhs => rw [hT]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc (T * T), ← Matrix.mul_assoc (T * T),
      Matrix.mul_assoc T T u, Matrix.mul_assoc T T v, hTTu, hTTv, Matrix.smul_mul,
      Matrix.smul_mul, ← smul_sub]
  -- the trace of `T²`
  have htrace : (T * T).trace = 2 * μ := by
    have h1 : T * T = (T * u) * uᴴ - (T * v) * vᴴ := by
      conv_lhs => rw [hT]
      rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    have e1 : (u * uᴴ).trace = 1 := by rw [Matrix.trace_mul_comm, hu]; simp
    have e2 : (v * vᴴ).trace = 1 := by rw [Matrix.trace_mul_comm, hv]; simp
    have e3 : (v * uᴴ).trace = star c := by rw [Matrix.trace_mul_comm, huv]; simp
    have e4 : (u * vᴴ).trace = c := by rw [Matrix.trace_mul_comm, hvu]; simp
    rw [h1, hTu, hTv, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      e1, e2, e3, e4, hμ]
    simp only [smul_eq_mul]
    ring
  have hμre : μ = ((1 - Complex.normSq c : ℝ) : ℂ) := by
    rw [hμ, Complex.star_def, Complex.mul_conj]; push_cast; rfl
  set r : ℝ := 1 - Complex.normSq c with hr
  have hTT : T * T = Tᴴ * T := by rw [hTh]
  have hr0 : 0 ≤ r := by
    have hpsd : (Tᴴ * T).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self T
    have h := hpsd.trace_nonneg
    rw [← hTT, htrace, hμre] at h
    have h2 : (0 : ℝ) ≤ 2 * r := by exact_mod_cast h
    linarith
  rcases hr0.eq_or_lt with h0 | hpos
  · -- `T = 0`
    have hz : (Tᴴ * T).trace = 0 := by rw [← hTT, htrace, hμre, ← h0]; simp
    have hT0 : T = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz
    rw [hT0, traceNorm_zero, ← h0, Real.sqrt_zero, mul_zero]
  · have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hpos
    have habs : absOp T = ((Real.sqrt r)⁻¹ : ℝ) • (T * T) := by
      refine posSemidef_eq_of_mul_self_eq (absOp_posSemidef T) ?_ ?_
      · rw [hTT]
        exact (Matrix.posSemidef_conjTranspose_mul_self T).smul (inv_nonneg.mpr hs.le)
      · rw [absOp_mul_self, ← hTT, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          show T * T * (T * T) = T * T * T * T by simp only [Matrix.mul_assoc], hcube,
          Matrix.smul_mul, hμre, ← Complex.coe_smul, smul_smul]
        have hk : (((Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr0, inv_mul_cancel₀ hpos.ne',
            Complex.ofReal_one]
        rw [hk, one_smul]
    rw [traceNorm_eq_trace_absOp, habs, ← Complex.coe_smul, Matrix.trace_smul, htrace, hμre,
      smul_eq_mul]
    have : ((Real.sqrt r)⁻¹ : ℂ) * (2 * (r : ℂ)) = ((2 * Real.sqrt r : ℝ) : ℂ) := by
      have h := Real.mul_self_sqrt hr0
      have hne : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      push_cast
      field_simp
      rw [← Complex.ofReal_pow, Real.sq_sqrt hr0]
    rw [Complex.ofReal_inv, this, Complex.ofReal_re]

/-! ## The purification of a density operator -/

variable {n : ℕ}

/-- The vector on system ⊗ ancilla whose components are the entries of `S`. -/
def vecOfMatrix (S : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n × Fin n) (Fin 1) ℂ :=
  fun p _ => S p.1 p.2

/-- `⟨vec S | A ⊗ 1 | vec S'⟩ = tr(Sᴴ A S')`. -/
theorem vecOfMatrix_inner (S S' A : Matrix (Fin n) (Fin n) ℂ) :
    (vecOfMatrix S)ᴴ * (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * vecOfMatrix S'
      = (Sᴴ * A * S').trace • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp only [Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, vecOfMatrix,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, smul_eq_mul, mul_one, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ]
  rw [Finset.sum_comm]

/-! ## The overlap infimum -/

/-- `δ(W) = inf { |tr(σ W)| : σ a density operator }`: the distance from the origin to the numerical
range of `W`. Defined for any square `W`; the theorems here use it for unitary `W`, where it is at
most `1`. -/
noncomputable def unitaryOverlap (W : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ⨅ σ : {σ : Matrix (Fin n) (Fin n) ℂ // IsDensityOperator σ}, ‖(σ.1 * W).trace‖

theorem unitaryOverlap_nonneg (W : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ unitaryOverlap W :=
  Real.iInf_nonneg fun _ => norm_nonneg _

theorem unitaryOverlap_le (W : Matrix (Fin n) (Fin n) ℂ) {σ : Matrix (Fin n) (Fin n) ℂ}
    (hσ : IsDensityOperator σ) : unitaryOverlap W ≤ ‖(σ * W).trace‖ :=
  ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact norm_nonneg _⟩
    (⟨σ, hσ⟩ : {σ : Matrix (Fin n) (Fin n) ℂ // IsDensityOperator σ})

/-! ## Stabilized unitaries -/

theorem kronecker_one_unitary {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) :
    (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hU,
    Matrix.one_mul, Matrix.one_kronecker_one]

theorem kronecker_one_conjTranspose_mul (U V : Matrix (Fin n) (Fin n) ℂ) :
    (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
      = (Vᴴ * U) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-! ## Upper bound: fidelity of the two outputs -/

/-- For every stabilized input `ρ` with reduced state `σ = ptrace2 ρ`, the outputs of two unitary
channels are at trace distance at most `√(1 − |tr(σ Vᴴ U)|²)`. -/
theorem traceDist_unitary_outputs_le {U V : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) {ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} (hρ : IsDensityOperator ρ) :
    traceDist ((U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ρ * (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ)
        ((V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ρ * (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ)
      ≤ Real.sqrt (1 - ‖(ptrace2 ρ * (Vᴴ * U)).trace‖ ^ 2) := by
  set UI := U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) with hUIdef
  set VI := V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) with hVIdef
  have hUI : UIᴴ * UI = 1 := kronecker_one_unitary hU
  have hVI : VIᴴ * VI = 1 := kronecker_one_unitary hV
  have hA := posSemidef_unitary_conj UI hρ.1
  have hB := posSemidef_unitary_conj VI hρ.1
  have htA : (UI * ρ * UIᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUI, Matrix.one_mul, hρ.2]
  have htB : (VI * ρ * VIᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVI, Matrix.one_mul, hρ.2]
  refine (traceDist_le_sqrt_one_sub_sqrtFidelity_sq hA hB htA htB).trans
    (Real.sqrt_le_sqrt ?_)
  have hF : ‖(ptrace2 ρ * (Vᴴ * U)).trace‖ ≤ sqrtFidelity hA hB := by
    rw [sqrtFidelity, psdSqrt_unitary_conj hρ.1 hUI, psdSqrt_unitary_conj hρ.1 hVI,
      show VI * psdSqrt hρ.1 * VIᴴ * (UI * psdSqrt hρ.1 * UIᴴ)
          = VI * ((psdSqrt hρ.1 * (VIᴴ * UI) * psdSqrt hρ.1) * UIᴴ) by simp only [Matrix.mul_assoc],
      traceNorm_unitary_mul hVI,
      traceNorm_mul_unitary (by rw [Matrix.conjTranspose_conjTranspose]; exact hUI)]
    refine le_trans (le_of_eq ?_) (norm_trace_le_traceNorm _)
    rw [Matrix.trace_mul_cycle, psdSqrt_mul_self, hUIdef, hVIdef, kronecker_one_conjTranspose_mul,
      trace_ptrace2_mul]
  have h0 : (0 : ℝ) ≤ ‖(ptrace2 ρ * (Vᴴ * U)).trace‖ := norm_nonneg _
  nlinarith [hF, h0]

/-! ## Lower bound: the purification of `σ` -/

/-- On the purification of a density operator `σ`, the outputs of two unitary channels are at
trace distance exactly `√(1 − |tr(σ Vᴴ U)|²)`. -/
theorem exists_input_traceDist_unitary_eq {U V : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) {σ : Matrix (Fin n) (Fin n) ℂ} (hσ : IsDensityOperator σ) :
    ∃ ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator ρ ∧
      traceDist ((U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ρ * (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ)
          ((V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ρ * (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ)
        = Real.sqrt (1 - ‖(σ * (Vᴴ * U)).trace‖ ^ 2) := by
  set S := psdSqrt hσ.1 with hSdef
  have hSh : Sᴴ = S := (psdSqrt_isHermitian hσ.1).eq
  have hSS : S * S = σ := psdSqrt_mul_self hσ.1
  set φ := vecOfMatrix S with hφ
  set UI := U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) with hUIdef
  set VI := V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) with hVIdef
  have hUI : UIᴴ * UI = 1 := kronecker_one_unitary hU
  have hVI : VIᴴ * VI = 1 := kronecker_one_unitary hV
  have hφφ : φᴴ * φ = 1 := by
    have h := vecOfMatrix_inner S S 1
    rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one, hSh, hSS, hσ.2, one_smul] at h
    exact h
  have hu : (UI * φ)ᴴ * (UI * φ) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UIᴴ, hUI, Matrix.one_mul, hφφ]
  have hv : (VI * φ)ᴴ * (VI * φ) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc VIᴴ, hVI, Matrix.one_mul, hφφ]
  have hc : ((VI * φ)ᴴ * (UI * φ)) 0 0 = (σ * (Vᴴ * U)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc VIᴴ, hUIdef, hVIdef,
      kronecker_one_conjTranspose_mul, ← Matrix.mul_assoc, vecOfMatrix_inner, hSh,
      Matrix.trace_mul_cycle, hSS]
    simp
  refine ⟨φ * φᴴ, ⟨Matrix.posSemidef_self_mul_conjTranspose φ, ?_⟩, ?_⟩
  · rw [Matrix.trace_mul_comm, hφφ]; simp
  · rw [show UI * (φ * φᴴ) * UIᴴ = (UI * φ) * (UI * φ)ᴴ by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
      show VI * (φ * φᴴ) * VIᴴ = (VI * φ) * (VI * φ)ᴴ by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]]
    unfold traceDist
    rw [traceNorm_pure_sub hu hv, hc, Complex.normSq_eq_norm_sq]
    ring

/-! ## The exact value -/

/-- **Lower bound from one density operator:** `√(1 − |tr(σ Vᴴ U)|²) ≤ diamondDist Φ_U Φ_V`. -/
theorem sqrt_one_sub_le_diamondDist_unitaryKraus {U V : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {σ : Matrix (Fin n) (Fin n) ℂ} (hσ : IsDensityOperator σ) :
    Real.sqrt (1 - ‖(σ * (Vᴴ * U)).trace‖ ^ 2)
      ≤ diamondDist (unitaryKraus U) (unitaryKraus V) := by
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hV' : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  obtain ⟨ρ, hρ, h⟩ := exists_input_traceDist_unitary_eq hU' hV' hσ
  have hle := le_diamondDist (isKrausChannel_unitaryKraus hU) (isKrausChannel_unitaryKraus hV) hρ
  rwa [krausMap_tensorKraus_unitaryKraus, krausMap_tensorKraus_unitaryKraus, h] at hle

/-- **Exact diamond distance between two unitary channels:**
`diamondDist Φ_U Φ_V = √(1 − δ²)`, with `δ = unitaryOverlap (Vᴴ U)` the distance from the origin to
`{tr(σ Vᴴ U) : σ a density operator}` (equivalent to Johnston–Kribs–Paulsen, arXiv:0711.3636,
Theorem 26, in the convention `diamondDist = ½‖·‖_◇`; see the module header for the two steps of
that equivalence that are not formalized). -/
theorem diamondDist_unitaryKraus_eq [NeZero n] {U V : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    diamondDist (unitaryKraus U) (unitaryKraus V)
      = Real.sqrt (1 - unitaryOverlap (Vᴴ * U) ^ 2) := by
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hV' : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hδ0 := unitaryOverlap_nonneg (Vᴴ * U)
  apply le_antisymm
  · apply Real.sSup_le _ (Real.sqrt_nonneg _)
    rintro d ⟨ρ, hρ, rfl⟩
    rw [krausMap_tensorKraus_unitaryKraus, krausMap_tensorKraus_unitaryKraus]
    refine (traceDist_unitary_outputs_le hU' hV' hρ).trans (Real.sqrt_le_sqrt ?_)
    have hσ : IsDensityOperator (ptrace2 ρ) :=
      ⟨ptrace2_posSemidef hρ.1, (trace_ptrace2 ρ).trans hρ.2⟩
    have h := unitaryOverlap_le (Vᴴ * U) hσ
    nlinarith [h, hδ0]
  · set D := diamondDist (unitaryKraus U) (unitaryKraus V) with hD
    have hD0 : 0 ≤ D := diamondDist_nonneg
    have hall : ∀ σ : {σ : Matrix (Fin n) (Fin n) ℂ // IsDensityOperator σ},
        Real.sqrt (1 - D ^ 2) ≤ ‖(σ.1 * (Vᴴ * U)).trace‖ := by
      intro σ
      have h := (Real.sqrt_le_iff.mp (sqrt_one_sub_le_diamondDist_unitaryKraus hU hV σ.2)).2
      exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by linarith⟩
    have : Nonempty {σ : Matrix (Fin n) (Fin n) ℂ // IsDensityOperator σ} :=
      ⟨⟨ptrace2 (maxEntangled n), ptrace2_posSemidef isDensityOperator_maxEntangled.1,
        (trace_ptrace2 _).trans isDensityOperator_maxEntangled.2⟩⟩
    have hle : Real.sqrt (1 - D ^ 2) ≤ unitaryOverlap (Vᴴ * U) := le_ciInf hall
    have h2 := (Real.sqrt_le_iff.mp hle).2
    exact Real.sqrt_le_iff.mpr ⟨hD0, by linarith⟩

/-- **Perfect distinguishability:** if some density operator `σ` has `tr(σ Vᴴ U) = 0` (the origin
lies in the numerical range of `Vᴴ U`), the two unitary channels are at diamond
distance `1`. -/
theorem diamondDist_unitaryKraus_eq_one {U V : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {σ : Matrix (Fin n) (Fin n) ℂ} (hσ : IsDensityOperator σ)
    (h0 : (σ * (Vᴴ * U)).trace = 0) :
    diamondDist (unitaryKraus U) (unitaryKraus V) = 1 := by
  refine le_antisymm
    (diamondDist_le_one (isKrausChannel_unitaryKraus hU) (isKrausChannel_unitaryKraus hV)) ?_
  have h := sqrt_one_sub_le_diamondDist_unitaryKraus hU hV hσ
  rwa [h0, norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one] at h

/-! ## Diagonal `W`: the convex hull of the eigenvalues -/

/-- For a density operator `σ` and a diagonal `W = diag(w)`, `tr(σ W) = ∑ᵢ pᵢ wᵢ` with
`pᵢ = σᵢᵢ` a probability vector: the value lies in the convex hull of the eigenvalues `wᵢ`. -/
theorem trace_mul_diagonal_eq_sum {σ : Matrix (Fin n) (Fin n) ℂ} (hσ : IsDensityOperator σ)
    (w : Fin n → ℂ) :
    (σ * Matrix.diagonal w).trace = ∑ i, (((σ i i).re : ℝ) : ℂ) * w i
      ∧ (∀ i, 0 ≤ (σ i i).re) ∧ ∑ i, (σ i i).re = 1 := by
  have hd : ∀ i, σ i i = (((σ i i).re : ℝ) : ℂ) := fun i => by
    have h := Complex.nonneg_iff.mp (hσ.1.diag_nonneg (i := i))
    exact Complex.ext rfl (by simpa using h.2.symm)
  refine ⟨?_, fun i => (Complex.nonneg_iff.mp (hσ.1.diag_nonneg (i := i))).1, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    exact Finset.sum_congr rfl fun i _ => by rw [← hd i]
  · have h := congrArg Complex.re hσ.2
    simpa [Matrix.trace, Matrix.diag_apply] using h

/-- Every probability vector is the diagonal of a density operator. -/
theorem isDensityOperator_diagonal {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    IsDensityOperator (Matrix.diagonal fun i => (p i : ℂ)) := by
  refine ⟨Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hp i), ?_⟩
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-- **For diagonal `W = diag(w)` the overlap infimum is the distance from the origin to the convex
hull of the eigenvalues `wᵢ`.** -/
theorem unitaryOverlap_diagonal [NeZero n] (w : Fin n → ℂ) :
    unitaryOverlap (Matrix.diagonal w)
      = ⨅ p : {p : Fin n → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}, ‖∑ i, (p.1 i : ℂ) * w i‖ := by
  have hne1 : Nonempty {σ : Matrix (Fin n) (Fin n) ℂ // IsDensityOperator σ} :=
    ⟨⟨ptrace2 (maxEntangled n), ptrace2_posSemidef isDensityOperator_maxEntangled.1,
      (trace_ptrace2 _).trans isDensityOperator_maxEntangled.2⟩⟩
  obtain ⟨σ₀⟩ := hne1
  have hne2 : Nonempty {p : Fin n → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} :=
    ⟨⟨fun i => (σ₀.1 i i).re, (trace_mul_diagonal_eq_sum σ₀.2 w).2⟩⟩
  have hne1 : Nonempty {σ : Matrix (Fin n) (Fin n) ℂ // IsDensityOperator σ} := ⟨σ₀⟩
  apply le_antisymm
  · refine le_ciInf fun p => ?_
    have h := unitaryOverlap_le (Matrix.diagonal w) (isDensityOperator_diagonal p.2.1 p.2.2)
    rwa [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal] at h
  · refine le_ciInf fun σ => ?_
    obtain ⟨h1, h2, h3⟩ := trace_mul_diagonal_eq_sum σ.2 w
    rw [h1]
    exact ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact norm_nonneg _⟩
      (⟨fun i => (σ.1 i i).re, h2, h3⟩ : {p : Fin n → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})

/-! ## Worked case: a phase gate on one qubit -/

/-- The phase gate `diag(1, w)`. -/
def phaseGate (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, w]

theorem phaseGate_mem_unitaryGroup {w : ℂ} (hw : ‖w‖ = 1) :
    phaseGate w ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h : (starRingEnd ℂ) w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseGate, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, h]

/-- **Phase gate against the identity:** for `|w| = 1`,
`diamondDist Φ_{diag(1,w)} id = √((1 − Re w)/2)`; for `w = e^{iθ}` this is `|sin(θ/2)|`. The
operator-norm bound `diamondDist_unitaryKraus_le` gives `|w − 1| = 2|sin(θ/2)|`, twice the exact
value. -/
theorem diamondDist_phaseGate_id {w : ℂ} (hw : ‖w‖ = 1) :
    diamondDist (unitaryKraus (phaseGate w)) (unitaryKraus (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = Real.sqrt ((1 - w.re) / 2) := by
  have hU := phaseGate_mem_unitaryGroup hw
  have hV : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := one_mem _
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h
    nlinarith [h]
  have hre : w.re ≤ 1 := by nlinarith [sq_nonneg w.im]
  have hW : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * phaseGate w = Matrix.diagonal ![1, w] := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul]; rfl
  apply le_antisymm
  · rw [diamondDist_unitaryKraus_eq hU hV, hW]
    refine Real.sqrt_le_sqrt ?_
    have hδ0 := unitaryOverlap_nonneg (Matrix.diagonal ![1, w])
    have hne : Nonempty {σ : Matrix (Fin 2) (Fin 2) ℂ // IsDensityOperator σ} :=
      ⟨⟨_, isDensityOperator_diagonal (p := ![1, 0]) (by intro i; fin_cases i <;> simp)
        (by simp)⟩⟩
    have hlow : Real.sqrt ((1 + w.re) / 2) ≤ unitaryOverlap (Matrix.diagonal ![1, w]) := by
      refine le_ciInf fun σ => ?_
      obtain ⟨h1, h2, h3⟩ := trace_mul_diagonal_eq_sum σ.2 ![1, w]
      rw [h1]
      refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
      rw [Fin.sum_univ_two] at h1 h3 ⊢
      set a := (σ.1 0 0).re
      set b := (σ.1 1 1).re
      have ha := h2 0
      have hb := h2 1
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        zero_mul, sub_zero, zero_add, add_zero]
      have hab : a * b ≤ 1 / 4 := by nlinarith [sq_nonneg (a - b)]
      have key : (a + b * w.re) * (a + b * w.re) + b * w.im * (b * w.im)
          = 1 - 2 * (a * b) * (1 - w.re) := by
        linear_combination b ^ 2 * hsq + (a + b + 1) * h3
      rw [key]
      nlinarith [mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr hre)]
    have h2 := (Real.sqrt_le_iff.mp hlow).2
    linarith
  · have hσ : IsDensityOperator (Matrix.diagonal fun i => ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i : ℂ)) :=
      isDensityOperator_diagonal (by intro i; fin_cases i <;> simp) (by simp; norm_num)
    have h := sqrt_one_sub_le_diamondDist_unitaryKraus hU hV hσ
    rw [hW, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    nlinarith [hsq]

end SKEFTHawking.QuantumNetwork
