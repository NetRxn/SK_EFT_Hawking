import SKEFTHawking.ExceptionalPoint
import SKEFTHawking.PauliMatrices

/-!
# An exceptional point does not lift the information per input above `t² (M - m)²`

**The sensor.** Take the matrix `ptBloch 1` at its exceptional point, remove the gain by
subtracting `i`, and add a perturbation `θ σ_z`:

  `M(θ) = ptBloch 1 - i + θ σ_z = [[θ, 1], [1, -2i - θ]]`   (`epSensor_eq`).

It is passive: `M(θ) = σ_x - i diag(0, 2) + θ σ_z` (`epSensor_eq_passive`). Its eigenvalues `λ`
satisfy `(λ + i)² = (θ + i)² + 1 = θ² + 2iθ` (`epSensor_det`), so they are
`2 √(|θ| |θ + 2i|)` apart (`norm_sub_eq_epSplitting`), and the splitting divided by `|θ|` is
unbounded as `θ → 0` (`tendsto_epSplitting_div`). At `θ = 0` the matrix is `ptBlochEP - i`
(`epSensor_zero_add`); its only eigenvalue is `-i`, with one line of eigenvectors
(`epSensor_zero_mulVec_eq_smul_iff`), and it is not diagonalizable
(`epSensor_zero_not_diagonalizable`).

**The bound.** Let `H(θ) = H₀ - iG + θV` with `H₀`, `V` self-adjoint and `G ≥ 0`, and send in
a unit vector `ψ` for a time `t ≥ 0`. The output `φ = exp(-itH(θ))ψ` is not normalized;
`P = ‖φ‖²` is the probability that the input was not lost. Let `F` be the quantum Fisher
information about `θ` of the normalized output. Then

* `exp(-itH(θ))` is a contraction (`norm_propagator_le_one`);
* `‖∂φ/∂θ‖ ≤ t‖V‖` (`norm_deriv_outputState_le`);
* `P F = 4 (‖∂φ‖² - |⟨φ, ∂φ⟩|² / P)` (`normSq_mul_pureStateQFI`);
* `P F ≤ 4 t² ‖V‖²` (`normSq_mul_pureStateQFI_le`), and also
  `P F + (∂P)² / P ≤ 4 t² ‖V‖²` (`normSq_mul_pureStateQFI_add_le`);
* for an input of any norm the last two hold with the factor `‖ψ‖²` on the right
  (`normSq_mul_pureStateQFI_le_mul_normSq`, `normSq_mul_pureStateQFI_add_le_mul_normSq`).

**Shifts of `V`.** Replacing `V` by `V - c`, with `c` real, multiplies the output by the phase
`exp(i t c θ)` (`outputState_sub_smul_one`). This changes neither `P` nor `F`
(`norm_outputState_sub_smul_one`, `pureStateQFI_outputState_sub_smul_one`). Hence

* `P F ≤ 4 t² ‖V - c‖²` for every real `c` (`normSq_mul_pureStateQFI_le_sub`);
* `P F ≤ t² (M - m)²` if the spectrum of `V` lies in `[m, M]`
  (`normSq_mul_pureStateQFI_le_width`);
* both bounds also hold for `P F + (∂P)² / P` (`normSq_mul_pureStateQFI_add_le_sub`,
  `normSq_mul_pureStateQFI_add_le_width`).

**The lossless maximum.** For `G = 0` and `H₀ = 0`, `F` is `4 t²` times the variance of `V` in
the input (`lossless_normSq_mul_pureStateQFI`), and its largest value over the inputs is
`t² (M - m)²` when `m` and `M` are the ends of the spectrum and eigenvalues
(`isGreatest_lossless_precision`; in finite dimension they always are eigenvalues,
`isGreatest_lossless_precision_of_finiteDimensional`). For `V = diag(0, 1)` the maximum is `t²`
(`isGreatest_precision_zero_one`), a quarter of `4 t² ‖V‖²`.

The bounds do not contain the spectrum of `H(θ)`. They hold at the exceptional point
(`epSensor_precision_le`: `P F ≤ 4t²`; `epSensor_precision_add_le`: also with `(∂P)² / P`), and
`G = 0`, `H₀ = 0`, `V = σ_z` attains this value (`precision_attained`).
`epSensor_splitting_unbounded_and_precision_bounded` states the defective point, the unbounded
splitting and the bounded information for this one sensor together.

**Scope.**

* `4 t² ‖V‖²` is the lossless maximum only if the ends of the spectrum satisfy `m = -M`, as for
  `V = σ_z`; otherwise `t² (M - m)²` is smaller. With loss, or with `H₀ ≠ 0`, `t² (M - m)²` is an
  upper bound, and no input is claimed to attain it.
* If an end of the spectrum is not an eigenvalue, which can happen only in infinite dimension,
  `t² (M - m)²` is proved as an upper bound only.
* Passive systems only (`G ≥ 0`). With real gain, amplifier noise must be added; that case is
  not covered.
* The parameter enters as `θV` with `V` self-adjoint. Sensing a loss rate, driven sensors and
  inputs that depend on `θ` are not covered.
* `P F` is the information in the surviving outputs per input. The information in whether the
  input survived (the `θ`-dependence of `P`) is not counted. Its part `(∂P)² / P` is included in
  `normSq_mul_pureStateQFI_add_le` and `normSq_mul_pureStateQFI_add_le_width`; its other part
  `(∂P)² / (1 - P)` is not.
* The comparison is at equal numbers of inputs and equal times. It is not a statement about
  detector noise or other technical noise.
* Pure input states, one input at a time.

`E` below is any complex Hilbert space and the operators are bounded; finite dimension is a
special case.

**Prior work.** Langbein, Phys. Rev. A 98, 023805 (2018); Chen, Jin and Liu, New J. Phys. 21,
083002 (2019); Ding, Wang and Chen, Phys. Rev. Lett. 131, 160801 (2023). No novelty is
claimed.
-/

namespace SKEFTHawking.NonHermitian

open Complex Matrix Filter Topology
open SKEFTHawking (σ_x σ_z)

/-! ### The splitting at the exceptional point -/

/-- The passive sensor: `ptBloch` at the exceptional point, shifted by `-i`, with the
perturbation `θ σ_z`. -/
noncomputable def epSensor (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ptBloch 1 - I • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (θ : ℂ) • σ_z

/-- The entries of the sensor matrix. -/
theorem epSensor_eq (θ : ℝ) : epSensor θ = !![(θ : ℂ), 1; 1, -2 * I - θ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [epSensor, ptBloch, σ_z]
  ring

/-- The sensor has the form `H₀ - iG + θV` with `H₀ = σ_x`, `G = diag(0, 2) ≥ 0`, `V = σ_z`. -/
theorem epSensor_eq_passive (θ : ℝ) :
    epSensor θ = σ_x - I • Matrix.diagonal ![0, 2] + (θ : ℂ) • σ_z := by
  rw [epSensor_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ_x, σ_z]
  ring

/-- The characteristic determinant of the sensor. -/
theorem epSensor_det (θ : ℝ) (lam : ℂ) :
    (epSensor θ - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det
      = (lam + I) ^ 2 - ((θ : ℂ) ^ 2 + 2 * I * θ) := by
  rw [epSensor_eq, Matrix.det_fin_two]
  simp
  linear_combination -Complex.I_sq

/-- `λ` is an eigenvalue exactly when `(λ + i)² = (θ + i)² + 1`. -/
theorem epSensor_det_eq_zero_iff (θ : ℝ) (lam : ℂ) :
    (epSensor θ - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0
      ↔ (lam + I) ^ 2 = ((θ : ℂ) + I) ^ 2 + 1 := by
  rw [epSensor_det, sub_eq_zero]
  have : ((θ : ℂ) + I) ^ 2 + 1 = (θ : ℂ) ^ 2 + 2 * I * θ := by linear_combination Complex.I_sq
  rw [this]

/-- At `θ = 0` the sensor is the exceptional point `ptBlochEP`, shifted by `-i`. -/
theorem epSensor_zero_add :
    epSensor 0 + I • (1 : Matrix (Fin 2) (Fin 2) ℂ) = ptBlochEP := by
  simp [epSensor, ptBlochEP]

/-- **The eigenvectors at `θ = 0`.** The only eigenvalue is `-i`, and its eigenvectors are the
nonzero multiples of `(1, -i)`. -/
theorem epSensor_zero_mulVec_eq_smul_iff {lam : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    epSensor 0 *ᵥ v = lam • v ↔ lam = -I ∧ v = v 0 • ![1, -I] := by
  obtain ⟨hnil, hker, hline, -⟩ := exceptional_point_defective
  have hM : epSensor 0 *ᵥ v = ptBlochEP *ᵥ v - I • v := by
    rw [← epSensor_zero_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      add_sub_cancel_right]
  rw [hM]
  constructor
  · intro h
    have h1 : ptBlochEP *ᵥ v = (lam + I) • v := by rw [add_smul, ← h, sub_add_cancel]
    have h2 : ((lam + I) * (lam + I)) • v = 0 := by
      rw [mul_smul, ← h1, ← Matrix.mulVec_smul, ← h1, Matrix.mulVec_mulVec, hnil,
        Matrix.zero_mulVec]
    have h3 : lam + I = 0 := mul_self_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv)
    refine ⟨eq_neg_of_add_eq_zero_left h3, ?_⟩
    rw [h3, zero_smul] at h1
    ext i
    fin_cases i
    · simp
    · simpa [mul_comm] using hline v h1
  · rintro ⟨rfl, h⟩
    have h1 : ptBlochEP *ᵥ v = 0 := by rw [h, Matrix.mulVec_smul, hker, smul_zero]
    rw [h1, zero_sub, neg_smul]

/-- **The sensor is defective at `θ = 0`:** its matrix is not diagonalizable. -/
theorem epSensor_zero_not_diagonalizable :
    ¬ ∃ (P : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
      IsUnit P ∧ epSensor 0 * P = P * Matrix.diagonal d := by
  rintro ⟨P, d, hP, h⟩
  have hdet : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).1 hP).ne_zero
  have hcol : ∀ j, P 1 j = -I * P 0 j := fun j => by
    have h0 : P.col j ≠ 0 := fun h0 => hdet (Matrix.det_eq_zero_of_column_eq_zero j (congrFun h0))
    have h1 : epSensor 0 *ᵥ P.col j = d j • P.col j := by
      ext i
      have := congrFun (congrFun h i) j
      rw [Matrix.mul_diagonal, mul_comm] at this
      exact this
    have h2 := congrFun ((epSensor_zero_mulVec_eq_smul_iff h0).1 h1).2 1
    simpa [mul_comm] using h2
  refine hdet ?_
  rw [Matrix.det_fin_two, hcol, hcol]
  ring

/-- The distance between the two eigenvalues, as a function of the perturbation `θ` at the
exceptional point. The splitting of `ptBloch g` itself, as a function of `g`, is
`eigenvalueSplitting` in `NonHermitianWinding.lean`. -/
noncomputable def epSplitting (θ : ℝ) : ℝ := 2 * √(|θ| * ‖(θ : ℂ) + 2 * I‖)

/-- The characteristic determinant has two roots, counted with multiplicity. -/
theorem exists_epSensor_roots (θ : ℝ) : ∃ lam₁ lam₂ : ℂ, ∀ lam : ℂ,
    (epSensor θ - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = (lam - lam₁) * (lam - lam₂) := by
  obtain ⟨s, hs⟩ := IsSquare.exists_sq ((θ : ℂ) ^ 2 + 2 * I * θ)
    (IsAlgClosed.isSquare _)
  exact ⟨-I + s, -I - s, fun lam => by rw [epSensor_det, hs]; ring⟩

/-- **The splitting.** The two roots of the characteristic determinant are
`2 √(|θ| |θ + 2i|)` apart. -/
theorem norm_sub_eq_epSplitting {θ : ℝ} {lam₁ lam₂ : ℂ}
    (h : ∀ lam : ℂ, (epSensor θ - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det
      = (lam - lam₁) * (lam - lam₂)) : ‖lam₁ - lam₂‖ = epSplitting θ := by
  simp only [epSensor_det] at h
  have h0 := h 0
  have h1 := h 1
  have hsum : lam₁ + lam₂ = -2 * I := by linear_combination h1 - h0
  have hsq : (lam₁ - lam₂) ^ 2 = 4 * ((θ : ℂ) * ((θ : ℂ) + 2 * I)) := by
    linear_combination (lam₁ + lam₂ - 2 * I) * hsum + 4 * h0
  have hn : ‖lam₁ - lam₂‖ ^ 2 = 4 * (|θ| * ‖(θ : ℂ) + 2 * I‖) := by
    rw [← norm_pow, hsq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [epSplitting, ← Real.sqrt_sq (norm_nonneg (lam₁ - lam₂)), hn, Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The splitting per unit of `θ` is unbounded** as `θ → 0`. -/
theorem tendsto_epSplitting_div :
    Tendsto (fun θ : ℝ => epSplitting θ / |θ|) (𝓝[≠] 0) atTop := by
  have h1 : Tendsto (fun θ : ℝ => (√|θ|)⁻¹) (𝓝[≠] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun θ : ℝ => √|θ|) (𝓝 0) (𝓝 (√|0|)) :=
        (Real.continuous_sqrt.comp continuous_abs).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact Real.sqrt_pos.2 (abs_pos.2 hθ)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hpos : 0 < |θ| := abs_pos.2 hθ
  have hs : 0 < √|θ| := Real.sqrt_pos.2 hpos
  have hb : 1 ≤ √‖(θ : ℂ) + 2 * I‖ := by
    rw [Real.one_le_sqrt]
    have := Complex.abs_im_le_norm ((θ : ℂ) + 2 * I)
    norm_num at this
    linarith
  rw [epSplitting, Real.sqrt_mul hpos.le, inv_eq_one_div, div_le_div_iff₀ hs hpos]
  have h2 : √|θ| * √|θ| = |θ| := Real.mul_self_sqrt hpos.le
  calc 1 * |θ| = 1 * (1 * |θ|) := by ring
    _ ≤ 2 * (√‖(θ : ℂ) + 2 * I‖ * |θ|) := by gcongr; norm_num
    _ = _ := by linear_combination (-2 * √‖(θ : ℂ) + 2 * I‖) * h2

/-! ### Lossy evolution -/

section Evolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `H(θ) = H₀ - iG + θV`. -/
noncomputable def lossyHamiltonian (H₀ G V : E →L[ℂ] E) (θ : ℝ) : E →L[ℂ] E :=
  H₀ - I • G + (θ : ℂ) • V

/-- `exp(-itH)`. -/
noncomputable def propagator (H : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-(I * (t : ℂ))) • H)

/-- The output `exp(-itH(θ))ψ`, not normalized. Its squared norm is the probability that the
input was not lost. -/
noncomputable def outputState (H₀ G V : E →L[ℂ] E) (ψ : E) (t θ : ℝ) : E :=
  propagator (lossyHamiltonian H₀ G V θ) t ψ

/-- The propagator as the semigroup `exp(tA)` with generator `A = -iH`. -/
theorem propagator_eq (H : E →L[ℂ] E) (t : ℝ) :
    propagator H t = NormedSpace.exp (t • ((-I) • H)) := by
  rw [propagator, ← Complex.coe_smul, smul_smul]
  congr 2
  ring

variable [CompleteSpace E]

/-- If `Re ⟨x, A x⟩ ≤ 0` for all `x`, then `exp(tA)` is a contraction for `t ≥ 0`. -/
theorem norm_exp_smul_le_one {A : E →L[ℂ] E} (hA : ∀ x, (inner ℂ x (A x)).re ≤ 0) {t : ℝ}
    (ht : 0 ≤ t) : ‖NormedSpace.exp (t • A)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
  set φ : ℝ → E := fun s => NormedSpace.exp (s • A) ψ with hφ
  have hd : ∀ s, HasDerivAt φ (A (φ s)) s := fun s => by
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s
    exact ((ContinuousLinearMap.apply ℂ E ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h
  have hn : ∀ s, HasDerivAt (fun s => ‖φ s‖ ^ 2) (2 * (inner ℂ (φ s) (A (φ s))).re) s :=
    fun s => by
      let _ := InnerProductSpace.rclikeToReal ℂ E
      exact (hd s).norm_sq
  have hanti : Antitone fun s => ‖φ s‖ ^ 2 :=
    antitone_of_deriv_nonpos (fun s => (hn s).differentiableAt) fun s => by
      rw [(hn s).deriv]
      linarith [hA (φ s)]
  have h0 : φ 0 = ψ := by simp [hφ]
  have h := hanti ht
  simp only [h0] at h
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The generator `-iH(θ)` of a passive system is dissipative. -/
theorem re_inner_lossyHamiltonian_le {H₀ G V : E →L[ℂ] E} (hH : IsSelfAdjoint H₀)
    (hG : G.IsPositive) (hV : IsSelfAdjoint V) (θ : ℝ) (x : E) :
    (inner ℂ x (((-I) • lossyHamiltonian H₀ G V θ) x)).re ≤ 0 := by
  have hr : ∀ {A : E →L[ℂ] E}, IsSelfAdjoint A → (inner ℂ x (A x)).im = 0 := fun {A} hA => by
    have h : inner ℂ (A x) x = inner ℂ x (A x) := hA.isSymmetric x x
    have h2 := inner_conj_symm (𝕜 := ℂ) x (A x)
    rw [h] at h2
    exact Complex.conj_eq_iff_im.1 h2
  have h1 := hr hH
  have h2 := hr hV
  have h3 : 0 ≤ (inner ℂ x (G x)).re := hG.re_inner_nonneg_right x
  have h : inner ℂ x (((-I) • lossyHamiltonian H₀ G V θ) x)
      = -I * (inner ℂ x (H₀ x) - I * inner ℂ x (G x) + θ * inner ℂ x (V x)) := by
    change inner ℂ x ((-I) • (H₀ x - I • G x + (θ : ℂ) • V x)) = _
    rw [inner_smul_right, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right]
  rw [h]
  simp [h1, h2]
  exact h3

/-- **The lossy evolution is a contraction.** -/
theorem norm_propagator_le_one {H₀ G V : E →L[ℂ] E} (hH : IsSelfAdjoint H₀)
    (hG : G.IsPositive) (hV : IsSelfAdjoint V) (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖propagator (lossyHamiltonian H₀ G V θ) t‖ ≤ 1 := by
  rw [propagator_eq]
  exact norm_exp_smul_le_one (re_inner_lossyHamiltonian_le hH hG hV θ) ht

/-- Two contraction semigroups differ by at most `t` times the distance of the generators. -/
theorem norm_exp_smul_sub_exp_smul_le_of_dissipative {A B : E →L[ℂ] E}
    (hA : ∀ x, (inner ℂ x (A x)).re ≤ 0) (hB : ∀ x, (inner ℂ x (B x)).re ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • B) - NormedSpace.exp (t • A)‖ ≤ t * ‖B - A‖ := by
  set F : ℝ → E →L[ℂ] E :=
    fun s => NormedSpace.exp ((t - s) • A) * NormedSpace.exp (s • B) with hF
  have hd : ∀ s, HasDerivAt F
      (NormedSpace.exp ((t - s) • A) * (B - A) * NormedSpace.exp (s • B)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((t - s) • A))
        ((-1 : ℝ) • (NormedSpace.exp ((t - s) • A) * A)) s :=
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
    refine (h1.mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s)).congr_deriv ?_
    rw [neg_one_smul]
    noncomm_ring
  have hb : ∀ s ∈ Set.Ico (0 : ℝ) t,
      ‖NormedSpace.exp ((t - s) • A) * (B - A) * NormedSpace.exp (s • B)‖ ≤ ‖B - A‖ :=
    fun s hs => by
      have h1 := norm_exp_smul_le_one hA (sub_nonneg.2 hs.2.le)
      have h2 := norm_exp_smul_le_one hB hs.1
      calc _ ≤ ‖NormedSpace.exp ((t - s) • A)‖ * ‖B - A‖ * ‖NormedSpace.exp (s • B)‖ :=
            (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
        _ ≤ 1 * ‖B - A‖ * 1 := by gcongr
        _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hd s).hasDerivWithinAt) hb t
    (Set.right_mem_Icc.2 ht)
  simpa [hF, mul_comm] using h

/-- **Lipschitz dependence on the parameter**, with constant `t‖V‖`. -/
theorem norm_propagator_sub_le {H₀ G V : E →L[ℂ] E} (hH : IsSelfAdjoint H₀)
    (hG : G.IsPositive) (hV : IsSelfAdjoint V) (θ θ' : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖propagator (lossyHamiltonian H₀ G V θ') t - propagator (lossyHamiltonian H₀ G V θ) t‖
      ≤ t * ‖V‖ * |θ' - θ| := by
  rw [propagator_eq, propagator_eq]
  refine (norm_exp_smul_sub_exp_smul_le_of_dissipative
    (re_inner_lossyHamiltonian_le hH hG hV θ) (re_inner_lossyHamiltonian_le hH hG hV θ')
    ht).trans_eq ?_
  have h : (-I) • lossyHamiltonian H₀ G V θ' - (-I) • lossyHamiltonian H₀ G V θ
      = (-I * ((θ' - θ : ℝ) : ℂ)) • V := by
    unfold lossyHamiltonian
    push_cast
    module
  rw [h, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I]
  ring

/-- The output is differentiable in the parameter. -/
theorem differentiableAt_outputState (H₀ G V : E →L[ℂ] E) (ψ : E) (t θ : ℝ) :
    DifferentiableAt ℝ (outputState H₀ G V ψ t) θ := by
  have h1 : DifferentiableAt ℝ (fun θ : ℝ => (-(I * (t : ℂ))) • lossyHamiltonian H₀ G V θ) θ := by
    unfold lossyHamiltonian
    have h : DifferentiableAt ℝ (fun θ : ℝ => H₀ - I • G + (θ : ℂ) • V) θ :=
      ((Complex.ofRealCLM.differentiableAt).smul_const V).const_add _
    exact h.const_smul (-(I * (t : ℂ)))
  have h2 : DifferentiableAt ℝ (fun θ : ℝ => propagator (lossyHamiltonian H₀ G V θ) t) θ :=
    DifferentiableAt.comp θ (NormedSpace.exp_analytic (𝕂 := ℝ) _).differentiableAt h1
  exact ((ContinuousLinearMap.apply ℂ E ψ).restrictScalars ℝ).differentiableAt.comp θ h2

/-- The output changes with the parameter at rate at most `t‖V‖‖ψ‖`, for any input `ψ`. -/
theorem norm_deriv_outputState_le_mul_norm {H₀ G V : E →L[ℂ] E} (hH : IsSelfAdjoint H₀)
    (hG : G.IsPositive) (hV : IsSelfAdjoint V) (ψ : E) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ‖deriv (outputState H₀ G V ψ t) θ‖ ≤ t * ‖V‖ * ‖ψ‖ := by
  refine (differentiableAt_outputState H₀ G V ψ t θ).hasDerivAt.le_of_lip' (by positivity)
    (Eventually.of_forall fun θ' => ?_)
  have h := ContinuousLinearMap.le_opNorm
    (propagator (lossyHamiltonian H₀ G V θ') t - propagator (lossyHamiltonian H₀ G V θ) t) ψ
  refine h.trans ((mul_le_mul_of_nonneg_right (norm_propagator_sub_le hH hG hV θ θ' ht)
    (norm_nonneg ψ)).trans_eq ?_)
  rw [Real.norm_eq_abs]
  ring

/-- **The output changes with the parameter at rate at most `t‖V‖`** for a unit input. -/
theorem norm_deriv_outputState_le {H₀ G V : E →L[ℂ] E} (hH : IsSelfAdjoint H₀)
    (hG : G.IsPositive) (hV : IsSelfAdjoint V) {ψ : E} (hψ : ‖ψ‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (θ : ℝ) : ‖deriv (outputState H₀ G V ψ t) θ‖ ≤ t * ‖V‖ := by
  simpa [hψ] using norm_deriv_outputState_le_mul_norm hH hG hV ψ ht θ

/-- The output is never zero: `exp(-itH)` is invertible. -/
theorem outputState_ne_zero (H₀ G V : E →L[ℂ] E) {ψ : E} (hψ : ψ ≠ 0) (t θ : ℝ) :
    outputState H₀ G V ψ t θ ≠ 0 := by
  intro h
  set A := (-(I * (t : ℂ))) • lossyHamiltonian H₀ G V θ with hA
  have h1 : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
    rw [← NormedSpace.exp_add_of_commute (Commute.refl A).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  have h2 : NormedSpace.exp (-A) (NormedSpace.exp A ψ) = ψ :=
    congrArg (fun B : E →L[ℂ] E => B ψ) h1
  have h3 : NormedSpace.exp A ψ = 0 := h
  rw [h3, map_zero] at h2
  exact hψ h2.symm

/-- The output for `H(θ) = θV`. -/
theorem outputState_zero_zero (V : E →L[ℂ] E) (ψ : E) (t θ : ℝ) :
    outputState 0 0 V ψ t θ = NormedSpace.exp ((((-(t * θ) : ℝ) : ℂ) * I) • V) ψ := by
  have h : (-(I * (t : ℂ))) • lossyHamiltonian 0 0 V θ = (((-(t * θ) : ℝ) : ℂ) * I) • V := by
    unfold lossyHamiltonian
    push_cast
    module
  rw [outputState, propagator, h]

/-- For `H(θ) = θV` the derivative is `-itVφ`. -/
theorem hasDerivAt_outputState_zero_zero (V : E →L[ℂ] E) (ψ : E) (t θ : ℝ) :
    HasDerivAt (outputState 0 0 V ψ t)
      ((-(I * (t : ℂ))) • V (outputState 0 0 V ψ t θ)) θ := by
  have hlin : ∀ s : ℝ, outputState 0 0 V ψ t s
      = NormedSpace.exp (s • ((-(I * (t : ℂ))) • V)) ψ := fun s => by
    rw [outputState_zero_zero, ← Complex.coe_smul, smul_smul]
    congr 3
    push_cast; ring
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-(I * (t : ℂ))) • V) θ
  have h2 := ((ContinuousLinearMap.apply ℂ E ψ).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt θ h
  rw [hlin]
  exact h2.congr_of_eventuallyEq (Eventually.of_forall hlin)

/-- **A shift of `V` is a phase.** Replacing `V` by `V - c` multiplies the output by
`exp(i t c θ)`, with or without loss. -/
theorem outputState_sub_smul_one (H₀ G V : E →L[ℂ] E) (ψ : E) (t c θ : ℝ) :
    outputState H₀ G (V - (c : ℂ) • 1) ψ t θ
      = Complex.exp (((t * c * θ : ℝ) : ℂ) * I) • outputState H₀ G V ψ t θ := by
  have h : (-(I * (t : ℂ))) • lossyHamiltonian H₀ G (V - (c : ℂ) • 1) θ
      = algebraMap ℂ (E →L[ℂ] E) (((t * c * θ : ℝ) : ℂ) * I)
        + (-(I * (t : ℂ))) • lossyHamiltonian H₀ G V θ := by
    rw [Algebra.algebraMap_eq_smul_one]
    unfold lossyHamiltonian
    push_cast
    module
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  rw [outputState, outputState, propagator, propagator, h,
    NormedSpace.exp_add_of_commute (Algebra.commutes _ _), ← NormedSpace.algebraMap_exp_comm,
    ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rfl

/-- If the spectrum of a self-adjoint `V` lies in `[m, M]`, then `V` is within `(M - m)/2` of the
multiple `(m + M)/2` of the identity. -/
theorem norm_sub_midpoint_le [Nontrivial E] {V : E →L[ℂ] E} (hV : IsSelfAdjoint V) {m M : ℝ}
    (h : spectrum ℝ V ⊆ Set.Icc m M) :
    ‖V - (((m + M) / 2 : ℝ) : ℂ) • (1 : E →L[ℂ] E)‖ ≤ (M - m) / 2 := by
  have hcfc : cfc (fun x : ℝ => x - (m + M) / 2) V
      = V - (((m + M) / 2 : ℝ) : ℂ) • (1 : E →L[ℂ] E) := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ => (m + M) / 2) V, cfc_id' ℝ V, cfc_const _ V,
      Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  obtain ⟨x, hx⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) V hV
  have hmM := (h hx).1.trans (h hx).2
  rw [← hcfc]
  refine norm_cfc_le (by linarith) fun y hy => ?_
  have hy' := h hy
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hy'.1, hy'.2]

end Evolution

/-! ### Quantum Fisher information of the surviving state -/

section Fisher

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The curve `φ/‖φ‖`. -/
noncomputable def normalizedState (φ : ℝ → E) (θ : ℝ) : E := ((‖φ θ‖⁻¹ : ℝ) : ℂ) • φ θ

/-- The quantum Fisher information `4 (‖∂n‖² - |⟨n, ∂n⟩|²)` of a curve `n` of unit vectors. It is
meaningful only where `n` is differentiable and of unit norm. -/
noncomputable def pureStateQFI (n : ℝ → E) (θ : ℝ) : ℝ :=
  4 * (‖deriv n θ‖ ^ 2 - ‖inner ℂ (n θ) (deriv n θ)‖ ^ 2)

/-- **Information per input.** For a curve `φ` that is not normalized and `P = ‖φ‖²`,
`P F = 4 (‖∂φ‖² - |⟨φ, ∂φ⟩|² / P)`, where `F` is the quantum Fisher information of `φ/‖φ‖`. -/
theorem normSq_mul_pureStateQFI {φ : ℝ → E} {φ' : E} {θ : ℝ} (h : HasDerivAt φ φ' θ)
    (h0 : φ θ ≠ 0) :
    ‖φ θ‖ ^ 2 * pureStateQFI (normalizedState φ) θ
      = 4 * (‖φ'‖ ^ 2 - ‖inner ℂ (φ θ) φ'‖ ^ 2 / ‖φ θ‖ ^ 2) := by
  have hN : ‖φ θ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hr : DifferentiableAt ℝ (fun s => ‖φ s‖⁻¹) θ := (h.differentiableAt.norm ℂ h0).inv hN
  obtain ⟨r', hr'⟩ : ∃ r', HasDerivAt (fun s => ‖φ s‖⁻¹) r' θ := ⟨_, hr.hasDerivAt⟩
  have hd : HasDerivAt (normalizedState φ)
      (((‖φ θ‖⁻¹ : ℝ) : ℂ) • φ' + ((r' : ℝ) : ℂ) • φ θ) θ := hr'.ofReal_comp.smul h
  set r := ‖φ θ‖⁻¹ with hrdef
  have hrN : r * ‖φ θ‖ = 1 := inv_mul_cancel₀ hN
  set a := inner ℂ (φ θ) φ' with ha
  have hself : inner ℂ (φ θ) (φ θ) = ((‖φ θ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h1 : ‖(r : ℂ) • φ' + (r' : ℂ) • φ θ‖ ^ 2
      = r ^ 2 * ‖φ'‖ ^ 2 + 2 * r * r' * a.re + r' ^ 2 * ‖φ θ‖ ^ 2 := by
    have hre : (inner ℂ φ' (φ θ)).re = a.re := by
      rw [ha, ← inner_conj_symm φ' (φ θ), Complex.conj_re]
    rw [@norm_add_sq ℂ, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, hre]
    ring
  have h2 : ‖inner ℂ (normalizedState φ θ) ((r : ℂ) • φ' + (r' : ℂ) • φ θ)‖ ^ 2
      = r ^ 2 * (r ^ 2 * ‖a‖ ^ 2 + 2 * r * r' * ‖φ θ‖ ^ 2 * a.re + r' ^ 2 * (‖φ θ‖ ^ 2) ^ 2) := by
    rw [normalizedState, inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right,
      hself, ← ha, Complex.conj_ofReal, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mul, Complex.normSq_ofReal]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [pureStateQFI, hd.deriv, h1, h2]
  have hr2 : r = 1 / ‖φ θ‖ := by rw [hrdef, one_div]
  rw [hr2]
  field_simp
  ring

/-- `P F ≤ 4 ‖∂φ‖²`. -/
theorem normSq_mul_pureStateQFI_le_deriv {φ : ℝ → E} {φ' : E} {θ : ℝ} (h : HasDerivAt φ φ' θ)
    (h0 : φ θ ≠ 0) :
    ‖φ θ‖ ^ 2 * pureStateQFI (normalizedState φ) θ ≤ 4 * ‖φ'‖ ^ 2 := by
  rw [normSq_mul_pureStateQFI h h0]
  have : 0 ≤ ‖inner ℂ (φ θ) φ'‖ ^ 2 / ‖φ θ‖ ^ 2 := by positivity
  linarith

/-- `P F + (∂P)² / P ≤ 4 ‖∂φ‖²` for `P = ‖φ‖²`, since `∂P = 2 Re ⟨φ, ∂φ⟩`. -/
theorem normSq_mul_pureStateQFI_add_le_deriv {φ : ℝ → E} {φ' : E} {θ : ℝ}
    (h : HasDerivAt φ φ' θ) (h0 : φ θ ≠ 0) :
    ‖φ θ‖ ^ 2 * pureStateQFI (normalizedState φ) θ
      + deriv (fun s => ‖φ s‖ ^ 2) θ ^ 2 / ‖φ θ‖ ^ 2 ≤ 4 * ‖φ'‖ ^ 2 := by
  have hP : HasDerivAt (fun s => ‖φ s‖ ^ 2) (2 * (inner ℂ (φ θ) φ').re) θ := by
    let _ := InnerProductSpace.rclikeToReal ℂ E
    exact h.norm_sq
  have hN : 0 < ‖φ θ‖ ^ 2 := by positivity
  have hre : (inner ℂ (φ θ) φ').re ^ 2 ≤ ‖inner ℂ (φ θ) φ'‖ ^ 2 :=
    sq_le_sq' (abs_le.1 (Complex.abs_re_le_norm _)).1 (Complex.re_le_norm _)
  have h1 := div_le_div_of_nonneg_right hre hN.le
  rw [normSq_mul_pureStateQFI h h0, hP.deriv, mul_pow, mul_div_assoc]
  linarith

/-- **Inputs of any norm.** `P F + (∂P)² / P ≤ 4t²‖V‖²‖ψ‖²` with `P = ‖φ‖²`. For a unit input this
is `normSq_mul_pureStateQFI_add_le`. For `ψ = 0` both sides are `0`. -/
theorem normSq_mul_pureStateQFI_add_le_mul_normSq [CompleteSpace E] {H₀ G V : E →L[ℂ] E}
    (hH : IsSelfAdjoint H₀) (hG : G.IsPositive) (hV : IsSelfAdjoint V) (ψ : E)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ‖outputState H₀ G V ψ t θ‖ ^ 2 * pureStateQFI (normalizedState (outputState H₀ G V ψ t)) θ
        + deriv (fun θ => ‖outputState H₀ G V ψ t θ‖ ^ 2) θ ^ 2 / ‖outputState H₀ G V ψ t θ‖ ^ 2
      ≤ 4 * t ^ 2 * ‖V‖ ^ 2 * ‖ψ‖ ^ 2 := by
  rcases eq_or_ne ψ 0 with rfl | h0
  · simp [outputState]
  refine (normSq_mul_pureStateQFI_add_le_deriv
    (differentiableAt_outputState H₀ G V ψ t θ).hasDerivAt
    (outputState_ne_zero H₀ G V h0 t θ)).trans ?_
  have h := norm_deriv_outputState_le_mul_norm hH hG hV ψ ht θ
  calc _ ≤ 4 * (t * ‖V‖ * ‖ψ‖) ^ 2 := by gcongr
    _ = _ := by ring

/-- **Inputs of any norm.** `P F ≤ 4t²‖V‖²‖ψ‖²` with `P = ‖φ‖²`. For a unit input this is
`normSq_mul_pureStateQFI_le`. -/
theorem normSq_mul_pureStateQFI_le_mul_normSq [CompleteSpace E] {H₀ G V : E →L[ℂ] E}
    (hH : IsSelfAdjoint H₀) (hG : G.IsPositive) (hV : IsSelfAdjoint V) (ψ : E)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ‖outputState H₀ G V ψ t θ‖ ^ 2 * pureStateQFI (normalizedState (outputState H₀ G V ψ t)) θ
      ≤ 4 * t ^ 2 * ‖V‖ ^ 2 * ‖ψ‖ ^ 2 :=
  (le_add_of_nonneg_right (by positivity)).trans
    (normSq_mul_pureStateQFI_add_le_mul_normSq hH hG hV ψ ht θ)

/-- **The information per input is at most `4t²‖V‖²`** for every system of the form
`H₀ - iG + θV` with `G ≥ 0`, whatever its spectrum. Here `P = ‖φ‖²` is the probability that the
input was not lost. The information in whether the input survived (the `θ`-dependence of `P`) is
not counted. Sensing a loss rate, driven sensors and inputs that depend on `θ` are not covered.
The statement compares equal numbers of inputs, not detector noise. With real gain, amplifier
noise must be added and the statement does not apply. -/
theorem normSq_mul_pureStateQFI_le [CompleteSpace E] {H₀ G V : E →L[ℂ] E}
    (hH : IsSelfAdjoint H₀) (hG : G.IsPositive) (hV : IsSelfAdjoint V) {ψ : E} (hψ : ‖ψ‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ‖outputState H₀ G V ψ t θ‖ ^ 2 * pureStateQFI (normalizedState (outputState H₀ G V ψ t)) θ
      ≤ 4 * t ^ 2 * ‖V‖ ^ 2 := by
  have h := normSq_mul_pureStateQFI_le_mul_normSq hH hG hV ψ ht θ
  rwa [hψ, one_pow, mul_one] at h

/-- The same bound with the term `(∂P)² / P` added to `P F`. The Fisher information of the event
"the input survived" is `(∂P)² / P + (∂P)² / (1 - P)`; the second term is not covered. -/
theorem normSq_mul_pureStateQFI_add_le [CompleteSpace E] {H₀ G V : E →L[ℂ] E}
    (hH : IsSelfAdjoint H₀) (hG : G.IsPositive) (hV : IsSelfAdjoint V) {ψ : E} (hψ : ‖ψ‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ‖outputState H₀ G V ψ t θ‖ ^ 2 * pureStateQFI (normalizedState (outputState H₀ G V ψ t)) θ
        + deriv (fun θ => ‖outputState H₀ G V ψ t θ‖ ^ 2) θ ^ 2 / ‖outputState H₀ G V ψ t θ‖ ^ 2
      ≤ 4 * t ^ 2 * ‖V‖ ^ 2 := by
  have h := normSq_mul_pureStateQFI_add_le_mul_normSq hH hG hV ψ ht θ
  rwa [hψ, one_pow, mul_one] at h

/-! ### Shifts of `V`: the bound by the width of the spectrum -/

/-- **The Fisher information does not see a phase.** Multiplying a curve of unit vectors by
`exp(iα)`, with a real `α` that may depend on the parameter, does not change it. -/
theorem pureStateQFI_phase_smul {n : ℝ → E} {α : ℝ → ℝ} {θ : ℝ} (hn : DifferentiableAt ℝ n θ)
    (hα : DifferentiableAt ℝ α θ) (h1 : ‖n θ‖ = 1) :
    pureStateQFI (fun s => Complex.exp ((α s : ℂ) * I) • n s) θ = pureStateQFI n θ := by
  have hu1 : ‖Complex.exp ((α θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he := (hα.hasDerivAt.ofReal_comp.mul_const I).cexp
  have hd : HasDerivAt (fun s => Complex.exp ((α s : ℂ) * I) • n s)
      (Complex.exp ((α θ : ℂ) * I) • (deriv n θ + (((deriv α θ : ℝ) : ℂ) * I) • n θ)) θ := by
    refine (he.smul hn.hasDerivAt).congr_deriv ?_
    rw [smul_add, smul_smul]
  rw [pureStateQFI, pureStateQFI, hd.deriv]
  set u := Complex.exp ((α θ : ℂ) * I)
  set n' := deriv n θ
  set κ := deriv α θ
  set a := inner ℂ (n θ) n' with ha
  have hself : inner ℂ (n θ) (n θ) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, h1]; simp
  have h2 : ‖u • (n' + ((κ : ℂ) * I) • n θ)‖ ^ 2 = ‖n'‖ ^ 2 + 2 * κ * a.im + κ ^ 2 := by
    rw [norm_smul, hu1, one_mul, @norm_add_sq ℂ, inner_smul_right, ← inner_conj_symm n' (n θ),
      ← ha, norm_smul, h1, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    simp
    ring
  have h3 : ‖inner ℂ (u • n θ) (u • (n' + ((κ : ℂ) * I) • n θ))‖ ^ 2
      = ‖a‖ ^ 2 + 2 * κ * a.im + κ ^ 2 := by
    rw [inner_smul_left, inner_smul_right, inner_add_right, inner_smul_right, hself, ← ha,
      norm_mul, norm_mul, RCLike.norm_conj, hu1, one_mul, one_mul, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  rw [h2, h3]
  ring

/-- Replacing `V` by `V - c` does not change the survival probability. -/
theorem norm_outputState_sub_smul_one [CompleteSpace E] (H₀ G V : E →L[ℂ] E) (ψ : E)
    (t c θ : ℝ) :
    ‖outputState H₀ G (V - (c : ℂ) • 1) ψ t θ‖ = ‖outputState H₀ G V ψ t θ‖ := by
  rw [outputState_sub_smul_one, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Replacing `V` by `V - c` does not change the Fisher information** of the normalized
output. -/
theorem pureStateQFI_outputState_sub_smul_one [CompleteSpace E] (H₀ G V : E →L[ℂ] E) {ψ : E}
    (hψ : ψ ≠ 0) (t c θ : ℝ) :
    pureStateQFI (normalizedState (outputState H₀ G (V - (c : ℂ) • 1) ψ t)) θ
      = pureStateQFI (normalizedState (outputState H₀ G V ψ t)) θ := by
  have h : normalizedState (outputState H₀ G (V - (c : ℂ) • 1) ψ t) = fun s =>
      Complex.exp (((t * c * s : ℝ) : ℂ) * I) • normalizedState (outputState H₀ G V ψ t) s := by
    funext s
    rw [normalizedState, norm_outputState_sub_smul_one, outputState_sub_smul_one, smul_comm]
    rfl
  have h0 := outputState_ne_zero H₀ G V hψ t θ
  have hN : ‖outputState H₀ G V ψ t θ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hd := differentiableAt_outputState H₀ G V ψ t θ
  have hr : DifferentiableAt ℝ (fun s => ‖outputState H₀ G V ψ t s‖⁻¹) θ := (hd.norm ℂ h0).inv hN
  have hn : DifferentiableAt ℝ (normalizedState (outputState H₀ G V ψ t)) θ :=
    (hr.hasDerivAt.ofReal_comp.smul hd.hasDerivAt).differentiableAt
  rw [h]
  refine pureStateQFI_phase_smul (α := fun s => t * c * s) hn (by fun_prop) ?_
  rw [normalizedState, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hN]

/-- `V - c` is self-adjoint for real `c`. -/
theorem isSelfAdjoint_sub_smul_one [CompleteSpace E] {V : E →L[ℂ] E} (hV : IsSelfAdjoint V)
    (c : ℝ) : IsSelfAdjoint (V - (c : ℂ) • (1 : E →L[ℂ] E)) :=
  hV.sub (IsSelfAdjoint.smul (Complex.conj_ofReal c) (IsSelfAdjoint.one _))

/-- **The information per input is at most `4t²‖V - c‖²` for every real `c`**, with or without
loss. `normSq_mul_pureStateQFI_le` is the case `c = 0`. -/
theorem normSq_mul_pureStateQFI_le_sub [CompleteSpace E] {H₀ G V : E →L[ℂ] E}
    (hH : IsSelfAdjoint H₀) (hG : G.IsPositive) (hV : IsSelfAdjoint V) {ψ : E} (hψ : ‖ψ‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (c θ : ℝ) :
    ‖outputState H₀ G V ψ t θ‖ ^ 2 * pureStateQFI (normalizedState (outputState H₀ G V ψ t)) θ
      ≤ 4 * t ^ 2 * ‖V - (c : ℂ) • (1 : E →L[ℂ] E)‖ ^ 2 := by
  have h0 : ψ ≠ 0 := fun h => by simp [h] at hψ
  have h := normSq_mul_pureStateQFI_le hH hG (isSelfAdjoint_sub_smul_one hV c) hψ ht θ
  rwa [norm_outputState_sub_smul_one, pureStateQFI_outputState_sub_smul_one H₀ G V h0] at h

/-- The same bound with the term `(∂P)² / P` added to `P F`. The same shift works because the
survival probability `P` does not depend on the phase either.
`normSq_mul_pureStateQFI_add_le` is the case `c = 0`. -/
theorem normSq_mul_pureStateQFI_add_le_sub [CompleteSpace E] {H₀ G V : E →L[ℂ] E}
    (hH : IsSelfAdjoint H₀) (hG : G.IsPositive) (hV : IsSelfAdjoint V) {ψ : E} (hψ : ‖ψ‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (c θ : ℝ) :
    ‖outputState H₀ G V ψ t θ‖ ^ 2 * pureStateQFI (normalizedState (outputState H₀ G V ψ t)) θ
        + deriv (fun θ => ‖outputState H₀ G V ψ t θ‖ ^ 2) θ ^ 2 / ‖outputState H₀ G V ψ t θ‖ ^ 2
      ≤ 4 * t ^ 2 * ‖V - (c : ℂ) • (1 : E →L[ℂ] E)‖ ^ 2 := by
  have h0 : ψ ≠ 0 := fun h => by simp [h] at hψ
  have h := normSq_mul_pureStateQFI_add_le hH hG (isSelfAdjoint_sub_smul_one hV c) hψ ht θ
  simp only [norm_outputState_sub_smul_one] at h
  rwa [pureStateQFI_outputState_sub_smul_one H₀ G V h0] at h

/-- **The information per input is at most `t² (M - m)²`** if the spectrum of `V` lies in
`[m, M]`, with or without loss. Without loss and with `H₀ = 0` this is the largest value over
the inputs when `m` and `M` are eigenvalues (`isGreatest_lossless_precision`). -/
theorem normSq_mul_pureStateQFI_le_width [CompleteSpace E] {H₀ G V : E →L[ℂ] E}
    (hH : IsSelfAdjoint H₀) (hG : G.IsPositive) (hV : IsSelfAdjoint V) {m M : ℝ}
    (hspec : spectrum ℝ V ⊆ Set.Icc m M) {ψ : E} (hψ : ‖ψ‖ = 1) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ‖outputState H₀ G V ψ t θ‖ ^ 2 * pureStateQFI (normalizedState (outputState H₀ G V ψ t)) θ
      ≤ t ^ 2 * (M - m) ^ 2 := by
  have : Nontrivial E := ⟨ψ, 0, fun h => by simp [h] at hψ⟩
  refine (normSq_mul_pureStateQFI_le_sub hH hG hV hψ ht ((m + M) / 2) θ).trans ?_
  calc _ ≤ 4 * t ^ 2 * ((M - m) / 2) ^ 2 := by gcongr; exact norm_sub_midpoint_le hV hspec
    _ = _ := by ring

/-- The same bound with the term `(∂P)² / P` added to `P F`. -/
theorem normSq_mul_pureStateQFI_add_le_width [CompleteSpace E] {H₀ G V : E →L[ℂ] E}
    (hH : IsSelfAdjoint H₀) (hG : G.IsPositive) (hV : IsSelfAdjoint V) {m M : ℝ}
    (hspec : spectrum ℝ V ⊆ Set.Icc m M) {ψ : E} (hψ : ‖ψ‖ = 1) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ‖outputState H₀ G V ψ t θ‖ ^ 2 * pureStateQFI (normalizedState (outputState H₀ G V ψ t)) θ
        + deriv (fun θ => ‖outputState H₀ G V ψ t θ‖ ^ 2) θ ^ 2 / ‖outputState H₀ G V ψ t θ‖ ^ 2
      ≤ t ^ 2 * (M - m) ^ 2 := by
  have : Nontrivial E := ⟨ψ, 0, fun h => by simp [h] at hψ⟩
  refine (normSq_mul_pureStateQFI_add_le_sub hH hG hV hψ ht ((m + M) / 2) θ).trans ?_
  calc _ ≤ 4 * t ^ 2 * ((M - m) / 2) ^ 2 := by gcongr; exact norm_sub_midpoint_le hV hspec
    _ = _ := by ring

/-! ### The lossless maximum -/

/-- **Without loss and with `H₀ = 0` the information is `4t²` times the variance of `V`** in the
input state, at every `θ`. -/
theorem lossless_normSq_mul_pureStateQFI [CompleteSpace E] {V : E →L[ℂ] E}
    (hV : IsSelfAdjoint V) {ψ : E} (hψ : ‖ψ‖ = 1) (t θ : ℝ) :
    ‖outputState 0 0 V ψ t θ‖ ^ 2 * pureStateQFI (normalizedState (outputState 0 0 V ψ t)) θ
      = 4 * t ^ 2 * (‖V ψ‖ ^ 2 - ‖inner ℂ ψ (V ψ)‖ ^ 2) := by
  have h0 : ψ ≠ 0 := fun h => by simp [h] at hψ
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  set A := (((-(t * θ) : ℝ) : ℂ) * I) • V with hA
  have hskew : A ∈ skewAdjoint (E →L[ℂ] E) := by
    rw [skewAdjoint.mem_iff, hA, star_smul, hV.star_eq, ← neg_smul]
    congr 1
    simp
  have hU : NormedSpace.exp A ∈ unitary (E →L[ℂ] E) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hskew
  have hφ : outputState 0 0 V ψ t θ = NormedSpace.exp A ψ := outputState_zero_zero V ψ t θ
  have hcomm : V (NormedSpace.exp A ψ) = NormedSpace.exp A (V ψ) := by
    have h : Commute V (NormedSpace.exp A) := ((Commute.refl V).smul_right _).exp_right
    exact congrArg (fun B : E →L[ℂ] E => B ψ) h
  rw [normSq_mul_pureStateQFI (hasDerivAt_outputState_zero_zero V ψ t θ)
    (outputState_ne_zero 0 0 V h0 t θ), hφ, hcomm, inner_smul_right, norm_smul, norm_mul,
    ContinuousLinearMap.norm_map_of_mem_unitary hU, ContinuousLinearMap.norm_map_of_mem_unitary hU,
    ContinuousLinearMap.inner_map_map_of_mem_unitary hU, hψ]
  simp only [norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul,
    mul_pow, sq_abs]
  ring

/-- **The lossless maximum.** Let the spectrum of `V` lie in `[m, M]` and let `m` and `M` be
eigenvalues. Without loss and with `H₀ = 0` the largest information per input over all unit
vectors is `t² (M - m)²`, at every `θ`. For `m < M` the input `(e + f)/√2` attains it, where `e`
and `f` are unit eigenvectors for `m` and `M`. -/
theorem isGreatest_lossless_precision [CompleteSpace E] {V : E →L[ℂ] E} (hV : IsSelfAdjoint V)
    {m M : ℝ} (hspec : spectrum ℝ V ⊆ Set.Icc m M) {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hVe : V e = (m : ℂ) • e) (hVf : V f = (M : ℂ) • f) (t θ : ℝ) :
    IsGreatest ((fun ψ => ‖outputState 0 0 V ψ t θ‖ ^ 2 *
      pureStateQFI (normalizedState (outputState 0 0 V ψ t)) θ) '' Metric.sphere 0 1)
      (t ^ 2 * (M - m) ^ 2) := by
  have hee : inner ℂ e e = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  have hff : inner ℂ f f = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hf]; simp
  constructor
  · by_cases hmM : m = M
    · refine ⟨e, by simpa using he, ?_⟩
      simp only
      rw [lossless_normSq_mul_pureStateQFI hV he, hVe, inner_smul_right, hee, norm_smul, he, hmM]
      simp
    · have hef : inner ℂ e f = (0 : ℂ) := by
        have h : inner ℂ (V e) f = inner ℂ e (V f) := hV.isSymmetric e f
        rw [hVe, hVf, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
        have h2 : ((m : ℂ) - M) * inner ℂ e f = 0 := by linear_combination h
        refine (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 ?_)
        exact_mod_cast hmM
      have hfe : inner ℂ f e = (0 : ℂ) := by rw [← inner_conj_symm, hef, map_zero]
      have hs : ‖((√2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
        rw [norm_inv, Complex.norm_real, inv_pow, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (by norm_num)]
        norm_num
      have hnorm : ∀ a b : ℝ, ‖((√2 : ℝ) : ℂ)⁻¹ • ((a : ℂ) • e + (b : ℂ) • f)‖ ^ 2
          = (a ^ 2 + b ^ 2) / 2 := fun a b => by
        rw [norm_smul, mul_pow, hs, @norm_add_sq ℂ, inner_smul_left, inner_smul_right, hef,
          norm_smul, norm_smul, he, hf]
        simp
        ring
      have hψ : ‖((√2 : ℝ) : ℂ)⁻¹ • (e + f)‖ = 1 := by
        have h := hnorm 1 1
        simp only [Complex.ofReal_one, one_smul] at h
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (h.trans (by norm_num))
      refine ⟨((√2 : ℝ) : ℂ)⁻¹ • (e + f), by simpa using hψ, ?_⟩
      simp only
      have hVψ : V (((√2 : ℝ) : ℂ)⁻¹ • (e + f))
          = ((√2 : ℝ) : ℂ)⁻¹ • ((m : ℂ) • e + (M : ℂ) • f) := by
        rw [map_smul, map_add, hVe, hVf]
      have hin : ‖inner ℂ (((√2 : ℝ) : ℂ)⁻¹ • (e + f))
          (((√2 : ℝ) : ℂ)⁻¹ • ((m : ℂ) • e + (M : ℂ) • f))‖ = |m + M| / 2 := by
        rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right]
        simp only [inner_smul_right, hee, hff, hef, hfe, mul_zero, mul_one, add_zero, zero_add]
        rw [← mul_assoc, norm_mul, norm_mul, RCLike.norm_conj, ← sq, hs, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_eq_abs]
        ring
      rw [lossless_normSq_mul_pureStateQFI hV hψ, hVψ, hnorm, hin, div_pow, sq_abs]
      ring
  · rintro _ ⟨ψ, hψ, rfl⟩
    have hψ' : ‖ψ‖ = 1 := by simpa using hψ
    have h := normSq_mul_pureStateQFI_le_width (IsSelfAdjoint.zero _)
      ContinuousLinearMap.isPositive_zero hV hspec hψ' (abs_nonneg t) θ
    simp only
    rw [lossless_normSq_mul_pureStateQFI hV hψ'] at h ⊢
    simpa only [sq_abs] using h

/-- **The lossless maximum in finite dimension** is `t² (λmax - λmin)²`, where `λmin` and `λmax`
are the smallest and the largest point of the spectrum of `V`. -/
theorem isGreatest_lossless_precision_of_finiteDimensional [FiniteDimensional ℂ E]
    [CompleteSpace E] {V : E →L[ℂ] E} (hV : IsSelfAdjoint V) {m M : ℝ}
    (hm : IsLeast (spectrum ℝ V) m) (hM : IsGreatest (spectrum ℝ V) M) (t θ : ℝ) :
    IsGreatest ((fun ψ => ‖outputState 0 0 V ψ t θ‖ ^ 2 *
      pureStateQFI (normalizedState (outputState 0 0 V ψ t)) θ) '' Metric.sphere 0 1)
      (t ^ 2 * (M - m) ^ 2) := by
  have key : ∀ r ∈ spectrum ℝ V, ∃ e : E, ‖e‖ = 1 ∧ V e = (r : ℂ) • e := fun r hr => by
    have hinj : ¬ Function.Injective (algebraMap ℝ (E →L[ℂ] E) r - V) := fun hinj =>
      hr (ContinuousLinearMap.isUnit_iff_bijective.2
        ⟨hinj, LinearMap.surjective_of_injective
          (f := (algebraMap ℝ (E →L[ℂ] E) r - V).toLinearMap) hinj⟩)
    obtain ⟨x, hx, hx0⟩ : ∃ x, (algebraMap ℝ (E →L[ℂ] E) r - V) x = 0 ∧ x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hinj ((injective_iff_map_eq_zero _).2 hcon)
    have hVx : V x = (r : ℂ) • x := by
      rw [Algebra.algebraMap_eq_smul_one] at hx
      have h : r • x - V x = 0 := hx
      rw [Complex.coe_smul]
      exact (sub_eq_zero.1 h).symm
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
    · rw [map_smul, hVx, smul_comm]
  obtain ⟨e, he, hVe⟩ := key m hm.1
  obtain ⟨f, hf, hVf⟩ := key M hM.1
  exact isGreatest_lossless_precision hV (fun r hr => ⟨hm.2 hr, hM.2 hr⟩) he hf hVe hVf t θ

end Fisher

/-! ### The exceptional point, and a control that attains the bound -/

section TwoLevel

/-- A `2 × 2` matrix as an operator on `ℂ²` with its Euclidean norm. -/
noncomputable def toOp (M : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M

/-- A Hermitian matrix gives a self-adjoint operator. -/
theorem isSelfAdjoint_toOp {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    IsSelfAdjoint (toOp M) :=
  (map_star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) M).symm.trans (congrArg _ hM)

/-- `σ_z = diag(1, -1)`. -/
theorem σ_z_eq_diagonal : σ_z = Matrix.diagonal ![(1 : ℂ), -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ_z]

open scoped Matrix.Norms.L2Operator in
/-- The operator norm of `σ_z` is `1`. -/
theorem norm_toOp_σ_z : ‖toOp σ_z‖ = 1 := by
  have h : ‖toOp σ_z‖ = ‖σ_z‖ := rfl
  rw [h, σ_z_eq_diagonal, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
  · fin_cases i <;> simp
  · simpa using norm_le_pi_norm (![(1 : ℂ), -1]) 0

/-- The loss operator `diag(0, 2)` of the sensor is positive. -/
theorem isPositive_loss : (toOp (Matrix.diagonal ![0, 2])).IsPositive := by
  have h : (Matrix.diagonal ![(0 : ℂ), 2]).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ContinuousLinearMap.isPositive_def'.2 ⟨isSelfAdjoint_toOp h, fun x => ?_⟩
  simp [ContinuousLinearMap.reApplyInnerSelf, toOp, PiLp.inner_apply, Matrix.mulVec_diagonal]
  nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]

/-- The sensor as an operator has the form `H₀ - iG + θV`, with `H₀ = σ_x`, `G = diag(0, 2)` and
`V = σ_z`. -/
theorem toOp_epSensor (θ : ℝ) : toOp (epSensor θ)
    = lossyHamiltonian (toOp σ_x) (toOp (Matrix.diagonal ![0, 2])) (toOp σ_z) θ := by
  rw [epSensor_eq_passive]
  simp only [toOp, lossyHamiltonian, map_add, map_sub, map_smul]

/-- **The sensor with the loss term.** At and near the exceptional point
`P F + (∂P)² / P ≤ 4t²`, for every `θ` and every unit input. -/
theorem epSensor_precision_add_le {ψ : EuclideanSpace ℂ (Fin 2)} (hψ : ‖ψ‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) (θ : ℝ) :
    ‖propagator (toOp (epSensor θ)) t ψ‖ ^ 2 *
        pureStateQFI (normalizedState fun θ => propagator (toOp (epSensor θ)) t ψ) θ
        + deriv (fun θ => ‖propagator (toOp (epSensor θ)) t ψ‖ ^ 2) θ ^ 2
          / ‖propagator (toOp (epSensor θ)) t ψ‖ ^ 2
      ≤ 4 * t ^ 2 := by
  have h := normSq_mul_pureStateQFI_add_le (isSelfAdjoint_toOp σ_x_hermitian) isPositive_loss
    (isSelfAdjoint_toOp σ_z_hermitian) hψ ht θ
  rw [norm_toOp_σ_z, one_pow, mul_one] at h
  simp only [toOp_epSensor]
  exact h

/-- **At and near the exceptional point the information per input is at most `4t²`**, for every
`θ`, although the eigenvalue splitting per unit of `θ` is unbounded
(`tendsto_epSplitting_div`). -/
theorem epSensor_precision_le {ψ : EuclideanSpace ℂ (Fin 2)} (hψ : ‖ψ‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) (θ : ℝ) :
    ‖propagator (toOp (epSensor θ)) t ψ‖ ^ 2 *
        pureStateQFI (normalizedState fun θ => propagator (toOp (epSensor θ)) t ψ) θ
      ≤ 4 * t ^ 2 :=
  (le_add_of_nonneg_right (by positivity)).trans (epSensor_precision_add_le hψ ht θ)

/-- **Unbounded splitting, bounded information.** For one and the same sensor: the matrix is not
diagonalizable at `θ = 0`, the eigenvalue splitting divided by `|θ|` tends to infinity as `θ → 0`,
and `P F + (∂P)² / P` is at most `4t²` for every unit input, every time `t ≥ 0` and every `θ`,
including `θ = 0`. -/
theorem epSensor_splitting_unbounded_and_precision_bounded :
    (¬ ∃ (P : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
      IsUnit P ∧ epSensor 0 * P = P * Matrix.diagonal d) ∧
    Tendsto (fun θ : ℝ => epSplitting θ / |θ|) (𝓝[≠] 0) atTop ∧
    ∀ ψ : EuclideanSpace ℂ (Fin 2), ‖ψ‖ = 1 → ∀ t : ℝ, 0 ≤ t → ∀ θ : ℝ,
      ‖propagator (toOp (epSensor θ)) t ψ‖ ^ 2 *
          pureStateQFI (normalizedState fun θ => propagator (toOp (epSensor θ)) t ψ) θ
          + deriv (fun θ => ‖propagator (toOp (epSensor θ)) t ψ‖ ^ 2) θ ^ 2
            / ‖propagator (toOp (epSensor θ)) t ψ‖ ^ 2
        ≤ 4 * t ^ 2 :=
  ⟨epSensor_zero_not_diagonalizable, tendsto_epSplitting_div,
    fun _ hψ _ ht θ => epSensor_precision_add_le hψ ht θ⟩

/-- The input `(1, 1)/√2`. -/
noncomputable def plusState : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun _ => ((√2 : ℝ) : ℂ)⁻¹

/-- The input `(1, 1)/√2` is a unit vector. -/
theorem norm_plusState : ‖plusState‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [plusState]

open scoped Matrix.Norms.L2Operator in
/-- `exp(a σ_z) = diag(exp a, exp(-a))`. -/
theorem exp_smul_toOp_σ_z (a : ℂ) :
    NormedSpace.exp (a • toOp σ_z) = toOp (Matrix.diagonal ![Complex.exp a, Complex.exp (-a)]) := by
  have hc : Continuous (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toLinearEquiv.toLinearMap
  let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h := NormedSpace.map_exp (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) hc (a • σ_z)
  rw [map_smul] at h
  refine h.symm.trans ?_
  rw [σ_z_eq_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 2
  funext i
  rw [Pi.coe_exp]
  fin_cases i <;> simp [Complex.exp_eq_exp_ℂ]

/-- **The bound is attained without loss and without an exceptional point.** For `G = 0`,
`H₀ = 0`, `V = σ_z` and the input `(1, 1)/√2`, nothing is lost and the information per input is
`4t²‖V‖² = 4t²`, at every `θ` and `t`. -/
theorem precision_attained (t θ : ℝ) :
    ‖outputState 0 0 (toOp σ_z) plusState t θ‖ = 1 ∧
    ‖outputState 0 0 (toOp σ_z) plusState t θ‖ ^ 2 *
        pureStateQFI (normalizedState (outputState 0 0 (toOp σ_z) plusState t)) θ
      = 4 * t ^ 2 * ‖toOp σ_z‖ ^ 2 := by
  set φ := outputState 0 0 (toOp σ_z) plusState t with hφdef
  have hd := hasDerivAt_outputState_zero_zero (toOp σ_z) plusState t θ
  rw [← hφdef] at hd
  have hs : ‖((√2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, inv_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨a, b, ha, hb, hval⟩ : ∃ a b : ℂ, ‖a‖ ^ 2 = 1 / 2 ∧ ‖b‖ ^ 2 = 1 / 2 ∧
      φ θ = WithLp.toLp 2 ![a, b] := by
    refine ⟨Complex.exp (((-(t * θ) : ℝ) : ℂ) * I) * ((√2 : ℝ) : ℂ)⁻¹,
      Complex.exp (((t * θ : ℝ) : ℂ) * I) * ((√2 : ℝ) : ℂ)⁻¹, ?_, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hs]
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hs]
    · rw [hφdef, outputState_zero_zero, exp_smul_toOp_σ_z]
      ext i
      fin_cases i <;> simp [toOp, plusState]
  have hV : toOp σ_z (φ θ) = WithLp.toLp 2 ![a, -b] := by
    rw [hval]
    ext i
    fin_cases i <;> simp [toOp, σ_z]
  have hn1 : ‖φ θ‖ = 1 := by
    have hn : ‖φ θ‖ ^ 2 = 1 := by
      rw [hval, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ha, hb]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hn
  have hdn : ‖(-(I * (t : ℂ))) • toOp σ_z (φ θ)‖ ^ 2 = t ^ 2 := by
    rw [norm_smul, mul_pow, hV, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, ha, hb, norm_mul,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, sq_abs]
    ring
  have hin : inner ℂ (φ θ) ((-(I * (t : ℂ))) • toOp σ_z (φ θ)) = 0 := by
    have h1 : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [inner_smul_right, hV, hval, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, neg_mul, h1, ha, hb]
    ring
  refine ⟨hn1, ?_⟩
  rw [normSq_mul_pureStateQFI hd (norm_ne_zero_iff.1 (by rw [hn1]; exact one_ne_zero)), hdn, hin,
    norm_toOp_σ_z]
  simp

/-! ### A spectrum that is not symmetric about zero -/

/-- `diag(0, 1)` is self-adjoint. -/
theorem isSelfAdjoint_toOp_zero_one : IsSelfAdjoint (toOp (Matrix.diagonal ![0, 1])) := by
  refine isSelfAdjoint_toOp ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The spectrum of `diag(0, 1)` lies in `[0, 1]`, since `diag(0, 1)` is a projection. -/
theorem spectrum_toOp_zero_one_subset :
    spectrum ℝ (toOp (Matrix.diagonal ![0, 1])) ⊆ Set.Icc 0 1 := by
  have h : IsIdempotentElem (toOp (Matrix.diagonal ![0, 1])) := by
    rw [IsIdempotentElem, toOp, ← map_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    funext i
    fin_cases i <;> simp
  refine (h.spectrum_subset ℝ).trans ?_
  rintro x (rfl | rfl) <;> simp

open scoped Matrix.Norms.L2Operator in
/-- The norm of `diag(0, 1)` is `1`, so `4t²‖V‖² = 4t²` for `V = diag(0, 1)`. -/
theorem norm_toOp_zero_one : ‖toOp (Matrix.diagonal ![0, 1])‖ = 1 := by
  have h : ‖toOp (Matrix.diagonal ![0, 1])‖ = ‖Matrix.diagonal ![(0 : ℂ), 1]‖ := rfl
  rw [h, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
  · fin_cases i <;> simp
  · simpa using norm_le_pi_norm (![(0 : ℂ), 1]) 1

/-- **For `V = diag(0, 1)`, `G = 0` and `H₀ = 0` the largest information per input is `t²`**, a
quarter of `4t²‖V‖² = 4t²` (`norm_toOp_zero_one`). -/
theorem isGreatest_precision_zero_one (t θ : ℝ) :
    IsGreatest ((fun ψ => ‖outputState 0 0 (toOp (Matrix.diagonal ![0, 1])) ψ t θ‖ ^ 2 *
      pureStateQFI (normalizedState (outputState 0 0 (toOp (Matrix.diagonal ![0, 1])) ψ t)) θ) ''
        Metric.sphere 0 1) (t ^ 2) := by
  have h := isGreatest_lossless_precision isSelfAdjoint_toOp_zero_one
    spectrum_toOp_zero_one_subset (e := EuclideanSpace.single 0 1)
    (f := EuclideanSpace.single 1 1) (by simp) (by simp)
    (by ext i; fin_cases i <;> simp [toOp, Matrix.mulVec_diagonal])
    (by ext i; fin_cases i <;> simp [toOp, Matrix.mulVec_diagonal]) t θ
  simpa using h

/-- The input `(1, 1)/√2` attains the maximum `t²` of `isGreatest_precision_zero_one`. -/
theorem precision_attained_zero_one (t θ : ℝ) :
    ‖outputState 0 0 (toOp (Matrix.diagonal ![0, 1])) plusState t θ‖ ^ 2 *
        pureStateQFI
          (normalizedState (outputState 0 0 (toOp (Matrix.diagonal ![0, 1])) plusState t)) θ
      = t ^ 2 := by
  have hs : ‖((√2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, inv_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num
  have hV : toOp (Matrix.diagonal ![0, 1]) plusState
      = WithLp.toLp 2 ![0, ((√2 : ℝ) : ℂ)⁻¹] := by
    ext i
    fin_cases i <;> simp [toOp, plusState]
  have h1 : ‖toOp (Matrix.diagonal ![0, 1]) plusState‖ ^ 2 = 1 / 2 := by
    rw [hV, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hs]
    norm_num
  have h2 : ‖inner ℂ plusState (toOp (Matrix.diagonal ![0, 1]) plusState)‖ = 1 / 2 := by
    rw [hV, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [plusState, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, zero_mul,
      zero_add, norm_mul, RCLike.norm_conj]
    rw [← sq, hs]
  rw [lossless_normSq_mul_pureStateQFI isSelfAdjoint_toOp_zero_one norm_plusState, h1, h2]
  ring

/-- An instance with loss: `H₀ = σ_x`, `G = diag(0, 2)` and `V = diag(0, 1)`. The bound is `t²`,
also with the term `(∂P)² / P`. -/
example {ψ : EuclideanSpace ℂ (Fin 2)} (hψ : ‖ψ‖ = 1) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    let φ := outputState (toOp σ_x) (toOp (Matrix.diagonal ![0, 2]))
      (toOp (Matrix.diagonal ![0, 1])) ψ t
    ‖φ θ‖ ^ 2 * pureStateQFI (normalizedState φ) θ
      + deriv (fun θ => ‖φ θ‖ ^ 2) θ ^ 2 / ‖φ θ‖ ^ 2 ≤ t ^ 2 := by
  have h := normSq_mul_pureStateQFI_add_le_width (isSelfAdjoint_toOp σ_x_hermitian)
    isPositive_loss isSelfAdjoint_toOp_zero_one spectrum_toOp_zero_one_subset hψ ht θ
  simpa using h

end TwoLevel

end SKEFTHawking.NonHermitian
