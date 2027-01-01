import SKEFTHawking.ExceptionalPoint
import SKEFTHawking.PauliMatrices

/-!
# An exceptional point does not lift the information per input above `4 t² ‖V‖²`

**The sensor.** Take the matrix `ptBloch 1` at its exceptional point, remove the gain by
subtracting `i`, and add a perturbation `θ σ_z`:

  `M(θ) = ptBloch 1 - i + θ σ_z = [[θ, 1], [1, -2i - θ]]`   (`epSensor_eq`).

It is passive: `M(θ) = σ_x - i diag(0, 2) + θ σ_z` (`epSensor_eq_passive`). Its eigenvalues `λ`
satisfy `(λ + i)² = (θ + i)² + 1 = θ² + 2iθ` (`epSensor_det`), so they are
`2 √(|θ| |θ + 2i|)` apart (`norm_sub_eq_epSplitting`), and the splitting divided by `|θ|` is
unbounded as `θ → 0` (`tendsto_epSplitting_div`).

**The bound.** Let `H(θ) = H₀ - iG + θV` with `H₀`, `V` self-adjoint and `G ≥ 0`, and send in
a unit vector `ψ` for a time `t ≥ 0`. The output `φ = exp(-itH(θ))ψ` is not normalized;
`P = ‖φ‖²` is the probability that the input was not lost. Let `F` be the quantum Fisher
information about `θ` of the normalized output. Then

* `exp(-itH(θ))` is a contraction (`norm_propagator_le_one`);
* `‖∂φ/∂θ‖ ≤ t‖V‖` (`norm_deriv_outputState_le`);
* `P F = 4 (‖∂φ‖² - |⟨φ, ∂φ⟩|² / P)` (`normSq_mul_pureStateQFI`);
* `P F ≤ 4 t² ‖V‖²` (`normSq_mul_pureStateQFI_le`), and also
  `P F + (∂P)² / P ≤ 4 t² ‖V‖²` (`normSq_mul_pureStateQFI_add_le`).

The bound does not contain the spectrum of `H(θ)`. It holds at the exceptional point
(`epSensor_precision_le`: `P F ≤ 4t²`), and `G = 0`, `H₀ = 0`, `V = σ_z` attains it
(`precision_attained`).

**Scope.**

* `4 t² ‖V‖²` is an upper bound, not in general the lossless maximum. For `G = 0` and `H₀ = 0`
  the largest value over the inputs is `t² (λmax - λmin)²`, where `λmin` and `λmax` are the ends
  of the spectrum of `V` (standard, not proved here). The two agree only if `λmin = -λmax`, as
  for `V = σ_z`.
* Passive systems only (`G ≥ 0`). With real gain, amplifier noise must be added; that case is
  not covered.
* The parameter enters as `θV` with `V` self-adjoint. Sensing a loss rate, driven sensors and
  inputs that depend on `θ` are not covered.
* `P F` is the information in the surviving outputs per input. The information in whether the
  input survived (the `θ`-dependence of `P`) is not counted. Its part `(∂P)² / P` is included in
  `normSq_mul_pureStateQFI_add_le`; its other part `(∂P)² / (1 - P)` is not.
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

/-- **The output changes with the parameter at rate at most `t‖V‖`.** -/
theorem norm_deriv_outputState_le {H₀ G V : E →L[ℂ] E} (hH : IsSelfAdjoint H₀)
    (hG : G.IsPositive) (hV : IsSelfAdjoint V) {ψ : E} (hψ : ‖ψ‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (θ : ℝ) : ‖deriv (outputState H₀ G V ψ t) θ‖ ≤ t * ‖V‖ := by
  refine (differentiableAt_outputState H₀ G V ψ t θ).hasDerivAt.le_of_lip' (by positivity)
    (Eventually.of_forall fun θ' => ?_)
  have h := ContinuousLinearMap.le_opNorm
    (propagator (lossyHamiltonian H₀ G V θ') t - propagator (lossyHamiltonian H₀ G V θ) t) ψ
  rw [hψ, mul_one] at h
  exact h.trans (norm_propagator_sub_le hH hG hV θ θ' ht)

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
  have h0 : ψ ≠ 0 := fun h => by simp [h] at hψ
  refine (normSq_mul_pureStateQFI_le_deriv
    (differentiableAt_outputState H₀ G V ψ t θ).hasDerivAt
    (outputState_ne_zero H₀ G V h0 t θ)).trans ?_
  have h := norm_deriv_outputState_le hH hG hV hψ ht θ
  calc _ ≤ 4 * (t * ‖V‖) ^ 2 := by gcongr
    _ = _ := by ring

/-- The same bound with the term `(∂P)² / P` added to `P F`. The Fisher information of the event
"the input survived" is `(∂P)² / P + (∂P)² / (1 - P)`; the second term is not covered. -/
theorem normSq_mul_pureStateQFI_add_le [CompleteSpace E] {H₀ G V : E →L[ℂ] E}
    (hH : IsSelfAdjoint H₀) (hG : G.IsPositive) (hV : IsSelfAdjoint V) {ψ : E} (hψ : ‖ψ‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ‖outputState H₀ G V ψ t θ‖ ^ 2 * pureStateQFI (normalizedState (outputState H₀ G V ψ t)) θ
        + deriv (fun θ => ‖outputState H₀ G V ψ t θ‖ ^ 2) θ ^ 2 / ‖outputState H₀ G V ψ t θ‖ ^ 2
      ≤ 4 * t ^ 2 * ‖V‖ ^ 2 := by
  have h0 : ψ ≠ 0 := fun h => by simp [h] at hψ
  refine (normSq_mul_pureStateQFI_add_le_deriv
    (differentiableAt_outputState H₀ G V ψ t θ).hasDerivAt
    (outputState_ne_zero H₀ G V h0 t θ)).trans ?_
  have h := norm_deriv_outputState_le hH hG hV hψ ht θ
  calc _ ≤ 4 * (t * ‖V‖) ^ 2 := by gcongr
    _ = _ := by ring

end Fisher

/-! ### The exceptional point, and a control that attains the bound -/

section TwoLevel

/-- A `2 × 2` matrix as an operator on `ℂ²` with its Euclidean norm. -/
noncomputable def toOp (M : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M

theorem isSelfAdjoint_toOp {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    IsSelfAdjoint (toOp M) :=
  (map_star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) M).symm.trans (congrArg _ hM)

theorem σ_z_eq_diagonal : σ_z = Matrix.diagonal ![(1 : ℂ), -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ_z]

open scoped Matrix.Norms.L2Operator in
theorem norm_toOp_σ_z : ‖toOp σ_z‖ = 1 := by
  have h : ‖toOp σ_z‖ = ‖σ_z‖ := rfl
  rw [h, σ_z_eq_diagonal, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
  · fin_cases i <;> simp
  · simpa using norm_le_pi_norm (![(1 : ℂ), -1]) 0

theorem isPositive_loss : (toOp (Matrix.diagonal ![0, 2])).IsPositive := by
  have h : (Matrix.diagonal ![(0 : ℂ), 2]).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ContinuousLinearMap.isPositive_def'.2 ⟨isSelfAdjoint_toOp h, fun x => ?_⟩
  simp [ContinuousLinearMap.reApplyInnerSelf, toOp, PiLp.inner_apply, Matrix.mulVec_diagonal]
  nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]

/-- **At and near the exceptional point the information per input is at most `4t²`**, for every
`θ`, although the eigenvalue splitting per unit of `θ` is unbounded
(`tendsto_epSplitting_div`). -/
theorem epSensor_precision_le {ψ : EuclideanSpace ℂ (Fin 2)} (hψ : ‖ψ‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) (θ : ℝ) :
    ‖propagator (toOp (epSensor θ)) t ψ‖ ^ 2 *
        pureStateQFI (normalizedState fun θ => propagator (toOp (epSensor θ)) t ψ) θ
      ≤ 4 * t ^ 2 := by
  have h : ∀ θ, toOp (epSensor θ)
      = lossyHamiltonian (toOp σ_x) (toOp (Matrix.diagonal ![0, 2])) (toOp σ_z) θ := fun θ => by
    rw [epSensor_eq_passive]
    simp only [toOp, lossyHamiltonian, map_add, map_sub, map_smul]
  have h2 := normSq_mul_pureStateQFI_le (isSelfAdjoint_toOp σ_x_hermitian) isPositive_loss
    (isSelfAdjoint_toOp σ_z_hermitian) hψ ht θ
  rw [norm_toOp_σ_z, one_pow, mul_one] at h2
  simp only [h]
  exact h2

/-- The input `(1, 1)/√2`. -/
noncomputable def plusState : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun _ => ((√2 : ℝ) : ℂ)⁻¹

theorem norm_plusState : ‖plusState‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [plusState]

open scoped Matrix.Norms.L2Operator in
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

end TwoLevel

end SKEFTHawking.NonHermitian
