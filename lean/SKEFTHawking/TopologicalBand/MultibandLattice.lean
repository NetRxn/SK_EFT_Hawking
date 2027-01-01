import SKEFTHawking.TopologicalBand.ChernInteger

/-!
# Lattice fluxes of a field of projections

Let `P : ℝ² → Matrix ι ι ℂ` be a `C¹` field of idempotent matrices, of any size and any rank. This
file compares the integral of `tr (P [∂₁P, ∂₂P])` over the chart `[0, 2π]²` with a sum over the
cells of a grid.

For three projections `p, a, b` let `D(p, a, b) = det (1 - p + p a b p)` (`triangleMatrix`). The
flux of a cell with the corners `P₀₀, P₁₀, P₁₁, P₀₁` is the difference of the principal logarithms
of `D(P₀₀, P₁₀, P₁₁)` and `D(P₀₀, P₀₁, P₁₁)` (`gridLog`). Each determinant belongs to a closed path,
so no frame is needed. Both paths close through the same diagonal, which cancels.

* `exists_grid_sum_gridLog`: the sum of the fluxes converges to the integral. The reason is the
  exact identity `p a b p - p = p (-(a - p)² - (b - p)² + (a - p)(b - p)) p` for idempotents. It
  expresses each determinant through products of first differences, so `C¹` regularity is enough.
* `exists_int_sum_gridLog`: if the field agrees on opposite edges of the chart, the sum is an
  integer multiple of `2π i`. The family is conjugate to a constant projection
  (`exists_conj_of_idempotent`), which splits each determinant into link numbers, and these cancel
  in pairs.

Together they give the integrality of the Chern number in `MultibandChern`. The norm on matrices is
the operator norm; all norms on a finite matrix space define the same `C¹` fields.

The flux is a frame-free form of the plaquette flux of T. Fukui, Y. Hatsugai, H. Suzuki, J. Phys.
Soc. Jpn. 74 (2005)
1674. No novelty is claimed.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix MeasureTheory Set Filter Asymptotics Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Uniform first-order expansion on a compact set -/

private theorem isBigO_one_of_continuous {E : Type*} [NormedAddCommGroup E] {g : ℝ × ℝ → E}
    (hg : Continuous g) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    (fun q : ℝ × (ℝ × ℝ) ↦ g q.2) =O[𝓝[>] 0 ×ˢ 𝓟 K] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine IsBigO.of_bound C ?_
  rw [eventually_prod_principal_iff]
  exact Eventually.of_forall fun _ x hx ↦ by simpa using hC x hx

private theorem eventually_uniform_close {E F : Type*} [NormedAddCommGroup E]
    [TopologicalSpace F] [AddZeroClass F] [ContinuousAdd F] {g : F → E}
    (hg : Continuous g) {K : Set F} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : F), ∀ x ∈ K, ‖g (x + u) - g x‖ < ε := by
  refine hK.eventually_forall_of_forall_eventually
    (P := fun u x ↦ ‖g (x + u) - g x‖ < ε) fun x _ ↦ ?_
  have hc : Continuous fun z : F × F ↦ ‖g (z.2 + z.1) - g z.2‖ := by fun_prop
  exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε)

private theorem uniform_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : ContDiff ℝ 1 f) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (v : ℝ × ℝ) :
    (fun q : ℝ × (ℝ × ℝ) ↦ f (q.2 + q.1 • v) - f q.2 - q.1 • fderiv ℝ f q.2 v)
      =o[𝓝[>] 0 ×ˢ 𝓟 K] fun q ↦ q.1 := by
  have hd : Continuous fun x ↦ fderiv ℝ f x v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [isLittleO_iff]
  intro ε hε
  have h0 : Tendsto (fun s : ℝ ↦ s • v) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ ↦ s • v := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (h0.eventually (eventually_uniform_close hd hK hε))
  rw [eventually_prod_principal_iff]
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs x hx
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ ↦ f (x + t • v) - t • fderiv ℝ f x v)
      (fderiv ℝ f (x + t • v) v - fderiv ℝ f x v) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h2 := ((hf.differentiable one_ne_zero) (x + t • v)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t : ℝ ↦ t • fderiv ℝ f x v) (fderiv ℝ f x v) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ f x v)
    exact h2.sub h3
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t (_ : t ∈ Icc 0 s) ↦ (hder t).hasDerivWithinAt) (C := ε) (fun t ht ↦ by
      refine (hball ?_ x hx).le
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.trans hs.2) s (right_mem_Icc.mpr hs.1.le)
  simp only [zero_smul, add_zero, sub_zero] at h
  rw [Real.norm_eq_abs, abs_of_pos hs.1]
  convert h using 2
  abel

/-! ## The logarithm of a determinant near the identity -/

private theorem hasDerivAt_det_line (M : Matrix ι ι ℂ) :
    HasDerivAt (fun r : ℂ ↦ det (1 + r • M)) (trace M) 0 := by
  obtain ⟨q, hq⟩ : ∃ q : Polynomial ℂ, ∀ r : ℂ,
      det (1 + r • M) = 1 + trace M * r + q.eval r * r ^ 2 :=
    ⟨_, fun r ↦ det_one_add_smul r M⟩
  simp only [hq]
  have h1 := ((hasDerivAt_id' (0 : ℂ)).const_mul (trace M)).const_add 1
  have h2 := (q.hasDerivAt (0 : ℂ)).fun_mul (hasDerivAt_pow 2 (0 : ℂ))
  exact (h1.fun_add h2).congr_deriv (by simp)

private theorem differentiable_det_one_add :
    Differentiable ℂ fun X : Matrix ι ι ℂ ↦ det (1 + X) := by
  have hentry (i j : ι) : ContDiff ℂ 1 fun X : Matrix ι ι ℂ ↦ (1 + X) i j := by
    have h := (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j)).contDiff (n := 1)
    exact (contDiff_const (c := (1 : Matrix ι ι ℂ) i j)).add h
  simp only [det_apply]
  refine Differentiable.fun_sum fun σ _ ↦ Differentiable.const_smul ?_ _
  exact (contDiff_prod fun i _ ↦ hentry _ _).differentiable one_ne_zero

private theorem hasFDerivAt_det :
    HasFDerivAt (𝕜 := ℂ) (fun X : Matrix ι ι ℂ ↦ det (1 + X))
      (LinearMap.toContinuousLinearMap (traceLinearMap ι ℂ ℂ)) 0 := by
  have h1 := (differentiable_det_one_add (ι := ι) 0).hasFDerivAt
  have he : fderiv ℂ (fun X : Matrix ι ι ℂ ↦ det (1 + X)) 0 =
      LinearMap.toContinuousLinearMap (traceLinearMap ι ℂ ℂ) := by
    refine ContinuousLinearMap.ext fun M ↦ ?_
    have hl : HasDerivAt (fun r : ℂ ↦ r • M) M 0 := by
      have h := (hasDerivAt_id' (0 : ℂ)).smul_const M
      rwa [one_smul] at h
    have h1' : HasFDerivAt (fun X : Matrix ι ι ℂ ↦ det (1 + X))
        (fderiv ℂ (fun X : Matrix ι ι ℂ ↦ det (1 + X)) 0) ((0 : ℂ) • M) := by
      rw [zero_smul]; exact h1
    have h2 := h1'.comp_hasDerivAt (0 : ℂ) hl
    exact h2.unique (hasDerivAt_det_line M)
  rwa [he] at h1

private theorem hasFDerivAt_log_det :
    HasFDerivAt (𝕜 := ℂ) (fun X : Matrix ι ι ℂ ↦ Complex.log (det (1 + X)))
      (LinearMap.toContinuousLinearMap (traceLinearMap ι ℂ ℂ)) 0 := by
  have h1 : det (1 + (0 : Matrix ι ι ℂ)) = 1 := by rw [add_zero, det_one]
  have h := (hasFDerivAt_det (ι := ι)).clog (by rw [h1]; exact Complex.one_mem_slitPlane)
  rwa [h1, inv_one, one_smul] at h

private theorem log_det_isLittleO :
    (fun X : Matrix ι ι ℂ ↦ Complex.log (det (1 + X)) - trace X) =o[𝓝 0] fun X ↦ X := by
  have h := (hasFDerivAt_log_det (ι := ι)).isLittleO
  simpa using h

/-! ## Three projections -/

private theorem triple_eq {R : Type*} [Ring R] {p a b : R} (hp : p * p = p) (ha : a * a = a)
    (hb : b * b = b) : p * a * b * p =
      p + p * (-((a - p) * (a - p)) - (b - p) * (b - p) + (a - p) * (b - p)) * p := by
  have h (x : R) : p * (p * x) = p * x := by rw [← mul_assoc, hp]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc, hp, ha, hb, h]
  abel

/-- The matrix whose determinant is the product of the three link determinants around the triangle
`p → a → b → p`: it is `p a b p` on the range of `p` and the identity on the kernel. -/
def triangleMatrix (p a b : Matrix ι ι ℂ) : Matrix ι ι ℂ := 1 - p + p * a * b * p

/-- The difference of the principal logarithms of the determinants of the paths `p → a → c` and
`p → b → c`. -/
def cellLog (p a c b : Matrix ι ι ℂ) : ℂ :=
  Complex.log (triangleMatrix p a c).det - Complex.log (triangleMatrix p b c).det

/-- Two members of a continuous family of idempotents on a connected space are conjugate. -/
theorem exists_conj_of_idempotent {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {P : X → Matrix ι ι ℂ} (hc : Continuous P) (hi : ∀ x, P x * P x = P x) (x y : X) :
    ∃ S : (Matrix ι ι ℂ)ˣ, P x * S = S * P y := by
  have hsymm : Std.Symm fun x y ↦ ∃ S : (Matrix ι ι ℂ)ˣ, P x * S = S * P y := ⟨by
    rintro x y ⟨S, hS⟩
    exact ⟨S⁻¹, by
      rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hS, Units.mul_inv_cancel_right]⟩⟩
  refine PreconnectedSpace.induction₂ (fun x y ↦ ∃ S : (Matrix ι ι ℂ)ˣ, P x * S = S * P y)
    (fun x ↦ ?_) ⟨?_⟩ x y
  · have hT : Continuous fun y ↦ P x * P y + (1 - P x) * (1 - P y) := by fun_prop
    have h1 : P x * P x + (1 - P x) * (1 - P x) = 1 := by
      have h := hi x
      simp only [mul_sub, sub_mul, mul_one, one_mul, h]
      abel
    have hu : ∀ᶠ y in 𝓝 x, IsUnit (P x * P y + (1 - P x) * (1 - P y)) :=
      hT.continuousAt.eventually (by
        beta_reduce; rw [h1]; exact Units.isOpen.mem_nhds isUnit_one)
    filter_upwards [hu] with y ⟨S, hS⟩
    refine ⟨S, ?_⟩
    rw [hS]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hi x]
    simp only [mul_assoc, hi y]
    abel
  · rintro x y z ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨S * T, by rw [Units.val_mul, ← mul_assoc, hS, mul_assoc, hT, mul_assoc]⟩

/-- For a continuous family of idempotents on a connected space, the determinant of a triangle is
the product of three link numbers, each of which depends only on the two projections of its link. -/
private theorem exists_link {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {P : X → Matrix ι ι ℂ} (hc : Continuous P) (hi : ∀ x, P x * P x = P x) (x₀ : X) :
    ∃ u : Matrix ι ι ℂ → Matrix ι ι ℂ → ℂ, ∀ x y z,
      (triangleMatrix (P x) (P y) (P z)).det =
        u (P x) (P y) * u (P y) (P z) * u (P z) (P x) := by
  classical
  set E := P x₀ with hE
  have hEE : E * E = E := hi x₀
  let S (Q : Matrix ι ι ℂ) : (Matrix ι ι ℂ)ˣ :=
    if h : ∃ S : (Matrix ι ι ℂ)ˣ, Q * S = S * E then h.choose else 1
  have hS (x : X) : P x * S (P x) = S (P x) * E := by
    have h := exists_conj_of_idempotent hc hi x x₀
    simp only [S, hE] at h ⊢
    rw [dite_eq_left h]
    exact h.choose_spec
  have hS1 (x : X) : S (P x) * E * ((S (P x))⁻¹ : (Matrix ι ι ℂ)ˣ) = P x := by
    rw [← hS, Units.mul_inv_cancel_right]
  refine ⟨fun A B ↦ (1 - E + E * ((S A)⁻¹ : (Matrix ι ι ℂ)ˣ) * S B * E).det, fun x y z ↦ ?_⟩
  rw [← det_mul, ← det_mul]
  have hm (a b : Matrix ι ι ℂ) : (1 - E + E * a * E) * (1 - E + E * b * E) =
      1 - E + E * (a * E * b) * E := by
    have h (x : Matrix ι ι ℂ) : E * (E * x) = E * x := by rw [← mul_assoc, hEE]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hEE, h, mul_one, one_mul]
    abel
  have h3 : 1 - E + E * (((S (P x))⁻¹ : (Matrix ι ι ℂ)ˣ) * S (P y) * E *
      (((S (P y))⁻¹ : (Matrix ι ι ℂ)ˣ) * S (P z)) * E *
        (((S (P z))⁻¹ : (Matrix ι ι ℂ)ˣ) * S (P x))) * E =
      ((S (P x))⁻¹ : (Matrix ι ι ℂ)ˣ) * triangleMatrix (P x) (P y) (P z) * S (P x) := by
    have h4 : E * ((S (P x))⁻¹ : (Matrix ι ι ℂ)ˣ) = ((S (P x))⁻¹ : (Matrix ι ι ℂ)ˣ) * P x := by
      rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, hS1]
    have e1 : E * (((S (P x))⁻¹ : (Matrix ι ι ℂ)ˣ) * S (P y) * E *
        (((S (P y))⁻¹ : (Matrix ι ι ℂ)ˣ) * S (P z)) * E *
          (((S (P z))⁻¹ : (Matrix ι ι ℂ)ˣ) * S (P x))) * E =
        E * ((S (P x))⁻¹ : (Matrix ι ι ℂ)ˣ) * (S (P y) * E * ((S (P y))⁻¹ : (Matrix ι ι ℂ)ˣ)) *
          (S (P z) * E * ((S (P z))⁻¹ : (Matrix ι ι ℂ)ˣ)) * (S (P x) * E) := by
      simp only [mul_assoc]
    rw [e1, hS1, hS1, h4, ← hS, triangleMatrix]
    have e2 : ((S (P x))⁻¹ : (Matrix ι ι ℂ)ˣ) * (1 - P x) * S (P x) = 1 - E := by
      rw [mul_assoc, sub_mul, one_mul, hS, mul_sub, Units.inv_mul, Units.inv_mul_cancel_left]
    rw [mul_add, add_mul, e2]
    simp only [mul_assoc]
  have h5 := hm (((S (P x))⁻¹ : (Matrix ι ι ℂ)ˣ) * S (P y))
    (((S (P y))⁻¹ : (Matrix ι ι ℂ)ˣ) * S (P z))
  simp only [← mul_assoc] at h5 h3 ⊢
  rw [h5]
  have h6 := hm (((S (P x))⁻¹ : (Matrix ι ι ℂ)ˣ) * S (P y) * E *
    ((S (P y))⁻¹ : (Matrix ι ι ℂ)ˣ) * S (P z)) (((S (P z))⁻¹ : (Matrix ι ι ℂ)ˣ) * S (P x))
  simp only [← mul_assoc] at h6
  rw [h6, h3]
  rw [det_mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-! ## One small cell -/

/-- The trace `tr (P [∂₁P, ∂₂P])` of a matrix field over the momentum plane. -/
def curvatureTrace (P : ℝ × ℝ → Matrix ι ι ℂ) (x : ℝ × ℝ) : ℂ :=
  trace (P x * (fderiv ℝ P x (1, 0) * fderiv ℝ P x (0, 1) -
    fderiv ℝ P x (0, 1) * fderiv ℝ P x (1, 0)))

/-- The curvature trace of a `C¹` field is continuous. -/
theorem continuous_curvatureTrace {P : ℝ × ℝ → Matrix ι ι ℂ} (hP : ContDiff ℝ 1 P) :
    Continuous (curvatureTrace P) := by
  have hd (v : ℝ × ℝ) : Continuous fun x ↦ fderiv ℝ P x v :=
    (hP.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (hP.continuous.mul (((hd _).mul (hd _)).sub ((hd _).mul (hd _)))).matrix_trace

section Cell

variable {P : ℝ × ℝ → Matrix ι ι ℂ} {K : Set (ℝ × ℝ)}

private abbrev incr (P : ℝ × ℝ → Matrix ι ι ℂ) (v : ℝ × ℝ) (q : ℝ × (ℝ × ℝ)) : Matrix ι ι ℂ :=
  P (q.2 + q.1 • v) - P q.2

private abbrev lin (P : ℝ × ℝ → Matrix ι ι ℂ) (v : ℝ × ℝ) (q : ℝ × (ℝ × ℝ)) : Matrix ι ι ℂ :=
  q.1 • fderiv ℝ P q.2 v

private abbrev quad (P : ℝ × ℝ → Matrix ι ι ℂ) (v w : ℝ × ℝ) (q : ℝ × (ℝ × ℝ)) :
    Matrix ι ι ℂ :=
  P q.2 * (-(incr P v q * incr P v q) - incr P w q * incr P w q + incr P v q * incr P w q) * P q.2

private theorem lin_isBigO (hP : ContDiff ℝ 1 P) (hK : IsCompact K) (v : ℝ × ℝ) :
    lin P v =O[𝓝[>] 0 ×ˢ 𝓟 K] fun q ↦ q.1 := by
  have h := isBigO_one_of_continuous
    ((hP.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))) hK
  simpa using (isBigO_refl (fun q : ℝ × (ℝ × ℝ) ↦ q.1) (𝓝[>] 0 ×ˢ 𝓟 K)).smul h

private theorem incr_isBigO (hP : ContDiff ℝ 1 P) (hK : IsCompact K) (v : ℝ × ℝ) :
    incr P v =O[𝓝[>] 0 ×ˢ 𝓟 K] fun q ↦ q.1 :=
  ((uniform_taylor hP hK v).isBigO.add (lin_isBigO hP hK v)).congr_left fun q ↦ by
    simp [incr, lin]

private theorem incr_mul_isLittleO (hP : ContDiff ℝ 1 P) (hK : IsCompact K) (v w : ℝ × ℝ) :
    (fun q ↦ P q.2 * (incr P v q * incr P w q - lin P v q * lin P w q))
      =o[𝓝[>] 0 ×ˢ 𝓟 K] fun q ↦ q.1 ^ 2 := by
  have h1 := (uniform_taylor hP hK v).mul_isBigO (incr_isBigO hP hK w)
  have h2 := (lin_isBigO hP hK v).mul_isLittleO (uniform_taylor hP hK w)
  refine ((isBigO_one_of_continuous hP.continuous hK).mul_isLittleO (h1.add h2)).congr
    (fun q ↦ ?_) fun q ↦ by ring
  congr 1
  simp only [incr, lin]
  noncomm_ring

private theorem quad_isBigO (hP : ContDiff ℝ 1 P) (hK : IsCompact K) (v w : ℝ × ℝ) :
    quad P v w =O[𝓝[>] 0 ×ˢ 𝓟 K] fun q ↦ q.1 ^ 2 := by
  have hv := incr_isBigO hP hK v
  have hw := incr_isBigO hP hK w
  have h0 := isBigO_one_of_continuous hP.continuous hK
  exact ((h0.mul (((hv.mul hv).neg_left.sub (hw.mul hw)).add (hv.mul hw))).mul h0).congr_right
    fun q ↦ by ring

private theorem tendsto_sq_zero :
    Tendsto (fun q : ℝ × (ℝ × ℝ) ↦ q.1 ^ 2) (𝓝[>] 0 ×ˢ 𝓟 K) (𝓝 0) := by
  have h : Tendsto (fun q : ℝ × (ℝ × ℝ) ↦ q.1) (𝓝[>] 0 ×ˢ 𝓟 K) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  simpa using h.pow 2

private theorem triangleMatrix_eq (hi : ∀ x, P x * P x = P x) (v w : ℝ × ℝ) (q : ℝ × (ℝ × ℝ)) :
    triangleMatrix (P q.2) (P (q.2 + q.1 • v)) (P (q.2 + q.1 • w)) = 1 + quad P v w q := by
  rw [triangleMatrix, triple_eq (hi _) (hi _) (hi _)]
  simp only [quad, incr]
  abel

private theorem log_triangle_isLittleO (hP : ContDiff ℝ 1 P) (hi : ∀ x, P x * P x = P x)
    (hK : IsCompact K) (v w : ℝ × ℝ) :
    (fun q : ℝ × (ℝ × ℝ) ↦ Complex.log
        (triangleMatrix (P q.2) (P (q.2 + q.1 • v)) (P (q.2 + q.1 • w))).det -
          trace (quad P v w q)) =o[𝓝[>] 0 ×ˢ 𝓟 K] fun q ↦ q.1 ^ 2 := by
  simp only [triangleMatrix_eq hi]
  have h := quad_isBigO hP hK v w
  exact (log_det_isLittleO.comp_tendsto (h.trans_tendsto tendsto_sq_zero)).trans_isBigO h

private theorem eventually_det_ne_zero (hP : ContDiff ℝ 1 P) (hi : ∀ x, P x * P x = P x)
    (hK : IsCompact K) (v w : ℝ × ℝ) :
    ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝[>] 0 ×ˢ 𝓟 K,
      (triangleMatrix (P q.2) (P (q.2 + q.1 • v)) (P (q.2 + q.1 • w))).det ≠ 0 := by
  simp only [triangleMatrix_eq hi]
  have h := (quad_isBigO hP hK v w).trans_tendsto tendsto_sq_zero
  have hc : Continuous fun X : Matrix ι ι ℂ ↦ det (1 + X) := by fun_prop
  exact h.eventually (hc.continuousAt.eventually_ne (by simp))

omit [DecidableEq ι] in
private theorem trace_quad (hi : ∀ x, P x * P x = P x) (v w : ℝ × ℝ) (q : ℝ × (ℝ × ℝ)) :
    trace (quad P v w q) = trace (P q.2 * (-(incr P v q * incr P v q) -
      incr P w q * incr P w q + incr P v q * incr P w q)) := by
  rw [quad, trace_mul_comm, ← mul_assoc, hi]

/-- **The flux through one small cell.** For a `C¹` field of idempotents the logarithm of the ratio
of the two path determinants equals `h² tr (P [∂₁P, ∂₂P])` up to an error `o (h²)`, uniformly on
compact sets. Only first derivatives enter: the terms of second order are exact products of two
first differences. -/
private theorem cellLog_isLittleO (hP : ContDiff ℝ 1 P) (hi : ∀ x, P x * P x = P x)
    (hK : IsCompact K) :
    (fun q : ℝ × (ℝ × ℝ) ↦ cellLog (P q.2) (P (q.2 + q.1 • (1, 0))) (P (q.2 + q.1 • (1, 1)))
        (P (q.2 + q.1 • (0, 1))) - (q.1 : ℂ) ^ 2 * curvatureTrace P q.2)
      =o[𝓝[>] 0 ×ˢ 𝓟 K] fun q ↦ q.1 ^ 2 := by
  have hl := (log_triangle_isLittleO hP hi hK (1, 0) (1, 1)).sub
    (log_triangle_isLittleO hP hi hK (0, 1) (1, 1))
  have hE (v w : ℝ × ℝ) := incr_mul_isLittleO hP hK v w
  have hR := (((hE (1, 0) (1, 1)).sub (hE (1, 0) (1, 0))).add (hE (0, 1) (0, 1))).sub
    (hE (0, 1) (1, 1))
  have ht := ((LinearMap.toContinuousLinearMap (traceLinearMap ι ℂ ℂ)).isBigO_comp _
    (𝓝[>] 0 ×ˢ 𝓟 K)).trans_isLittleO hR
  refine (hl.add ht).congr_left fun q ↦ ?_
  have hv : fderiv ℝ P q.2 (1, 1) = fderiv ℝ P q.2 (1, 0) + fderiv ℝ P q.2 (0, 1) := by
    rw [← map_add]; simp
  have hT : (q.1 : ℂ) ^ 2 * curvatureTrace P q.2 =
      trace (P q.2 * (lin P (1, 0) q * lin P (0, 1) q - lin P (0, 1) q * lin P (1, 0) q)) := by
    have : P q.2 * (lin P (1, 0) q * lin P (0, 1) q - lin P (0, 1) q * lin P (1, 0) q) =
        (q.1 ^ 2) • (P q.2 * (fderiv ℝ P q.2 (1, 0) * fderiv ℝ P q.2 (0, 1) -
          fderiv ℝ P q.2 (0, 1) * fderiv ℝ P q.2 (1, 0))) := by
      simp only [lin, smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_sub, pow_two]
    rw [this, trace_smul, curvatureTrace, Complex.real_smul]
    push_cast
    rfl
  rw [hT, cellLog, trace_quad hi, trace_quad hi]
  have hL : lin P (1, 1) q = lin P (1, 0) q + lin P (0, 1) q := by
    simp only [lin, hv, smul_add]
  simp only [LinearMap.coe_toContinuousLinearMap', traceLinearMap_apply, hL, mul_add, mul_sub,
    mul_neg, trace_add, trace_sub, trace_neg]
  ring

private theorem cellLog_tendsto (hP : ContDiff ℝ 1 P) (hi : ∀ x, P x * P x = P x)
    (hK : IsCompact K) :
    Tendsto (fun q : ℝ × (ℝ × ℝ) ↦ cellLog (P q.2) (P (q.2 + q.1 • (1, 0)))
      (P (q.2 + q.1 • (1, 1))) (P (q.2 + q.1 • (0, 1)))) (𝓝[>] 0 ×ˢ 𝓟 K) (𝓝 0) := by
  have h1 := (cellLog_isLittleO hP hi hK).isBigO.trans_tendsto tendsto_sq_zero
  have h2 : (fun q : ℝ × (ℝ × ℝ) ↦ (q.1 ^ 2) • curvatureTrace P q.2)
      =O[𝓝[>] 0 ×ˢ 𝓟 K] fun q ↦ q.1 ^ 2 :=
    ((isBigO_refl (fun q : ℝ × (ℝ × ℝ) ↦ q.1 ^ 2) (𝓝[>] 0 ×ˢ 𝓟 K)).smul
      (isBigO_one_of_continuous (continuous_curvatureTrace hP) hK)).congr_right
        fun q ↦ by rw [smul_eq_mul, mul_one]
  have h := h1.add (h2.trans_tendsto tendsto_sq_zero)
  rw [add_zero] at h
  refine h.congr fun q ↦ ?_
  rw [Complex.real_smul, Complex.ofReal_pow, sub_add_cancel]

end Cell

/-! ## Integrals over the grid -/

private theorem cell_integral {T : ℝ × ℝ → ℂ} (hT : Continuous T) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ‖(∫ s in x.1..x.1 + h, ∫ t in x.2..x.2 + h, T (s, t)) -
      (h : ℂ) ^ 2 * T x‖ ≤ ε * h ^ 2 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_uniform_close hT hK hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh x hx
  have hh0 := hh.1.le
  have hin (s : ℝ) : ∫ t in x.2..x.2 + h, (T (s, t) - T x) =
      (∫ t in x.2..x.2 + h, T (s, t)) - h • T x := by
    have hc : Continuous fun t ↦ T (s, t) := by fun_prop
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      add_sub_cancel_left]
  have hpar : Continuous fun s ↦ ∫ t in x.2..x.2 + h, T (s, t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t ↦ T (s, t)) (μ := volume) hT _ _
  have hout : ∫ s in x.1..x.1 + h, ∫ t in x.2..x.2 + h, (T (s, t) - T x) =
      (∫ s in x.1..x.1 + h, ∫ t in x.2..x.2 + h, T (s, t)) - (h : ℂ) ^ 2 * T x := by
    simp_rw [hin]
    rw [intervalIntegral.integral_sub (hpar.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      add_sub_cancel_left, smul_smul, Complex.real_smul]
    push_cast
    ring
  rw [← hout]
  have hb (s : ℝ) (hs : s ∈ uIoc x.1 (x.1 + h)) :
      ‖∫ t in x.2..x.2 + h, (T (s, t) - T x)‖ ≤ ε * h := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun t ht ↦ ?_).trans_eq
      (by rw [add_sub_cancel_left, abs_of_nonneg hh0])
    rw [uIoc_of_le (by linarith)] at hs ht
    have hu := hball (y := (s - x.1, t - x.2)) (by
      rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_lt, abs_lt]
      have := hh.2
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2, ht.1, ht.2]) x hx
    simpa [Prod.add_def] using hu.le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq ?_
  rw [add_sub_cancel_left, abs_of_nonneg hh0]
  ring

private theorem sum_grid_integral {T : ℝ × ℝ → ℂ} (hT : Continuous T) (w : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (∫ s in w * i..w * (i + 1 : ℕ), ∫ t in w * j..w * (j + 1 : ℕ), T (s, t)) =
    ∫ s in (0 : ℝ)..w * n, ∫ t in (0 : ℝ)..w * n, T (s, t) := by
  have hpar (a b : ℝ) : Continuous fun s ↦ ∫ t in a..b, T (s, t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t ↦ T (s, t)) (μ := volume) hT _ _
  have h1 (i : ℕ) : ∑ j ∈ Finset.range n,
      (∫ s in w * i..w * (i + 1 : ℕ), ∫ t in w * j..w * (j + 1 : ℕ), T (s, t)) =
      ∫ s in w * i..w * (i + 1 : ℕ), ∫ t in (0 : ℝ)..w * n, T (s, t) := by
    rw [← intervalIntegral.integral_finsetSum fun j _ ↦ (hpar _ _).intervalIntegrable _ _]
    congr 1
    funext s
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := fun t ↦ T (s, t))
      (μ := volume) (a := fun j : ℕ ↦ w * j) (n := n)
      fun k _ ↦ (hT.comp (by fun_prop)).intervalIntegrable _ _
    simpa using h
  simp_rw [h1]
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun s ↦ ∫ t in (0 : ℝ)..w * n, T (s, t)) (μ := volume) (a := fun j : ℕ ↦ w * j) (n := n)
    fun k _ ↦ (hpar _ _).intervalIntegrable _ _
  simpa using h

/-! ## The lattice sum -/

/-- The logarithmic flux of the field `P` through the cell `(i, j)` of the grid with `n²` cells. -/
def gridLog (P : ℝ × ℝ → Matrix ι ι ℂ) (n i j : ℕ) : ℂ :=
  cellLog (P (gridPoint n i j)) (P (gridPoint n (i + 1) j)) (P (gridPoint n (i + 1) (j + 1)))
    (P (gridPoint n i (j + 1)))

private theorem gridPoint_succ (n i j : ℕ) :
    gridPoint n (i + 1) j = gridPoint n i j + (2 * Real.pi / n) • (1, 0) ∧
    gridPoint n (i + 1) (j + 1) = gridPoint n i j + (2 * Real.pi / n) • (1, 1) ∧
    gridPoint n i (j + 1) = gridPoint n i j + (2 * Real.pi / n) • (0, 1) := by
  simp [gridPoint, mul_add]

private theorem gridPoint_mem {n i j : ℕ} (hi : i < n) (hj : j < n) :
    gridPoint n i j ∈ Icc ((0 : ℝ), (0 : ℝ)) (2 * Real.pi, 2 * Real.pi) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr ((Nat.zero_le i).trans_lt hi)
  have h {m : ℕ} (hm : m < n) : 0 ≤ 2 * Real.pi / n * m ∧ 2 * Real.pi / n * m ≤ 2 * Real.pi := by
    refine ⟨by positivity, ?_⟩
    calc 2 * Real.pi / n * m ≤ 2 * Real.pi / n * n :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hm.le) (by positivity)
      _ = 2 * Real.pi := div_mul_cancel₀ _ hn.ne'
  exact ⟨Prod.le_def.mpr ⟨(h hi).1, (h hj).1⟩, Prod.le_def.mpr ⟨(h hi).2, (h hj).2⟩⟩

/-- **The lattice sum converges to the curvature integral.** On every sufficiently fine grid all
path determinants are nonzero, all logarithmic fluxes are smaller than one, and their sum differs
from `∫ tr (P [∂₁P, ∂₂P])` by at most `ε`. -/
theorem exists_grid_sum_gridLog {P : ℝ × ℝ → Matrix ι ι ℂ} (hP : ContDiff ℝ 1 P)
    (hi : ∀ x, P x * P x = P x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n ∧ (∀ i < n, ∀ j < n,
      (triangleMatrix (P (gridPoint n i j)) (P (gridPoint n (i + 1) j))
        (P (gridPoint n (i + 1) (j + 1)))).det ≠ 0 ∧
      (triangleMatrix (P (gridPoint n i j)) (P (gridPoint n i (j + 1)))
        (P (gridPoint n (i + 1) (j + 1)))).det ≠ 0 ∧ ‖gridLog P n i j‖ < 1) ∧
      ‖∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, gridLog P n i j -
        ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, curvatureTrace P (s, t)‖ ≤ ε := by
  have hK : IsCompact (Icc ((0 : ℝ), (0 : ℝ)) (2 * Real.pi, 2 * Real.pi)) := isCompact_Icc
  have hT := continuous_curvatureTrace hP
  have hη : 0 < ε / (8 * Real.pi ^ 2) := by positivity
  have h1 := eventually_prod_principal_iff.mp ((cellLog_isLittleO hP hi hK).bound hη)
  have h2 := eventually_prod_principal_iff.mp (eventually_det_ne_zero hP hi hK (1, 0) (1, 1))
  have h3 := eventually_prod_principal_iff.mp (eventually_det_ne_zero hP hi hK (0, 1) (1, 1))
  have h4 := eventually_prod_principal_iff.mp ((cellLog_tendsto hP hi hK).eventually
    (Metric.ball_mem_nhds 0 one_pos))
  have h5 := cell_integral hT hK hη
  have hn : Tendsto (fun n : ℕ ↦ 2 * Real.pi / (n : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact mem_Ioi.mpr (by positivity)
  have hall := (hn.eventually (h1.and (h2.and (h3.and (h4.and h5))))).and (eventually_gt_atTop 0)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hall
  refine ⟨n₀, fun n hge ↦ ?_⟩
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, hpos⟩ := hn₀ n hge
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
  refine ⟨hpos, fun i hi' j hj ↦ ?_, ?_⟩
  · obtain ⟨e1, e2, e3⟩ := gridPoint_succ n i j
    have hm := gridPoint_mem hi' hj
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, e2]; exact c2 _ hm
    · rw [e3, e2]; exact c3 _ hm
    · rw [gridLog, e1, e2, e3]; simpa using c4 _ hm
  · have hs := sum_grid_integral hT (2 * Real.pi / n) n
    rw [div_mul_cancel₀ _ hnR.ne'] at hs
    rw [← hs, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have hcell (i) (hi' : i ∈ Finset.range n) (j) (hj : j ∈ Finset.range n) :
        ‖gridLog P n i j - ∫ s in 2 * Real.pi / n * i..2 * Real.pi / n * (i + 1 : ℕ),
          ∫ t in 2 * Real.pi / n * j..2 * Real.pi / n * (j + 1 : ℕ), curvatureTrace P (s, t)‖ ≤
        ε / n ^ 2 := by
      obtain ⟨e1, e2, e3⟩ := gridPoint_succ n i j
      have hm := gridPoint_mem (Finset.mem_range.mp hi') (Finset.mem_range.mp hj)
      have b1 := c1 _ hm
      have b2 := c5 _ hm
      have hsucc (m : ℕ) : 2 * Real.pi / n * ((m + 1 : ℕ) : ℝ) =
          2 * Real.pi / n * m + 2 * Real.pi / n := by push_cast; ring
      rw [gridLog, e1, e2, e3, hsucc, hsucc]
      rw [norm_sub_rev] at b2
      rw [Real.norm_of_nonneg (by positivity)] at b1
      have h := (norm_add_le _ _).trans (add_le_add b1 b2)
      simp only [sub_add_sub_cancel] at h
      refine h.trans_eq ?_
      field_simp
      ring
    refine (norm_sum_le_of_le _ fun i hi' ↦ norm_sum_le_of_le _ (hcell i hi')).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp

/-- **The lattice sum is an integer multiple of `2π i`** if the field agrees on opposite edges of
the chart. The logarithms of the link numbers cancel in pairs. -/
theorem exists_int_sum_gridLog {P : ℝ × ℝ → Matrix ι ι ℂ} (hP : Continuous P)
    (hi : ∀ x, P x * P x = P x) (hx : ∀ r, P (2 * Real.pi, r) = P (0, r))
    (hy : ∀ r, P (r, 2 * Real.pi) = P (r, 0)) {n : ℕ} (hn : 0 < n)
    (hd : ∀ i < n, ∀ j < n,
      (triangleMatrix (P (gridPoint n i j)) (P (gridPoint n (i + 1) j))
        (P (gridPoint n (i + 1) (j + 1)))).det ≠ 0 ∧
      (triangleMatrix (P (gridPoint n i j)) (P (gridPoint n i (j + 1)))
        (P (gridPoint n (i + 1) (j + 1)))).det ≠ 0) :
    ∃ m : ℤ, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, gridLog P n i j =
      m * (2 * Real.pi * Complex.I) := by
  obtain ⟨u, hu⟩ := exists_link hP hi 0
  let H (i j : ℕ) := Complex.log (u (P (gridPoint n i j)) (P (gridPoint n (i + 1) j)))
  let V (i j : ℕ) := Complex.log (u (P (gridPoint n i j)) (P (gridPoint n i (j + 1))))
  have hend : 2 * Real.pi / n * n = 2 * Real.pi :=
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have hcell (i) (hi' : i ∈ Finset.range n) (j) (hj : j ∈ Finset.range n) :
      ∃ m : ℤ, gridLog P n i j =
        (H i j - H i (j + 1)) + (V (i + 1) j - V i j) + m * (2 * Real.pi * Complex.I) := by
    obtain ⟨h1, h2⟩ := hd i (Finset.mem_range.mp hi') j (Finset.mem_range.mp hj)
    have e1 := hu (gridPoint n i j) (gridPoint n (i + 1) j) (gridPoint n (i + 1) (j + 1))
    have e2 := hu (gridPoint n i j) (gridPoint n i (j + 1)) (gridPoint n (i + 1) (j + 1))
    have n1 := h1
    have n2 := h2
    rw [e1] at n1
    rw [e2] at n2
    simp only [mul_ne_zero_iff] at n1 n2
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp
      (show Complex.exp (gridLog P n i j -
        ((H i j - H i (j + 1)) + (V (i + 1) j - V i j))) = 1 by
        simp only [gridLog, cellLog, H, V, Complex.exp_sub, Complex.exp_add,
          Complex.exp_log h1, Complex.exp_log h2, Complex.exp_log n1.1.1, Complex.exp_log n1.1.2,
          Complex.exp_log n2.1.1, Complex.exp_log n2.1.2]
        rw [e1, e2]
        have := n1.1.1; have := n1.1.2; have := n1.2; have := n2.1.1; have := n2.1.2
        field_simp)
    exact ⟨m, by rw [← hm]; ring⟩
  choose! m hm using hcell
  have hH (i : ℕ) : H i n = H i 0 := by
    simp only [H, gridPoint, hend, Nat.cast_zero, mul_zero, hy]
  have hV (j : ℕ) : V n j = V 0 j := by
    simp only [V, gridPoint, hend, Nat.cast_zero, mul_zero, hx]
  have hHsum : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (H i j - H i (j + 1)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [Finset.sum_range_sub', hH, sub_self]
  have hVsum : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (V (i + 1) j - V i j) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Finset.sum_range_sub (fun i ↦ V i j), hV, sub_self]
  refine ⟨∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, m i j, ?_⟩
  rw [Finset.sum_congr rfl fun i hi' ↦ Finset.sum_congr rfl (hm i hi')]
  simp only [Finset.sum_add_distrib]
  rw [hHsum, hVsum]
  push_cast
  simp only [Finset.sum_mul, zero_add]

end

end SKEFTHawking.TopologicalBand
