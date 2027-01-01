import SKEFTHawking.TopologicalBand.MultibandLattice
import SKEFTHawking.TopologicalBand.WilsonDiracPositive

/-!
# The Chern number of a field of projections of any rank

Let `P` be a `C¹` field of idempotent matrices on the momentum plane, of any size and rank, that
agrees on opposite edges of the chart `[0, 2π]²`. Its Berry curvature is
`F = -i tr (P [∂₁P, ∂₂P])` and its Chern number is `C(P) = (2π)⁻¹ ∫ F`.

* `exists_int_eq_projectionChern`: `C(P)` is an integer.
* `projectionChern_eq_latticeChern`: on every sufficiently fine grid `C(P)` equals the lattice
  number of the phases of the overlap determinants, for every choice of orthonormal frames.
* `projectionChern_eq_of_connected`, `projectionChern_homotopy`: homotopy invariance.
* `projectionChern_one_sub`, `projectionChern_add`, `projectionChern_conj`: the complement, sums of
  orthogonal projections, and constant changes of basis.
* `projectionChern_blochProj`: for two bands `C(P)` is `continuumPauliChern`, with the same sign.
* `exists_int_eq_filledBandChern`, `filledBandChern_eq_of_gapped`: the filled bands of a gapped
  Hermitian field. Their spectral projection is smooth by `contDiffAt_fermiProjection`.

## Method

The cell fluxes of `MultibandLattice` add up to an integer multiple of `2π i` on every fine grid,
and the sum converges to the integral of `tr (P [∂₁P, ∂₂P])`. No smooth frame, no Stokes theorem and
no second derivative is used.

## Conventions and scope

The sign of `F` is that of the phases of `⟨u(k), u(k')⟩`, so that `C(P)` agrees with the lattice
number and with `continuumPauliChern`. The opposite sign `F = i tr (P [∂₁P, ∂₂P])` also occurs in
the literature. `projectionChern` is a complex number because `P` need not be Hermitian; for
Hermitian `P` the curvature is real (`projectionCurvature_im`). The grid size in the comparison
depends on the field and is not made explicit.

The results are standard: D. J. Thouless, M. Kohmoto, M. P. Nightingale, M. den Nijs, Phys. Rev.
Lett. 49 (1982) 405; J. E. Avron, R. Seiler, B. Simon, Phys. Rev. Lett. 51 (1983) 51; T. Fukui,
Y. Hatsugai, H. Suzuki, J. Phys. Soc. Jpn. 74 (2005) 1674. No novelty is claimed.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix MeasureTheory Set Filter Topology SKEFTHawking.Topological
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Curvature and Chern number -/

/-- The Berry curvature `F = -i tr (P [∂₁P, ∂₂P])` of a field of projections. The sign is that of
the connection `-i ⟨u, ∂u⟩` and of the phases of the link overlaps `⟨u(k), u(k')⟩`, as in
`continuumPauliChern` and `latticeChern`. -/
def projectionCurvature (P : ℝ × ℝ → Matrix ι ι ℂ) (x : ℝ × ℝ) : ℂ :=
  -Complex.I * curvatureTrace P x

/-- The Chern number `C(P) = (2π)⁻¹ ∫ F` of a field of projections over the chart `[0, 2π]²`. -/
def projectionChern (P : ℝ × ℝ → Matrix ι ι ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, projectionCurvature P (s, t)

omit [DecidableEq ι] in
private theorem projectionChern_eq (P : ℝ × ℝ → Matrix ι ι ℂ) :
    projectionChern P = (2 * Real.pi : ℂ)⁻¹ * (-Complex.I *
      ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, curvatureTrace P (s, t)) := by
  simp only [projectionChern, projectionCurvature, intervalIntegral.integral_const_mul]

private theorem star_fderiv {P : ℝ × ℝ → Matrix ι ι ℂ} (hh : ∀ x, (P x).IsHermitian)
    (x v : ℝ × ℝ) : (fderiv ℝ P x v)ᴴ = fderiv ℝ P x v := by
  have h : (fun y ↦ star (P y)) = P := funext hh
  have h2 := fderiv_star (𝕜 := ℝ) (f := P) (x := x)
  rw [h] at h2
  exact (DFunLike.congr_fun h2 v).symm

/-- The curvature of a field of Hermitian matrices is real. -/
theorem projectionCurvature_im {P : ℝ × ℝ → Matrix ι ι ℂ} (hh : ∀ x, (P x).IsHermitian)
    (x : ℝ × ℝ) : (projectionCurvature P x).im = 0 := by
  have hT : star (curvatureTrace P x) = -curvatureTrace P x := by
    rw [curvatureTrace, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_sub,
      conjTranspose_mul, conjTranspose_mul, star_fderiv hh, star_fderiv hh, (hh x).eq,
      trace_mul_comm, ← trace_neg, ← mul_neg, neg_sub]
  have h := congrArg Complex.re hT
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
  simp only [projectionCurvature, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im]
  linarith

/-- A change of basis by a constant invertible matrix, for instance a unitary one, does not change
the curvature. -/
theorem projectionCurvature_conj {P : ℝ × ℝ → Matrix ι ι ℂ} {x : ℝ × ℝ}
    (hP : DifferentiableAt ℝ P x) (S : (Matrix ι ι ℂ)ˣ) :
    projectionCurvature (fun y ↦ S.val * P y * (S⁻¹).val) x = projectionCurvature P x := by
  have hd (v : ℝ × ℝ) : fderiv ℝ (fun y ↦ S.val * P y * (S⁻¹).val) x v =
      S.val * fderiv ℝ P x v * (S⁻¹).val := by
    have h := (ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℂ) S.val
      (S⁻¹).val).hasFDerivAt.comp x hP.hasFDerivAt
    exact DFunLike.congr_fun h.fderiv v
  have hm (a b : Matrix ι ι ℂ) : (S.val * a * (S⁻¹).val) * (S.val * b * (S⁻¹).val) =
      S.val * (a * b) * (S⁻¹).val := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  simp only [projectionCurvature, curvatureTrace, hd, hm, ← sub_mul, ← mul_sub]
  rw [mul_assoc, trace_mul_comm, mul_assoc, Units.inv_mul, mul_one]

/-- The Chern number does not change under a constant change of basis. -/
theorem projectionChern_conj {P : ℝ × ℝ → Matrix ι ι ℂ} (hP : Differentiable ℝ P)
    (S : (Matrix ι ι ℂ)ˣ) :
    projectionChern (fun y ↦ S.val * P y * (S⁻¹).val) = projectionChern P := by
  simp only [projectionChern, projectionCurvature_conj (hP _)]

/-- The curvature of the complementary field `1 - P` is the negative of the curvature of `P`. -/
theorem projectionCurvature_one_sub (P : ℝ × ℝ → Matrix ι ι ℂ) (x : ℝ × ℝ) :
    projectionCurvature (fun y ↦ 1 - P y) x = -projectionCurvature P x := by
  simp only [projectionCurvature, curvatureTrace, fderiv_const_sub, _root_.neg_apply, neg_mul_neg,
    sub_mul, one_mul, trace_sub, trace_mul_comm (fderiv ℝ P x (1, 0)) (fderiv ℝ P x (0, 1))]
  ring

/-- The occupied and the empty bands have opposite Chern numbers. -/
theorem projectionChern_one_sub (P : ℝ × ℝ → Matrix ι ι ℂ) :
    projectionChern (fun y ↦ 1 - P y) = -projectionChern P := by
  simp only [projectionChern, projectionCurvature_one_sub, intervalIntegral.integral_neg, mul_neg]

/-! ## Orthogonal sums -/

section Sum

omit [DecidableEq ι]

private theorem cross_one {P Q P₁ P₂ Q₁ Q₂ : Matrix ι ι ℂ} (hp : P * P = P) (hq : Q * Q = Q)
    (h1 : P * Q₁ = -(P₁ * Q)) (h4 : Q * P₂ = -(Q₂ * P)) :
    trace (P * (P₁ * Q₂)) = -trace (Q * (P₂ * P₁)) ∧
    trace (P * (Q₁ * P₂)) = -trace (Q * (P₂ * P₁)) ∧
    trace (P * (Q₁ * Q₂)) = trace (Q * (P₂ * P₁)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, h4, neg_mul, trace_neg, neg_neg]
  · rw [← mul_assoc, h1, neg_mul, trace_neg, mul_assoc, trace_mul_comm, mul_assoc]
  · calc trace (P * (Q₁ * Q₂)) = trace ((P * Q₁) * (Q₂ * P)) := by
          conv_lhs => rw [← hp, mul_assoc, trace_mul_comm]
          simp only [mul_assoc]
      _ = trace (Q * (P₂ * P₁)) := by
          have h4' : Q₂ * P = -(Q * P₂) := by rw [h4, neg_neg]
          rw [h1, h4', neg_mul_neg, mul_assoc, ← mul_assoc Q, hq, trace_mul_comm, mul_assoc]

private theorem trace_sum {P Q P₁ P₂ Q₁ Q₂ : Matrix ι ι ℂ} (hp : P * P = P) (hq : Q * Q = Q)
    (h1 : P * Q₁ = -(P₁ * Q)) (h2 : P * Q₂ = -(P₂ * Q)) (h3 : Q * P₁ = -(Q₁ * P))
    (h4 : Q * P₂ = -(Q₂ * P)) :
    trace ((P + Q) * ((P₁ + Q₁) * (P₂ + Q₂) - (P₂ + Q₂) * (P₁ + Q₁))) =
      trace (P * (P₁ * P₂ - P₂ * P₁)) + trace (Q * (Q₁ * Q₂ - Q₂ * Q₁)) := by
  obtain ⟨a1, a2, a3⟩ := cross_one hp hq h1 h4
  obtain ⟨b1, b2, b3⟩ := cross_one hp hq h2 h3
  obtain ⟨c1, c2, c3⟩ := cross_one hq hp h3 h2
  obtain ⟨d1, d2, d3⟩ := cross_one hq hp h4 h1
  simp only [add_mul, mul_add, mul_sub, trace_add, trace_sub]
  linear_combination a1 + a2 + a3 - b1 - b2 - b3 + c1 + c2 - d1 - d2 + 2 * c3 - 2 * d3

end Sum

/-- **Additivity.** For two differentiable fields of idempotents with `P Q = Q P = 0` the curvature
of `P + Q` is the sum of the two curvatures. -/
theorem projectionCurvature_add {P Q : ℝ × ℝ → Matrix ι ι ℂ} (hP : Differentiable ℝ P)
    (hQ : Differentiable ℝ Q) (hp : ∀ x, P x * P x = P x) (hq : ∀ x, Q x * Q x = Q x)
    (hpq : ∀ x, P x * Q x = 0) (hqp : ∀ x, Q x * P x = 0) (x : ℝ × ℝ) :
    projectionCurvature (fun y ↦ P y + Q y) x =
      projectionCurvature P x + projectionCurvature Q x := by
  have key {A B : ℝ × ℝ → Matrix ι ι ℂ} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
      (h0 : ∀ x, A x * B x = 0) (v : ℝ × ℝ) :
      A x * fderiv ℝ B x v = -(fderiv ℝ A x v * B x) := by
    have h := (hA x).hasFDerivAt.mul' (hB x).hasFDerivAt
    have hz : (fun y ↦ A y * B y) = fun _ ↦ 0 := funext h0
    have hz' : A * B = fun _ ↦ 0 := funext h0
    rw [hz'] at h
    have h2 := DFunLike.congr_fun (h.unique (hasFDerivAt_const (0 : Matrix ι ι ℂ) x)) v
    exact eq_neg_of_add_eq_zero_left (by simpa using h2)
  have hd (v : ℝ × ℝ) : fderiv ℝ (fun y ↦ P y + Q y) x v = fderiv ℝ P x v + fderiv ℝ Q x v := by
    rw [fderiv_fun_add (hP x) (hQ x)]
    rfl
  simp only [projectionCurvature, curvatureTrace, hd]
  rw [trace_sum (hp x) (hq x) (key hP hQ hpq _) (key hP hQ hpq _) (key hQ hP hqp _)
    (key hQ hP hqp _), mul_add]

private theorem continuous_projectionCurvature {P : ℝ × ℝ → Matrix ι ι ℂ} (hP : ContDiff ℝ 1 P) :
    Continuous (projectionCurvature P) := continuous_const.mul (continuous_curvatureTrace hP)

private theorem chart_integral_add {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, (f (s, t) + g (s, t)) =
      (∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, f (s, t)) +
        ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, g (s, t) := by
  have hi {h : ℝ × ℝ → ℂ} (hh : Continuous h) (s : ℝ) :
      IntervalIntegrable (fun t ↦ h (s, t)) volume 0 (2 * Real.pi) :=
    (hh.comp (Continuous.prodMk_right s)).intervalIntegrable _ _
  have ho {h : ℝ × ℝ → ℂ} (hh : Continuous h) :
      IntervalIntegrable (fun s ↦ ∫ t in (0 : ℝ)..2 * Real.pi, h (s, t)) volume 0
        (2 * Real.pi) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t ↦ h (s, t)) (μ := volume) hh _ _).intervalIntegrable _ _
  simp_rw [intervalIntegral.integral_add (hi hf _) (hi hg _)]
  exact intervalIntegral.integral_add (ho hf) (ho hg)

/-- The Chern number of an orthogonal sum is the sum of the Chern numbers. -/
theorem projectionChern_add {P Q : ℝ × ℝ → Matrix ι ι ℂ} (hP : ContDiff ℝ 1 P)
    (hQ : ContDiff ℝ 1 Q) (hp : ∀ x, P x * P x = P x) (hq : ∀ x, Q x * Q x = Q x)
    (hpq : ∀ x, P x * Q x = 0) (hqp : ∀ x, Q x * P x = 0) :
    projectionChern (fun y ↦ P y + Q y) = projectionChern P + projectionChern Q := by
  simp only [projectionChern, projectionCurvature_add (hP.differentiable one_ne_zero)
    (hQ.differentiable one_ne_zero) hp hq hpq hqp]
  rw [chart_integral_add (continuous_projectionCurvature hP) (continuous_projectionCurvature hQ),
    mul_add]

section Blocks

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private def blockLinear : (Matrix ι ι ℂ × Matrix κ κ ℂ) →L[ℝ] Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ fromBlocks A.1 0 0 A.2
      map_add' := fun A B ↦ by simp [fromBlocks_add]
      map_smul' := fun c A ↦ by simp [fromBlocks_smul] }

private theorem contDiff_fromBlocks {P : ℝ × ℝ → Matrix ι ι ℂ} {Q : ℝ × ℝ → Matrix κ κ ℂ}
    (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) :
    ContDiff ℝ 1 fun p ↦ fromBlocks (P p) 0 0 (Q p) :=
  (blockLinear (ι := ι) (κ := κ)).contDiff.comp (hP.prodMk hQ)

/-- The Chern number of a direct sum of two fields of matrices is the sum of the Chern numbers. -/
theorem projectionChern_fromBlocks {P : ℝ × ℝ → Matrix ι ι ℂ} {Q : ℝ × ℝ → Matrix κ κ ℂ}
    (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) :
    projectionChern (fun p ↦ fromBlocks (P p) 0 0 (Q p)) =
      projectionChern P + projectionChern Q := by
  have hd (x v : ℝ × ℝ) : fderiv ℝ (fun p ↦ fromBlocks (P p) 0 0 (Q p)) x v =
      fromBlocks (fderiv ℝ P x v) 0 0 (fderiv ℝ Q x v) := by
    have h := (blockLinear (ι := ι) (κ := κ)).hasFDerivAt.comp x
      ((hP.differentiable one_ne_zero x).hasFDerivAt.prodMk
        (hQ.differentiable one_ne_zero x).hasFDerivAt)
    exact DFunLike.congr_fun h.fderiv v
  have hF (x : ℝ × ℝ) : projectionCurvature (fun p ↦ fromBlocks (P p) 0 0 (Q p)) x =
      projectionCurvature P x + projectionCurvature Q x := by
    simp only [projectionCurvature, curvatureTrace, hd, fromBlocks_multiply, Matrix.mul_sub,
      trace_sub, trace_fromBlocks, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    ring
  simp only [projectionChern, hF]
  rw [chart_integral_add (continuous_projectionCurvature hP) (continuous_projectionCurvature hQ),
    mul_add]

end Blocks

/-! ## Integrality -/

/-- **The Chern number of a field of projections is an integer.** Let `P` be a `C¹` field of
idempotent matrices of any size and rank that agrees on opposite edges of the chart `[0, 2π]²`. Then
`(2π)⁻¹ ∫ -i tr (P [∂₁P, ∂₂P])` is an integer. The matrices need not be Hermitian. -/
theorem exists_int_eq_projectionChern {P : ℝ × ℝ → Matrix ι ι ℂ} (hP : ContDiff ℝ 1 P)
    (hi : ∀ x, P x * P x = P x) (hx : ∀ r, P (2 * Real.pi, r) = P (0, r))
    (hy : ∀ r, P (r, 2 * Real.pi) = P (r, 0)) : ∃ m : ℤ, projectionChern P = m := by
  have h : projectionChern P ∈ closure (Set.range ((↑) : ℤ → ℂ)) := by
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨n₀, hn₀⟩ := exists_grid_sum_gridLog hP hi hε
    obtain ⟨hn, hd, hs⟩ := hn₀ n₀ le_rfl
    obtain ⟨m, hm⟩ := exists_int_sum_gridLog hP.continuous hi hx hy hn
      fun i hi' j hj ↦ ⟨(hd i hi' j hj).1, (hd i hi' j hj).2.1⟩
    refine ⟨m, ⟨m, rfl⟩, ?_⟩
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have he : projectionChern P - m = (2 * Real.pi : ℂ)⁻¹ * (Complex.I *
        (m * (2 * Real.pi * Complex.I) - ∫ s in (0 : ℝ)..2 * Real.pi,
          ∫ t in (0 : ℝ)..2 * Real.pi, curvatureTrace P (s, t))) := by
      rw [projectionChern_eq]
      have hI := Complex.I_mul_I
      have h3 : (2 * Real.pi : ℂ)⁻¹ * (Complex.I * (m * (2 * Real.pi * Complex.I))) = -m := by
        rw [show Complex.I * ((m : ℂ) * (2 * Real.pi * Complex.I)) =
          (2 * Real.pi) * (m * (Complex.I * Complex.I)) by ring, inv_mul_cancel_left₀ hpi, hI]
        ring
      rw [mul_sub, mul_sub, h3]
      ring
    have hnorm : ‖(2 * Real.pi : ℂ)⁻¹‖ < 1 := by
      rw [norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.two_pi_pos.le]
      exact inv_lt_one_of_one_lt₀ (by linarith [Real.pi_gt_three])
    rw [dist_eq_norm, he, norm_mul, norm_mul, Complex.norm_I, one_mul, ← hm]
    exact (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans_lt (by nlinarith)
  rw [Complex.isClosed_range_intCast.closure_eq] at h
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm.symm⟩

/-- On every sufficiently fine grid the sum of the logarithmic cell fluxes is exactly `2π i` times
the Chern number, and every single flux is smaller than one. -/
theorem exists_grid_sum_gridLog_eq {P : ℝ × ℝ → Matrix ι ι ℂ} (hP : ContDiff ℝ 1 P)
    (hi : ∀ x, P x * P x = P x) (hx : ∀ r, P (2 * Real.pi, r) = P (0, r))
    (hy : ∀ r, P (r, 2 * Real.pi) = P (r, 0)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n ∧ (∀ i < n, ∀ j < n,
      (triangleMatrix (P (gridPoint n i j)) (P (gridPoint n (i + 1) j))
        (P (gridPoint n (i + 1) (j + 1)))).det ≠ 0 ∧
      (triangleMatrix (P (gridPoint n i j)) (P (gridPoint n i (j + 1)))
        (P (gridPoint n (i + 1) (j + 1)))).det ≠ 0 ∧ ‖gridLog P n i j‖ < 1) ∧
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, gridLog P n i j =
        2 * Real.pi * Complex.I * projectionChern P := by
  obtain ⟨M, hM⟩ := exists_int_eq_projectionChern hP hi hx hy
  obtain ⟨n₀, hn₀⟩ := exists_grid_sum_gridLog hP hi one_pos
  refine ⟨n₀, fun n hge ↦ ?_⟩
  obtain ⟨hn, hd, hs⟩ := hn₀ n hge
  refine ⟨hn, hd, ?_⟩
  obtain ⟨m, hm⟩ := exists_int_sum_gridLog hP.continuous hi hx hy hn
    fun i hi' j hj ↦ ⟨(hd i hi' j hj).1, (hd i hi' j hj).2.1⟩
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hJ : ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, curvatureTrace P (s, t) =
      M * (2 * Real.pi * Complex.I) := by
    rw [projectionChern_eq, inv_mul_eq_iff_eq_mul₀ hpi] at hM
    linear_combination Complex.I * hM + (∫ s in (0 : ℝ)..2 * Real.pi,
      ∫ t in (0 : ℝ)..2 * Real.pi, curvatureTrace P (s, t)) * Complex.I_mul_I
  rw [hm, hJ, ← sub_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le,
    ← Int.cast_sub, Complex.norm_intCast] at hs
  have hlt : |((m - M : ℤ) : ℝ)| < 1 := by
    by_contra! h
    nlinarith [Real.pi_gt_three]
  have h0 : m - M = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
  rw [hm, hM, sub_eq_zero.mp h0]
  ring

/-! ## The lattice number of Fukui, Hatsugai and Suzuki -/

/-- Orthonormal frames of the ranges of the projections at the grid points, one matrix with `r`
orthonormal columns for every point of the finite torus. No relation between the frames at
different points is assumed. -/
def IsGridFrame (P : ℝ × ℝ → Matrix ι ι ℂ) {n r : ℕ} (A : Torus n n → Matrix ι (Fin r) ℂ) : Prop :=
  ∀ k, (A k)ᴴ * A k = 1 ∧ A k * (A k)ᴴ = P (gridPoint n k.1.val k.2.val)

/-- The link field of a family of frames: the phases of the overlap determinants
`det (A(k)ᴴ A(k + e_μ))`. -/
def detLink {n r : ℕ} (A : Torus n n → Matrix ι (Fin r) ℂ) : LinkField n n :=
  fun μ k ↦ phase ((A k)ᴴ * A (shift n n μ k)).det

private theorem exists_frame {Q : Matrix ι ι ℂ} (hh : Q.IsHermitian) (hi : Q * Q = Q) {r : ℕ}
    (hr : Q.rank = r) : ∃ A : Matrix ι (Fin r) ℂ, Aᴴ * A = 1 ∧ A * Aᴴ = Q := by
  have hcard : Fintype.card {i // hh.eigenvalues i ≠ 0} = r := by
    rw [← hh.rank_eq_card_non_zero_eigs, hr]
  let e : Fin r ≃ {i // hh.eigenvalues i ≠ 0} := (Fintype.equivFinOfCardEq hcard).symm
  let U : Matrix ι ι ℂ := hh.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hh.eigenvectorUnitary
  have hQ : Q = U * diagonal (fun i ↦ (hh.eigenvalues i : ℂ)) * Uᴴ := hh.spectral_theorem
  have hev (i : ι) (h : hh.eigenvalues i ≠ 0) : (hh.eigenvalues i : ℂ) = 1 := by
    have h1 : diagonal (fun i ↦ (hh.eigenvalues i : ℂ)) * diagonal (fun i ↦ (hh.eigenvalues i : ℂ))
        = diagonal (fun i ↦ (hh.eigenvalues i : ℂ)) := by
      have h2 : diagonal (fun i ↦ (hh.eigenvalues i : ℂ)) = Uᴴ * Q * U := by
        conv_rhs => rw [hQ]
        simp only [mul_assoc, hU, mul_one]
        rw [← mul_assoc, hU, one_mul]
      rw [h2]
      calc Uᴴ * Q * U * (Uᴴ * Q * U) = Uᴴ * Q * (U * Uᴴ) * Q * U := by simp only [mul_assoc]
        _ = Uᴴ * Q * U := by rw [hU', mul_one, mul_assoc Uᴴ, hi]
    rw [diagonal_mul_diagonal] at h1
    have h3 := congrFun (diagonal_injective h1) i
    have h4 : (hh.eigenvalues i : ℂ) ≠ 0 := by exact_mod_cast h
    exact mul_left_cancel₀ h4 (by rw [mul_one]; exact h3)
  refine ⟨U.submatrix id fun a ↦ (e a).1, ?_, ?_⟩
  · ext a b
    change (Uᴴ * U) (e a).1 (e b).1 = _
    have hab : (e a).1 = (e b).1 ↔ a = b := by rw [← Subtype.ext_iff, e.apply_eq_iff_eq]
    rw [hU, Matrix.one_apply, Matrix.one_apply]
    simp only [hab]
  · ext i j
    have h1 : Q i j = ∑ l, U i l * (hh.eigenvalues l : ℂ) * star (U j l) :=
      (congrFun (congrFun hQ i) j).trans (by
        rw [Matrix.mul_apply]
        simp only [mul_diagonal, conjTranspose_apply])
    rw [h1, Matrix.mul_apply]
    simp only [submatrix_apply, conjTranspose_apply, id]
    rw [Equiv.sum_comp e fun l : {i // hh.eigenvalues i ≠ 0} ↦ U i l * star (U j l),
      ← Finset.sum_subtype (Finset.univ.filter fun l ↦ hh.eigenvalues l ≠ 0) (by simp)
        (fun l ↦ U i l * star (U j l)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with h
    · rw [hev l h, mul_one]
    · rw [not_not.mp h]; simp

/-- Orthonormal frames exist on every grid: a continuous field of Hermitian projections has constant
rank `r`, and at each grid point the range of the projection has an orthonormal basis. -/
theorem exists_isGridFrame {P : ℝ × ℝ → Matrix ι ι ℂ} (hP : Continuous P)
    (hi : ∀ x, P x * P x = P x) (hh : ∀ x, (P x).IsHermitian) (n : ℕ) :
    ∃ A : Torus n n → Matrix ι (Fin (P 0).rank) ℂ, IsGridFrame P A := by
  have hr (x : ℝ × ℝ) : (P x).rank = (P 0).rank := by
    obtain ⟨S, hS⟩ := exists_conj_of_idempotent hP hi x 0
    have hd : IsUnit (S : Matrix ι ι ℂ).det := (isUnit_iff_isUnit_det _).mp S.isUnit
    rw [← rank_mul_eq_left_of_isUnit_det _ (P x) hd, hS, rank_mul_eq_right_of_isUnit_det _ _ hd]
  choose A hA using fun k : Torus n n ↦
    exists_frame (hh (gridPoint n k.1.val k.2.val)) (hi _) (hr _)
  exact ⟨A, hA⟩

private theorem det_triangle_frames {r : ℕ} {A B C : Matrix ι (Fin r) ℂ} (hA : Aᴴ * A = 1) :
    (triangleMatrix (A * Aᴴ) (B * Bᴴ) (C * Cᴴ)).det =
      (Aᴴ * B).det * (Bᴴ * C).det * (Cᴴ * A).det := by
  have h1 : triangleMatrix (A * Aᴴ) (B * Bᴴ) (C * Cᴴ) =
      1 + A * ((Aᴴ * B * (Bᴴ * C) * (Cᴴ * A) - 1) * Aᴴ) := by
    simp only [triangleMatrix, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [h1, det_one_add_mul_comm, Matrix.mul_assoc _ Aᴴ A, hA, Matrix.mul_one, add_sub_cancel,
    det_mul, det_mul]

private theorem phase_inv {a : ℂ} (ha : a ≠ 0) : phase a⁻¹ = (phase a)⁻¹ := by
  have h := phase_mul a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, show (1 : ℂ) = ((1 : Circle) : ℂ) by simp, phase_coe_circle] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem finEquiv_natCast {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = ((i.val : ℕ) : ZMod n) := by
  have h : (ZMod.finEquiv n i).val = i.val := by
    cases n with
    | zero => exact i.elim0
    | succ n => rfl
  rw [← h, ZMod.natCast_zmod_val]

private theorem sum_torus_range {n : ℕ} [NeZero n] (f : ℕ → ℕ → ℝ) :
    ∑ k : Torus n n, f k.1.val k.2.val =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f i j := by
  let e : Fin n × Fin n ≃ Torus n n :=
    Equiv.prodCongr (ZMod.finEquiv n).toEquiv (ZMod.finEquiv n).toEquiv
  rw [← Equiv.sum_comp e fun k : Torus n n ↦ f k.1.val k.2.val, Fintype.sum_prod_type]
  have h (i : Fin n) : (ZMod.finEquiv n i).val = i.val := by
    rw [finEquiv_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  have h2 (i j : Fin n) : f (e (i, j)).1.val (e (i, j)).2.val = f i.val j.val := by
    change f (ZMod.finEquiv n i).val (ZMod.finEquiv n j).val = _
    rw [h, h]
  simp only [h2]
  simp_rw [Fin.sum_univ_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j ∈ Finset.range n, f i j) n

omit [Fintype ι] [DecidableEq ι] in
private theorem field_corner {P : ℝ × ℝ → Matrix ι ι ℂ}
    (hx : ∀ r, P (2 * Real.pi, r) = P (0, r)) (hy : ∀ r, P (r, 2 * Real.pi) = P (r, 0)) {n : ℕ}
    (hn : 0 < n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    P (gridPoint n (i : ZMod n).val (j : ZMod n).val) = P (gridPoint n i j) := by
  have hend : 2 * Real.pi / n * n = 2 * Real.pi :=
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  simp only [ZMod.val_natCast, gridPoint]
  rcases hi.eq_or_lt with h1 | h1 <;> rcases hj.eq_or_lt with h2 | h2 <;>
    simp only [h1, h2, Nat.mod_self, Nat.mod_eq_of_lt, Nat.cast_zero, mul_zero, hend, hx, hy]

/-- **The Chern number is the lattice number of Fukui, Hatsugai and Suzuki on every sufficiently
fine grid.** Let `P` be a `C¹` field of Hermitian projections that agrees on opposite edges of the
chart. There is an `n₀` such that on every grid with `n ≥ n₀` and for every choice of orthonormal
frames `A(k)` at the grid points all overlap determinants `det (A(k)ᴴ A(k'))` of neighbours are
nonzero, and the lattice number of their phases is the Chern number of `P`. The statement does not
assume that `P` is Hermitian; a frame exists at a grid point only if `P` is Hermitian there, and for
Hermitian `P` frames exist by `exists_isGridFrame`. -/
theorem projectionChern_eq_latticeChern {P : ℝ × ℝ → Matrix ι ι ℂ} (hP : ContDiff ℝ 1 P)
    (hi : ∀ x, P x * P x = P x) (hx : ∀ r, P (2 * Real.pi, r) = P (0, r))
    (hy : ∀ r, P (r, 2 * Real.pi) = P (r, 0)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ {r : ℕ} (A : Torus n n → Matrix ι (Fin r) ℂ),
      IsGridFrame P A → (∀ μ k, ((A k)ᴴ * A (shift n n μ k)).det ≠ 0) ∧
        projectionChern P = latticeChern n n (detLink A) := by
  obtain ⟨n₀, hn₀⟩ := exists_grid_sum_gridLog_eq hP hi hx hy
  obtain ⟨M, hM⟩ := exists_int_eq_projectionChern hP hi hx hy
  refine ⟨n₀, fun n hge _ r A hA ↦ ?_⟩
  obtain ⟨hn, hd, hs⟩ := hn₀ n hge
  have corner (k : Torus n n) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
      A (k + ((a : ZMod n), (b : ZMod n))) * (A (k + ((a : ZMod n), (b : ZMod n))))ᴴ =
        P (gridPoint n (k.1.val + a) (k.2.val + b)) := by
    have h1 := ZMod.val_lt k.1
    have h2 := ZMod.val_lt k.2
    have hk : k + ((a : ZMod n), (b : ZMod n)) =
        (((k.1.val + a : ℕ) : ZMod n), ((k.2.val + b : ℕ) : ZMod n)) := by
      ext <;> simp
    rw [(hA _).2, hk, field_corner hx hy hn (by omega) (by omega)]
  have c00 (k : Torus n n) : A k * (A k)ᴴ = P (gridPoint n k.1.val k.2.val) := (hA k).2
  have c10 (k : Torus n n) : A (shift n n 0 k) * (A (shift n n 0 k))ᴴ =
      P (gridPoint n (k.1.val + 1) k.2.val) := by
    simpa [shiftVec] using corner k (a := 1) (b := 0) le_rfl zero_le_one
  have c01 (k : Torus n n) : A (shift n n 1 k) * (A (shift n n 1 k))ᴴ =
      P (gridPoint n k.1.val (k.2.val + 1)) := by
    simpa [shiftVec] using corner k (a := 0) (b := 1) zero_le_one le_rfl
  have c11 (k : Torus n n) : A (shift n n 1 (shift n n 0 k)) * (A (shift n n 1 (shift n n 0 k)))ᴴ =
      P (gridPoint n (k.1.val + 1) (k.2.val + 1)) := by
    simpa [shiftVec, add_assoc] using corner k (a := 1) (b := 1) le_rfl le_rfl
  have key (k : Torus n n) := hd k.1.val (ZMod.val_lt k.1) k.2.val (ZMod.val_lt k.2)
  simp only [← c00, ← c10, ← c01, ← c11, det_triangle_frames (hA _).1, mul_ne_zero_iff] at key
  have hne (μ : Fin 2) (k : Torus n n) : ((A k)ᴴ * A (shift n n μ k)).det ≠ 0 := by
    fin_cases μ
    · exact (key k).1.1.1
    · exact (key k).2.1.1.1
  refine ⟨hne, ?_⟩
  have harg (k : Torus n n) :
      plaquetteArg n n (detLink A) k = (gridLog P n k.1.val k.2.val).im := by
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨h4, h5⟩, -⟩, h6⟩ := key k
    have hexp : Complex.exp (gridLog P n k.1.val k.2.val) =
        ((A k)ᴴ * A (shift n n 0 k)).det *
          ((A (shift n n 0 k))ᴴ * A (shift n n 1 (shift n n 0 k))).det *
          (((A (shift n n 1 k))ᴴ * A (shift n n 1 (shift n n 0 k))).det)⁻¹ *
          (((A k)ᴴ * A (shift n n 1 k)).det)⁻¹ := by
      rw [gridLog, cellLog, ← c00, ← c10, ← c01, ← c11, Complex.exp_sub,
        det_triangle_frames (hA _).1, det_triangle_frames (hA _).1,
        Complex.exp_log (mul_ne_zero (mul_ne_zero h1 h2) h3),
        Complex.exp_log (mul_ne_zero (mul_ne_zero h4 h5) h3)]
      field_simp
    have hplaq : plaquette n n (detLink A) k =
        phase (Complex.exp (gridLog P n k.1.val k.2.val)) := by
      rw [hexp, phase_mul _ _ (mul_ne_zero (mul_ne_zero h1 h2) (inv_ne_zero h5)) (inv_ne_zero h4),
        phase_mul _ _ (mul_ne_zero h1 h2) (inv_ne_zero h5), phase_mul _ _ h1 h2, phase_inv h5,
        phase_inv h4]
      simp only [plaquette, detLink, shift_comm n n 0 1 k]
    have him := (Complex.abs_im_le_norm (gridLog P n k.1.val k.2.val)).trans_lt h6
    rw [abs_lt] at him
    rw [plaquetteArg, hplaq, arg_phase, ← Complex.log_im, Complex.log_exp
      (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
  have hsum := sum_plaquetteArg_eq_two_pi_mul_latticeChern n n (detLink A)
  simp only [harg] at hsum
  rw [sum_torus_range fun i j ↦ (gridLog P n i j).im] at hsum
  have h := congrArg Complex.im hs
  simp only [Complex.im_sum, hM] at h
  rw [hsum] at h
  have h2 : (2 * Real.pi * Complex.I * (M : ℂ)).im = 2 * Real.pi * M := by
    simp [Complex.mul_im]
  rw [h2] at h
  have h3 := mul_left_cancel₀ Real.two_pi_pos.ne' h
  rw [hM]
  exact_mod_cast h3.symm

/-! ## Homotopy invariance -/

private theorem continuous_chart_integral {X : Type*} [TopologicalSpace X] {f : X × (ℝ × ℝ) → ℂ}
    (hf : Continuous f) : Continuous fun x ↦
      ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, f (x, (s, t)) := by
  have h1 : Continuous fun q : X × ℝ ↦ ∫ t in (0 : ℝ)..2 * Real.pi, f (q.1, (q.2, t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : X × ℝ) t ↦ f (q.1, (q.2, t))) (μ := volume)
      (hf.comp (by fun_prop : Continuous fun q : (X × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2)))) _ _
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x s ↦ ∫ t in (0 : ℝ)..2 * Real.pi, f (x, (s, t))) (μ := volume) h1 _ _

/-- **Homotopy invariance.** Let `P x`, `x` in a connected space, be `C¹` fields of idempotents
that agree on opposite edges of the chart. If the fields and their first derivatives are jointly
continuous in the parameter and the momenta, the Chern number does not depend on the parameter. -/
theorem projectionChern_eq_of_connected {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {P : X → ℝ × ℝ → Matrix ι ι ℂ} (hP : ∀ x, ContDiff ℝ 1 (P x))
    (hc : Continuous fun q : X × (ℝ × ℝ) ↦ P q.1 q.2)
    (hc' : ∀ v, Continuous fun q : X × (ℝ × ℝ) ↦ fderiv ℝ (P q.1) q.2 v)
    (hi : ∀ x p, P x p * P x p = P x p) (hx : ∀ x r, P x (2 * Real.pi, r) = P x (0, r))
    (hy : ∀ x r, P x (r, 2 * Real.pi) = P x (r, 0)) (x y : X) :
    projectionChern (P x) = projectionChern (P y) := by
  have hF : Continuous fun q : X × (ℝ × ℝ) ↦ projectionCurvature (P q.1) q.2 :=
    continuous_const.mul (hc.mul (((hc' _).mul (hc' _)).sub ((hc' _).mul (hc' _)))).matrix_trace
  have hC : Continuous fun x ↦ projectionChern (P x) := by
    have h := continuous_chart_integral hF
    simp only [projectionChern]
    exact continuous_const.mul h
  choose m hm using fun x ↦ exists_int_eq_projectionChern (hP x) (hi x) (hx x) (hy x)
  have hmc : Continuous m := by
    rw [Complex.isClosedEmbedding_intCast.isInducing.continuous_iff]
    exact hC.congr hm
  rw [hm, hm, hmc.isConst_of_preconnectedSpace x y]

/-- Homotopy invariance for a family `P (t, p)` that is jointly `C¹` at the points with
`t ∈ [0, 1]` and consists of idempotents there. -/
theorem projectionChern_homotopy {P : ℝ × ℝ × ℝ → Matrix ι ι ℂ}
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ContDiffAt ℝ 1 P (t, p))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, P (t, p) * P (t, p) = P (t, p))
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, P (t, 2 * Real.pi, r) = P (t, 0, r))
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, P (t, r, 2 * Real.pi) = P (t, r, 0)) :
    projectionChern (fun p ↦ P (0, p)) = projectionChern fun p ↦ P (1, p) := by
  have hd (t : Icc (0 : ℝ) 1) (p v : ℝ × ℝ) :
      fderiv ℝ (fun p ↦ P (t, p)) p v = fderiv ℝ P (t, p) (0, v) := by
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) (t : ℝ) p).prodMk (hasFDerivAt_id p)
    have h2 := ((hP t t.2 p).differentiableAt one_ne_zero).hasFDerivAt.comp p h1
    exact DFunLike.congr_fun h2.fderiv v
  have hj : Continuous fun q : Icc (0 : ℝ) 1 × (ℝ × ℝ) ↦ ((q.1 : ℝ), q.2) := by fun_prop
  refine projectionChern_eq_of_connected (X := Icc (0 : ℝ) 1) (P := fun t p ↦ P (t, p))
    (fun t ↦ contDiff_iff_contDiffAt.mpr fun p ↦
      (hP t t.2 p).comp p (contDiffAt_const.prodMk contDiffAt_id))
    (continuous_iff_continuousAt.mpr fun q ↦
      ContinuousAt.comp (f := fun q : Icc (0 : ℝ) 1 × (ℝ × ℝ) ↦ ((q.1 : ℝ), q.2))
        (hP q.1 q.1.2 q.2).continuousAt hj.continuousAt)
    (fun v ↦ ?_)
    (fun t ↦ hi t t.2) (fun t ↦ hx t t.2) (fun t ↦ hy t t.2) ⟨0, by simp⟩ ⟨1, by simp⟩
  simp only [hd]
  refine continuous_iff_continuousAt.mpr fun q ↦ ?_
  have h := ((hP q.1 q.1.2 q.2).fderiv_right (m := 0) (by simp)).continuousAt
  exact (ContinuousAt.comp (f := fun q : Icc (0 : ℝ) 1 × (ℝ × ℝ) ↦ ((q.1 : ℝ), q.2)) h
    hj.continuousAt).clm_apply continuousAt_const

/-! ## Two bands -/

private theorem trace_pauli (n a b : Fin 3 → ℝ) :
    trace ((2⁻¹ : ℂ) • (1 + blochPauli n) *
      (((2⁻¹ : ℂ) • blochPauli a) * ((2⁻¹ : ℂ) • blochPauli b) -
        ((2⁻¹ : ℂ) • blochPauli b) * ((2⁻¹ : ℂ) • blochPauli a))) =
      Complex.I / 2 * (sphereAreaDensity n a b : ℝ) := by
  simp [trace, blochPauli, Matrix.mul_apply, Fin.sum_univ_two, sphereAreaDensity, dotProduct,
    Fin.sum_univ_three, cross_apply]
  ring

private def pauliLinear : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦ (2⁻¹ : ℂ) • blochPauli d
      map_add' := fun a b ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [blochPauli] <;> ring
      map_smul' := fun c a ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [blochPauli] <;> ring }

/-- The curvature of the lower band of `d · σ` is half the area density of the occupied unit vector
`-d / ‖d‖`. -/
theorem projectionCurvature_blochProj {d : ℝ × ℝ → Fin 3 → ℝ} {x : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (fun p ↦ occupiedBlochVector (d p)) x) :
    projectionCurvature (fun p ↦ blochProj (d p)) x =
      ((cartesianSphereDensity (fun p ↦ occupiedBlochVector (d p)) x / 2 : ℝ) : ℂ) := by
  have he : (fun p ↦ blochProj (d p)) =
      fun p ↦ (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        pauliLinear (occupiedBlochVector (d p)) := by
    funext p
    rw [← sphereProjector_occupiedBlochVector, sphereProjector, smul_add]
    rfl
  have hf (v : ℝ × ℝ) : fderiv ℝ (fun p ↦ blochProj (d p)) x v =
      (2⁻¹ : ℂ) • blochPauli (fderiv ℝ (fun p ↦ occupiedBlochVector (d p)) x v) := by
    have h := (pauliLinear.hasFDerivAt.comp x hd.hasFDerivAt).const_add
      ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    rw [he]
    exact DFunLike.congr_fun h.fderiv v
  rw [projectionCurvature, curvatureTrace, hf, hf, ← sphereProjector_occupiedBlochVector,
    sphereProjector, trace_pauli, cartesianSphereDensity]
  push_cast
  linear_combination (-(sphereAreaDensity (occupiedBlochVector (d x))
    (fderiv ℝ (fun p ↦ occupiedBlochVector (d p)) x (1, 0))
    (fderiv ℝ (fun p ↦ occupiedBlochVector (d p)) x (0, 1)) : ℂ) / 2) * Complex.I_mul_I

private theorem contDiff_occupiedBloch {d : ℝ × ℝ → Fin 3 → ℝ} (hd : ContDiff ℝ 2 d)
    (hg : ∀ p, d p ≠ 0) : ContDiff ℝ 2 fun p ↦ occupiedBlochVector (d p) := by
  have he : (fun p ↦ occupiedBlochVector (d p)) = fun p ↦ sphereNormalize (-d p) := by
    funext p i
    simp [sphereNormalize, occupiedBlochVector, dNormSq, smul_eq_mul]
  rw [he]
  exact contDiff_iff_contDiffAt.mpr fun p ↦
    contDiffAt_sphereNormalize hd.neg.contDiffAt (neg_ne_zero.mpr (hg p))

/-- The projection on the lower band of a `C²` field without zeros is `C²`. -/
theorem contDiff_blochProj {d : ℝ × ℝ → Fin 3 → ℝ} (hd : ContDiff ℝ 2 d) (hg : ∀ p, d p ≠ 0) :
    ContDiff ℝ 2 fun p ↦ blochProj (d p) := by
  have he : (fun p ↦ blochProj (d p)) =
      fun p ↦ (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        pauliLinear (occupiedBlochVector (d p)) := by
    funext p
    rw [← sphereProjector_occupiedBlochVector, sphereProjector, smul_add]
    rfl
  rw [he]
  exact contDiff_const.add (pauliLinear.contDiff.comp (contDiff_occupiedBloch hd hg))

/-- **Two bands.** For the lower band `P = (1 - d · σ / ‖d‖) / 2` of a `C²` field `d` without zeros
the Chern number of the projection is `continuumPauliChern d`, with the same sign. -/
theorem projectionChern_blochProj {d : ℝ × ℝ → Fin 3 → ℝ} (hd : ContDiff ℝ 2 d)
    (hg : ∀ p, d p ≠ 0) :
    projectionChern (fun p ↦ blochProj (d p)) = (continuumPauliChern d : ℂ) := by
  have hf := (contDiff_occupiedBloch hd hg).differentiable two_ne_zero
  simp only [projectionChern, projectionCurvature_blochProj (hf _),
    intervalIntegral.integral_ofReal]
  rw [continuumPauliChern_eq_sphereArea hd hg]
  simp only [intervalIntegral.integral_div]
  push_cast
  field_simp
  ring

private theorem wilsonDirac_ne_zero (p : ℝ × ℝ) : wilsonDiracD 1 p ≠ 0 := by
  intro h
  have h0 : Real.sin p.1 = 0 := congrFun h 0
  have h1 : Real.sin p.2 = 0 := congrFun h 1
  have h2 : 1 + Real.cos p.1 + Real.cos p.2 = 0 := congrFun h 2
  rcases Real.sin_eq_zero_iff_cos_eq.mp h0 with h3 | h3 <;>
    rcases Real.sin_eq_zero_iff_cos_eq.mp h1 with h4 | h4 <;> rw [h3, h4] at h2 <;>
    norm_num at h2

/-- **A field of projections with Chern number one:** the lower band of the Wilson-Dirac field at
mass one. -/
theorem projectionChern_wilsonDirac_one :
    projectionChern (fun p ↦ blochProj (wilsonDiracD 1 p)) = 1 := by
  have h : continuumPauliChern (wilsonDiracD 1) = wilsonDiracAnalyticChern 1 :=
    (occupiedPauli_integral_coordinate_identity (contDiff_wilsonDiracD 1)
      fun p _ ↦ wilsonDirac_ne_zero p).symm
  rw [projectionChern_blochProj (contDiff_wilsonDiracD 1) wilsonDirac_ne_zero, h,
    wilsonDiracAnalyticChern_one, Complex.ofReal_one]

private theorem blochProj_isHermitian (d : Fin 3 → ℝ) : (blochProj d).IsHermitian := by
  rw [IsHermitian, blochProj, conjTranspose_smul, conjTranspose_sub, conjTranspose_smul,
    (blochPauli_isHermitian _).eq, conjTranspose_one]
  simp

/-- The hypotheses of the integrality theorem and of the comparison with the lattice number hold
for a field with more than two bands and a nonzero number: two copies of the Wilson-Dirac lower band
form a field of `4 × 4` Hermitian projections of trace two with the Chern number `2`. -/
example : let P : ℝ × ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fun p ↦
      fromBlocks (blochProj (wilsonDiracD 1 p)) 0 0 (blochProj (wilsonDiracD 1 p))
    ContDiff ℝ 1 P ∧ (∀ p, P p * P p = P p) ∧ (∀ p, (P p).IsHermitian) ∧ (∀ p, trace (P p) = 2) ∧
      (∀ r, P (2 * Real.pi, r) = P (0, r)) ∧ (∀ r, P (r, 2 * Real.pi) = P (r, 0)) ∧
      projectionChern P = 2 := by
  have hs : ContDiff ℝ 2 fun p ↦ blochProj (wilsonDiracD 1 p) :=
    contDiff_blochProj (contDiff_wilsonDiracD 1) wilsonDirac_ne_zero
  have hs1 := hs.of_le one_le_two
  have hi (p : ℝ × ℝ) := blochProj_idem _ (wilsonDirac_ne_zero p)
  refine ⟨contDiff_fromBlocks hs1 hs1, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun r ↦ ?_, fun r ↦ ?_,
    ?_⟩
  · simp [fromBlocks_multiply, hi]
  · exact (blochProj_isHermitian _).fromBlocks (by simp) (blochProj_isHermitian _)
  · rw [trace_fromBlocks]
    simp [blochProj, blochPauli, trace, Fin.sum_univ_two]
    ring
  · simp [wilsonDiracD]
  · simp [wilsonDiracD]
  · rw [projectionChern_fromBlocks hs1 hs1, projectionChern_wilsonDirac_one]
    norm_num

/-! ## Filled bands of a gapped Hamiltonian -/

/-- The spectral projection of a Hermitian matrix on the eigenvalues below `μ`, defined by the
functional calculus. -/
def fermiProjection (μ : ℝ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ ↦ if x < μ then (1 : ℝ) else 0) H

private theorem continuousOn_spectrum (H : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ H) := by
  have := H.finite_real_spectrum
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

/-- The spectral projection is idempotent. -/
theorem fermiProjection_mul_self (μ : ℝ) (H : Matrix ι ι ℂ) :
    fermiProjection μ H * fermiProjection μ H = fermiProjection μ H := by
  rw [fermiProjection, ← cfc_mul _ _ H (continuousOn_spectrum H _) (continuousOn_spectrum H _)]
  congr 1
  funext x
  split_ifs <;> simp

/-- The spectral projection is Hermitian. -/
theorem fermiProjection_isHermitian (μ : ℝ) (H : Matrix ι ι ℂ) :
    (fermiProjection μ H).IsHermitian :=
  cfc_predicate (R := ℝ) (p := IsSelfAdjoint) _ H

private theorem sub_eq_cfc {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    H - algebraMap ℝ (Matrix ι ι ℂ) μ = cfc (fun x : ℝ ↦ x - μ) H := by
  have hs : IsSelfAdjoint H := hH
  rw [cfc_sub _ _ H (continuousOn_spectrum H _) (continuousOn_spectrum H _), cfc_id' ℝ H,
    cfc_const μ H]

private theorem fermi_mul_abs {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    (1 - (2 : ℝ) • fermiProjection μ H) * cfc (fun x : ℝ ↦ |x - μ|) H =
      H - algebraMap ℝ (Matrix ι ι ℂ) μ := by
  have hs : IsSelfAdjoint H := hH
  have hc := continuousOn_spectrum H
  rw [sub_eq_cfc hH, fermiProjection, ← cfc_smul _ _ H (hc _), ← cfc_one ℝ H,
    ← cfc_sub _ _ H (hc _) (hc _), ← cfc_mul _ _ H (hc _) (hc _)]
  congr 1
  funext x
  simp only [Pi.one_apply, smul_eq_mul]
  split_ifs with h
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith)]; ring

private theorem abs_mul_abs {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    cfc (fun x : ℝ ↦ |x - μ|) H * cfc (fun x : ℝ ↦ |x - μ|) H =
      (H - algebraMap ℝ (Matrix ι ι ℂ) μ) * (H - algebraMap ℝ (Matrix ι ι ℂ) μ) := by
  have hc := continuousOn_spectrum H
  rw [sub_eq_cfc hH, ← cfc_mul _ _ H (hc _) (hc _), ← cfc_mul _ _ H (hc _) (hc _)]
  congr 1
  funext x
  exact abs_mul_abs_self _

/-- The root of `|H - μ|` is Hermitian and invertible if `μ` is not an eigenvalue. -/
private theorem exists_root {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {μ : ℝ}
    (hg : μ ∉ spectrum ℝ H) : ∃ D : Matrix ι ι ℂ, Dᴴ = D ∧ IsUnit D ∧
      D * D = cfc (fun x : ℝ ↦ |x - μ|) H := by
  have hs : IsSelfAdjoint H := hH
  have hc := continuousOn_spectrum H
  refine ⟨cfc (fun x : ℝ ↦ √|x - μ|) H, cfc_predicate (R := ℝ) (p := IsSelfAdjoint) _ H, ?_, ?_⟩
  · have h1 : cfc (fun x : ℝ ↦ √|x - μ|) H * cfc (fun x : ℝ ↦ (√|x - μ|)⁻¹) H = 1 := by
      rw [← cfc_mul _ _ H (hc _) (hc _), ← cfc_one ℝ H]
      refine cfc_congr fun x hx ↦ ?_
      have : 0 < |x - μ| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hg (h ▸ hx))
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr this).ne'
    exact IsUnit.of_mul_eq_one _ h1
  · rw [← cfc_mul _ _ H (hc _) (hc _)]
    congr 1
    funext x
    exact Real.mul_self_sqrt (abs_nonneg _)

open scoped ComplexOrder in
private theorem anticomm_eq_zero {D Y : Matrix ι ι ℂ} (hD : Dᴴ = D) (hu : IsUnit D)
    (h : D * D * Y + Y * (D * D) = 0) : Y = 0 := by
  have h1 : trace ((D * Y)ᴴ * (D * Y)) + trace ((Y * D)ᴴ * (Y * D)) = 0 := by
    have h2 := congrArg (fun Z ↦ trace (Yᴴ * Z)) h
    simp only [mul_add, trace_add, mul_zero, trace_zero] at h2
    rw [← h2, conjTranspose_mul, conjTranspose_mul, hD]
    congr 1
    · simp only [mul_assoc]
    · rw [mul_assoc, trace_mul_comm]
      simp only [mul_assoc]
  have hn (Z : Matrix ι ι ℂ) : 0 ≤ trace (Zᴴ * Z) :=
    (posSemidef_conjTranspose_mul_self Z).trace_nonneg
  have h3 := (add_eq_zero_iff_of_nonneg (hn _) (hn _)).mp h1
  have h4 := trace_conjTranspose_mul_self_eq_zero_iff.mp h3.1
  exact hu.mul_right_eq_zero.mp h4

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffAt_abs {H : E → Matrix ι ι ℂ} {n : WithTop ℕ∞} (hn : n ≠ 0) {x₀ : E}
    (hH : ContDiffAt ℝ n H x₀) (hc : Continuous H) (hh : ∀ x, (H x).IsHermitian) {μ : ℝ}
    (hg : μ ∉ spectrum ℝ (H x₀)) :
    Continuous (fun x ↦ cfc (fun t : ℝ ↦ |t - μ|) (H x)) ∧
      ContDiffAt ℝ n (fun x ↦ cfc (fun t : ℝ ↦ |t - μ|) (H x)) x₀ := by
  set B : E → Matrix ι ι ℂ := fun x ↦ cfc (fun t : ℝ ↦ |t - μ|) (H x) with hB
  have hBc : Continuous B :=
    hc.cfc_of_mem_nhdsSet (s := univ) _ univ_mem (fun x ↦ hh x) (by fun_prop)
  refine ⟨hBc, ?_⟩
  obtain ⟨D, hD, hu, hDD⟩ := exists_root (hh x₀) hg
  let L : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) (B x₀) +
      (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip (B x₀)
  have hL (Y : Matrix ι ι ℂ) : L Y = B x₀ * Y + Y * B x₀ := rfl
  have hinj : Function.Injective (L : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ) := by
    refine (injective_iff_map_eq_zero _).mpr fun Y hY ↦ anticomm_eq_zero hD hu ?_
    rw [hDD]
    exact hY
  let e : Matrix ι ι ℂ ≃L[ℝ] Matrix ι ι ℂ :=
    (LinearEquiv.ofInjectiveEndo (L : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ) hinj).toContinuousLinearEquiv
  have he (Y : Matrix ι ι ℂ) : e Y = B x₀ * Y + Y * B x₀ := rfl
  have hs : ContDiffAt ℝ n (fun X : Matrix ι ι ℂ ↦ X * X) (B x₀) :=
    contDiffAt_id.mul contDiffAt_id
  have hd : HasFDerivAt (fun X : Matrix ι ι ℂ ↦ X * X)
      (e : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) (B x₀) := by
    refine ((hasFDerivAt_id (𝕜 := ℝ) (B x₀)).mul' (hasFDerivAt_id (B x₀))).congr_fderiv ?_
    ext1 Y
    exact (he Y).symm
  have hψ := hs.to_localInverse hd hn
  have hleft := (hBc.continuousAt (x := x₀)).eventually
    (hs.hasStrictFDerivAt hd hn).eventually_left_inverse
  have hsq (x : E) : B x * B x = (H x - algebraMap ℝ (Matrix ι ι ℂ) μ) *
      (H x - algebraMap ℝ (Matrix ι ι ℂ) μ) := abs_mul_abs (hh x) μ
  have hS : ContDiffAt ℝ n (fun x ↦ B x * B x) x₀ := by
    simp only [hsq]
    exact (hH.sub contDiffAt_const).mul (hH.sub contDiffAt_const)
  exact (ContDiffAt.comp x₀ hψ hS).congr_of_eventuallyEq
    (hleft.mono fun x hx ↦ hx.symm)

/-- **Smoothness of the spectral projection.** Let `H` be a continuous family of Hermitian matrices
that is `Cⁿ` at `x₀`, `n ≥ 1`, and let `μ` not be an eigenvalue of `H x₀`. Then the spectral
projection of `H x` below `μ` is `Cⁿ` at `x₀`. -/
theorem contDiffAt_fermiProjection {H : E → Matrix ι ι ℂ} {n : WithTop ℕ∞} (hn : n ≠ 0) {x₀ : E}
    (hH : ContDiffAt ℝ n H x₀) (hc : Continuous H) (hh : ∀ x, (H x).IsHermitian) {μ : ℝ}
    (hg : μ ∉ spectrum ℝ (H x₀)) : ContDiffAt ℝ n (fun x ↦ fermiProjection μ (H x)) x₀ := by
  obtain ⟨hBc, hB⟩ := contDiffAt_abs hn hH hc hh hg
  obtain ⟨D, -, hu, hDD⟩ := exists_root (hh x₀) hg
  obtain ⟨u, hu'⟩ := hu.mul hu
  rw [hDD] at hu'
  have hinv : ContDiffAt ℝ n (fun x ↦ Ring.inverse (cfc (fun t : ℝ ↦ |t - μ|) (H x))) x₀ := by
    have h := contDiffAt_ringInverse ℝ u (n := n)
    rw [hu'] at h
    exact h.comp x₀ hB
  have hunit : ∀ᶠ x in 𝓝 x₀, IsUnit (cfc (fun t : ℝ ↦ |t - μ|) (H x)) :=
    hBc.continuousAt.eventually (Units.isOpen.mem_nhds ⟨u, hu'⟩)
  have hS : ContDiffAt ℝ n (fun x ↦ (1 / 2 : ℝ) • (1 - (H x - algebraMap ℝ (Matrix ι ι ℂ) μ) *
      Ring.inverse (cfc (fun t : ℝ ↦ |t - μ|) (H x)))) x₀ :=
    (contDiffAt_const.sub ((hH.sub contDiffAt_const).mul hinv)).const_smul _
  refine hS.congr_of_eventuallyEq (hunit.mono fun x hx ↦ ?_)
  beta_reduce
  rw [← fermi_mul_abs (hh x) μ, Ring.mul_inverse_cancel_right _ _ hx, sub_sub_cancel, smul_smul]
  norm_num

end Smooth

/-- **The Chern number of the filled bands is an integer.** Let `H` be a `C¹` field of Hermitian
matrices of any size that agrees on opposite edges of the chart, and let `μ` lie in a gap, so that
it is not an eigenvalue of `H(k)` for any `k`. Then the Chern number of the spectral projection
below `μ` is an integer. -/
theorem exists_int_eq_filledBandChern {H : ℝ × ℝ → Matrix ι ι ℂ} (hH : ContDiff ℝ 1 H)
    (hh : ∀ k, (H k).IsHermitian) {μ : ℝ} (hg : ∀ k, μ ∉ spectrum ℝ (H k))
    (hx : ∀ r, H (2 * Real.pi, r) = H (0, r)) (hy : ∀ r, H (r, 2 * Real.pi) = H (r, 0)) :
    ∃ m : ℤ, projectionChern (fun k ↦ fermiProjection μ (H k)) = m :=
  exists_int_eq_projectionChern
    (contDiff_iff_contDiffAt.mpr fun k ↦
      contDiffAt_fermiProjection one_ne_zero hH.contDiffAt hH.continuous hh (hg k))
    (fun _ ↦ fermiProjection_mul_self _ _) (fun r ↦ by simp only [hx]) fun r ↦ by simp only [hy]

/-- **The Chern number of the filled bands changes only if the gap closes.** If a `C¹` family
`H (t, k)` of Hermitian matrices agrees on opposite edges and the fixed level `μ` stays in the gap
for all `t ∈ [0, 1]`, the filled bands at `t = 0` and `t = 1` have the same Chern number. -/
theorem filledBandChern_eq_of_gapped {H : ℝ × ℝ × ℝ → Matrix ι ι ℂ} (hH : ContDiff ℝ 1 H)
    (hh : ∀ q, (H q).IsHermitian) {μ : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, μ ∉ spectrum ℝ (H (t, k)))
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, H (t, 2 * Real.pi, r) = H (t, 0, r))
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, H (t, r, 2 * Real.pi) = H (t, r, 0)) :
    projectionChern (fun k ↦ fermiProjection μ (H (0, k))) =
      projectionChern fun k ↦ fermiProjection μ (H (1, k)) :=
  projectionChern_homotopy (P := fun q ↦ fermiProjection μ (H q))
    (fun t ht k ↦ contDiffAt_fermiProjection one_ne_zero hH.contDiffAt hH.continuous hh (hg t ht k))
    (fun _ _ _ ↦ fermiProjection_mul_self _ _) (fun t ht r ↦ by simp only [hx t ht])
    fun t ht r ↦ by simp only [hy t ht]

private theorem spectrum_blochPauli {d : Fin 3 → ℝ} {x : ℝ} (hx : x ∈ spectrum ℝ (blochPauli d)) :
    x ^ 2 = dNormSq d := by
  have hH := blochPauli_isHermitian d
  have hs : IsSelfAdjoint (blochPauli d) := hH
  have hc := continuousOn_spectrum (blochPauli d)
  have h : cfc (fun x : ℝ ↦ x * x) (blochPauli d) = cfc (fun _ : ℝ ↦ dNormSq d) (blochPauli d) := by
    rw [cfc_mul _ _ _ (hc _) (hc _), cfc_id' ℝ _, cfc_const _ _, blochPauli_sq,
      Algebra.algebraMap_eq_smul_one]
    ext i j
    simp [Matrix.smul_apply]
  have h2 := (cfc_eq_cfc_iff_eqOn hs (hc _) (hc _)).mp h hx
  rw [pow_two]
  exact h2

/-- For the two-band Hamiltonian `d · σ` with `d ≠ 0` the value `0` lies in the gap. -/
theorem zero_notMem_spectrum_blochPauli {d : Fin 3 → ℝ} (hd : d ≠ 0) :
    (0 : ℝ) ∉ spectrum ℝ (blochPauli d) := fun h ↦ by
  have h1 := spectrum_blochPauli h
  have h2 := Real.sqrt_pos.mp (blochPauli_gap_pos d hd)
  linarith [h1 ▸ h2, show (0 : ℝ) ^ 2 = 0 by norm_num]

/-- For the two-band Hamiltonian `d · σ` the spectral projection below `0` is `blochProj d`. -/
theorem fermiProjection_blochPauli {d : Fin 3 → ℝ} (hd : d ≠ 0) :
    fermiProjection 0 (blochPauli d) = blochProj d := by
  have hH := blochPauli_isHermitian d
  have hs : IsSelfAdjoint (blochPauli d) := hH
  have hc := continuousOn_spectrum (blochPauli d)
  have hr := blochPauli_gap_pos d hd
  have h : fermiProjection 0 (blochPauli d) =
      cfc (fun x : ℝ ↦ 2⁻¹ - (2⁻¹ * (√(dNormSq d))⁻¹) * x) (blochPauli d) := by
    refine cfc_congr fun x hx ↦ ?_
    have h1 := spectrum_blochPauli hx
    have h2 : √(dNormSq d) = |x| := by rw [← h1, Real.sqrt_sq_eq_abs]
    have h3 : |x| ≠ 0 := by rw [← h2]; exact hr.ne'
    rw [h2]
    split_ifs with h4
    · rw [abs_of_neg h4, inv_neg]
      linear_combination (-(1 / 2) : ℝ) * mul_inv_cancel₀ h4.ne
    · rw [abs_of_nonneg (not_lt.mp h4)] at h3 ⊢
      field_simp
      ring
  rw [h, cfc_sub _ _ _ (hc _) (hc _), cfc_const _ _, cfc_const_mul _ _ _ (hc _), cfc_id' ℝ _,
    blochProj, Algebra.algebraMap_eq_smul_one]
  ext i j
  simp [Matrix.smul_apply, mul_sub, mul_assoc]

/-- The Wilson-Dirac Hamiltonian at mass one satisfies all hypotheses of
`exists_int_eq_filledBandChern` with `μ = 0`, and the number of its filled band is `1`. -/
example : ContDiff ℝ 1 (fun k ↦ blochPauli (wilsonDiracD 1 k)) ∧
    (∀ k, (blochPauli (wilsonDiracD 1 k)).IsHermitian) ∧
    (∀ k, (0 : ℝ) ∉ spectrum ℝ (blochPauli (wilsonDiracD 1 k))) ∧
    (∀ r, blochPauli (wilsonDiracD 1 (2 * Real.pi, r)) = blochPauli (wilsonDiracD 1 (0, r))) ∧
    (∀ r, blochPauli (wilsonDiracD 1 (r, 2 * Real.pi)) = blochPauli (wilsonDiracD 1 (r, 0))) ∧
    projectionChern (fun k ↦ fermiProjection 0 (blochPauli (wilsonDiracD 1 k))) = 1 := by
  refine ⟨?_, fun _ ↦ blochPauli_isHermitian _,
    fun k ↦ zero_notMem_spectrum_blochPauli (wilsonDirac_ne_zero k), fun r ↦ by simp [wilsonDiracD],
    fun r ↦ by simp [wilsonDiracD], ?_⟩
  · have h : (fun k ↦ blochPauli (wilsonDiracD 1 k)) =
        fun k ↦ (2 : ℂ) • pauliLinear (wilsonDiracD 1 k) := by
      funext k
      change _ = (2 : ℂ) • ((2⁻¹ : ℂ) • blochPauli (wilsonDiracD 1 k))
      rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    rw [h]
    exact (pauliLinear.contDiff.comp (contDiff_wilsonDiracD 1)).const_smul _
  · simp only [fermiProjection_blochPauli (wilsonDirac_ne_zero _), projectionChern_wilsonDirac_one]

end

end SKEFTHawking.TopologicalBand
