import Mathlib
import SKEFTHawking.WaveEquation1D

/-!
# The Cauchy problem for the one-dimensional wave equation

`∂²u/∂t² = c² ∂²u/∂x²` on `ℝ × ℝ` with data `u(0,·) = φ` and `∂ₜu(0,·) = ψ`.

* `roughWave_isClassicalWaveSolution`, `roughWave_not_continuousAt`: the pointwise predicate
  `IsClassicalWaveSolution` of `WaveEquation1D` has a solution that is continuous nowhere. It has
  zero data and is not zero, so the predicate does not determine a solution from its data. The
  reason is that `deriv` is `0` where no derivative exists.
* `IsRegularWaveSolution` adds that `u` is twice continuously differentiable as a function of two
  variables, and `SolvesWaveCauchy` adds the data.
* `solvesWaveCauchy_iff`: for `c ≠ 0`, `φ` of class `C²` and `ψ` of class `C¹` the only solution is
  d'Alembert's formula `dAlembert c φ ψ`.
* `SolvesWaveCauchy.eq_of_eqOn`: the value at `(t, x)` depends only on the data on
  `[x - |c t|, x + |c t|]`.
* `SolvesWaveCauchy.abs_le`, `SolvesWaveCauchy.abs_sub_le`: `|u(t, x)| ≤ M + |t| N` if `|φ| ≤ M` and
  `|ψ| ≤ N` on that interval, and the same bound for the difference of two solutions. These hold
  for every `c`; that the data are of class `C²` and `C¹` follows from the existence of a solution
  (`SolvesWaveCauchy.contDiff_data`).
* `WaveProblemWellPosed c` states existence, uniqueness and continuous dependence together, in the
  sense of Hadamard. The dependence is on the values of the data in the supremum norm; derivatives
  of the solutions are not controlled. `waveProblemWellPosed_iff`: it holds if and only if
  `c ≠ 0`. For `c = 0` existence fails: the solution would be `φ + t ψ`, which is not `C²` for every
  `ψ` of class `C¹`.

The formula and the argument along the characteristics `x ± c t` are due to d'Alembert (1747, from
memory). The result concerns this linear equation with constant speed on a flat line. It says
nothing about the Einstein equations. No novelty is claimed.
-/

namespace SKEFTHawking.WaveCauchyProblem

open SKEFTHawking.WaveEquation1D Set
open scoped ContDiff

/-! ## The pointwise predicate admits functions that are continuous nowhere -/

/-- The function that is `1` at irrational times and `0` at rational times. -/
noncomputable def roughWave (t _x : ℝ) : ℝ := by
  classical exact if Irrational t then 1 else 0

private theorem rough_not_continuousAt (x t : ℝ) : ¬ ContinuousAt (fun s => roughWave s x) t := by
  intro h
  obtain ⟨U, hU, hUo, htU⟩ := mem_nhds_iff.1 (h (Metric.ball_mem_nhds _ (half_pos one_pos)))
  obtain ⟨a, ha, haU⟩ := dense_irrational.exists_mem_open hUo ⟨t, htU⟩
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hUo ⟨t, htU⟩
  have h1 := hU haU
  have h2 := hU hq
  have h3 : roughWave a x = 1 := ite_eq_left ha
  have h4 : roughWave q x = 0 := ite_eq_right (Rat.not_irrational q)
  simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, h3, h4] at h1 h2
  rw [abs_lt] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- **A function that is continuous nowhere satisfies the pointwise predicate,** for every speed. It
also has zero data and is not zero. -/
theorem roughWave_isClassicalWaveSolution (c : ℝ) :
    IsClassicalWaveSolution roughWave c ∧ (∀ x, roughWave 0 x = 0) ∧
      (∀ x, partialDeriv_t roughWave 0 x = 0) ∧ roughWave √2 0 = 1 := by
  have h1 : ∀ t x, partialDeriv_t roughWave t x = 0 := fun t x =>
    deriv_zero_of_not_differentiableAt fun h => rough_not_continuousAt x t h.continuousAt
  have h2 : ∀ t x, partialDeriv_x roughWave t x = 0 := fun t x => by
    change deriv (fun _ : ℝ => roughWave t x) x = 0
    exact deriv_const _ _
  refine ⟨fun t x => ?_, fun x => ite_eq_right (by simp), h1 0, ite_eq_left irrational_sqrt_two⟩
  simp [secondPartialDeriv_t, secondPartialDeriv_x, h1, h2]

/-- As a function of two variables `roughWave` is continuous at no point. -/
theorem roughWave_not_continuousAt (p : ℝ × ℝ) :
    ¬ ContinuousAt (fun q : ℝ × ℝ => roughWave q.1 q.2) p := fun h =>
  rough_not_continuousAt p.2 p.1
    (ContinuousAt.comp (x := p.1) (f := fun s : ℝ => (s, p.2)) h (by fun_prop))

/-! ## Regular solutions -/

/-- A regular solution: `u` is twice continuously differentiable as a function of two variables and
satisfies the wave equation with speed `c`. -/
structure IsRegularWaveSolution (u : ℝ → ℝ → ℝ) (c : ℝ) : Prop where
  /-- `u` is of class `C²` in `(t, x)`. -/
  contDiff : ContDiff ℝ 2 fun p : ℝ × ℝ => u p.1 p.2
  /-- The wave equation at every point. -/
  wave : IsClassicalWaveSolution u c

/-- `u` is a regular solution with `u(0,·) = φ` and `∂ₜu(0,·) = ψ`. -/
structure SolvesWaveCauchy (c : ℝ) (φ ψ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop
    extends IsRegularWaveSolution u c where
  /-- The initial value. -/
  initial : ∀ x, u 0 x = φ x
  /-- The initial velocity. -/
  velocity : ∀ x, partialDeriv_t u 0 x = ψ x

/-- D'Alembert's formula
`(φ(x + c t) + φ(x - c t))/2 + (1/(2 c)) ∫ ψ` over `[x - c t, x + c t]`. -/
noncomputable def dAlembert (c : ℝ) (φ ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (φ (x + c * t) + φ (x - c * t)) / 2 + 1 / (2 * c) * ∫ y in (x - c * t)..(x + c * t), ψ y

/-! ## Existence -/

/-- Every sum of two travelling waves of class `C²` is a regular solution. -/
theorem isRegularWaveSolution_travelling {F G : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hG : ContDiff ℝ 2 G) (c : ℝ) :
    IsRegularWaveSolution (fun t x => F (x + c * t) + G (x - c * t)) c ∧
      ∀ t x, partialDeriv_t (fun t x => F (x + c * t) + G (x - c * t)) t x =
        c * deriv F (x + c * t) - c * deriv G (x - c * t) := by
  have key : ∀ {K : ℝ → ℝ}, Differentiable ℝ K → ∀ a t x : ℝ,
      HasDerivAt (fun s => K (x + a * s)) (a * deriv K (x + a * t)) t ∧
        HasDerivAt (fun y => K (y + a * t)) (deriv K (x + a * t)) x := by
    intro K hK a t x
    have h1 : HasDerivAt (fun s : ℝ => x + a * s) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).const_add x
    have h2 : HasDerivAt (fun y : ℝ => y + a * t) 1 x := (hasDerivAt_id x).add_const _
    refine ⟨?_, ?_⟩
    · rw [mul_comm]
      exact (hK _).hasDerivAt.comp t h1
    · exact ((hK _).hasDerivAt.comp x h2).congr_deriv (mul_one _)
  have hF1 := hF.differentiable (by norm_num)
  have hG1 := hG.differentiable (by norm_num)
  have hF2 : Differentiable ℝ (deriv F) :=
    (contDiff_succ_iff_deriv (n := 1).1 hF).2.2.differentiable (by norm_num)
  have hG2 : Differentiable ℝ (deriv G) :=
    (contDiff_succ_iff_deriv (n := 1).1 hG).2.2.differentiable (by norm_num)
  have e : (fun t x => F (x + c * t) + G (x - c * t)) =
      fun t x => F (x + c * t) + G (x + -c * t) := by
    funext t x
    rw [neg_mul, sub_eq_add_neg]
  have ht : ∀ t x, partialDeriv_t (fun t x => F (x + c * t) + G (x + -c * t)) t x =
      c * deriv F (x + c * t) + -c * deriv G (x + -c * t) := fun t x =>
    ((key hF1 c t x).1.add (key hG1 (-c) t x).1).deriv
  have hx : ∀ t x, partialDeriv_x (fun t x => F (x + c * t) + G (x + -c * t)) t x =
      deriv F (x + c * t) + deriv G (x + -c * t) := fun t x =>
    ((key hF1 c t x).2.add (key hG1 (-c) t x).2).deriv
  refine ⟨⟨?_, ?_⟩, fun t x => ?_⟩
  · exact (hF.comp (by fun_prop)).add (hG.comp (by fun_prop))
  · rw [e]
    intro t x
    have h1 : secondPartialDeriv_t (fun t x => F (x + c * t) + G (x + -c * t)) t x =
        c * (c * deriv (deriv F) (x + c * t)) + -c * (-c * deriv (deriv G) (x + -c * t)) := by
      unfold secondPartialDeriv_t
      simp only [ht]
      exact (((key hF2 c t x).1.const_mul c).add ((key hG2 (-c) t x).1.const_mul (-c))).deriv
    have h2 : secondPartialDeriv_x (fun t x => F (x + c * t) + G (x + -c * t)) t x =
        deriv (deriv F) (x + c * t) + deriv (deriv G) (x + -c * t) := by
      unfold secondPartialDeriv_x
      simp only [hx]
      exact ((key hF2 c t x).2.add (key hG2 (-c) t x).2).deriv
    rw [h1, h2]
    ring
  · rw [e, ht, sub_eq_add_neg x, ← neg_mul c t]
    ring

private theorem contDiff_primitive {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 2 (fun x => ∫ y in (0 : ℝ)..x, ψ y) ∧
      ∀ x, deriv (fun x => ∫ y in (0 : ℝ)..x, ψ y) x = ψ x := by
  have h1 : ∀ x, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, ψ y) (ψ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hψ.continuous.intervalIntegrable _ _)
      (hψ.continuous.stronglyMeasurableAtFilter _ _) hψ.continuous.continuousAt
  have h2 : deriv (fun x => ∫ y in (0 : ℝ)..x, ψ y) = ψ := funext fun x => (h1 x).deriv
  refine ⟨(contDiff_succ_iff_deriv (n := 1)).2 ⟨fun x => (h1 x).differentiableAt, by simp, ?_⟩,
    fun x => (h1 x).deriv⟩
  rw [h2]
  exact hψ

/-- **Existence:** for `c ≠ 0`, `φ` of class `C²` and `ψ` of class `C¹`, d'Alembert's formula is a
regular solution with these data. -/
theorem solvesWaveCauchy_dAlembert {c : ℝ} (hc : c ≠ 0) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiff ℝ 1 ψ) : SolvesWaveCauchy c φ ψ (dAlembert c φ ψ) := by
  obtain ⟨hP, hP'⟩ := contDiff_primitive hψ
  set P : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, ψ y with hPdef
  have e : dAlembert c φ ψ = fun t x => (φ (x + c * t) / 2 + P (x + c * t) / (2 * c)) +
      (φ (x - c * t) / 2 - P (x - c * t) / (2 * c)) := by
    funext t x
    have h : ∫ y in (x - c * t)..(x + c * t), ψ y = P (x + c * t) - P (x - c * t) :=
      (intervalIntegral.integral_interval_sub_left (hψ.continuous.intervalIntegrable _ _)
        (hψ.continuous.intervalIntegrable _ _)).symm
    rw [dAlembert, h]
    ring
  have hF : ContDiff ℝ 2 fun y => φ y / 2 + P y / (2 * c) :=
    (hφ.div_const _).add (hP.div_const _)
  have hG : ContDiff ℝ 2 fun y => φ y / 2 - P y / (2 * c) :=
    (hφ.div_const _).sub (hP.div_const _)
  have hφ1 : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    (hφ.differentiable (by norm_num) x).hasDerivAt
  have hP1 : ∀ x, HasDerivAt P (ψ x) x := fun x => by
    rw [← hP' x]
    exact (hP.differentiable (by norm_num) x).hasDerivAt
  obtain ⟨h1, h2⟩ := isRegularWaveSolution_travelling hF hG c
  rw [e]
  refine ⟨h1, fun x => ?_, fun x => ?_⟩
  · simp only [mul_zero, add_zero, sub_zero]
    ring
  · have h3 : ∀ y, deriv (fun y => φ y / 2 + P y / (2 * c)) y = deriv φ y / 2 + ψ y / (2 * c) :=
      fun y => (((hφ1 y).div_const 2).add ((hP1 y).div_const (2 * c))).deriv
    have h4 : ∀ y, deriv (fun y => φ y / 2 - P y / (2 * c)) y = deriv φ y / 2 - ψ y / (2 * c) :=
      fun y => (((hφ1 y).div_const 2).sub ((hP1 y).div_const (2 * c))).deriv
    rw [h2, h3, h4]
    simp only [mul_zero, add_zero, sub_zero]
    field_simp
    ring

/-! ## Uniqueness -/

section Unique

variable {U V : ℝ × ℝ → ℝ} {c : ℝ}

private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ × ℝ → E} (hG : Differentiable ℝ G) (t x a b s : ℝ) :
    HasDerivAt (fun s : ℝ => G (t + s * a, x + s * b))
      (fderiv ℝ G (t + s * a, x + s * b) (a, b)) s := by
  have h1 : HasDerivAt (fun s : ℝ => ((t + s * a, x + s * b) : ℝ × ℝ)) (a, b) s := by
    have h2 := ((hasDerivAt_id s).mul_const a).const_add t
    have h3 := ((hasDerivAt_id s).mul_const b).const_add x
    simpa using h2.prodMk h3
  exact (hG _).hasFDerivAt.comp_hasDerivAt s h1

private theorem partial_eq (hU : Differentiable ℝ U) (t x : ℝ) :
    partialDeriv_t (fun t x => U (t, x)) t x = fderiv ℝ U (t, x) (1, 0) ∧
      partialDeriv_x (fun t x => U (t, x)) t x = fderiv ℝ U (t, x) (0, 1) := by
  have h1 := hasDerivAt_line hU 0 x 1 0 t
  have h2 := hasDerivAt_line hU t 0 0 1 x
  simp only [mul_one, mul_zero, zero_add, add_zero] at h1 h2
  exact ⟨h1.deriv, h2.deriv⟩

private theorem second_partial_eq (hU : ContDiff ℝ 2 U) (t x : ℝ) :
    secondPartialDeriv_t (fun t x => U (t, x)) t x =
        fderiv ℝ (fderiv ℝ U) (t, x) (1, 0) (1, 0) ∧
      secondPartialDeriv_x (fun t x => U (t, x)) t x =
        fderiv ℝ (fderiv ℝ U) (t, x) (0, 1) (0, 1) := by
  have hd := hU.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ U) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 := (hasDerivAt_line hD 0 x 1 0 t).clm_apply (hasDerivAt_const t ((1, 0) : ℝ × ℝ))
  have h2 := (hasDerivAt_line hD t 0 0 1 x).clm_apply (hasDerivAt_const x ((0, 1) : ℝ × ℝ))
  simp only [mul_one, mul_zero, zero_add, add_zero, map_zero] at h1 h2
  constructor
  · unfold secondPartialDeriv_t
    simp only [(partial_eq hd _ _).1]
    exact h1.deriv
  · unfold secondPartialDeriv_x
    simp only [(partial_eq hd _ _).2]
    exact h2.deriv

/-- A solution with zero data vanishes. First `∂ₜW - c ∂ₓW` is constant along `x - c t`, then `W` is
constant along `x + c t`. -/
private theorem eq_zero_of_data (hU : ContDiff ℝ 2 U)
    (hw : ∀ p, fderiv ℝ (fderiv ℝ U) p (1, 0) (1, 0) =
      c ^ 2 * fderiv ℝ (fderiv ℝ U) p (0, 1) (0, 1))
    (h0 : ∀ x, U (0, x) = 0) (h1 : ∀ x, fderiv ℝ U (0, x) (1, 0) = 0) (t x : ℝ) :
    U (t, x) = 0 := by
  have hd := hU.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ U) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsplit : ∀ b : ℝ, ((1, b) : ℝ × ℝ) = (1, 0) + b • (0, 1) := fun b => by simp
  have h01 : ∀ y, fderiv ℝ U (0, y) (0, 1) = 0 := fun y => by
    rw [← (partial_eq hd 0 y).2]
    unfold partialDeriv_x
    simp only [h0]
    exact deriv_const _ _
  have hchar : ∀ t x, fderiv ℝ U (t, x) (1, -c) = 0 := by
    intro t x
    have hf : ∀ s, HasDerivAt
        (fun s : ℝ => fderiv ℝ U (0 + s * 1, x - c * t + s * c) (1, -c)) 0 s := by
      intro s
      have h2 := (hasDerivAt_line hD 0 (x - c * t) 1 c s).clm_apply
        (hasDerivAt_const s ((1, -c) : ℝ × ℝ))
      refine h2.congr_deriv ?_
      set p : ℝ × ℝ := (0 + s * 1, x - c * t + s * c)
      have hs : fderiv ℝ (fderiv ℝ U) p (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ U) p (0, 1) (1, 0) :=
        second_derivative_symmetric (fun y => (hd y).hasFDerivAt) (hD p).hasFDerivAt _ _
      rw [hsplit c, hsplit (-c)]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, map_zero, add_zero]
      linear_combination hw p - c * hs
    have h3 := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
      (fun s => (hf s).deriv) t 0
    simp only [zero_add, mul_one, zero_mul, add_zero] at h3
    rw [show x - c * t + t * c = x by ring] at h3
    rw [h3, hsplit (-c), map_add, map_smul, h1, h01]
    simp
  have hg : ∀ s, HasDerivAt (fun s : ℝ => U (0 + s * 1, x + c * t + s * -c)) 0 s := fun s =>
    (hasDerivAt_line hd 0 (x + c * t) 1 (-c) s).congr_deriv (hchar _ _)
  have h4 := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  simp only [zero_add, mul_one, zero_mul, add_zero] at h4
  rw [show x + c * t + t * -c = x by ring] at h4
  rw [h4, h0]

end Unique

/-- **Uniqueness:** two regular solutions with the same data are equal. This holds for every `c`. -/
theorem SolvesWaveCauchy.unique {c : ℝ} {φ ψ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : SolvesWaveCauchy c φ ψ u) (hv : SolvesWaveCauchy c φ ψ v) : u = v := by
  set U : ℝ × ℝ → ℝ := fun p => u p.1 p.2 with hU
  set V : ℝ × ℝ → ℝ := fun p => v p.1 p.2 with hV
  have cU : ContDiff ℝ 2 U := hu.contDiff
  have cV : ContDiff ℝ 2 V := hv.contDiff
  have dU := cU.differentiable (by norm_num)
  have dV := cV.differentiable (by norm_num)
  have DU : Differentiable ℝ (fderiv ℝ U) :=
    (cU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have DV : Differentiable ℝ (fderiv ℝ V) :=
    (cV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e1 : fderiv ℝ (U - V) = fderiv ℝ U - fderiv ℝ V :=
    funext fun p => fderiv_sub (dU p) (dV p)
  have e2 : ∀ p, fderiv ℝ (fderiv ℝ (U - V)) p =
      fderiv ℝ (fderiv ℝ U) p - fderiv ℝ (fderiv ℝ V) p := fun p => by
    rw [e1]; exact fderiv_sub (DU p) (DV p)
  have key := eq_zero_of_data (U := U - V) (c := c) (cU.sub cV)
    (fun p => by
      have h1 := hu.wave p.1 p.2
      have h2 := hv.wave p.1 p.2
      have h3 := second_partial_eq cU p.1 p.2
      have h4 := second_partial_eq cV p.1 p.2
      simp only [hU, hV] at h3 h4
      rw [h3.1, h3.2] at h1
      rw [h4.1, h4.2] at h2
      rw [e2]
      simp only [sub_apply]
      linear_combination h1 - h2)
    (fun x => by simp [hU, hV, hu.initial, hv.initial])
    (fun x => by
      have h1 := hu.velocity x
      have h2 := hv.velocity x
      have h3 := (partial_eq dU 0 x).1
      have h4 := (partial_eq dV 0 x).1
      simp only [hU, hV] at h3 h4
      rw [e1, Pi.sub_apply, sub_apply, ← h3, ← h4, h1, h2, sub_self])
  funext t x
  exact sub_eq_zero.1 (key t x)

/-- **The Cauchy problem is solved by d'Alembert's formula and by nothing else.** -/
theorem solvesWaveCauchy_iff {c : ℝ} (hc : c ≠ 0) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiff ℝ 1 ψ) (u : ℝ → ℝ → ℝ) :
    SolvesWaveCauchy c φ ψ u ↔ u = dAlembert c φ ψ :=
  ⟨fun h => h.unique (solvesWaveCauchy_dAlembert hc hφ hψ),
    fun h => h ▸ solvesWaveCauchy_dAlembert hc hφ hψ⟩

/-- **The regularity of the data follows from that of the solution:** if the problem has a regular
solution, then `φ` is of class `C²` and `ψ` of class `C¹`. -/
theorem SolvesWaveCauchy.contDiff_data {c : ℝ} {φ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : SolvesWaveCauchy c φ ψ u) : ContDiff ℝ 2 φ ∧ ContDiff ℝ 1 ψ := by
  have hU : ContDiff ℝ 2 fun p : ℝ × ℝ => u p.1 p.2 := hu.contDiff
  have hline : ContDiff ℝ 2 fun x : ℝ => ((0 : ℝ), x) := by fun_prop
  constructor
  · rw [show φ = fun x => u 0 x from funext fun x => (hu.initial x).symm]
    exact hU.comp hline
  · rw [show ψ = fun x => fderiv ℝ (fun p : ℝ × ℝ => u p.1 p.2) (0, x) (1, 0) from
      funext fun x => (hu.velocity x).symm.trans
        (partial_eq (hU.differentiable (by norm_num)) 0 x).1]
    exact ((hU.fderiv_right (m := 1) (by norm_num)).comp
      (hline.of_le (by norm_num))).clm_apply contDiff_const

/-- **Speed zero:** the only candidate for a solution is `φ + t ψ`. -/
theorem SolvesWaveCauchy.eq_add_mul {φ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : SolvesWaveCauchy 0 φ ψ u) (t x : ℝ) : u t x = φ x + t * ψ x := by
  have hU : ContDiff ℝ 2 fun p : ℝ × ℝ => u p.1 p.2 := hu.contDiff
  have hline : ContDiff ℝ 2 fun t => u t x := hU.comp (f := fun t : ℝ => (t, x)) (by fun_prop)
  have hv : ∀ s, partialDeriv_t u s x = ψ x := by
    intro s
    rw [← hu.velocity x]
    refine is_const_of_deriv_eq_zero (f := fun t => partialDeriv_t u t x) ?_ (fun r => ?_) s 0
    · exact ((contDiff_succ_iff_deriv (n := 1)).1 hline).2.2.differentiable (by norm_num)
    · have h := hu.wave r x
      rwa [zero_pow two_ne_zero, zero_mul] at h
  have hd : ∀ s, HasDerivAt (fun t => u t x - t * ψ x) 0 s := fun s => by
    have h4 : HasDerivAt (fun t => u t x) (ψ x) s := by
      rw [← hv s]
      exact (hline.differentiable (by norm_num) s).hasDerivAt
    exact (h4.sub ((hasDerivAt_id s).mul_const (ψ x))).congr_deriv (by ring)
  have h5 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [hu.initial, zero_mul, sub_zero] at h5
  linarith

/-! ## Domain of dependence and bounds -/

private theorem uIcc_eq (a x : ℝ) : uIcc (x - a) (x + a) = Icc (x - |a|) (x + |a|) := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, uIcc_of_le (by linarith)]
  · rw [abs_of_nonpos h, uIcc_of_ge (by linarith)]
    rw [← sub_eq_add_neg, sub_neg_eq_add]

/-- **Continuous dependence with a local bound.** If the data of two solutions differ by at most `M`
and `N` on `[x - |c t|, x + |c t|]`, then the solutions differ at `(t, x)` by at most
`M + |t| N`. This holds for every speed `c`. -/
theorem SolvesWaveCauchy.abs_sub_le {c : ℝ} {φ ψ φ' ψ' : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : SolvesWaveCauchy c φ ψ u) (hv : SolvesWaveCauchy c φ' ψ' v)
    {t x M N : ℝ} (hM : ∀ y ∈ Icc (x - |c * t|) (x + |c * t|), |φ y - φ' y| ≤ M)
    (hN : ∀ y ∈ Icc (x - |c * t|) (x + |c * t|), |ψ y - ψ' y| ≤ N) :
    |u t x - v t x| ≤ M + |t| * N := by
  obtain ⟨hφ, hψ⟩ := hu.contDiff_data
  obtain ⟨hφ', hψ'⟩ := hv.contDiff_data
  rcases eq_or_ne c 0 with rfl | hc
  · have h1 := hM x (by simp)
    have h2 := hN x (by simp)
    rw [hu.eq_add_mul, hv.eq_add_mul,
      show φ x + t * ψ x - (φ' x + t * ψ' x) = (φ x - φ' x) + t * (ψ x - ψ' x) by ring]
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
  rw [(solvesWaveCauchy_iff hc hφ hψ u).1 hu, (solvesWaveCauchy_iff hc hφ' hψ' v).1 hv]
  rw [← uIcc_eq] at hM hN
  have h1 := hM _ left_mem_uIcc
  have h2 := hM _ right_mem_uIcc
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - c * t) (b := x + c * t)
    (f := fun y => ψ y - ψ' y) (C := N) fun y hy => hN y (uIoc_subset_uIcc hy)
  rw [intervalIntegral.integral_sub (hψ.continuous.intervalIntegrable _ _)
    (hψ'.continuous.intervalIntegrable _ _), Real.norm_eq_abs,
    show x + c * t - (x - c * t) = 2 * c * t by ring, abs_mul] at h3
  have hc2 : 0 < |2 * c| := abs_pos.2 (mul_ne_zero two_ne_zero hc)
  have h4 : |1 / (2 * c) * ((∫ y in (x - c * t)..(x + c * t), ψ y) -
      ∫ y in (x - c * t)..(x + c * t), ψ' y)| ≤ |t| * N := by
    rw [abs_mul, abs_div, abs_one, one_div, inv_mul_le_iff₀ hc2]
    linarith
  have h5 : dAlembert c φ ψ t x - dAlembert c φ' ψ' t x =
      (φ (x + c * t) - φ' (x + c * t)) / 2 + (φ (x - c * t) - φ' (x - c * t)) / 2 +
        1 / (2 * c) * ((∫ y in (x - c * t)..(x + c * t), ψ y) -
          ∫ y in (x - c * t)..(x + c * t), ψ' y) := by
    unfold dAlembert
    ring
  rw [h5]
  rw [abs_le] at h1 h2 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]

/-- **Finite propagation speed:** if the data of two solutions agree on `[x - |c t|, x + |c t|]`,
the solutions agree at `(t, x)`. -/
theorem SolvesWaveCauchy.eq_of_eqOn {c : ℝ} {φ ψ φ' ψ' : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : SolvesWaveCauchy c φ ψ u) (hv : SolvesWaveCauchy c φ' ψ' v)
    {t x : ℝ} (h1 : EqOn φ φ' (Icc (x - |c * t|) (x + |c * t|)))
    (h2 : EqOn ψ ψ' (Icc (x - |c * t|) (x + |c * t|))) : u t x = v t x := by
  have h := hu.abs_sub_le hv (t := t) (x := x) (M := 0) (N := 0)
    (fun y hy => by rw [h1 hy, sub_self, abs_zero]) fun y hy => by rw [h2 hy, sub_self, abs_zero]
  rw [mul_zero, add_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- The zero function solves the problem with zero data. -/
theorem solvesWaveCauchy_zero (c : ℝ) :
    SolvesWaveCauchy c (fun _ => 0) (fun _ => 0) fun _ _ => 0 :=
  ⟨⟨contDiff_const, const_isClassicalWaveSolution 0 c⟩, fun _ => rfl, fun _ => deriv_const _ _⟩

/-- **Bound by the data:** `|u(t, x)| ≤ M + |t| N` if `|φ| ≤ M` and `|ψ| ≤ N` on
`[x - |c t|, x + |c t|]`. -/
theorem SolvesWaveCauchy.abs_le {c : ℝ} {φ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : SolvesWaveCauchy c φ ψ u) {t x M N : ℝ}
    (hM : ∀ y ∈ Icc (x - |c * t|) (x + |c * t|), |φ y| ≤ M)
    (hN : ∀ y ∈ Icc (x - |c * t|) (x + |c * t|), |ψ y| ≤ N) : |u t x| ≤ M + |t| * N := by
  simpa using hu.abs_sub_le (solvesWaveCauchy_zero c)
    (t := t) (x := x) (M := M) (N := N) (by simpa using hM) (by simpa using hN)

/-- A nontrivial instance: the standing wave `sin x cos (c t)` has the data `sin` and `0`. -/
theorem solvesWaveCauchy_standing {c : ℝ} (hc : c ≠ 0) :
    SolvesWaveCauchy c Real.sin (fun _ => 0) fun t x => Real.sin x * Real.cos (c * t) := by
  rw [solvesWaveCauchy_iff hc Real.contDiff_sin contDiff_const]
  funext t x
  rw [dAlembert, intervalIntegral.integral_zero, Real.sin_add, Real.sin_sub]
  ring

/-! ## Well-posedness -/

/-- **Well-posedness of the Cauchy problem for the wave equation with speed `c`,** in the sense of
Hadamard: for all data of class `C²` and `C¹` there is exactly one regular solution, and on a
bounded time interval solutions are uniformly close if their data are uniformly close. Closeness is
that of the values of `u`, `φ` and `ψ`. Derivatives of `φ`, `ψ` or `u` are not compared, so this is
continuous dependence in the supremum norm and not in `C²`. The data of the second field are of
class `C²` and `C¹` by `SolvesWaveCauchy.contDiff_data`. The predicate has content: it fails for
`c = 0` (`waveProblemWellPosed_iff`). -/
structure WaveProblemWellPosed (c : ℝ) : Prop where
  /-- Existence and uniqueness. -/
  existsUnique : ∀ φ ψ : ℝ → ℝ, ContDiff ℝ 2 φ → ContDiff ℝ 1 ψ → ∃! u, SolvesWaveCauchy c φ ψ u
  /-- Continuous dependence on the data, uniformly for `|t| ≤ T`. -/
  continuousDependence : ∀ T ε : ℝ, 0 < ε → ∃ δ > 0, ∀ (φ ψ φ' ψ' : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
    SolvesWaveCauchy c φ ψ u → SolvesWaveCauchy c φ' ψ' v →
    (∀ y, |φ y - φ' y| ≤ δ) → (∀ y, |ψ y - ψ' y| ≤ δ) → ∀ t x, |t| ≤ T → |u t x - v t x| ≤ ε

/-- For `c = 0` there are data of class `C²` and `C¹` without a regular solution: `φ = 0` and
`ψ(x) = ∫₀ˣ |y| dy`. -/
theorem exists_data_without_solution : ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧
    ∀ u, ¬ SolvesWaveCauchy 0 (fun _ => 0) ψ u := by
  set ψ : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, |y| with hψ
  have h1 : ∀ x, HasDerivAt ψ |x| x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (continuous_abs.intervalIntegrable _ _)
      (continuous_abs.stronglyMeasurableAtFilter _ _) continuous_abs.continuousAt
  have h2 : deriv ψ = fun x => |x| := funext fun x => (h1 x).deriv
  refine ⟨ψ, contDiff_one_iff_deriv.2 ⟨fun x => (h1 x).differentiableAt, ?_⟩, fun u hu => ?_⟩
  · rw [h2]
    exact continuous_abs
  · have hU : ContDiff ℝ 2 fun p : ℝ × ℝ => u p.1 p.2 := hu.contDiff
    have h3 : (fun x => u 1 x) = ψ := by
      funext x
      rw [hu.eq_add_mul, zero_add, one_mul]
    have h6 : ContDiff ℝ 2 ψ := by
      rw [← h3]
      exact hU.comp (f := fun x : ℝ => ((1 : ℝ), x)) (by fun_prop)
    have h7 := ((contDiff_succ_iff_deriv (n := 1)).1 h6).2.2.differentiable (by norm_num) 0
    rw [h2] at h7
    exact not_differentiableAt_abs_zero h7

/-- **The Cauchy problem for `∂²u/∂t² = c² ∂²u/∂x²` is well posed if and only if `c ≠ 0`.** -/
theorem waveProblemWellPosed_iff (c : ℝ) : WaveProblemWellPosed c ↔ c ≠ 0 := by
  constructor
  · rintro h rfl
    obtain ⟨ψ, hψ, hno⟩ := exists_data_without_solution
    obtain ⟨u, hu, -⟩ := h.existsUnique _ ψ contDiff_const hψ
    exact hno u hu
  · intro hc
    refine ⟨fun φ ψ hφ hψ => ⟨_, solvesWaveCauchy_dAlembert hc hφ hψ, fun v hv =>
      (solvesWaveCauchy_iff hc hφ hψ v).1 hv⟩, fun T ε hε => ?_⟩
    have hT : 0 < 1 + |T| := by positivity
    refine ⟨ε / (1 + |T|), div_pos hε hT, ?_⟩
    intro φ ψ φ' ψ' u v hu hv h1 h2 t x ht
    have hδ : 0 < ε / (1 + |T|) := div_pos hε hT
    have h3 := hu.abs_sub_le hv (t := t) (x := x) (fun y _ => h1 y)
      fun y _ => h2 y
    have h4 : |t| * (ε / (1 + |T|)) ≤ |T| * (ε / (1 + |T|)) :=
      mul_le_mul_of_nonneg_right (ht.trans (le_abs_self T)) hδ.le
    have h5 : (1 + |T|) * (ε / (1 + |T|)) = ε := mul_div_cancel₀ ε hT.ne'
    linarith

end SKEFTHawking.WaveCauchyProblem
