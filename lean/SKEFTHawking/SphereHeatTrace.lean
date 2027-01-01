import Mathlib
import SKEFTHawking.HeatKernelExpansion
import SKEFTHawking.InducedNewtonConstant

/-!
# Heat-kernel coefficients from the spectra of the unit `S³` and `S⁵`

The heat traces of the scalar Laplacian and of the squared Dirac operator on
the round unit `S³` and `S⁵` are sums of `n^{2j} e^{-s n²}` over integers or
half-integers. Poisson summation evaluates them for `s → 0+` up to an error
smaller than every power of `s`. With the factor `D Vol (4πs)^{-d/2}` removed,
`D` the fibre dimension, the results are

* scalar `S³`: `e^s`, and scalar `S⁵`: `(1 - 2s/3) e^{4s}`,
* spinor `S³`: `1 - s/2`, and spinor `S⁵`: `1 - 5s/3 + 3s²/4`.

If the normalized trace has the local form
`1 + p R s + (a R² + b Ric² + c Riem²) s² + o(s²)` with the same `(p, a, b, c)`
on `S³`, `S⁵` and `S³ × S³`, these traces fix
`(1/6; 5/360, -2/360, 2/360)` for the scalar and
`(-1/12; 5/1440, -8/1440, -7/1440)` per spinor component. The scalar `p` and all
four spinor coefficients agree with the values used in `InducedNewtonConstant`
and `HeatKernelExpansion`. The library has no table for the scalar `a, b, c`.

## Scope

The spectra of the round spheres enter as the definitions of the sums. They are
not derived from differential operators here. The curvature invariants of the
unit spheres are typed in as well (`unitSphere`), not derived from a metric.
That a local expansion exists with coefficients independent of the space and its
dimension is Gilkey's theorem, which is not proved here. That the true
heat-kernel coefficients satisfy `UniversalOnSpheres` is the assumption; the
predicate itself holds for exactly one set of values. The two spheres give two
equations for `(a, b, c)`. The product `S³ × S³`, whose spectrum is the sum of
the two spectra and whose heat trace is therefore the product of the heat
traces, supplies the third, `a = p²/2`. Total derivatives do
not appear on homogeneous spaces, so their coefficients are not determined.
The results are textbook material (Gilkey; Vassilevich, Phys. Rep. 388, 279
(2003); Camporesi and Higuchi (1996) for the Dirac spectra). No novelty is
claimed.
-/

namespace SKEFTHawking.SphereHeatTrace

open Real Filter Asymptotics Topology
open scoped Nat

noncomputable section

/-! ## Functions smaller than every power -/

/-- `f(s)` is smaller than every power of `s` as `s → 0+`. -/
abbrev Negligible (f : ℝ → ℝ) : Prop := SuperpolynomialDecay (𝓝[>] 0) (fun s ↦ s⁻¹) f

/-- A negligible function is `o(s^N)` as `s → 0+` for every `N`. -/
theorem Negligible.isLittleO {f : ℝ → ℝ} (hf : Negligible f) (N : ℕ) :
    f =o[𝓝[>] 0] fun s ↦ s ^ N := by
  have h := (superpolynomialDecay_iff_isLittleO f tendsto_inv_nhdsGT_zero).1 hf (-N)
  simpa using h

private theorem pos_mem : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin

private theorem Negligible.mul_bounded {f g : ℝ → ℝ} (hf : Negligible f)
    (hg : g =O[𝓝[>] 0] fun _ ↦ (1 : ℝ)) : Negligible fun s ↦ f s * g s := by
  obtain ⟨C, hC⟩ := hg.bound
  refine (hf.mul_const C).trans_eventually_abs_le ?_
  filter_upwards [hC] with s hs
  simp only [Function.comp, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [norm_one, mul_one] at hs
  exact hs.trans (le_abs_self C)

private theorem bounded_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    g =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
  ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ

private theorem Negligible.comp_div_four {f : ℝ → ℝ} (hf : Negligible f) :
    Negligible fun s ↦ f (s / 4) := by
  intro n
  have ht : Tendsto (fun s : ℝ ↦ s / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ ↦ s / 4) (𝓝 0) (𝓝 (0 / 4)) := tendsto_id.div_const 4
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [pos_mem] with s hs
      exact div_pos hs four_pos
  have h := ((hf n).comp ht).const_mul ((1 / 4 : ℝ) ^ n)
  rw [mul_zero] at h
  refine h.congr fun s ↦ ?_
  simp only [Function.comp]
  rw [← mul_assoc, ← mul_pow]
  congr 2
  rw [inv_div]
  ring

/-! ## Gaussian sums -/

/-- `∑_{n ∈ ℤ} n^{2j} e^{-s n²}`. -/
def intGaussSum (j : ℕ) (s : ℝ) : ℝ := ∑' n : ℤ, (n : ℝ) ^ (2 * j) * exp (-s * (n : ℝ) ^ 2)

/-- `∑ m^{2j} e^{-s m²}` over the half-integers `m = n + 1/2`, `n ∈ ℤ`. -/
def halfGaussSum (j : ℕ) (s : ℝ) : ℝ :=
  ∑' n : ℤ, ((n : ℝ) + 1 / 2) ^ (2 * j) * exp (-s * ((n : ℝ) + 1 / 2) ^ 2)

/-- Closed form of the Gaussian moment `∫ x^{2j} e^{-s x²} dx`. -/
def gaussMoment (j : ℕ) (s : ℝ) : ℝ := (2 * j - 1)‼ / (2 * s) ^ j * (√π / √s)

/-- `gaussMoment` is the Gaussian integral. -/
theorem integral_eq_gaussMoment (j : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, x ^ (2 * j) * exp (-s * x ^ 2) = gaussMoment j s := by
  have h1 : ∫ x : ℝ, x ^ (2 * j) * exp (-s * x ^ 2) =
      ∫ x : ℝ, (fun y : ℝ ↦ y ^ (2 * j) * exp (-s * y ^ 2)) |x| := by
    simp only [sq_abs, pow_mul]
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * j) * exp (-s * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ ((2 * j : ℕ) : ℝ) * exp (-s * x ^ (2 : ℝ)) := by
    simp only [Real.rpow_natCast, Real.rpow_two]
  rw [h1, integral_comp_abs (f := fun y : ℝ ↦ y ^ (2 * j) * exp (-s * y ^ 2)), h2,
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith [Nat.cast_nonneg (α := ℝ) (2 * j)]) hs]
  have h3 : (((2 * j : ℕ) : ℝ) + 1) / 2 = j + 1 / 2 := by
    push_cast
    ring
  rw [neg_div, h3, Real.Gamma_nat_add_half, gaussMoment, Real.rpow_neg hs.le, Real.rpow_add hs,
    Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_pow]
  have := (Real.sqrt_pos.2 hs).ne'
  field_simp

private theorem summable_gauss (j : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable fun n : ℤ ↦ (n : ℝ) ^ (2 * j) * exp (-s * (n : ℝ) ^ 2) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 (div_pos hs pi_pos) (2 * j)).congr fun n ↦ ?_
  rw [Int.cast_abs, pow_mul, sq_abs, ← pow_mul]
  congr 2
  field_simp
  ring

private theorem hasSum_gauss (j : ℕ) {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℤ ↦ (n : ℝ) ^ (2 * j) * exp (-s * (n : ℝ) ^ 2)) (intGaussSum j s) :=
  (summable_gauss j hs).hasSum

private theorem hasDerivAt_intGaussSum (j : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (intGaussSum j) (-intGaussSum (j + 1) s) s := by
  have h := hasDerivAt_tsum_of_isPreconnected (summable_gauss (j + 1) (half_pos hs))
    (t := Set.Ioi (s / 2)) isOpen_Ioi isPreconnected_Ioi
    (g := fun (n : ℤ) t ↦ (n : ℝ) ^ (2 * j) * exp (-t * (n : ℝ) ^ 2))
    (g' := fun (n : ℤ) t ↦ -((n : ℝ) ^ (2 * (j + 1)) * exp (-t * (n : ℝ) ^ 2)))
    (y₀ := s) (y := s) (fun n t _ ↦ ?_) (fun n t ht ↦ ?_) (Set.mem_Ioi.2 (half_lt_self hs))
    (summable_gauss j hs) (Set.mem_Ioi.2 (half_lt_self hs))
  · rw [tsum_neg] at h
    exact h
  · have h := (((hasDerivAt_id t).neg.mul_const ((n : ℝ) ^ 2)).exp).const_mul ((n : ℝ) ^ (2 * j))
    refine h.congr_deriv ?_
    simp only [id, Pi.neg_apply]
    ring
  · have h0 : 0 ≤ (n : ℝ) ^ (2 * (j + 1)) := by
      rw [pow_mul]
      positivity
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (exp_pos _).le)]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) h0
    have := mul_le_mul_of_nonneg_right (Set.mem_Ioi.1 ht).le (sq_nonneg (n : ℝ))
    linarith

/-- Poisson summation for the Gaussian, in the variable `s`. -/
theorem intGaussSum_zero_dual {s : ℝ} (hs : 0 < s) :
    intGaussSum 0 s = √π / √s * intGaussSum 0 (π ^ 2 / s) := by
  have h := Real.tsum_exp_neg_mul_int_sq (div_pos hs pi_pos)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div hs.le, one_div_div] at h
  have e1 : -π * (s / π) = -s := by field_simp
  have e2 : -π / (s / π) = -(π ^ 2 / s) := by field_simp
  rw [e1, e2] at h
  simpa only [intGaussSum, mul_zero, pow_zero, one_mul] using h

private theorem hasDerivAt_root {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s ↦ √π / √s) (-(√π / √s) / (2 * s)) s := by
  have hr := (Real.sqrt_pos.2 hs).ne'
  refine ((hasDerivAt_const s (√π)).div (Real.hasDerivAt_sqrt hs.ne') hr).congr_deriv ?_
  rw [Real.sq_sqrt hs.le]
  field_simp
  ring

private theorem hasDerivAt_dual (j : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s ↦ intGaussSum j (π ^ 2 / s))
      (intGaussSum (j + 1) (π ^ 2 / s) * (π ^ 2 / s ^ 2)) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ π ^ 2 / s) (-(π ^ 2 / s ^ 2)) s := by
    refine ((hasDerivAt_const s (π ^ 2)).div (hasDerivAt_id s) hs.ne').congr_deriv ?_
    simp only [id]
    ring
  refine (HasDerivAt.comp s (hasDerivAt_intGaussSum j (by positivity)) h1).congr_deriv ?_
  ring

private theorem intGaussSum_one_dual {s : ℝ} (hs : 0 < s) :
    intGaussSum 1 s = √π / √s * (intGaussSum 0 (π ^ 2 / s) / (2 * s) -
      π ^ 2 / s ^ 2 * intGaussSum 1 (π ^ 2 / s)) := by
  have h := (hasDerivAt_root hs).mul (hasDerivAt_dual 0 hs)
  have h' := h.congr_of_eventuallyEq (f₁ := intGaussSum 0) (by
    filter_upwards [lt_mem_nhds hs] with t ht using intGaussSum_zero_dual ht)
  have := (hasDerivAt_intGaussSum 0 hs).unique h'
  simp only [zero_add] at this
  linear_combination -this

private theorem intGaussSum_two_dual {s : ℝ} (hs : 0 < s) :
    intGaussSum 2 s = √π / √s * (3 * intGaussSum 0 (π ^ 2 / s) / (4 * s ^ 2) -
      3 * π ^ 2 / s ^ 3 * intGaussSum 1 (π ^ 2 / s) +
      π ^ 4 / s ^ 4 * intGaussSum 2 (π ^ 2 / s)) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 s := by
    simpa using (hasDerivAt_id s).const_mul 2
  have h2 : HasDerivAt (fun s : ℝ ↦ π ^ 2 / s ^ 2) (-(2 * π ^ 2 / s ^ 3)) s := by
    refine ((hasDerivAt_const s (π ^ 2)).div (hasDerivAt_pow 2 s)
      (pow_ne_zero 2 hs.ne')).congr_deriv ?_
    field_simp
    ring
  have h := (hasDerivAt_root hs).mul (((hasDerivAt_dual 0 hs).div h1 (by positivity)).sub
    (h2.mul (hasDerivAt_dual 1 hs)))
  have h' := h.congr_of_eventuallyEq (f₁ := intGaussSum 1) (by
    filter_upwards [lt_mem_nhds hs] with t ht using intGaussSum_one_dual ht)
  have := (hasDerivAt_intGaussSum 1 hs).unique h'
  simp only [zero_add, one_add_one_eq_two, Pi.sub_apply, Pi.mul_apply, Pi.div_apply] at this
  rw [neg_eq_iff_eq_neg.1 this]
  field_simp
  ring

/-- The dual sum minus its zero mode is exponentially small. -/
private theorem abs_intGaussSum_sub_le (j : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    |intGaussSum j t - 0 ^ j| ≤ exp (1 - t) * intGaussSum j 1 := by
  have h := (hasSum_gauss j (by linarith : 0 < t)).sub (hasSum_ite_eq (0 : ℤ) ((0 : ℝ) ^ j))
  have hb := (hasSum_gauss j one_pos).mul_left (exp (1 - t))
  rw [← h.tsum_eq, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hb fun n ↦ ?_
  have h0 : 0 ≤ (n : ℝ) ^ (2 * j) := by
    rw [pow_mul]
    positivity
  by_cases hn : n = 0
  · subst hn
    have : ((0 : ℤ) : ℝ) ^ (2 * j) * exp (-t * ((0 : ℤ) : ℝ) ^ 2) - (0 : ℝ) ^ j = 0 := by
      rcases j.eq_zero_or_pos with rfl | hj
      · simp
      · simp [hj.ne']
    rw [ite_eq_left rfl, this, norm_zero]
    positivity
  · rw [ite_eq_right hn, sub_zero, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (exp_pos _).le),
      mul_left_comm, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) h0
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 :=
      (one_le_sq_iff_one_le_abs _).2 (by exact_mod_cast Int.one_le_abs hn)
    nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hn1)]

private theorem negligible_dual (j : ℕ) : Negligible fun s ↦ intGaussSum j (π ^ 2 / s) - 0 ^ j := by
  have he : Negligible fun s ↦ exp (-s⁻¹) := fun n ↦
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp tendsto_inv_nhdsGT_zero
  refine (he.mul_const (exp 1 * intGaussSum j 1)).trans_eventually_abs_le ?_
  filter_upwards [pos_mem, Ioo_mem_nhdsGT one_pos] with s hs hs1
  have hinv : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1.2.le
  have hpi : 1 ≤ π ^ 2 := by nlinarith [pi_gt_three]
  have hle : s⁻¹ ≤ π ^ 2 / s := by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (by linarith) hpi
  have h0 : 0 ≤ intGaussSum j 1 := tsum_nonneg fun n ↦ by
    rw [pow_mul]
    positivity
  simp only [Function.comp]
  refine (abs_intGaussSum_sub_le j (hinv.trans hle)).trans ((?_ : _ ≤ _).trans (le_abs_self _))
  rw [← mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) h0
  linarith

private theorem Negligible.root_mul {f : ℝ → ℝ} (hf : Negligible f) (k : ℕ) :
    Negligible fun s ↦ √π / √s * (s⁻¹ ^ k * f s) := by
  have h := ((hf.mul_bounded (bounded_of_continuous Real.continuous_sqrt)).param_pow_mul
    (k + 1)).const_mul (√π)
  refine h.congr' ?_
  filter_upwards [pos_mem] with s hs
  have hr := (Real.sqrt_pos.2 hs).ne'
  simp only [Pi.mul_apply, Pi.pow_apply]
  have : s⁻¹ * √s = (√s)⁻¹ := by
    nth_rw 1 [← Real.sq_sqrt hs.le]
    field_simp
  calc
    _ = √π * (s⁻¹ * √s) * (s⁻¹ ^ k * f s) := by ring
    _ = _ := by rw [this]; ring

/-- For `j = 0, 1, 2` the sum over the integers equals the Gaussian integral up
to an error smaller than every power of `s`. -/
theorem intGaussSum_sub_gaussMoment_negligible {j : ℕ} (hj : j ≤ 2) :
    Negligible fun s ↦ intGaussSum j s - gaussMoment j s := by
  have e0 := negligible_dual 0
  have e1 := negligible_dual 1
  have e2 := negligible_dual 2
  interval_cases j
  · refine (e0.root_mul 0).congr' ?_
    filter_upwards [pos_mem] with s hs
    rw [intGaussSum_zero_dual hs]
    simp [gaussMoment]
    ring
  · refine (((e0.root_mul 1).const_mul (1 / 2)).add ((e1.root_mul 2).const_mul (-π ^ 2))).congr' ?_
    filter_upwards [pos_mem] with s hs
    rw [intGaussSum_one_dual hs]
    simp [gaussMoment]
    field_simp
    ring
  · refine ((((e0.root_mul 2).const_mul (3 / 4)).add ((e1.root_mul 3).const_mul
      (-3 * π ^ 2))).add ((e2.root_mul 4).const_mul (π ^ 4))).congr' ?_
    filter_upwards [pos_mem] with s hs
    rw [intGaussSum_two_dual hs]
    simp [gaussMoment, Nat.doubleFactorial]
    field_simp
    ring

private theorem summable_half (j : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable fun n : ℤ ↦ ((n : ℝ) + 1 / 2) ^ (2 * j) * exp (-s * ((n : ℝ) + 1 / 2) ^ 2) := by
  have hinj : Function.Injective fun n : ℤ ↦ 2 * n + 1 := fun a b h ↦ by
    simp only at h
    omega
  refine (((summable_gauss j (by positivity : 0 < s / 4)).comp_injective hinj).mul_left
    ((1 / 4 : ℝ) ^ j)).congr fun n ↦ ?_
  simp only [Function.comp]
  push_cast
  rw [← mul_assoc]
  congr 1
  · rw [pow_mul, pow_mul, ← mul_pow]
    congr 1
    ring
  · congr 1
    ring

private theorem hasSum_half (j : ℕ) {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℤ ↦ ((n : ℝ) + 1 / 2) ^ (2 * j) * exp (-s * ((n : ℝ) + 1 / 2) ^ 2))
      (halfGaussSum j s) := (summable_half j hs).hasSum

/-- Integers at a quarter of the parameter split into even and odd ones. This
replaces a separate Poisson summation for the half-integers, whose dual sum
carries the alternating sign `(-1)^n`. -/
theorem halfGaussSum_eq (j : ℕ) {s : ℝ} (hs : 0 < s) :
    halfGaussSum j s = (1 / 4) ^ j * intGaussSum j (s / 4) - intGaussSum j s := by
  let f : ℤ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ j * ((k : ℝ) ^ (2 * j) * exp (-(s / 4) * (k : ℝ) ^ 2))
  have hf : HasSum f ((1 / 4) ^ j * intGaussSum j (s / 4)) :=
    (hasSum_gauss j (by positivity : 0 < s / 4)).mul_left _
  have h2 : Function.Injective fun n : ℤ ↦ 2 * n := fun a b h ↦ by
    simp only at h
    omega
  have h3 : Function.Injective fun n : ℤ ↦ 2 * n + 1 := fun a b h ↦ by
    simp only at h
    omega
  have hc : IsCompl (Set.range fun n : ℤ ↦ 2 * n) (Set.range fun n : ℤ ↦ 2 * n + 1) := by
    convert Int.isCompl_even_odd using 1
    · ext n
      simp [even_iff_exists_two_mul]
    · ext n
      simp [Odd]
  have he : HasSum (f ∘ fun n : ℤ ↦ 2 * n) (intGaussSum j s) := by
    refine (hasSum_gauss j hs).congr_fun fun n ↦ ?_
    simp only [f, Function.comp]
    push_cast
    rw [← mul_assoc]
    congr 1
    · rw [pow_mul, pow_mul, ← mul_pow]
      congr 1
      ring
    · congr 1
      ring
  have ho : HasSum (f ∘ fun n : ℤ ↦ 2 * n + 1) (halfGaussSum j s) := by
    refine (hasSum_half j hs).congr_fun fun n ↦ ?_
    simp only [f, Function.comp]
    push_cast
    rw [← mul_assoc]
    congr 1
    · rw [pow_mul, pow_mul, ← mul_pow]
      congr 1
      ring
    · congr 1
      ring
  have he' : HasSum (f ∘ ((↑) : (Set.range fun n : ℤ ↦ 2 * n) → ℤ)) (intGaussSum j s) :=
    h2.hasSum_range_iff.2 he
  have ho' : HasSum (f ∘ ((↑) : (Set.range fun n : ℤ ↦ 2 * n + 1) → ℤ)) (halfGaussSum j s) :=
    h3.hasSum_range_iff.2 ho
  have := (HasSum.add_isCompl hc he' ho').unique hf
  linarith

/-- For `j = 0, 1, 2` the sum over the half-integers equals the same Gaussian
integral up to an error smaller than every power of `s`. -/
theorem halfGaussSum_sub_gaussMoment_negligible {j : ℕ} (hj : j ≤ 2) :
    Negligible fun s ↦ halfGaussSum j s - gaussMoment j s := by
  have h := intGaussSum_sub_gaussMoment_negligible hj
  refine ((h.comp_div_four.const_mul ((1 / 4) ^ j)).add (h.const_mul (-1))).congr' ?_
  filter_upwards [pos_mem] with s hs
  have hm : (1 / 4) ^ j * gaussMoment j (s / 4) = 2 * gaussMoment j s := by
    have h4 : √(s / 4) = √s / 2 := by
      rw [Real.sqrt_div hs.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hr := (Real.sqrt_pos.2 hs).ne'
    have h5 : (2 * s) ^ j = 4 ^ j * (2 * (s / 4)) ^ j := by
      rw [← mul_pow]
      congr 1
      ring
    rw [gaussMoment, gaussMoment, h4, h5, one_div, inv_pow]
    field_simp
  simp only [Pi.add_apply]
  rw [halfGaussSum_eq j hs]
  linear_combination -hm

/-! ## The four traces -/

/-- `∑ m_i e^{-s λ_i}` for eigenvalues `λ` with multiplicities `m`. -/
def heatTrace {ι : Type*} (mult eig : ι → ℝ) (s : ℝ) : ℝ := ∑' i, mult i * exp (-s * eig i)

/-- Scalar Laplacian on the unit `S³`: eigenvalue `n² - 1` with multiplicity
`n²`, `n = k + 1 ≥ 1`. -/
def scalarThree : ℝ → ℝ :=
  heatTrace (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) fun k ↦ ((k : ℝ) + 1) ^ 2 - 1

/-- Scalar Laplacian on the unit `S⁵`: eigenvalue `n² - 4` with multiplicity
`n²(n² - 1)/12`, `n = k + 2 ≥ 2`. -/
def scalarFive : ℝ → ℝ :=
  heatTrace (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 2 * (((k : ℝ) + 2) ^ 2 - 1) / 12)
    fun k ↦ ((k : ℝ) + 2) ^ 2 - 4

/-- Squared Dirac operator on the unit `S³`: eigenvalue `m²` with multiplicity
`2(m² - 1/4)`, both signs of the Dirac eigenvalue `±m` counted, `m = k + 3/2`. -/
def spinorThree : ℝ → ℝ :=
  heatTrace (fun k : ℕ ↦ 2 * (((k : ℝ) + 3 / 2) ^ 2 - 1 / 4)) fun k ↦ ((k : ℝ) + 3 / 2) ^ 2

/-- Squared Dirac operator on the unit `S⁵`: eigenvalue `m²` with multiplicity
`(m² - 1/4)(m² - 9/4)/3`, both signs of `±m` counted, `m = k + 5/2`. -/
def spinorFive : ℝ → ℝ :=
  heatTrace (fun k : ℕ ↦ (((k : ℝ) + 5 / 2) ^ 2 - 1 / 4) * (((k : ℝ) + 5 / 2) ^ 2 - 9 / 4) / 3)
    fun k ↦ ((k : ℝ) + 5 / 2) ^ 2

private theorem cast_choose_succ (n k : ℕ) :
    ((n + 1).choose (k + 1) : ℝ) = (n + 1) / (k + 1) * n.choose k := by
  have h : ((n + 1 : ℕ) : ℝ) * n.choose k = (n + 1).choose (k + 1) * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  push_cast at h
  field_simp
  linarith

/-- The multiplicities in the four sums. On `S^d` the spherical harmonics of
degree `k` number `C(k+d, d) - C(k+d-2, d)`, and each sign of the Dirac
eigenvalue `±(k + d/2)` has multiplicity `2^{(d-1)/2} C(k+d-1, d-1)`. -/
theorem multiplicities (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 = (k + 3).choose 3 - (k + 1).choose 3 ∧
    ((k : ℝ) + 2) ^ 2 * (((k : ℝ) + 2) ^ 2 - 1) / 12 = (k + 5).choose 5 - (k + 3).choose 5 ∧
    2 * (((k : ℝ) + 3 / 2) ^ 2 - 1 / 4) = 2 * (2 * (k + 2).choose 2) ∧
    (((k : ℝ) + 5 / 2) ^ 2 - 1 / 4) * (((k : ℝ) + 5 / 2) ^ 2 - 9 / 4) / 3 =
      2 * (4 * (k + 4).choose 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [cast_choose_succ, Nat.cast_choose_two]
    push_cast
    ring

private theorem fold_even {f : ℤ → ℝ} {S : ℝ} (hf : HasSum f S) (heven : ∀ n, f (-n) = f n)
    (h0 : f 0 = 0) : HasSum (fun k : ℕ ↦ f (k + 1)) (S / 2) := by
  have h := (hasSum_nat_add_iff' 1).2 hf.nat_add_neg
  simp only [heven, h0, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero,
    sub_zero] at h
  refine (h.div_const 2).congr_fun fun k ↦ ?_
  push_cast
  ring

private theorem fold_half {g : ℝ → ℝ} {S : ℝ} (hg : HasSum (fun n : ℤ ↦ g (n + 1 / 2)) S)
    (heven : ∀ x, g (-x) = g x) : HasSum (fun k : ℕ ↦ g (k + 1 / 2)) (S / 2) := by
  refine (hg.nat_add_neg_add_one.div_const 2).congr_fun fun k ↦ ?_
  have : ((-((k : ℤ) + 1) : ℤ) : ℝ) + 1 / 2 = -(k + 1 / 2) := by
    push_cast
    ring
  rw [this, heven]
  push_cast
  ring

private theorem hasSum_scalarThree {s : ℝ} (hs : 0 < s) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * exp (-s * (((k : ℝ) + 1) ^ 2 - 1)))
      (exp s / 2 * intGaussSum 1 s) := by
  have h := (fold_even (hasSum_gauss 1 hs) (fun n ↦ by simp) (by simp)).mul_left (exp s)
  rw [show exp s * (intGaussSum 1 s / 2) = exp s / 2 * intGaussSum 1 s by ring] at h
  refine h.congr_fun fun k ↦ ?_
  rw [show -s * (((k : ℝ) + 1) ^ 2 - 1) = s + -s * ((k : ℝ) + 1) ^ 2 by ring, exp_add]
  push_cast
  ring

private theorem hasSum_scalarFive {s : ℝ} (hs : 0 < s) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 2 * (((k : ℝ) + 2) ^ 2 - 1) / 12 *
      exp (-s * (((k : ℝ) + 2) ^ 2 - 4)))
      (exp (4 * s) / 24 * (intGaussSum 2 s - intGaussSum 1 s)) := by
  have h := fold_even ((hasSum_gauss 2 hs).sub (hasSum_gauss 1 hs))
    (fun n ↦ by simp only [Int.cast_neg, pow_mul, neg_sq]) (by simp)
  have h' := ((hasSum_nat_add_iff' 1).2 h).mul_left (exp (4 * s) / 12)
  simp only [Finset.range_one, Finset.sum_singleton] at h'
  rw [show exp (4 * s) / 12 * ((intGaussSum 2 s - intGaussSum 1 s) / 2 - _) =
    exp (4 * s) / 24 * (intGaussSum 2 s - intGaussSum 1 s) by push_cast; ring] at h'
  refine h'.congr_fun fun k ↦ ?_
  rw [show -s * (((k : ℝ) + 2) ^ 2 - 4) = 4 * s + -s * ((k : ℝ) + 2) ^ 2 by ring, exp_add]
  push_cast
  rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
  ring

private theorem hasSum_spinorThree {s : ℝ} (hs : 0 < s) :
    HasSum (fun k : ℕ ↦ 2 * (((k : ℝ) + 3 / 2) ^ 2 - 1 / 4) *
      exp (-s * ((k : ℝ) + 3 / 2) ^ 2)) (halfGaussSum 1 s - halfGaussSum 0 s / 4) := by
  have h0 := (hasSum_half 1 hs).sub ((hasSum_half 0 hs).div_const 4)
  have h := fold_half (g := fun x ↦ x ^ (2 * 1) * exp (-s * x ^ 2) -
    x ^ (2 * 0) * exp (-s * x ^ 2) / 4) h0 (fun x ↦ by simp)
  have h' := ((hasSum_nat_add_iff' 1).2 h).mul_left 2
  simp only [Finset.range_one, Finset.sum_singleton] at h'
  rw [show 2 * ((halfGaussSum 1 s - halfGaussSum 0 s / 4) / 2 - _) =
    halfGaussSum 1 s - halfGaussSum 0 s / 4 by push_cast; ring] at h'
  refine h'.congr_fun fun k ↦ ?_
  push_cast
  rw [show (k : ℝ) + 1 + 1 / 2 = k + 3 / 2 by ring]
  ring

private theorem hasSum_spinorFive {s : ℝ} (hs : 0 < s) :
    HasSum (fun k : ℕ ↦ (((k : ℝ) + 5 / 2) ^ 2 - 1 / 4) * (((k : ℝ) + 5 / 2) ^ 2 - 9 / 4) / 3 *
      exp (-s * ((k : ℝ) + 5 / 2) ^ 2))
      ((halfGaussSum 2 s - 5 / 2 * halfGaussSum 1 s + 9 / 16 * halfGaussSum 0 s) / 6) := by
  have h0 := ((hasSum_half 2 hs).sub ((hasSum_half 1 hs).mul_left (5 / 2))).add
    ((hasSum_half 0 hs).mul_left (9 / 16))
  have h := fold_half (g := fun x ↦ x ^ (2 * 2) * exp (-s * x ^ 2) -
    5 / 2 * (x ^ (2 * 1) * exp (-s * x ^ 2)) + 9 / 16 * (x ^ (2 * 0) * exp (-s * x ^ 2))) h0
    (fun x ↦ by simp only [pow_mul, neg_sq])
  have h' := ((hasSum_nat_add_iff' 2).2 h).mul_left (1 / 3)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h'
  rw [show 1 / 3 * ((halfGaussSum 2 s - 5 / 2 * halfGaussSum 1 s + 9 / 16 * halfGaussSum 0 s) /
    2 - _) = (halfGaussSum 2 s - 5 / 2 * halfGaussSum 1 s + 9 / 16 * halfGaussSum 0 s) / 6 by
      push_cast; ring] at h'
  refine h'.congr_fun fun k ↦ ?_
  push_cast
  rw [show (k : ℝ) + 2 + 1 / 2 = k + 5 / 2 by ring]
  ring

/-! ## Closed forms -/

/-- Closed form of the volume of the unit sphere `S^d` in `ℝ^{d+1}`; not derived
from a measure here. -/
def sphereVolume (d : ℕ) : ℝ := 2 * π ^ (((d : ℝ) + 1) / 2) / Gamma (((d : ℝ) + 1) / 2)

/-- The closed form at `d = 3` is `2π²`. -/
theorem sphereVolume_three : sphereVolume 3 = 2 * π ^ 2 := by
  rw [sphereVolume, show (((3 : ℕ) : ℝ) + 1) / 2 = 2 by norm_num, Real.Gamma_two, Real.rpow_two,
    div_one]

/-- The closed form at `d = 5` is `π³`. -/
theorem sphereVolume_five : sphereVolume 5 = π ^ 3 := by
  have h : Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [sphereVolume, show (((5 : ℕ) : ℝ) + 1) / 2 = 3 by norm_num, h,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- The factor `(4πs)^{-d/2}`. -/
def heatPrefactor (d : ℕ) (s : ℝ) : ℝ := (√(4 * π * s))⁻¹ ^ d

/-- For `s > 0` the factor is the real power `(4πs)^{-d/2}`. -/
theorem heatPrefactor_eq_rpow (d : ℕ) {s : ℝ} (hs : 0 < s) :
    heatPrefactor d s = (4 * π * s) ^ (-(d : ℝ) / 2) := by
  have h : 0 ≤ 4 * π * s := by positivity
  rw [heatPrefactor, Real.sqrt_eq_rpow, ← Real.rpow_neg h, ← Real.rpow_natCast, ← Real.rpow_mul h]
  congr 1
  ring

private theorem heatPrefactor_eq (d : ℕ) (s : ℝ) :
    heatPrefactor d s = 1 / (2 * √π * √s) ^ d := by
  rw [heatPrefactor, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, inv_pow, one_div]

/-- Heat trace per unit volume and fibre dimension `D`, with `(4πs)^{-d/2}`
removed. -/
def localTrace (d : ℕ) (D : ℝ) (T : ℝ → ℝ) (s : ℝ) : ℝ :=
  T s / (D * sphereVolume d * heatPrefactor d s)

private theorem negligible_localTrace {d : ℕ} {D : ℝ} {T K : ℝ → ℝ}
    (hD : D * sphereVolume d ≠ 0)
    (h : Negligible fun s ↦ T s - D * sphereVolume d * heatPrefactor d s * K s) :
    Negligible fun s ↦ localTrace d D T s - K s := by
  have hc : Continuous fun s : ℝ ↦ √(4 * π * s) ^ d / (D * sphereVolume d) := by fun_prop
  refine (h.mul_bounded (bounded_of_continuous hc)).congr' ?_
  filter_upwards [pos_mem] with s hs
  have hr : √(4 * π * s) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  obtain ⟨hD1, hD2⟩ := mul_ne_zero_iff.1 hD
  rw [localTrace, heatPrefactor, inv_pow]
  field_simp

/-- Scalar on `S³`: `Vol(S³) (4πs)^{-3/2} e^s`. -/
theorem scalarThree_asymptotic :
    Negligible fun s ↦ scalarThree s - 1 * sphereVolume 3 * heatPrefactor 3 s * exp s := by
  refine ((intGaussSum_sub_gaussMoment_negligible one_le_two).mul_bounded
    (bounded_of_continuous (by fun_prop : Continuous fun s ↦ exp s / 2))).congr' ?_
  filter_upwards [pos_mem] with s hs
  have hp := (Real.sqrt_pos.2 pi_pos).ne'
  have hr := (Real.sqrt_pos.2 hs).ne'
  have key : 1 / (2 * √s ^ 2) * (√π / √s) / 2 = 2 * (√π ^ 2) ^ 2 * (1 / (2 * √π * √s) ^ 3) := by
    field_simp
  rw [Real.sq_sqrt hs.le, Real.sq_sqrt pi_pos.le] at key
  rw [show scalarThree s = _ from (hasSum_scalarThree hs).tsum_eq, sphereVolume_three,
    heatPrefactor_eq 3 s, one_mul, ← key]
  simp [gaussMoment]
  ring

/-- Scalar on `S⁵`: `Vol(S⁵) (4πs)^{-5/2} (1 - 2s/3) e^{4s}`. -/
theorem scalarFive_asymptotic :
    Negligible fun s ↦ scalarFive s -
      1 * sphereVolume 5 * heatPrefactor 5 s * ((1 - 2 * s / 3) * exp (4 * s)) := by
  refine (Negligible.mul_bounded ((intGaussSum_sub_gaussMoment_negligible le_rfl).add
    ((intGaussSum_sub_gaussMoment_negligible one_le_two).const_mul (-1)))
    (bounded_of_continuous (by fun_prop : Continuous fun s ↦ exp (4 * s) / 24))).congr' ?_
  filter_upwards [pos_mem] with s hs
  have hp := (Real.sqrt_pos.2 pi_pos).ne'
  have hr := (Real.sqrt_pos.2 hs).ne'
  have key : (3 / (2 * √s ^ 2) ^ 2 * (√π / √s) - 1 / (2 * √s ^ 2) * (√π / √s)) / 24 =
      (√π ^ 2) ^ 3 * (1 / (2 * √π * √s) ^ 5) * (1 - 2 * √s ^ 2 / 3) := by
    field_simp
    ring
  rw [Real.sq_sqrt hs.le, Real.sq_sqrt pi_pos.le] at key
  rw [show scalarFive s = _ from (hasSum_scalarFive hs).tsum_eq, sphereVolume_five,
    heatPrefactor_eq 5 s, one_mul, ← mul_assoc, ← key]
  simp [gaussMoment, Nat.doubleFactorial]
  ring

/-- Spinor on `S³`: `2 Vol(S³) (4πs)^{-3/2} (1 - s/2)`. -/
theorem spinorThree_asymptotic :
    Negligible fun s ↦ spinorThree s - 2 * sphereVolume 3 * heatPrefactor 3 s * (1 - s / 2) := by
  refine ((halfGaussSum_sub_gaussMoment_negligible one_le_two).add
    ((halfGaussSum_sub_gaussMoment_negligible zero_le_two).const_mul (-1 / 4))).congr' ?_
  filter_upwards [pos_mem] with s hs
  have hp := (Real.sqrt_pos.2 pi_pos).ne'
  have hr := (Real.sqrt_pos.2 hs).ne'
  have key : 1 / (2 * √s ^ 2) * (√π / √s) - √π / √s / 4 =
      2 * (2 * (√π ^ 2) ^ 2) * (1 / (2 * √π * √s) ^ 3) * (1 - √s ^ 2 / 2) := by
    field_simp
    ring
  rw [Real.sq_sqrt hs.le, Real.sq_sqrt pi_pos.le] at key
  rw [show spinorThree s = _ from (hasSum_spinorThree hs).tsum_eq, sphereVolume_three,
    heatPrefactor_eq 3 s, ← key]
  simp [gaussMoment]
  ring

/-- Spinor on `S⁵`: `4 Vol(S⁵) (4πs)^{-5/2} (1 - 5s/3 + 3s²/4)`. -/
theorem spinorFive_asymptotic :
    Negligible fun s ↦ spinorFive s -
      4 * sphereVolume 5 * heatPrefactor 5 s * (1 - 5 * s / 3 + 3 * s ^ 2 / 4) := by
  refine ((((halfGaussSum_sub_gaussMoment_negligible le_rfl).const_mul (1 / 6)).add
    ((halfGaussSum_sub_gaussMoment_negligible one_le_two).const_mul (-5 / 12))).add
    ((halfGaussSum_sub_gaussMoment_negligible zero_le_two).const_mul (3 / 32))).congr' ?_
  filter_upwards [pos_mem] with s hs
  have hp := (Real.sqrt_pos.2 pi_pos).ne'
  have hr := (Real.sqrt_pos.2 hs).ne'
  have key : (3 / (2 * √s ^ 2) ^ 2 * (√π / √s) - 5 / 2 * (1 / (2 * √s ^ 2) * (√π / √s)) +
      9 / 16 * (√π / √s)) / 6 = 4 * (√π ^ 2) ^ 3 * (1 / (2 * √π * √s) ^ 5) *
        (1 - 5 * √s ^ 2 / 3 + 3 * (√s ^ 2) ^ 2 / 4) := by
    field_simp
    ring
  rw [Real.sq_sqrt hs.le, Real.sq_sqrt pi_pos.le] at key
  rw [show spinorFive s = _ from (hasSum_spinorFive hs).tsum_eq, sphereVolume_five,
    heatPrefactor_eq 5 s, ← key]
  simp [gaussMoment, Nat.doubleFactorial]
  ring

/-! ## Products -/

/-- The heat trace of a sum of commuting operators on a product is the product
of the heat traces. -/
theorem heatTrace_prod {ι κ : Type*} {m l : ι → ℝ} {m' l' : κ → ℝ} {s : ℝ}
    (h : Summable fun i ↦ ‖m i * exp (-s * l i)‖)
    (h' : Summable fun k ↦ ‖m' k * exp (-s * l' k)‖) :
    heatTrace (fun i : ι × κ ↦ m i.1 * m' i.2) (fun i ↦ l i.1 + l' i.2) s =
      heatTrace m l s * heatTrace m' l' s := by
  rw [heatTrace, heatTrace, heatTrace, tsum_mul_tsum_of_summable_norm h h']
  refine tsum_congr fun i ↦ ?_
  rw [mul_add, exp_add]
  ring

private theorem localTrace_square {m l : ℕ → ℝ} {D S s : ℝ} (hm : ∀ k, 0 ≤ m k)
    (h : HasSum (fun k ↦ m k * exp (-s * l k)) S) :
    heatTrace (fun i : ℕ × ℕ ↦ m i.1 * m i.2) (fun i ↦ l i.1 + l i.2) s /
        (D ^ 2 * sphereVolume 3 ^ 2 * heatPrefactor 6 s) =
      localTrace 3 D (heatTrace m l) s * localTrace 3 D (heatTrace m l) s := by
  have hn : Summable fun k ↦ ‖m k * exp (-s * l k)‖ := h.summable.congr fun k ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (hm k) (exp_pos _).le)]
  rw [heatTrace_prod hn hn, localTrace, div_mul_div_comm, heatPrefactor, heatPrefactor]
  congr 1
  ring

/-- Normalized scalar trace of `S³ × S³`, as a sum over its own spectrum:
eigenvalues add, multiplicities multiply, and the dimension is six. -/
def scalarThreeThree (s : ℝ) : ℝ :=
  heatTrace (fun i : ℕ × ℕ ↦ ((i.1 : ℝ) + 1) ^ 2 * ((i.2 : ℝ) + 1) ^ 2)
    (fun i ↦ (((i.1 : ℝ) + 1) ^ 2 - 1) + (((i.2 : ℝ) + 1) ^ 2 - 1)) s /
    (1 ^ 2 * sphereVolume 3 ^ 2 * heatPrefactor 6 s)

/-- Normalized trace of the squared Dirac operator on `S³ × S³`, as a sum over
its own spectrum. Squared Dirac eigenvalues add as well. The trace is taken on
the tensor product of the two spinor bundles, of rank four. The spinor bundle of
the product has rank eight, two copies of it, so the trace per volume and
component is the same. -/
def spinorThreeThree (s : ℝ) : ℝ :=
  heatTrace (fun i : ℕ × ℕ ↦ 2 * (((i.1 : ℝ) + 3 / 2) ^ 2 - 1 / 4) *
      (2 * (((i.2 : ℝ) + 3 / 2) ^ 2 - 1 / 4)))
    (fun i ↦ ((i.1 : ℝ) + 3 / 2) ^ 2 + ((i.2 : ℝ) + 3 / 2) ^ 2) s /
    (2 ^ 2 * sphereVolume 3 ^ 2 * heatPrefactor 6 s)

/-- The normalized scalar trace of `S³ × S³` is the square of the one on `S³`. -/
theorem scalarThree_product {s : ℝ} (hs : 0 < s) :
    scalarThreeThree s = localTrace 3 1 scalarThree s * localTrace 3 1 scalarThree s :=
  localTrace_square (m := fun k ↦ ((k : ℝ) + 1) ^ 2) (l := fun k ↦ ((k : ℝ) + 1) ^ 2 - 1)
    (fun k ↦ sq_nonneg ((k : ℝ) + 1)) (hasSum_scalarThree hs)

/-- The normalized spinor trace of `S³ × S³` is the square of the one on `S³`. -/
theorem spinorThree_product {s : ℝ} (hs : 0 < s) :
    spinorThreeThree s = localTrace 3 2 spinorThree s * localTrace 3 2 spinorThree s :=
  localTrace_square (m := fun k ↦ 2 * (((k : ℝ) + 3 / 2) ^ 2 - 1 / 4))
    (l := fun k ↦ ((k : ℝ) + 3 / 2) ^ 2) (fun k ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    (hasSum_spinorThree hs)

/-! ## Two-term expansions -/

/-- `K(s) = 1 + x s + y s² + o(s²)` as `s → 0+`. -/
def HasTaylorTwo (K : ℝ → ℝ) (x y : ℝ) : Prop :=
  (fun s ↦ K s - (1 + x * s + y * s ^ 2)) =o[𝓝[>] 0] fun s ↦ s ^ 2

/-- The two coefficients of such an expansion are unique. -/
theorem HasTaylorTwo.unique {K : ℝ → ℝ} {x y x' y' : ℝ} (h : HasTaylorTwo K x y)
    (h' : HasTaylorTwo K x' y') : x = x' ∧ y = y' := by
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hq := (h'.sub h).tendsto_div_nhds_zero
  have h1 : x - x' = 0 := by
    have hl := hq.mul hid
    rw [mul_zero] at hl
    have hr : Tendsto (fun s : ℝ ↦ (x - x') + (y - y') * s) (𝓝[>] 0) (𝓝 (x - x')) := by
      simpa using (hid.const_mul (y - y')).const_add (x - x')
    refine tendsto_nhds_unique hr (hl.congr' ?_)
    filter_upwards [pos_mem] with s hs
    field_simp
    ring
  refine ⟨by linarith, ?_⟩
  have h2 : y - y' = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds (x := y - y') (f := 𝓝[>] (0 : ℝ)))
      (hq.congr' ?_)
    filter_upwards [pos_mem] with s hs
    rw [show x = x' by linarith]
    field_simp
    ring
  linarith

/-- The expansion of a product: first coefficients add, and the second one gains
the cross term `x x'`. -/
theorem HasTaylorTwo.mul {K L : ℝ → ℝ} {x y x' y' : ℝ} (hK : HasTaylorTwo K x y)
    (hL : HasTaylorTwo L x' y') :
    HasTaylorTwo (fun s ↦ K s * L s) (x + x') (y + y' + x * x') := by
  have hP : (fun s : ℝ ↦ 1 + x * s + y * s ^ 2) =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
    bounded_of_continuous (by fun_prop)
  have hP' : (fun s : ℝ ↦ 1 + x' * s + y' * s ^ 2) =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
    bounded_of_continuous (by fun_prop)
  have h2 : (fun s : ℝ ↦ s ^ 2) =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
    bounded_of_continuous (by fun_prop)
  have hLb : L =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
    refine ((hL.isBigO.trans h2).add hP').congr_left fun s ↦ ?_
    ring
  have h3 : (fun s : ℝ ↦ s * (x * y' + y * x' + y * y' * s)) =o[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
    rw [isLittleO_one_iff]
    have : Continuous fun s : ℝ ↦ s * (x * y' + y * x' + y * y' * s) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hsum := ((hK.mul_isBigO hLb).add (hP.mul_isLittleO hL |>.congr_right fun s ↦ by ring)).add
    (((isBigO_refl (fun s : ℝ ↦ s ^ 2) (𝓝[>] 0)).mul_isLittleO h3))
  refine (hsum.congr_left fun s ↦ ?_).congr_right fun s ↦ mul_one _
  ring

private theorem HasTaylorTwo.of_negligible {K L : ℝ → ℝ} {x y : ℝ}
    (h : Negligible fun s ↦ K s - L s) (hL : HasTaylorTwo L x y) : HasTaylorTwo K x y :=
  ((h.isLittleO 2).add hL).congr_left fun s ↦ by ring

/-- The expansion only sees the trace at small positive `s`. -/
private theorem hasTaylorTwo_congr {K L : ℝ → ℝ} {x y : ℝ} (h : ∀ s, 0 < s → K s = L s) :
    HasTaylorTwo K x y ↔ HasTaylorTwo L x y :=
  isLittleO_congr (pos_mem.mono fun s hs ↦ by simp only [h s hs]) .rfl

private theorem hasTaylorTwo_poly (x y : ℝ) : HasTaylorTwo (fun s ↦ 1 + x * s + y * s ^ 2) x y :=
  (isLittleO_zero _ _).congr_left fun _ ↦ (sub_self _).symm

private theorem hasTaylorTwo_exp : HasTaylorTwo exp 1 (1 / 2) := by
  have h := (Real.exp_sub_sum_range_isBigO_pow 3).mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine (h.trans_isLittleO ((isLittleO_pow_pow (by norm_num : 2 < 3)).mono
    nhdsWithin_le_nhds)).congr_left fun s ↦ ?_
  simp [Finset.sum_range_succ]
  ring

private theorem hasTaylorTwo_exp_four : HasTaylorTwo (fun s ↦ exp (4 * s)) 4 8 := by
  have h := hasTaylorTwo_exp.mul hasTaylorTwo_exp
  have h2 := h.mul h
  norm_num at h2
  refine h2.congr_left fun s ↦ ?_
  have e : exp (4 * s) = exp s * exp s * (exp s * exp s) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  simp only [e]

/-- Scalar on `S³`: the normalized trace is `1 + s + s²/2 + o(s²)`. -/
theorem scalarThree_taylor : HasTaylorTwo (localTrace 3 1 scalarThree) 1 (1 / 2) :=
  .of_negligible (negligible_localTrace (by rw [sphereVolume_three]; positivity)
    scalarThree_asymptotic) hasTaylorTwo_exp

/-- Scalar on `S⁵`: the normalized trace is `1 + 10s/3 + 16s²/3 + o(s²)`. -/
theorem scalarFive_taylor : HasTaylorTwo (localTrace 5 1 scalarFive) (10 / 3) (16 / 3) := by
  refine .of_negligible (negligible_localTrace (by rw [sphereVolume_five]; positivity)
    scalarFive_asymptotic) ?_
  have h := (hasTaylorTwo_poly (-2 / 3) 0).mul hasTaylorTwo_exp_four
  norm_num at h
  exact h.congr_left fun s ↦ by ring

/-- Spinor on `S³`: the normalized trace is `1 - s/2 + o(s²)`. -/
theorem spinorThree_taylor : HasTaylorTwo (localTrace 3 2 spinorThree) (-1 / 2) 0 := by
  refine .of_negligible (negligible_localTrace (by rw [sphereVolume_three]; positivity)
    spinorThree_asymptotic) ?_
  exact (hasTaylorTwo_poly (-1 / 2) 0).congr_left fun s ↦ by ring

/-- Spinor on `S⁵`: the normalized trace is `1 - 5s/3 + 3s²/4 + o(s²)`. -/
theorem spinorFive_taylor : HasTaylorTwo (localTrace 5 4 spinorFive) (-5 / 3) (3 / 4) := by
  refine .of_negligible (negligible_localTrace (by rw [sphereVolume_five]; positivity)
    spinorFive_asymptotic) ?_
  exact (hasTaylorTwo_poly (-5 / 3) (3 / 4)).congr_left fun s ↦ by ring

/-- Scalar on `S³ × S³`: the normalized trace is `1 + 2s + 2s² + o(s²)`. -/
theorem scalarThreeThree_taylor : HasTaylorTwo scalarThreeThree 2 2 := by
  have h := (hasTaylorTwo_congr fun _ ↦ scalarThree_product).2
    (scalarThree_taylor.mul scalarThree_taylor)
  norm_num at h
  exact h

/-- Spinor on `S³ × S³`: the normalized trace is `1 - s + s²/4 + o(s²)`. -/
theorem spinorThreeThree_taylor : HasTaylorTwo spinorThreeThree (-1) (1 / 4) := by
  have h := (hasTaylorTwo_congr fun _ ↦ spinorThree_product).2
    (spinorThree_taylor.mul spinorThree_taylor)
  norm_num at h
  exact h

/-! ## Local coefficients -/

/-- Curvature invariants `(R, Ric², Riem²)` of a homogeneous space. -/
structure Curvature where
  /-- Scalar curvature. -/
  scalar : ℝ
  /-- Squared Ricci tensor. -/
  ricciSq : ℝ
  /-- Squared Riemann tensor. -/
  riemannSq : ℝ

/-- The unit `S^d`: `R = d(d-1)`, `Ric² = d(d-1)²`, `Riem² = 2d(d-1)`. -/
def unitSphere (d : ℕ) : Curvature :=
  ⟨d * (d - 1), d * (d - 1) ^ 2, 2 * d * (d - 1)⟩

/-- The invariants add on a Riemannian product. -/
def Curvature.prod (M N : Curvature) : Curvature :=
  ⟨M.scalar + N.scalar, M.ricciSq + N.ricciSq, M.riemannSq + N.riemannSq⟩

/-- The local expansion `K(s) = 1 + p R s + (a R² + b Ric² + c Riem²) s² + o(s²)`
of a normalized heat trace on a homogeneous space. -/
def HasLocalExpansion (K : ℝ → ℝ) (M : Curvature) (p a b c : ℝ) : Prop :=
  HasTaylorTwo K (p * M.scalar) (a * M.scalar ^ 2 + b * M.ricciSq + c * M.riemannSq)

/-- If one set of coefficients serves two spaces and their product, whose
normalized heat trace is the product, then the cross term `R₁R₂` gives
`a = p²/2`. -/
theorem quadratic_coefficient {K L : ℝ → ℝ} {M N : Curvature} {p a b c : ℝ}
    (hM : M.scalar ≠ 0) (hN : N.scalar ≠ 0) (hK : HasLocalExpansion K M p a b c)
    (hL : HasLocalExpansion L N p a b c)
    (hKL : HasLocalExpansion (fun s ↦ K s * L s) (M.prod N) p a b c) : a = p ^ 2 / 2 := by
  have h := (HasTaylorTwo.unique hKL (hK.mul hL)).2
  simp only [Curvature.prod] at h
  have h2 : (a - p ^ 2 / 2) * (M.scalar * N.scalar) = 0 := by linear_combination h / 2
  have := (mul_eq_zero.1 h2).resolve_right (mul_ne_zero hM hN)
  linarith

/-- One set of coefficients `(p, a, b, c)` serves the unit `S³`, the unit `S⁵`
and the product `S³ × S³`, given the normalized traces `K₃`, `K₅`, `K₃₃` of the
three spaces. The coefficient theorems take for `K₃₃` the sum over the product
spectrum. That the true heat-kernel coefficients satisfy this predicate is the
assumption; for the traces used here the predicate holds for exactly one set of
values (`scalar_coefficients_iff`, `spinor_coefficients_iff`). -/
def UniversalOnSpheres (K₃ K₅ K₃₃ : ℝ → ℝ) (p a b c : ℝ) : Prop :=
  HasLocalExpansion K₃ (unitSphere 3) p a b c ∧ HasLocalExpansion K₅ (unitSphere 5) p a b c ∧
    HasLocalExpansion K₃₃ ((unitSphere 3).prod (unitSphere 3)) p a b c

/-- Scalar Laplacian: the spectra of the two spheres and of the product fix the
local coefficients, and these coefficients do satisfy all the conditions. -/
theorem scalar_coefficients_iff {p a b c : ℝ} :
    UniversalOnSpheres (localTrace 3 1 scalarThree) (localTrace 5 1 scalarFive)
        scalarThreeThree p a b c ↔
      p = 1 / 6 ∧ a = 5 / 360 ∧ b = -2 / 360 ∧ c = 2 / 360 := by
  constructor
  · rintro ⟨h3, h5, h33⟩
    replace h33 := (hasTaylorTwo_congr fun _ ↦ scalarThree_product).1 h33
    have ha := quadratic_coefficient (by norm_num [unitSphere]) (by norm_num [unitSphere]) h3 h3 h33
    obtain ⟨e1, e2⟩ := HasTaylorTwo.unique h3 scalarThree_taylor
    obtain ⟨-, e4⟩ := HasTaylorTwo.unique h5 scalarFive_taylor
    norm_num [unitSphere] at e1 e2 e4
    have hp : p = 1 / 6 := by linarith
    subst hp
    norm_num at ha
    subst ha
    refine ⟨rfl, by norm_num, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> unfold HasLocalExpansion
    · convert scalarThree_taylor using 1 <;> norm_num [unitSphere]
    · convert scalarFive_taylor using 1 <;> norm_num [unitSphere]
    · convert scalarThreeThree_taylor using 1 <;> norm_num [unitSphere, Curvature.prod]

/-- Squared Dirac operator, per spinor component: the spectra of the two spheres
and of the product fix the local coefficients, and these coefficients do satisfy
all the conditions. -/
theorem spinor_coefficients_iff {p a b c : ℝ} :
    UniversalOnSpheres (localTrace 3 2 spinorThree) (localTrace 5 4 spinorFive)
        spinorThreeThree p a b c ↔
      p = -1 / 12 ∧ a = 5 / 1440 ∧ b = -8 / 1440 ∧ c = -7 / 1440 := by
  constructor
  · rintro ⟨h3, h5, h33⟩
    replace h33 := (hasTaylorTwo_congr fun _ ↦ spinorThree_product).1 h33
    have ha := quadratic_coefficient (by norm_num [unitSphere]) (by norm_num [unitSphere]) h3 h3 h33
    obtain ⟨e1, e2⟩ := HasTaylorTwo.unique h3 spinorThree_taylor
    obtain ⟨-, e4⟩ := HasTaylorTwo.unique h5 spinorFive_taylor
    norm_num [unitSphere] at e1 e2 e4
    have hp : p = -1 / 12 := by linarith
    subst hp
    norm_num at ha
    subst ha
    refine ⟨rfl, by norm_num, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> unfold HasLocalExpansion
    · convert spinorThree_taylor using 1 <;> norm_num [unitSphere]
    · convert spinorFive_taylor using 1 <;> norm_num [unitSphere]
    · convert spinorThreeThree_taylor using 1 <;> norm_num [unitSphere, Curvature.prod]

/-! ## Comparison with the tabulated coefficients -/

open InducedNewtonConstant HeatKernelExpansion

/-- The scalar conditions in terms of the tabulated coefficient of `R`: they hold
exactly for `p = kOneScalar` and the listed quadratic coefficients, for which the
library has no table. -/
theorem scalar_table_iff {p a b c : ℝ} :
    UniversalOnSpheres (localTrace 3 1 scalarThree) (localTrace 5 1 scalarFive)
        scalarThreeThree p a b c ↔
      p = kOneScalar ∧ a = 5 / 360 ∧ b = -2 / 360 ∧ c = 2 / 360 :=
  scalar_coefficients_iff

/-- The spinor conditions in terms of the tabulated coefficients: for any nonzero
number `N_f` of four-component Dirac fields they hold exactly when `p` is
`kOneSpinorComponent` and `a, b, c` reproduce the three `a₄` tables. The tables
carry the fibre trace `4 N_f` and the factor `(4π)⁻²` of four dimensions. -/
theorem spinor_table_iff {p a b c N_f : ℝ} (hN : N_f ≠ 0) :
    UniversalOnSpheres (localTrace 3 2 spinorThree) (localTrace 5 4 spinorFive)
        spinorThreeThree p a b c ↔
      p = kOneSpinorComponent ∧
        4 * N_f * a * fourPiSqInv = a4_R_sq_coef N_f ∧
        4 * N_f * b * fourPiSqInv = a4_Ricci_sq_coef N_f ∧
        4 * N_f * c * fourPiSqInv = a4_Riemann_sq_coef N_f := by
  have key (x y z : ℝ) (h : z = 4 * N_f * y * fourPiSqInv) :
      4 * N_f * x * fourPiSqInv = z ↔ x = y := by
    rw [h, mul_left_inj' fourPiSqInv_pos.ne', mul_right_inj' (mul_ne_zero four_ne_zero hN)]
  rw [spinor_coefficients_iff,
    key a (5 / 1440) _ (by unfold a4_R_sq_coef; ring),
    key b (-8 / 1440) _ (by unfold a4_Ricci_sq_coef; ring),
    key c (-7 / 1440) _ (by unfold a4_Riemann_sq_coef; ring),
    show kOneSpinorComponent = -1 / 12 by norm_num [kOneSpinorComponent]]

/-- The `a₂` table is the fibre trace `4 N_f` and the factor `(4π)⁻²` times the
coefficient per component, the value of `p` in `spinor_table_iff`. -/
theorem a2_R_coefficient_eq (N_f : ℝ) :
    a2_R_coefficient N_f = 4 * N_f * kOneSpinorComponent * fourPiSqInv := by
  unfold a2_R_coefficient kOneSpinorComponent
  ring

end

end SKEFTHawking.SphereHeatTrace
