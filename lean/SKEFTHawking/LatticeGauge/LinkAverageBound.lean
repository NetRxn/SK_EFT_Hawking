import SKEFTHawking.LatticeGauge.CoarseWilsonExchange
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The SU(2) average over one whole link

Weight Haar measure on SU(2) by `exp (x u(U V))`, where `u(U) = Re tr U / 2`, `V` is a fixed
element of SU(2) and `x ≥ 0`. Define `ρ(x)` as the mean of `u(U)` at `V = 1`. By right invariance
of Haar measure the mean of `u(U V)` is `ρ(x)` for every `V` (`integral_halfTrace_linkLaw`). At
`V = 1` it satisfies `x E[1 - u²] = 3 ρ(x)`, which follows from invariance under left rotations.
Since `E[u²] ≥ ρ(x)²`, this gives

* `0 ≤ ρ(x) ≤ m(x) := (√(9 + 4 x²) - 3) / (2 x) ≤ 2 x / (2 x + 3)`,
* `E[U] = ρ(x) V⁻¹`, so the operator norm of the matrix mean is `ρ(x)`.

In the finite anisotropic Wilson law of `CoarseWilson`, for `βv ≥ 0` and `L ≥ 2`, a vertical link
lies in four vertical faces, and its conditional law given all other links has this form with
`x ≤ 8 βv`. Averaging one whole link in each time layer replaces the factor
`bias (16 βv) = tanh (8 βv)` of `CoarseWilson.height_bound` by `m(8 βv)` (`height_bound'`), which is
smaller when `βv > 0` (`linkBound_pow_lt_bias_pow`). Explicitly, a loop of height `n` has mean at
most `(1 - 3 / (16 βv + 3)) ^ n` in absolute value (`height_bound_rational`). The bounds that
average links on both vertical sides and on the whole perimeter, and the conditional area law with
the resulting rate, are in `TwoSidedLinkBound`.

Scope. This gives a stronger form of one ingredient of `CoarseWilson.area_law`. That theorem and
its `rate` are not changed here, and it remains conditional on its transmission hypothesis. The
bound here is exponential in the height of the loop only. It is no evidence for the area law
itself.

Prior work: averaging over links to bound Wilson loops is known, see B. Simon and L. G. Yaffe,
Phys. Lett. B 115 (1982) 145, and S. Chatterjee, arXiv:2006.16229. No novelty is claimed.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace SKEFTHawking.LatticeGauge.LinkAverage

open SKEFTHawking.ADW.FiniteGrassmannCoframe (SU2)
open SKEFTHawking.ADW.FiniteGrassmannDiracBerezin (su2Haar)
open SKEFTHawking.ADW.QuaternionSU2Sphere
open SKEFTHawking.ADW.FiniteDiracQuaternionSpecialization

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Haar measure and coordinates -/

/-- `su2Haar` is a Haar measure. Local, so that importing this file adds no global instance. -/
local instance su2Haar_isHaar: su2Haar.IsHaarMeasure := by unfold su2Haar; infer_instance

private theorem eq_haar (μ : Measure SU2) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    μ = su2Haar := by
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace μ su2Haar
  have hm := congrArg (fun ν : Measure SU2 ↦ ν Set.univ) h
  simp only [measure_univ, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hm
  have hs : μ.haarScalarFactor su2Haar = 1 := by exact_mod_cast hm.symm
  rw [h, hs, one_smul]

/-- `su2Haar` is invariant under right translations. -/
local instance su2Haar_rightInvariant: su2Haar.IsMulRightInvariant := ⟨fun g ↦ by
  have hg : Measurable fun U : SU2 ↦ U * g := measurable_mul_const g
  have : IsProbabilityMeasure (su2Haar.map fun U ↦ U * g) :=
    ⟨by rw [Measure.map_apply hg .univ, Set.preimage_univ, measure_univ]⟩
  have : (su2Haar.map fun U ↦ U * g).IsMulLeftInvariant := ⟨fun h ↦ by
    rw [Measure.map_map (measurable_const_mul h) hg]
    have : (fun U : SU2 ↦ h * U) ∘ (fun U ↦ U * g) = (fun U ↦ U * g) ∘ fun U ↦ h * U := by
      funext U; simp [mul_assoc]
    rw [this, ← Measure.map_map hg (measurable_const_mul h), map_mul_left_eq_self]⟩
  exact eq_haar _⟩

/-- `su2Haar` is invariant under inversion. -/
local instance su2Haar_invInvariant: su2Haar.IsInvInvariant := ⟨by
  change su2Haar.map (fun U ↦ U⁻¹) = su2Haar
  have hi : Measurable fun U : SU2 ↦ U⁻¹ := measurable_inv
  have : IsProbabilityMeasure (su2Haar.map fun U ↦ U⁻¹) :=
    ⟨by rw [Measure.map_apply hi .univ, Set.preimage_univ, measure_univ]⟩
  have : (su2Haar.map fun U ↦ U⁻¹).IsMulLeftInvariant := ⟨fun h ↦ by
    rw [Measure.map_map (measurable_const_mul h) hi]
    have : (fun U : SU2 ↦ h * U) ∘ (fun U ↦ U⁻¹) = (fun U ↦ U⁻¹) ∘ fun U ↦ U * h⁻¹ := by
      funext U; simp
    rw [this, ← Measure.map_map hi (measurable_mul_const _), map_mul_right_eq_self]⟩
  exact eq_haar _⟩

private theorem integrable_cont {E : Type*} [NormedAddCommGroup E] {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopologyEither X E] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `u(U) = Re tr U / 2`, the first quaternion coordinate. -/
def halfTrace (U : SU2) : ℝ := (U.val.trace).re / 2

theorem halfTrace_eq (U : SU2) : halfTrace U = coordinates U.val 0 := by
  have h : (U.val.trace).re = (Matrix.trace (realBlock (coordinates U.val))).re := by
    rw [block_coordinates]
  rw [halfTrace, h]
  simp [Matrix.trace, Fin.sum_univ_two, quaternionBlock]

private theorem cont_coord (i : Fin 4) : Continuous fun U : SU2 ↦ coordinates U.val i := by
  have h (a b : Fin 2) : Continuous fun U : SU2 ↦ U.val a b :=
    (continuous_apply_apply a b).comp continuous_subtypeVal
  fin_cases i
  · exact Complex.continuous_re.comp (h 0 0)
  · exact Complex.continuous_im.comp (h 0 1)
  · exact Complex.continuous_re.comp (h 0 1)
  · exact Complex.continuous_im.comp (h 0 0)

theorem continuous_halfTrace : Continuous halfTrace := by
  simpa only [← halfTrace_eq] using cont_coord 0

private theorem sq_sum (U : SU2) : coordinates U.val 0 ^ 2 + coordinates U.val 1 ^ 2 +
    coordinates U.val 2 ^ 2 + coordinates U.val 3 ^ 2 = 1 := unit_coordinates U

theorem abs_halfTrace_le (U : SU2) : |halfTrace U| ≤ 1 := by
  rw [halfTrace_eq, ← sq_le_one_iff_abs_le_one]
  nlinarith [sq_sum U, sq_nonneg (coordinates U.val 1), sq_nonneg (coordinates U.val 2),
    sq_nonneg (coordinates U.val 3)]

/-! ## Rotation invariance differentiated under the integral -/

/-- Rotation by `θ` in the plane of the unit and the imaginary direction `j + 1`. -/
private def rot (j : Fin 3) (θ : ℝ) : SU2 :=
  quaternionSU2 (fun i ↦ if i = 0 then Real.cos θ else if i = j.succ then Real.sin θ else 0) (by
    have := Real.sin_sq_add_cos_sq θ
    fin_cases j <;> simp [UnitQuaternion, Fin.ext_iff])

private theorem rot_zero (j : Fin 3) (θ : ℝ) (U : SU2) :
    coordinates (rot j θ * U).val 0 =
      Real.cos θ * coordinates U.val 0 - Real.sin θ * coordinates U.val j.succ := by
  have h : (rot j θ * U).val = (rot j θ).val * realBlock (coordinates U.val) := by
    rw [block_coordinates]; rfl
  rw [h]
  generalize coordinates U.val = q
  fin_cases j <;> simp [rot, quaternionSU2, coordinates, quaternionBlock, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.ext_iff, sub_eq_add_neg, -Complex.ofReal_cos, -Complex.ofReal_sin]

private theorem rot_succ (j : Fin 3) (θ : ℝ) (U : SU2) :
    coordinates (rot j θ * U).val j.succ =
      Real.cos θ * coordinates U.val j.succ + Real.sin θ * coordinates U.val 0 := by
  have h : (rot j θ * U).val = (rot j θ).val * realBlock (coordinates U.val) := by
    rw [block_coordinates]; rfl
  rw [h]
  generalize coordinates U.val = q
  fin_cases j <;> simp [rot, quaternionSU2, coordinates, quaternionBlock, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.ext_iff, -Complex.ofReal_cos, -Complex.ofReal_sin]

private theorem integral_deriv_eq_zero {f f' : ℝ → SU2 → ℝ}
    (hf : Continuous (Function.uncurry f)) (hf' : Continuous (Function.uncurry f'))
    (hd : ∀ θ U, HasDerivAt (fun t ↦ f t U) (f' θ U) θ)
    (hc : ∀ θ, ∫ U, f θ U ∂su2Haar = ∫ U, f 0 U ∂su2Haar) :
    ∫ U, f' 0 U ∂su2Haar = 0 := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := SU2))).exists_bound_of_continuousOn hf'.continuousOn
  have hs (θ : ℝ) : Continuous (f θ) := hf.comp (Continuous.prodMk_right θ)
  have hs' (θ : ℝ) : Continuous (f' θ) := hf'.comp (Continuous.prodMk_right θ)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar) (F := f) (F' := f')
    (x₀ := 0) (s := Set.Icc (-1) 1) (bound := fun _ ↦ C)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun θ ↦ (integrable_cont (hs θ)).aestronglyMeasurable)
    (integrable_cont (hs 0)) (integrable_cont (hs' 0)).aestronglyMeasurable
    (ae_of_all _ fun U θ hθ ↦ hC (θ, U) ⟨hθ, Set.mem_univ _⟩) (integrable_const C)
    (ae_of_all _ fun U θ _ ↦ hd θ U)).2
  have he : (fun θ ↦ ∫ U, f θ U ∂su2Haar) = fun _ ↦ ∫ U, f 0 U ∂su2Haar := funext hc
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

private theorem rotation_identity (x : ℝ) (j : Fin 3) :
    ∫ U : SU2, (coordinates U.val 0 - x * coordinates U.val j.succ ^ 2) *
      Real.exp (x * coordinates U.val 0) ∂su2Haar = 0 := by
  let f := fun (θ : ℝ) (U : SU2) ↦
    (Real.cos θ * coordinates U.val j.succ + Real.sin θ * coordinates U.val 0) *
      Real.exp (x * (Real.cos θ * coordinates U.val 0 - Real.sin θ * coordinates U.val j.succ))
  let f' := fun (θ : ℝ) (U : SU2) ↦
    (-Real.sin θ * coordinates U.val j.succ + Real.cos θ * coordinates U.val 0) *
      Real.exp (x * (Real.cos θ * coordinates U.val 0 - Real.sin θ * coordinates U.val j.succ)) +
    (Real.cos θ * coordinates U.val j.succ + Real.sin θ * coordinates U.val 0) *
      (Real.exp (x * (Real.cos θ * coordinates U.val 0 - Real.sin θ * coordinates U.val j.succ)) *
        (x * (-Real.sin θ * coordinates U.val 0 - Real.cos θ * coordinates U.val j.succ)))
  have h0 : Continuous fun p : ℝ × SU2 ↦ coordinates p.2.val 0 := (cont_coord 0).comp continuous_snd
  have hj : Continuous fun p : ℝ × SU2 ↦ coordinates p.2.val j.succ :=
    (cont_coord _).comp continuous_snd
  have h := integral_deriv_eq_zero (f := f) (f' := f')
    (by simp only [f, Function.uncurry_def]; fun_prop)
    (by simp only [f', Function.uncurry_def]; fun_prop)
    (fun θ U ↦ by
      have hc := Real.hasDerivAt_cos θ
      have hs := Real.hasDerivAt_sin θ
      exact ((hc.mul_const _).add (hs.mul_const _)).mul
        ((((hc.mul_const _).sub (hs.mul_const _)).const_mul x).exp))
    (fun θ ↦ by
      have hi := integral_mul_left_eq_self (μ := su2Haar)
        (fun U : SU2 ↦ coordinates U.val j.succ * Real.exp (x * coordinates U.val 0)) (rot j θ)
      simp only [rot_zero, rot_succ] at hi
      simpa [f] using hi)
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  simp only [f', Real.cos_zero, Real.sin_zero]
  ring_nf

/-! ## The scalar mean -/

/-- Haar measure weighted by `exp (x u(U V))`, normalized. -/
def linkLaw (x : ℝ) (V : SU2) : Measure SU2 := su2Haar.tilted fun U ↦ x * halfTrace (U * V)

private theorem cont_weight (x : ℝ) (V : SU2) : Continuous fun U : SU2 ↦ x * halfTrace (U * V) :=
  continuous_const.mul (continuous_halfTrace.comp (continuous_mul_const V))

instance linkLaw_probability (x : ℝ) (V : SU2) : IsProbabilityMeasure (linkLaw x V) :=
  isProbabilityMeasure_tilted (integrable_cont (Real.continuous_exp.comp (cont_weight x V)))

/-- The mean `ρ(x)` of `u` under the weight `exp (x u)`. -/
def linkMean (x : ℝ) : ℝ := ∫ U, halfTrace U ∂linkLaw x 1

/-- The mean of `u(U V)` under the weight `exp (x u(U V))` is `ρ(x)` for every `V`, by right
invariance of Haar measure. -/
theorem integral_halfTrace_linkLaw (x : ℝ) (V : SU2) :
    ∫ U, halfTrace (U * V) ∂linkLaw x V = linkMean x := by
  simp only [linkMean, linkLaw, integral_tilted, mul_one]
  rw [integral_mul_right_eq_self (μ := su2Haar) (fun U : SU2 ↦ Real.exp (x * halfTrace U)) V]
  exact integral_mul_right_eq_self (μ := su2Haar) (fun U : SU2 ↦ (Real.exp (x * halfTrace U) /
    ∫ W, Real.exp (x * halfTrace W) ∂su2Haar) • halfTrace U) V

/-- Rotation invariance: `x E[1 - u²] = 3 E[u]`. -/
theorem link_identity (x : ℝ) :
    x * ∫ U, (1 - halfTrace U ^ 2) ∂linkLaw x 1 = 3 * linkMean x := by
  have key : ∫ U : SU2, (3 * halfTrace U - x * (1 - halfTrace U ^ 2)) *
      Real.exp (x * halfTrace U) ∂su2Haar = 0 := by
    have hi (j : Fin 3) : Integrable (fun U : SU2 ↦
        (coordinates U.val 0 - x * coordinates U.val j.succ ^ 2) *
          Real.exp (x * coordinates U.val 0)) su2Haar := by
      have := cont_coord 0
      have := cont_coord j.succ
      exact integrable_cont (by fun_prop)
    have h := integral_finsetSum Finset.univ fun j _ ↦ hi j
    simp only [rotation_identity, Finset.sum_const_zero] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
    have hs := sq_sum U
    simp only [halfTrace_eq, Fin.sum_univ_three]
    change _ = (_ - x * coordinates U.val 1 ^ 2) * _ + (_ - x * coordinates U.val 2 ^ 2) * _ +
      (_ - x * coordinates U.val 3 ^ 2) * _
    linear_combination (x *Real.exp (x * coordinates U.val 0)) * hs
  have hc := continuous_halfTrace
  have ht : ∫ U, (3 * halfTrace U - x * (1 - halfTrace U ^ 2)) ∂linkLaw x 1 = 0 := by
    rw [linkLaw, integral_tilted]
    simp only [mul_one, smul_eq_mul]
    calc
      _ = ∫ U : SU2, (∫ U, Real.exp (x * halfTrace U) ∂su2Haar)⁻¹ *
          ((3 * halfTrace U - x * (1 - halfTrace U ^ 2)) * Real.exp (x * halfTrace U))
            ∂su2Haar := integral_congr_ae (ae_of_all _ fun U ↦ by ring)
      _ = 0 := by rw [integral_const_mul, key, mul_zero]
  rw [integral_sub (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)),
    integral_const_mul, integral_const_mul] at ht
  exact (sub_eq_zero.1 ht).symm

/-- With no weight the mean vanishes. -/
theorem linkMean_zero : linkMean 0 = 0 := by
  have := link_identity 0
  linarith

theorem linkMean_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ linkMean x := by
  have h := link_identity x
  have : 0 ≤ ∫ U, (1 - halfTrace U ^ 2) ∂linkLaw x 1 := integral_nonneg fun U ↦
    sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (abs_halfTrace_le U))
  nlinarith [mul_nonneg hx this]

/-- The identity and `E[u²] ≥ E[u]²` give a quadratic inequality for the mean. -/
theorem linkMean_quadratic {x : ℝ} (hx : 0 ≤ x) :
    3 * linkMean x ≤ x * (1 - linkMean x ^ 2) := by
  have hc := continuous_halfTrace
  have hs : 0 ≤ ∫ U, (halfTrace U - linkMean x) ^ 2 ∂linkLaw x 1 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have he : ∫ U, (halfTrace U - linkMean x) ^ 2 ∂linkLaw x 1 =
      (1 - linkMean x ^ 2) - ∫ U, (1 - halfTrace U ^ 2) ∂linkLaw x 1 := by
    have h (U : SU2) : (halfTrace U - linkMean x) ^ 2 =
        (1 + linkMean x ^ 2) - (2 * linkMean x) * halfTrace U - (1 - halfTrace U ^ 2) := by ring
    simp_rw [h]
    rw [integral_sub (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)),
      integral_sub (integrable_const _) (integrable_cont (by fun_prop)), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    change _ - 2 * linkMean x * linkMean x - _ = _
    ring
  rw [← link_identity]
  exact mul_le_mul_of_nonneg_left (by linarith) hx

/-! ## The bound `m` -/

/-- `m(x) = (√(9 + 4 x²) - 3) / (2 x)`. Division by zero gives the correct value `m(0) = 0`. -/
def linkBound (x : ℝ) : ℝ := (√(9 + 4 * x ^ 2) - 3) / (2 * x)

private theorem sqrt_ge (x : ℝ) : 3 ≤ √(9 + 4 * x ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])

/-- The same bound with no cancellation. -/
theorem linkBound_eq (x : ℝ) : linkBound x = 2 * x / (3 + √(9 + 4 * x ^ 2)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [linkBound]
  have h := sqrt_ge x
  have hs := Real.sq_sqrt (show 0 ≤ 9 + 4 * x ^ 2 by positivity)
  rw [linkBound, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination hs

theorem linkBound_zero : linkBound 0 = 0 := by simp [linkBound]

theorem linkBound_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ linkBound x := by
  rw [linkBound_eq]; positivity

theorem linkBound_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : linkBound x ≤ linkBound y := by
  have hy := hx.trans h
  rw [linkBound_eq, linkBound_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : x * √(9 + 4 * y ^ 2) ≤ y * √(9 + 4 * x ^ 2) := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [pow_le_pow_left₀ hx h 2]
  nlinarith

/-- The rational bound. -/
theorem linkBound_le {x : ℝ} (hx : 0 ≤ x) : linkBound x ≤ 2 * x / (2 * x + 3) := by
  rw [linkBound_eq]
  have : 2 * x ≤ √(9 + 4 * x ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- **Mean of one whole link.** `ρ(x) ≤ m(x)`. -/
theorem linkMean_le {x : ℝ} (hx : 0 ≤ x) : linkMean x ≤ linkBound x := by
  rcases hx.eq_or_lt with rfl | hx'
  · rw [linkMean_zero, linkBound_zero]
  have hq := linkMean_quadratic hx
  have h : 2 * x * linkMean x + 3 ≤ √(9 + 4 * x ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_le_mul_of_nonneg_left hq hx]
  rw [linkBound, le_div_iff₀ (by positivity)]
  linarith

theorem linkMean_le_rational {x : ℝ} (hx : 0 ≤ x) : linkMean x ≤ 2 * x / (2 * x + 3) :=
  (linkMean_le hx).trans (linkBound_le hx)

/-- The gap closes no faster than `3 / (2 x + 3)`. -/
theorem one_sub_linkMean_ge {x : ℝ} (hx : 0 ≤ x) : 3 / (2 * x + 3) ≤ 1 - linkMean x := by
  have h := linkMean_le_rational hx
  have : 3 / (2 * x + 3) = 1 - 2 * x / (2 * x + 3) := by field_simp; ring
  linarith

/-- Averaging the whole link beats averaging only its sign. -/
theorem linkBound_lt_tanh {x : ℝ} (hx : 0 < x) : linkBound x < Real.tanh x := by
  have hs := Real.self_lt_sinh_iff.2 hx
  have hc := Real.cosh_pos x
  have h1 := Real.one_le_cosh x
  have hid := Real.cosh_sq x
  set s := Real.sinh x
  set c := Real.cosh x
  have hs0 : 0 < s := hx.trans hs
  rw [Real.tanh_eq_sinh_div_cosh, linkBound, div_lt_div_iff₀ (by positivity) hc]
  have h : √(9 + 4 * x ^ 2) < 3 + 2 * x * s / c := by
    rw [Real.sqrt_lt' (by positivity)]
    have hq : (3 + 2 * x * s / c) ^ 2 - (9 + 4 * x ^ 2) = 4 * x * (3 * s * c - x) / c ^ 2 := by
      field_simp
      linear_combination (-(4 * x ^ 2)) * hid
    have : 0 < 4 * x * (3 * s * c - x) / c ^ 2 := by
      have : 0 < 3 * s * c - x := by nlinarith
      positivity
    linarith
  have := mul_lt_mul_of_pos_right h hc
  have he : (3 + 2 * x * s / c) * c = 3 * c + 2 * x * s := by field_simp
  change (√(9 + 4 * x ^ 2) - 3) * c < s * (2 * x)
  linarith

/-! ## The matrix mean -/

theorem add_inv_val (U : SU2) : U.val + (U⁻¹).val = (2 * halfTrace U) • (1 : M₂) := by
  change U.val + star U.val = _
  rw [halfTrace_eq]
  conv_lhs => rw [← block_coordinates U]
  generalize coordinates U.val = q
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quaternionBlock, Matrix.star_apply] <;> ring

theorem halfTrace_inv (U : SU2) : halfTrace U⁻¹ = halfTrace U := by
  have h : (U⁻¹).val.trace = star U.val.trace := Matrix.trace_conjTranspose _
  rw [halfTrace, h]
  simp [halfTrace]

private theorem cont_val : Continuous fun U : SU2 ↦ U.val := continuous_subtypeVal

private theorem mean_one (x : ℝ) : ∫ U : SU2, U.val ∂linkLaw x 1 = linkMean x • (1 : M₂) := by
  have hi : ∫ U : SU2, (U⁻¹).val ∂linkLaw x 1 = ∫ U : SU2, U.val ∂linkLaw x 1 := by
    simp only [linkLaw, integral_tilted, mul_one]
    have h := integral_inv_eq_self (μ := su2Haar) fun U : SU2 ↦
      (Real.exp (x * halfTrace U) / ∫ U, Real.exp (x * halfTrace U) ∂su2Haar) • U.val
    simpa only [halfTrace_inv] using h
  have hs := integral_add (μ := linkLaw x 1) (integrable_cont cont_val)
    (integrable_cont (cont_val.comp continuous_inv))
  simp only [Function.comp_def, add_inv_val, hi] at hs
  rw [integral_smul_const, integral_const_mul, ← two_smul ℝ, mul_smul] at hs
  exact (smul_right_injective _ (two_ne_zero (α := ℝ)) hs).symm

/-- The matrix mean of a weighted link is a multiple of the inverse of the reference element. -/
theorem linkLaw_mean (x : ℝ) (V : SU2) :
    ∫ U : SU2, U.val ∂linkLaw x V = linkMean x • (V⁻¹).val := by
  have h1 := mean_one x
  simp only [linkLaw, integral_tilted, mul_one] at h1 ⊢
  rw [← integral_mul_right_eq_self (fun U : SU2 ↦ Real.exp (x * halfTrace U)) V] at h1
  rw [← integral_mul_right_eq_self (fun U : SU2 ↦ _ • U.val) V] at h1
  have h2 := congrArg (· * (V⁻¹).val) h1
  simp only [smul_mul_assoc, one_mul] at h2
  rw [← h2, ← integral_mul_const_of_integrable]
  · refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
    have hv : (U * V).val * (V⁻¹).val = U.val := congrArg Subtype.val (mul_inv_cancel_right U V)
    simp only [smul_mul_assoc, hv]
  · exact integrable_cont (((Real.continuous_exp.comp (cont_weight x V)).div_const _).smul
      (cont_val.comp (continuous_mul_const V)))

/-- The operator norm of the matrix mean is exactly `ρ(x)`. -/
theorem norm_linkLaw_mean {x : ℝ} (hx : 0 ≤ x) (V : SU2) :
    ‖∫ U : SU2, U.val ∂linkLaw x V‖ = linkMean x := by
  let W : unitary M₂ := ⟨(V⁻¹).val, (Matrix.mem_specialUnitaryGroup_iff.mp (V⁻¹).property).1⟩
  have hW : ‖(V⁻¹).val‖ = 1 := CStarRing.norm_coe_unitary W
  rw [linkLaw_mean, norm_smul, hW, mul_one, Real.norm_of_nonneg (linkMean_nonneg hx)]

theorem norm_linkLaw_mean_le {x : ℝ} (hx : 0 ≤ x) (V : SU2) :
    ‖∫ U : SU2, U.val ∂linkLaw x V‖ ≤ linkBound x :=
  (norm_linkLaw_mean hx V).trans_le (linkMean_le hx)

private theorem norm_weighted_le {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (V : SU2) :
    ‖∫ U : SU2, Real.exp (a + x * halfTrace (U * V)) • U.val ∂su2Haar‖ ≤
      linkBound x * ∫ U : SU2, Real.exp (a + x * halfTrace (U * V)) ∂su2Haar := by
  have h := norm_linkLaw_mean_le hx V
  have hp : 0 < ∫ U : SU2, Real.exp (x * halfTrace (U * V)) ∂su2Haar :=
    integral_exp_pos (integrable_cont (Real.continuous_exp.comp (cont_weight x V)))
  simp only [linkLaw, integral_tilted, div_eq_inv_mul, mul_smul] at h
  rw [integral_smul, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp] at h
  simp only [Real.exp_add, mul_smul]
  rw [integral_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos a).le, integral_const_mul]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos a).le
    _ = _ := by ring

/-! ## Log weights that are linear in one link -/

/-- `φ` is affine in the matrix of its argument, with linear part of quaternion norm at most
`k`. -/
private def Affine (k : ℝ) (φ : SU2 → ℝ) : Prop :=
  ∃ (a : ℝ) (q : Coordinates), ‖q‖ ≤ k ∧
    ∀ g : SU2, φ g = a + (Matrix.trace (g.val * realBlock q.ofLp)).re

private theorem block_add (p q : Coordinates) :
    realBlock (p + q).ofLp = realBlock p.ofLp + realBlock q.ofLp := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionBlock] <;> ring

private theorem block_smul (c : ℝ) (q : Coordinates) :
    realBlock (c • q).ofLp = c • realBlock q.ofLp := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionBlock] <;> ring

private theorem Affine.mono {k l : ℝ} {φ : SU2 → ℝ} (h : Affine k φ) (hl : k ≤ l) :
    Affine l φ := by
  obtain ⟨a, q, hq, he⟩ := h
  exact ⟨a, q, hq.trans hl, he⟩

private theorem Affine.const (a : ℝ) : Affine 0 fun _ ↦ a :=
  ⟨a, 0, by simp, fun g ↦ by
    have h : realBlock (0 : Coordinates).ofLp = 0 := by simpa using block_smul 0 0
    rw [h]; simp⟩

private theorem Affine.add {k l : ℝ} {φ ψ : SU2 → ℝ} (h : Affine k φ) (h' : Affine l ψ) :
    Affine (k + l) fun g ↦ φ g + ψ g := by
  obtain ⟨a, q, hq, he⟩ := h
  obtain ⟨b, p, hp, hf⟩ := h'
  refine ⟨a + b, q + p, (norm_add_le _ _).trans (add_le_add hq hp), fun g ↦ ?_⟩
  dsimp only
  rw [he, hf, block_add, mul_add, Matrix.trace_add, Complex.add_re]
  ring

private theorem Affine.mul_left {k c : ℝ} (hc : 0 ≤ c) {φ : SU2 → ℝ} (h : Affine k φ) :
    Affine (c * k) fun g ↦ c * φ g := by
  obtain ⟨a, q, hq, he⟩ := h
  refine ⟨c * a, c • q, ?_, fun g ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hq hc
  · dsimp only
    rw [he, block_smul, mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    ring

private theorem Affine.sum {I : Type*} (s : Finset I) {k : I → ℝ} {φ : I → SU2 → ℝ}
    (h : ∀ i, Affine (k i) (φ i)) : Affine (∑ i ∈ s, k i) fun g ↦ ∑ i ∈ s, φ i g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Affine.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem trace_inv (g : SU2) : (Matrix.trace (g⁻¹).val).re = (Matrix.trace g.val).re := by
  have h := halfTrace_inv g
  unfold halfTrace at h
  linarith

/-- One face in which the link appears forwards. -/
private theorem Affine.face (A B : SU2) :
    Affine 1 fun g ↦ (Matrix.trace (A * g * B).val).re := by
  refine ⟨0, (sphereOfSU2 (B * A)).val, ?_, fun g ↦ ?_⟩
  · exact (mem_sphere_zero_iff_norm.1 (sphereOfSU2 (B * A)).property).le
  · change _ = 0 + (Matrix.trace (g.val * realBlock (coordinates (B * A).val))).re
    rw [block_coordinates, zero_add]
    change (Matrix.trace (A.val * g.val * B.val)).re = (Matrix.trace (g.val * (B.val * A.val))).re
    rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.trace_mul_comm]

/-- One face in which the link appears backwards. -/
private theorem Affine.face_inv (A B : SU2) :
    Affine 1 fun g ↦ (Matrix.trace (A * g⁻¹ * B).val).re := by
  obtain ⟨a, q, hq, he⟩ := Affine.face B⁻¹ A⁻¹
  refine ⟨a, q, hq, fun g ↦ ?_⟩
  rw [← he]
  dsimp only
  rw [← trace_inv, show (A * g⁻¹ * B)⁻¹ = B⁻¹ * g * A⁻¹ by group]

/-- A link whose log weight has linear part of norm at most `k` has mean at most `m(2 k)`. -/
private theorem Affine.norm_le {k : ℝ} {φ : SU2 → ℝ} (h : Affine k φ) :
    ‖∫ g : SU2, Real.exp (φ g) • g.val ∂su2Haar‖ ≤
      linkBound (2 * k) * ∫ g, Real.exp (φ g) ∂su2Haar := by
  obtain ⟨a, q, hq, he⟩ := h
  obtain ⟨V, hV⟩ : ∃ V : SU2, realBlock q.ofLp = ‖q‖ • V.val := by
    by_cases h0 : q = 0
    · refine ⟨1, ?_⟩
      subst h0
      simpa using block_smul 0 0
    · have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨su2OfSphere ⟨‖q‖⁻¹ • q, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · change _ = ‖q‖ • realBlock (‖q‖⁻¹ • q).ofLp
        rw [block_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hw (g : SU2) : φ g = a + 2 * ‖q‖ * halfTrace (g * V) := by
    rw [he, hV, mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, halfTrace]
    change _ = a + 2 * ‖q‖ * ((Matrix.trace (g.val * V.val)).re / 2)
    ring
  simp only [hw]
  refine (norm_weighted_le (by positivity) a V).trans ?_
  exact mul_le_mul_of_nonneg_right (linkBound_mono (by positivity) (by linarith))
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-! ## One vertical link of the Wilson law -/

section Layer

open CoarseWilson WilsonSlab
open GaussianField (FinLatticeSites)

variable {L n : ℕ} [NeZero L]

/-- The field that is `g` on the vertical link at `x₀` and trivial elsewhere. -/
private def single (x₀ : FinLatticeSites 3 L) (g : SU2) : Field L :=
  fun l ↦ if l = ⟨x₀, 2⟩ then g else 1

omit [NeZero L] in
private theorem cont_single (x₀ : FinLatticeSites 3 L) : Continuous (single x₀) := by
  apply continuous_pi
  intro l
  unfold single
  split <;> fun_prop

omit [NeZero L] in
private theorem face_affine (hL : 2 ≤ L) (x₀ x : FinLatticeSites 3 L) (H z : Field L)
    (a : Fin 3) (ha : a < 2) :
    Affine ((if x = x₀ then 1 else 0) + (if siteShift 3 L x a = x₀ then 1 else 0)) fun g ↦
      (Matrix.trace (plaquetteHolonomy (G := SU2) (splice H (single x₀ g * z))
        ⟨x, a, 2, ha⟩).val).re := by
  have hs : siteShift 3 L x a ≠ x := by
    intro e
    have h := congrFun e a
    simp [siteShift] at h
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hL
      ((ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h))
  have hol (g : SU2) : plaquetteHolonomy (G := SU2) (splice H (single x₀ g * z)) ⟨x, a, 2, ha⟩ =
      H ⟨x, a⟩ * ((if siteShift 3 L x a = x₀ then g else 1) * z ⟨siteShift 3 L x a, 2⟩) *
        (H ⟨siteShift 3 L x 2, a⟩)⁻¹ * ((if x = x₀ then g else 1) * z ⟨x, 2⟩)⁻¹ := by
    simp [plaquetteHolonomy, LatticePlaquette.boundaryLinks, splice, single, ha.ne]
  simp only [hol]
  by_cases h : x = x₀
  · have h' : siteShift 3 L x a ≠ x₀ := h ▸ hs
    simp only [h, h ▸ h', ↓reduceIte, add_zero, one_mul, mul_inv_rev, ← mul_assoc]
    simpa using Affine.face_inv (H ⟨x₀, a⟩ * z ⟨siteShift 3 L x₀ a, 2⟩ *
      (H ⟨siteShift 3 L x₀ 2, a⟩)⁻¹ * (z ⟨x₀, 2⟩)⁻¹) 1
  · by_cases h' : siteShift 3 L x a = x₀
    · simp only [h, h', ↓reduceIte, zero_add, one_mul]
      simpa only [mul_assoc] using Affine.face (H ⟨x, a⟩)
        (z ⟨x₀, 2⟩ * (H ⟨siteShift 3 L x 2, a⟩)⁻¹ * (z ⟨x, 2⟩)⁻¹)
    · simp only [h, h', ↓reduceIte, add_zero]
      exact Affine.const _

/-- Four vertical faces contain a given vertical link, so the linear part of the log weight has
norm at most `4 βv`. -/
private theorem layer_affine (hL : 2 ≤ L) {βv : ℝ} (hv : 0 ≤ βv) (x₀ : FinLatticeSites 3 L)
    (t : ZMod L) (H z : Field L) :
    Affine (4 * βv) fun g ↦ layerWeight βv t H (single x₀ g * z) := by
  let k := fun (a : Fin 3) (x : FinLatticeSites 3 L) ↦
    ((if x = x₀ then 1 else 0) + (if siteShift 3 L x a = x₀ then 1 else 0) : ℝ)
  have hk (a x) : 0 ≤ k a x := by dsimp only [k]; positivity
  have hsum (a : Fin 3) : ∑ x, k a x ≤ 2 := by
    have h1 : ∑ x : FinLatticeSites 3 L, (if siteShift 3 L x a = x₀ then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_boole]
      refine Nat.cast_le_one.2 (Finset.card_le_one.2 ?_)
      intro u hu v hv
      exact siteShift_injective a
        ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm)
    simp only [k, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hx (x : FinLatticeSites 3 L) : Affine (βv * (k 0 x + k 1 x)) fun g ↦
      if x 2 = t then starWeight βv x H (single x₀ g * z) else 0 := by
    by_cases ht : x 2 = t
    · simp only [ht, ↓reduceIte, starWeight]
      have h := (((face_affine hL x₀ x H z 0 (by decide)).add
        (face_affine hL x₀ x H z 1 (by decide))).mul_left hv).add (Affine.const (-4 * βv))
      rw [add_zero] at h
      convert h using 2
      ring
    · simp only [ht, ↓reduceIte]
      exact (Affine.const 0).mono (mul_nonneg hv (add_nonneg (hk _ _) (hk _ _)))
  refine (Affine.sum Finset.univ hx).mono ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  nlinarith [hsum 0, hsum 1]

private theorem cont_layerWeight (βv : ℝ) (t : ZMod L) (H : Field L) :
    Continuous (layerWeight βv t H) := by
  have hc : Continuous (splice (L := L) H) := by
    apply continuous_pi
    intro l
    simp only [splice]
    split <;> fun_prop
  have hch : Continuous FiniteRarity.chord :=
    sphereHomeomorphSU2.symm.continuous.dist continuous_const
  apply continuous_finsetSum
  intro x _
  by_cases h : x 2 = t
  · simp only [h, ↓reduceIte, starWeight, FiniteRarity.trace_deficit, plaquetteHolonomy]
    fun_prop
  · simp only [h, ↓reduceIte]
    exact continuous_const

variable [Fintype (LatticeLink 3 L)]

private abbrev base (L : ℕ) [Fintype (LatticeLink 3 L)] : Measure (Field L) :=
  Measure.pi fun _ ↦ su2Haar

omit [NeZero L] in
/-- Average one link first. -/
private theorem average_link {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x₀ : FinLatticeSites 3 L) {G : Field L → E} (hG : Continuous G) :
    ∫ z, G z ∂base L = ∫ z, ∫ g, G (single x₀ g * z) ∂su2Haar ∂base L := by
  have hc : Continuous fun p : Field L × SU2 ↦ G (single x₀ p.2 * p.1) :=
    hG.comp (((cont_single x₀).comp continuous_snd).mul continuous_fst)
  rw [integral_integral_swap (f := fun z g ↦ G (single x₀ g * z)) (integrable_cont hc)]
  simp only [integral_mul_left_eq_self, integral_const, probReal_univ, one_smul]

/-- Averaging one whole vertical link in a time layer bounds the slab map by `m(8 βv)`. -/
theorem norm_slab_le (hL : 2 ≤ L) {βv : ℝ} (hv : 0 ≤ βv) (x₀ : FinLatticeSites 3 L)
    (t : ZMod L) {l : LatticeLink 3 L} (hl : l ≠ ⟨x₀, 2⟩) (H : Field L) (M : M₂) :
    ‖slab (layerKernel βv t H) (link ⟨x₀, 2⟩) (link l) M‖ ≤ linkBound (8 * βv) * ‖M‖ := by
  let W := layerWeight βv t H
  have hW : Continuous W := cont_layerWeight βv t H
  have hlink (l : LatticeLink 3 L) : Continuous fun z : Field L ↦ (link l z : M₂) :=
    show Continuous (fun z : Field L ↦ (z l).val) from
      continuous_subtypeVal.comp (continuous_apply l)
  let G := fun z : Field L ↦ Real.exp (W z) •
    ((link ⟨x₀, 2⟩ z : M₂) * M * star (link l z : M₂))
  have hG : Continuous G := (Real.continuous_exp.comp hW).smul
    (((hlink _).mul continuous_const).mul (hlink l).star)
  have hp : 0 < ∫ z, Real.exp (W z) ∂base L :=
    integral_exp_pos (integrable_cont (Real.continuous_exp.comp hW))
  have hs : slab (layerKernel βv t H) (link ⟨x₀, 2⟩) (link l) M =
      (∫ z, Real.exp (W z) ∂base L)⁻¹ • ∫ z, G z ∂base L := by
    rw [slab, layerKernel_apply, integral_tilted, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [G, smul_smul, div_eq_inv_mul]
    rfl
  have hc : Continuous fun p : Field L × SU2 ↦ Real.exp (W (single x₀ p.2 * p.1)) :=
    Real.continuous_exp.comp
      (hW.comp (((cont_single x₀).comp continuous_snd).mul continuous_fst))
  have hinner (z : Field L) : ‖∫ g, G (single x₀ g * z) ∂su2Haar‖ ≤
      linkBound (8 * βv) * ‖M‖ * ∫ g, Real.exp (W (single x₀ g * z)) ∂su2Haar := by
    have he (g : SU2) : G (single x₀ g * z) = (Real.exp (W (single x₀ g * z)) • g.val) *
        ((link ⟨x₀, 2⟩ z : M₂) * M * star (link l z : M₂)) := by
      have h1 : (link ⟨x₀, 2⟩ (single x₀ g * z) : M₂) = g.val * (link ⟨x₀, 2⟩ z : M₂) := by
        simp [link, single]
      have h2 : (link l (single x₀ g * z) : M₂) = link l z := by simp [link, single, hl]
      simp only [G, h1, h2, smul_mul_assoc, mul_assoc]
    have hi : Integrable (fun g : SU2 ↦ Real.exp (W (single x₀ g * z)) • g.val) su2Haar :=
      integrable_cont ((hc.comp (Continuous.prodMk_right z)).smul cont_val)
    simp only [he]
    rw [integral_mul_const_of_integrable hi]
    have hn : ‖(link ⟨x₀, 2⟩ z : M₂) * M * star (link l z : M₂)‖ = ‖M‖ := by
      change ‖(link ⟨x₀, 2⟩ z : M₂) * M * ((star (link l z) : unitary M₂) : M₂)‖ = _
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    have ha := (layer_affine hL hv x₀ t H z).norm_le
    rw [show 2 * (4 * βv) = 8 * βv by ring] at ha
    refine (norm_mul_le _ _).trans ?_
    rw [hn]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg M)).trans_eq (by ring)
  have hI : ‖∫ z, G z ∂base L‖ ≤ linkBound (8 * βv) * ‖M‖ * ∫ z, Real.exp (W z) ∂base L := by
    have hZ : Continuous fun z ↦ Real.exp (W z) := Real.continuous_exp.comp hW
    rw [average_link x₀ hG, average_link x₀ hZ, ← integral_const_mul]
    exact norm_integral_le_of_norm_le
      ((integrable_cont (μ := (base L).prod su2Haar) hc).integral_prod_left.const_mul _)
      (ae_of_all _ hinner)
  rw [hs, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp]
  exact hI.trans_eq (by ring)

/-- **Height bound with one whole link averaged per layer.** Each time layer contributes
`m(8 βv)` in place of the factor `tanh (8 βv)` of `CoarseWilson.height_bound`. The statement gives
decay in the height `n` only, with no dependence on the width `R`. This gives a stronger form of
one ingredient of `CoarseWilson.area_law`. That theorem and its `rate` are not changed here, and it
remains conditional on its transmission hypothesis. The bound is no evidence for the area law
itself. -/
theorem height_bound' (βh : ℝ) {βv : ℝ} (hv : 0 ≤ βv) (o : FinLatticeSites 3 L)
    {R : ℕ} (hr : 0 < R) (hR : 2 * R ≤ L) (hn : n ≤ L) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ linkBound (8 * βv) ^ n := by
  have hm : 0 ≤ linkBound (8 * βv) := linkBound_nonneg (by positivity)
  have hlink (l : LatticeLink 3 L) : StronglyMeasurable fun z : Field L ↦ (link l z : M₂) :=
    (continuous_subtypeVal.comp (continuous_apply l) :
      Continuous fun z : Field L ↦ (z l).val).stronglyMeasurable
  rw [gaugeLaw_resamples o βh βv hn _ (continuous_loop o R n)]
  simp_rw [refresh_loop o R hn]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := linkBound (8 * βv) ^ n)
    (ae_of_all _ fun H ↦ ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs]
  refine (abs_wilson_le _ _ _ _ _ (fun _ ↦ hlink _) (fun _ ↦ hlink _)
    (fun _ ↦ linkBound (8 * βv)) (fun _ ↦ hm) fun j M ↦ ?_).trans_eq (by simp)
  refine norm_slab_le (by omega) hv (vertical o j.val (R, 0)).site _ ?_ H M
  intro he
  have hh := chart_inj o j.val hR (u := (0, 0)) (v := (R, 0))
    (by simpa [radius]) (by simp [radius]) he
  simp at hh
  omega

/-- The new factor is strictly smaller than the old one at every positive coupling. -/
theorem linkBound_lt_bias {βv : ℝ} (hv : 0 < βv) :
    linkBound (8 * βv) < bias (16 * βv) := by
  refine (linkBound_lt_tanh (by positivity)).trans_eq ?_
  rw [Real.tanh_eq, bias, show 16 * βv = 8 * βv + 8 * βv by ring, Real.exp_add, Real.exp_neg]
  have := Real.exp_pos (8 * βv)
  field_simp

/-- **The new height bound is never larger than the old one,** `tanh (8 βv) ^ n`. -/
theorem linkBound_pow_le_bias_pow {βv : ℝ} (hv : 0 ≤ βv) (n : ℕ) :
    linkBound (8 * βv) ^ n ≤ bias (16 * βv) ^ n := by
  refine pow_le_pow_left₀ (linkBound_nonneg (by positivity)) ?_ n
  rcases hv.eq_or_lt with rfl | hv'
  · simp [linkBound, bias]
  · exact (linkBound_lt_bias hv').le

/-- **The new height bound is strictly smaller than the old one** for `βv > 0` and height at least
one. -/
theorem linkBound_pow_lt_bias_pow {βv : ℝ} (hv : 0 < βv) (hn : n ≠ 0) :
    linkBound (8 * βv) ^ n < bias (16 * βv) ^ n :=
  pow_lt_pow_left₀ (linkBound_lt_bias hv) (linkBound_nonneg (by positivity)) hn

/-- **`CoarseWilson.height_bound` with strict inequality:** for `βv > 0` and height at least one
the loop mean lies strictly below `bias (16 βv) ^ n`. -/
theorem abs_integral_loop_lt_bias_pow (βh : ℝ) {βv : ℝ} (hv : 0 < βv) (o : FinLatticeSites 3 L)
    {R : ℕ} (hr : 0 < R) (hR : 2 * R ≤ L) (hn : n ≤ L) (hn0 : n ≠ 0) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| < bias (16 * βv) ^ n :=
  (height_bound' βh hv.le o hr hR hn).trans_lt (linkBound_pow_lt_bias_pow hv hn0)

/-- **Explicit decay in the height:** the loop mean is at most `(1 - 3 / (16 βv + 3)) ^ n`. The gap
`3 / (16 βv + 3)` closes like `1 / βv`, while the gap `1 - tanh (8 βv)` of
`CoarseWilson.height_bound` closes exponentially fast in `βv`. Like `height_bound'` this is decay
in the height only and no evidence for the area law. -/
theorem height_bound_rational (βh : ℝ) {βv : ℝ} (hv : 0 ≤ βv) (o : FinLatticeSites 3 L)
    {R : ℕ} (hr : 0 < R) (hR : 2 * R ≤ L) (hn : n ≤ L) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ (1 - 3 / (16 * βv + 3)) ^ n := by
  have hx : 0 ≤ 8 * βv := by positivity
  refine (height_bound' βh hv o hr hR hn).trans (pow_le_pow_left₀ (linkBound_nonneg hx) ?_ n)
  refine (linkBound_le hx).trans_eq ?_
  field_simp
  ring

end Layer

end SKEFTHawking.LatticeGauge.LinkAverage
