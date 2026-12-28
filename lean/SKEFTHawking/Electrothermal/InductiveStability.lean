import SKEFTHawking.Electrothermal.ETFModel
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Stability of a voltage-biased bolometer with inductance and series resistance

`ETFModel.etf_stable_iff` treats the current as instantaneous. With an inductance `L` and a series
resistance `R_L` in the bias circuit, the current is a second dynamical variable. Let the resistance
also depend on current, with sensitivity `β = (I/R) ∂R/∂I`. The linearized equations about the bias
point (sensor voltage `V`, current `V/R`) are

    L δI' = -(R_L + R (1 + β)) δI - (V/R) (∂R/∂T) δT
    C δT' = V (2 + β) δI + (V² (∂R/∂T) / R² - G) δT.

* `planar_decay_iff`: every solution of a real planar linear system tends to zero iff its trace is
  negative and its determinant is positive (the Routh-Hurwitz condition in dimension two).
* `inductive_stable_iff`: every perturbation of the bolometer decays iff
  `0 < R_L + R (1 + β) + ℒ (R - R_L)` and `L G (ℒ - 1) < C (R_L + R (1 + β))`.
* `inductive_stable_iff_of_loadless`: at `R_L = β = 0` these are `-1 < ℒ` and `L G (ℒ - 1) < C R`, so the
  condition `-1 < ℒ` of the model without inductance is necessary and, for `ℒ > 1`, not sufficient.

The linearized equations are the definition of the model here. They are not derived from the nonlinear
circuit. For the small-signal theory see Irwin and Hilton, *Transition-Edge Sensors* (2005).
-/

namespace SKEFTHawking.Electrothermal

open Filter Topology

/-- `(x, y)` solves the planar linear system with matrix `!![a, b; c, d]`. -/
def SolvesPlanar (a b c d : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (a * x t + b * y t) t ∧ HasDerivAt y (c * x t + d * y t) t

/-- Every solution of the planar system tends to zero. -/
def PlanarDecay (a b c d : ℝ) : Prop :=
  ∀ x y : ℝ → ℝ, SolvesPlanar a b c d x y → Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0)

/-- Quadratic form `det · |v|² + |adj(M) v|²`. -/
private noncomputable def W (a b c d x y : ℝ) : ℝ :=
  (a * d - b * c) * (x ^ 2 + y ^ 2) + ((d * x - b * y) ^ 2 + (a * y - c * x) ^ 2)

private theorem hasDerivAt_W {a b c d : ℝ} {x y : ℝ → ℝ} (h : SolvesPlanar a b c d x y) (t : ℝ) :
    HasDerivAt (fun s => W a b c d (x s) (y s))
      (2 * (a * d - b * c) * (a + d) * (x t ^ 2 + y t ^ 2)) t := by
  obtain ⟨hx, hy⟩ := h t
  have := (((hx.pow 2).add (hy.pow 2)).const_mul (a * d - b * c)).add
    ((((hx.const_mul d).sub (hy.const_mul b)).pow 2).add
      (((hy.const_mul a).sub (hx.const_mul c)).pow 2))
  refine this.congr_deriv ?_
  simp only [Pi.sub_apply, Nat.cast_ofNat]
  ring

/-- Every initial value has a solution. -/
theorem exists_solvesPlanar (a b c d x₀ y₀ : ℝ) :
    ∃ x y : ℝ → ℝ, SolvesPlanar a b c d x y ∧ x 0 = x₀ ∧ y 0 = y₀ := by
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let u : ℝ → ℝ × ℝ := fun t => NormedSpace.exp (t • A) (x₀, y₀)
  have hu : ∀ t, HasDerivAt u (A (u t)) t := fun t => by
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).clm_apply (hasDerivAt_const t (x₀, y₀))
    simpa [u] using h
  refine ⟨fun t => (u t).1, fun t => (u t).2, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [A, Function.comp_def] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t)
  · simpa [A, Function.comp_def] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t)
  · simp [u]
  · simp [u]

/-- **Routh-Hurwitz in dimension two, for trajectories.** -/
theorem planar_decay_iff (a b c d : ℝ) :
    PlanarDecay a b c d ↔ a + d < 0 ∧ 0 < a * d - b * c := by
  constructor
  · intro h
    have hdet : 0 < a * d - b * c := by
      by_contra hd
      push Not at hd
      -- a nonnegative real eigenvalue
      set q := √((a + d) ^ 2 - 4 * (a * d - b * c)) with hq
      have hq2 : q ^ 2 = (a + d) ^ 2 - 4 * (a * d - b * c) := Real.sq_sqrt (by nlinarith [sq_nonneg (a + d)])
      have hqa : |a + d| ≤ q := Real.abs_le_sqrt (by linarith)
      set l := (a + d + q) / 2 with hl
      have hl0 : 0 ≤ l := by have := neg_abs_le (a + d); rw [hl]; linarith
      have hchar : (a - l) * (d - l) - b * c = 0 := by rw [hl]; nlinarith
      obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := !![a - l, b; c, d - l])).2
        (by rw [Matrix.det_fin_two_of]; exact hchar)
      have e0 := congrFun hMv 0
      have e1 := congrFun hMv 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
      have hE : ∀ (k t : ℝ), HasDerivAt (fun s => Real.exp (l * s) * k) (l * (Real.exp (l * t) * k)) t :=
        fun k t => by
          have := (((hasDerivAt_id t).const_mul l).exp).mul_const k
          refine this.congr_deriv ?_
          simp; ring
      obtain ⟨hx, hy⟩ := h (fun s => Real.exp (l * s) * v 0) (fun s => Real.exp (l * s) * v 1)
        (fun t => ⟨(hE _ t).congr_deriv (by linear_combination (-Real.exp (l * t)) * e0),
          (hE _ t).congr_deriv (by linear_combination (-Real.exp (l * t)) * e1)⟩)
      have key : ∀ k : ℝ, Tendsto (fun s => Real.exp (l * s) * k) atTop (𝓝 0) → k = 0 := by
        intro k hk
        have h1 := hk.abs
        rw [abs_zero] at h1
        have : |k| ≤ 0 := ge_of_tendsto h1 (by
          filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact le_mul_of_one_le_left (abs_nonneg k) (Real.one_le_exp (mul_nonneg hl0 hs)))
        exact abs_eq_zero.1 (le_antisymm this (abs_nonneg k))
      exact hv (by ext i; fin_cases i <;> [exact key _ hx; exact key _ hy])
    refine ⟨?_, hdet⟩
    by_contra ht
    push Not at ht
    obtain ⟨x, y, hs, hx0, hy0⟩ := exists_solvesPlanar a b c d 1 0
    obtain ⟨hx, hy⟩ := h x y hs
    have hmono : Monotone fun s => W a b c d (x s) (y s) :=
      monotone_of_deriv_nonneg (fun t => (hasDerivAt_W hs t).differentiableAt)
        (fun t => by rw [(hasDerivAt_W hs t).deriv]; positivity)
    have hlim : Tendsto (fun s => W a b c d (x s) (y s)) atTop (𝓝 (W a b c d 0 0)) := by
      unfold W
      exact (((hx.pow 2).add (hy.pow 2)).const_mul _).add
        ((((hx.const_mul d).sub (hy.const_mul b)).pow 2).add
          (((hy.const_mul a).sub (hx.const_mul c)).pow 2))
    have hle := hmono.ge_of_tendsto hlim 0
    simp only [hx0, hy0, W] at hle
    nlinarith [sq_nonneg d, sq_nonneg c]
  · rintro ⟨ht, hdet⟩ x y hs
    set D := a * d - b * c with hD
    set K := D + 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) with hK
    have hKpos : 0 < K := by positivity
    set r := 2 * D * (-(a + d)) / K with hr
    have hrpos : 0 < r := by have : 0 < -(a + d) := by linarith
                             positivity
    have hWK : ∀ t, W a b c d (x t) (y t) ≤ K * (x t ^ 2 + y t ^ 2) := fun t => by
      unfold W; rw [hK, ← hD]
      nlinarith [sq_nonneg (d * x t + b * y t), sq_nonneg (a * y t + c * x t),
        mul_nonneg (sq_nonneg a) (sq_nonneg (x t)), mul_nonneg (sq_nonneg b) (sq_nonneg (x t)),
        mul_nonneg (sq_nonneg c) (sq_nonneg (y t)), mul_nonneg (sq_nonneg d) (sq_nonneg (y t))]
    have hanti : Antitone fun s => Real.exp (r * s) * W a b c d (x s) (y s) := by
      have hd : ∀ t, HasDerivAt (fun s => Real.exp (r * s) * W a b c d (x s) (y s))
          (Real.exp (r * t) * (r * W a b c d (x t) (y t) +
            2 * D * (a + d) * (x t ^ 2 + y t ^ 2))) t := fun t => by
        refine ((((hasDerivAt_id t).const_mul r).exp).mul (hasDerivAt_W hs t)).congr_deriv ?_
        simp; ring
      refine antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) (fun t => ?_)
      rw [(hd t).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have h1 := mul_le_mul_of_nonneg_left (hWK t) hrpos.le
      have h2 : r * (K * (x t ^ 2 + y t ^ 2)) = 2 * D * (-(a + d)) * (x t ^ 2 + y t ^ 2) := by
        rw [hr]; field_simp
      linarith
    have hbound : ∀ t, 0 ≤ t → D * (x t ^ 2 + y t ^ 2) ≤ Real.exp (-(r * t)) * W a b c d (x 0) (y 0) :=
      fun t h0 => by
        have h1 := hanti h0
        simp only [mul_zero, Real.exp_zero, one_mul] at h1
        have h2 : D * (x t ^ 2 + y t ^ 2) ≤ W a b c d (x t) (y t) := by
          unfold W; rw [← hD]; nlinarith [sq_nonneg (d * x t - b * y t), sq_nonneg (a * y t - c * x t)]
        rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
        nlinarith [Real.exp_pos (r * t)]
    have hexp : Tendsto (fun t => Real.exp (-(r * t)) * W a b c d (x 0) (y 0)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hrpos)).mul_const (W a b c d (x 0) (y 0))
      simpa using this
    have hsq : Tendsto (fun t => D * (x t ^ 2 + y t ^ 2)) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun t => by positivity)
        ((eventually_ge_atTop 0).mono hbound) hexp
    have hsum : Tendsto (fun t => x t ^ 2 + y t ^ 2) atTop (𝓝 0) := by
      have := hsq.const_mul D⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ hdet.ne'] using this
    have fin : ∀ z : ℝ → ℝ, (∀ t, z t ^ 2 ≤ x t ^ 2 + y t ^ 2) → Tendsto z atTop (𝓝 0) := fun z hz => by
      have h1 := (squeeze_zero (fun t => sq_nonneg (z t)) hz hsum).sqrt
      simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h1
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 h1
    exact ⟨fin x fun t => by nlinarith [sq_nonneg (y t)], fin y fun t => by nlinarith [sq_nonneg (x t)]⟩

namespace ETFModel

/-- `(δI, δT)` solves the linearized circuit and heat-balance equations with inductance `L` and
series resistance `R_L`, for a sensor with current sensitivity `β`. Here `m.V` is the voltage across
the sensor, so the source voltage is `m.V * (1 + R_L / m.R)`. -/
def SolvesInductive (m : ETFModel) (L R_L β : ℝ) (δI δT : ℝ → ℝ) : Prop :=
  ∀ t, ∃ δI' δT' : ℝ, HasDerivAt δI δI' t ∧ HasDerivAt δT δT' t ∧
    L * δI' = -(R_L + m.R * (1 + β)) * δI t - m.V / m.R * m.dRdT * δT t ∧
    m.C * δT' = m.V * (2 + β) * δI t + (m.V ^ 2 * m.dRdT / m.R ^ 2 - m.G) * δT t

/-- Every perturbation of current and temperature decays. -/
def InductiveDecay (m : ETFModel) (L R_L β : ℝ) : Prop :=
  ∀ δI δT : ℝ → ℝ, m.SolvesInductive L R_L β δI δT →
    Tendsto δI atTop (𝓝 0) ∧ Tendsto δT atTop (𝓝 0)

theorem solvesInductive_iff (m : ETFModel) {L R_L β : ℝ} (hL : L ≠ 0) (hC : m.C ≠ 0)
    (δI δT : ℝ → ℝ) :
    m.SolvesInductive L R_L β δI δT ↔
      SolvesPlanar (-(R_L + m.R * (1 + β)) / L) (-(m.V / m.R * m.dRdT) / L) (m.V * (2 + β) / m.C)
        ((m.V ^ 2 * m.dRdT / m.R ^ 2 - m.G) / m.C) δI δT := by
  refine forall_congr' fun t => ⟨?_, ?_⟩
  · rintro ⟨i, θ, hi, hθ, e1, e2⟩
    refine ⟨hi.congr_deriv ?_, hθ.congr_deriv ?_⟩
    · apply mul_left_cancel₀ hL; rw [e1]; field_simp; ring
    · apply mul_left_cancel₀ hC; rw [e2]; field_simp
  · rintro ⟨hi, hθ⟩
    exact ⟨_, _, hi, hθ, by field_simp; ring, by field_simp⟩

/-- **Stability with inductance, series resistance and current-dependent resistance.** The two
conditions are a positive determinant and a negative trace. Oscillating decay counts as stable. -/
theorem inductive_stable_iff (m : ETFModel) {L R_L β : ℝ} (hL : 0 < L) (hC : 0 < m.C) (hG : 0 < m.G)
    (hR : 0 < m.R) :
    m.InductiveDecay L R_L β ↔
      0 < R_L + m.R * (1 + β) + m.loopGain * (m.R - R_L) ∧
        L * m.G * (m.loopGain - 1) < m.C * (R_L + m.R * (1 + β)) := by
  have h1 : m.InductiveDecay L R_L β ↔ PlanarDecay (-(R_L + m.R * (1 + β)) / L) (-(m.V / m.R * m.dRdT) / L)
      (m.V * (2 + β) / m.C) ((m.V ^ 2 * m.dRdT / m.R ^ 2 - m.G) / m.C) := by
    simp only [InductiveDecay, PlanarDecay, m.solvesInductive_iff hL.ne' hC.ne']
  have hdet : -(R_L + m.R * (1 + β)) / L * ((m.V ^ 2 * m.dRdT / m.R ^ 2 - m.G) / m.C) -
      -(m.V / m.R * m.dRdT) / L * (m.V * (2 + β) / m.C) =
      (R_L + m.R * (1 + β) + m.loopGain * (m.R - R_L)) * (m.G / (L * m.C)) := by
    unfold loopGain; field_simp; ring
  have htr : -(R_L + m.R * (1 + β)) / L + (m.V ^ 2 * m.dRdT / m.R ^ 2 - m.G) / m.C =
      (L * m.G * (m.loopGain - 1) - m.C * (R_L + m.R * (1 + β))) / (L * m.C) := by
    unfold loopGain; field_simp; ring
  rw [h1, planar_decay_iff, hdet, htr, mul_pos_iff_of_pos_right (by positivity),
    div_lt_iff₀ (by positivity), zero_mul, sub_neg, and_comm]

/-- **No series resistance, resistance a function of temperature alone.** The condition `-1 < ℒ` is joined by an upper limit on `L`. -/
theorem inductive_stable_iff_of_loadless (m : ETFModel) {L : ℝ} (hL : 0 < L) (hC : 0 < m.C)
    (hG : 0 < m.G) (hR : 0 < m.R) :
    m.InductiveDecay L 0 0 ↔ -1 < m.loopGain ∧ L * m.G * (m.loopGain - 1) < m.C * m.R := by
  rw [m.inductive_stable_iff hL hC hG hR, zero_add, sub_zero, add_zero, mul_one,
    show m.R + m.loopGain * m.R = (1 + m.loopGain) * m.R by ring, mul_pos_iff_of_pos_right hR]
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by linarith, h'⟩

/-- At `R_L = β = 0` and `ℒ > 1`, if `C R / (G (ℒ - 1)) ≤ L` then some perturbation does not decay,
although every perturbation decays in the model without inductance. -/
theorem unstable_of_large_inductance (m : ETFModel) {L : ℝ} (hC : 0 < m.C) (hG : 0 < m.G)
    (hR : 0 < m.R) (hℒ : 1 < m.loopGain) (hL : m.C * m.R / (m.G * (m.loopGain - 1)) ≤ L) :
    m.PerturbationsDecay ∧ ¬ m.InductiveDecay L 0 0 := by
  have h1 : 0 < m.G * (m.loopGain - 1) := mul_pos hG (by linarith)
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  refine ⟨(m.etf_stable_iff hC hG).2 (by linarith), fun h => ?_⟩
  have := ((m.inductive_stable_iff_of_loadless hLpos hC hG hR).1 h).2
  rw [div_le_iff₀ h1] at hL
  linarith [mul_assoc L m.G (m.loopGain - 1)]

end ETFModel

end SKEFTHawking.Electrothermal
