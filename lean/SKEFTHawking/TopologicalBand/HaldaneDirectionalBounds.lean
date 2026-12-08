import Mathlib.Analysis.Calculus.Taylor
import SKEFTHawking.GrapheneBand.HaldaneWitness
import SKEFTHawking.TopologicalBand.HemisphereAdmission

/-!
# Directional Taylor bounds for the pinned Haldane model

For the phase convention `t = t₂ = 1`, `φ = π/2`, the coordinate projection and its
two slopes agree with the analytic Haldane field. A quadratic Taylor remainder
with weights `(1, 1, 6)` reduces the hemisphere certificate to three directed
scalar bounds at a cell center.
-/

namespace SKEFTHawking.TopologicalBand

open Set Matrix SKEFTHawking.GrapheneBand

noncomputable section

private theorem firstTaylorBound {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hsecond : ∀ y, |iteratedDeriv 2 f y| ≤ 1)
    (x0 x : ℝ) :
    |f x - f x0 - (x - x0) * deriv f x0| ≤ (x - x0) ^ 2 / 2 := by
  by_cases hxx : x0 = x
  · subst x
    simp
  obtain ⟨y, _, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) hxx hf.contDiffOn
  have hu : UniqueDiffOn ℝ (uIcc x0 x) := uniqueDiffOn_Icc (by grind)
  have hderiv : iteratedDerivWithin 1 f (uIcc x0 x) x0 = deriv f x0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (by norm_num)) left_mem_uIcc,
      iteratedDeriv_one]
  have htaylor : taylorWithinEval f 1 (uIcc x0 x) x0 x =
      f x0 + (x - x0) * deriv f x0 := by
    rw [show (1 : Nat) = 0 + 1 by decide, taylorWithinEval_succ, taylor_within_zero_eval]
    norm_num [hderiv, smul_eq_mul]
  calc
    |f x - f x0 - (x - x0) * deriv f x0| =
        |iteratedDeriv 2 f y| * (x - x0) ^ 2 / 2 := by
      rw [show f x - f x0 - (x - x0) * deriv f x0 =
          f x - taylorWithinEval f 1 (uIcc x0 x) x0 x by rw [htaylor]; ring, hlag]
      norm_num [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (x - x0))]
    _ ≤ (x - x0) ^ 2 / 2 := by
      calc
        _ ≤ 1 * (x - x0) ^ 2 / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hsecond y) (sq_nonneg _)) (by norm_num)
        _ = _ := by ring

/-- Sine has a quadratic remainder for a first-order expansion at any center. -/
theorem sin_linearTaylor_bound (x0 x : ℝ) :
    |Real.sin x - Real.sin x0 - (x - x0) * Real.cos x0| ≤ (x - x0) ^ 2 / 2 := by
  simpa only [Real.deriv_sin] using
    firstTaylorBound Real.contDiff_sin (Real.abs_iteratedDeriv_sin_le_one 2) x0 x

/-- Cosine has a quadratic remainder for a first-order expansion at any center. -/
theorem cos_linearTaylor_bound (x0 x : ℝ) :
    |Real.cos x - Real.cos x0 + (x - x0) * Real.sin x0| ≤ (x - x0) ^ 2 / 2 := by
  simpa only [Real.deriv_cos, Pi.neg_apply, mul_neg, sub_neg_eq_add] using
    firstTaylorBound Real.contDiff_cos (Real.abs_iteratedDeriv_cos_le_one 2) x0 x

/-- Coordinate expression for the projection of the pinned Haldane field. -/
def haldaneProjection (u : Fin 3 → ℝ) (m : ℝ) (p : ℝ × ℝ) : ℝ :=
  u 0 * (1 + Real.cos p.1 + Real.cos p.2) -
  u 1 * (Real.sin p.1 + Real.sin p.2) +
  u 2 * (m - 2 * (Real.sin p.1 + Real.sin (p.2 - p.1) - Real.sin p.2))

/-- Partial derivative of the projection with respect to the first chart coordinate. -/
def haldaneSlopeX (u : Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  -u 0 * Real.sin p.1 - u 1 * Real.cos p.1 -
    2 * u 2 * (Real.cos p.1 - Real.cos (p.2 - p.1))

/-- Partial derivative of the projection with respect to the second chart coordinate. -/
def haldaneSlopeY (u : Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  -u 0 * Real.sin p.2 - u 1 * Real.cos p.2 -
    2 * u 2 * (Real.cos (p.2 - p.1) - Real.cos p.2)

private def sinRem (x0 x : ℝ) : ℝ :=
  Real.sin x - Real.sin x0 - (x - x0) * Real.cos x0

private def cosRem (x0 x : ℝ) : ℝ :=
  Real.cos x - Real.cos x0 + (x - x0) * Real.sin x0

private theorem square_le_of_abs_le {v r : ℝ} (h : |v| ≤ r) : v ^ 2 ≤ r ^ 2 := by
  have := mul_le_mul h h (abs_nonneg _) ((abs_nonneg _).trans h)
  simpa only [← pow_two, sq_abs] using this

/-- The two single-coordinate modes have displacement at most `r` and the difference
mode has displacement at most `2r`. Their scalar remainders give the weights `(1, 1, 6)`. -/
theorem haldaneProjection_taylor_bound (u : Fin 3 → ℝ) (m r : ℝ) (c p : ℝ × ℝ)
    (hx : |p.1 - c.1| ≤ r) (hy : |p.2 - c.2| ≤ r) :
    |haldaneProjection u m p - haldaneProjection u m c - (p.1 - c.1) * haldaneSlopeX u c -
        (p.2 - c.2) * haldaneSlopeY u c| ≤
      (|u 0| + |u 1| + 6 * |u 2|) * r ^ 2 := by
  have hSx : |sinRem c.1 p.1| ≤ r ^ 2 / 2 :=
    (sin_linearTaylor_bound c.1 p.1).trans
      (div_le_div_of_nonneg_right (square_le_of_abs_le hx) (by norm_num))
  have hSy : |sinRem c.2 p.2| ≤ r ^ 2 / 2 :=
    (sin_linearTaylor_bound c.2 p.2).trans
      (div_le_div_of_nonneg_right (square_le_of_abs_le hy) (by norm_num))
  have hCx : |cosRem c.1 p.1| ≤ r ^ 2 / 2 :=
    (cos_linearTaylor_bound c.1 p.1).trans
      (div_le_div_of_nonneg_right (square_le_of_abs_le hx) (by norm_num))
  have hCy : |cosRem c.2 p.2| ≤ r ^ 2 / 2 :=
    (cos_linearTaylor_bound c.2 p.2).trans
      (div_le_div_of_nonneg_right (square_le_of_abs_le hy) (by norm_num))
  have hD : |(p.2 - p.1) - (c.2 - c.1)| ≤ 2 * r := by
    rw [show (p.2 - p.1) - (c.2 - c.1) = (p.2 - c.2) - (p.1 - c.1) by ring]
    calc
      _ ≤ |p.2 - c.2| + |p.1 - c.1| := abs_sub _ _
      _ ≤ 2 * r := by linarith
  have hSd : |sinRem (c.2 - c.1) (p.2 - p.1)| ≤ 2 * r ^ 2 := by
    have hs := (sin_linearTaylor_bound (c.2 - c.1) (p.2 - p.1)).trans
      (div_le_div_of_nonneg_right (square_le_of_abs_le hD) (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_pow, show (2 : ℝ) ^ 2 * r ^ 2 / 2 = 2 * r ^ 2 by ring] at hs
    exact hs
  let rc := cosRem c.1 p.1 + cosRem c.2 p.2
  let rs := sinRem c.1 p.1 + sinRem c.2 p.2
  let rd := sinRem c.1 p.1 + sinRem (c.2 - c.1) (p.2 - p.1) - sinRem c.2 p.2
  have hc : |rc| ≤ r ^ 2 := (abs_add_le _ _).trans (by linarith)
  have hs : |rs| ≤ r ^ 2 := (abs_add_le _ _).trans (by linarith)
  have hd : |rd| ≤ 3 * r ^ 2 := (abs_sub _ _).trans (by
    have h := abs_add_le (sinRem c.1 p.1) (sinRem (c.2 - c.1) (p.2 - p.1))
    linarith)
  have hform : haldaneProjection u m p - haldaneProjection u m c - (p.1 - c.1) * haldaneSlopeX u c -
        (p.2 - c.2) * haldaneSlopeY u c = u 0 * rc - u 1 * rs - 2 * u 2 * rd := by
    unfold haldaneProjection haldaneSlopeX haldaneSlopeY rc rs rd cosRem sinRem
    ring
  rw [hform]
  calc
    _ ≤ |u 0 * rc| + |u 1 * rs| + |2 * u 2 * rd| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (|u 0| + |u 1| + 6 * |u 2|) * r ^ 2 := by
      simp only [abs_mul, Nat.abs_ofNat]
      calc
        _ ≤ |u 0| * r ^ 2 + |u 1| * r ^ 2 + (2 * |u 2|) * (3 * r ^ 2) := by
          gcongr
        _ = _ := by ring

/-- The coordinate formula is the projection of the repository Haldane model at
`t = t₂ = 1` and `φ = π/2`. -/
theorem haldaneProjection_eq_dot (u : Fin 3 → ℝ) (m : ℝ) (p : ℝ × ℝ) :
    haldaneProjection u m p = u ⬝ᵥ haldaneD 1 1 (Real.pi / 2) m p := by
  simp [haldaneProjection, dotProduct, Fin.sum_univ_three, haldaneD, structureFactor_re,
    structureFactor_im, haldaneNNN, Real.sin_pi_div_two]
  ring

theorem hasDerivAt_haldaneProjection_x (u : Fin 3 → ℝ) (m : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun x => haldaneProjection u m (x, p.2)) (haldaneSlopeX u p) p.1 := by
  have hdelta := (Real.hasDerivAt_sin (p.2 - p.1)).comp p.1
    ((hasDerivAt_const p.1 p.2).sub (hasDerivAt_id p.1))
  have hcos := (((hasDerivAt_const p.1 1).add (Real.hasDerivAt_cos p.1)).add
    (hasDerivAt_const p.1 (Real.cos p.2))).const_mul (u 0)
  have hsin := ((Real.hasDerivAt_sin p.1).add (hasDerivAt_const p.1 (Real.sin p.2))).const_mul (u 1)
  have hzTerm := (((Real.hasDerivAt_sin p.1).add hdelta).sub
      (hasDerivAt_const p.1 (Real.sin p.2))).const_mul 2
  have hz := ((hasDerivAt_const p.1 m).sub hzTerm).const_mul (u 2)
  exact ((hcos.sub hsin).add hz).congr_deriv (by unfold haldaneSlopeX; ring)

theorem hasDerivAt_haldaneProjection_y (u : Fin 3 → ℝ) (m : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun y => haldaneProjection u m (p.1, y)) (haldaneSlopeY u p) p.2 := by
  have hdelta := (Real.hasDerivAt_sin (p.2 - p.1)).comp p.2
    ((hasDerivAt_id p.2).sub (hasDerivAt_const p.2 p.1))
  have hcos := ((hasDerivAt_const p.2 (1 + Real.cos p.1)).add
    (Real.hasDerivAt_cos p.2)).const_mul (u 0)
  have hsin := ((hasDerivAt_const p.2 (Real.sin p.1)).add (Real.hasDerivAt_sin p.2)).const_mul (u 1)
  have hzTerm := (((hasDerivAt_const p.2 (Real.sin p.1)).add hdelta).sub
      (Real.hasDerivAt_sin p.2)).const_mul 2
  have hz := ((hasDerivAt_const p.2 m).sub hzTerm).const_mul (u 2)
  exact ((hcos.sub hsin).add hz).congr_deriv (by unfold haldaneSlopeY; ring)

/-- The center and slope enclosures suffice to construct the directional certificate
for the actual Haldane field. -/
theorem haldaneDirectionalCertificate {b : DirectionalBounds} {u : Fin 3 → ℚ}
    (m : ℝ) (c : ℝ × ℝ)
    (hCenter : (b.centerLower : ℝ) ≤ haldaneProjection (realAxis u) m c)
    (hX : |haldaneSlopeX (realAxis u) c| ≤ (b.dxUpper : ℝ))
    (hY : |haldaneSlopeY (realAxis u) c| ≤ (b.dyUpper : ℝ)) :
    DirectionalCertificate b u (haldaneD 1 1 (Real.pi / 2) m) c
      (haldaneSlopeX (realAxis u) c) (haldaneSlopeY (realAxis u) c) := by
  refine ⟨?_, ?_, ?_, hX, hY, ?_⟩
  · simpa only [haldaneProjection_eq_dot] using hasDerivAt_haldaneProjection_x (realAxis u) m c
  · simpa only [haldaneProjection_eq_dot] using hasDerivAt_haldaneProjection_y (realAxis u) m c
  · simpa only [haldaneProjection_eq_dot] using hCenter
  · intro p hp
    obtain ⟨⟨hxlo, hxhi⟩, ⟨hylo, hyhi⟩⟩ := hp
    have hx : |p.1 - c.1| ≤ (b.radius : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hy : |p.2 - c.2| ≤ (b.radius : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← haldaneProjection_eq_dot, ← haldaneProjection_eq_dot]
    have h := (abs_le.mp (haldaneProjection_taylor_bound (realAxis u) m (b.radius : ℝ) c p hx hy)).1
    simpa only [mul_comm ((b.radius : ℝ) ^ 2)] using h

/-- Once the three rational center and slope enclosures are certified, admission
gives strictly positive projection on the entire closed Haldane cell. -/
theorem haldane_cellDirection_pos {b : DirectionalBounds} {u : Fin 3 → ℚ}
    {m : ℝ} {c p : ℝ × ℝ}
    (hAccepts : b.accepts u = true)
    (hCenter : (b.centerLower : ℝ) ≤ haldaneProjection (realAxis u) m c)
    (hX : |haldaneSlopeX (realAxis u) c| ≤ (b.dxUpper : ℝ))
    (hY : |haldaneSlopeY (realAxis u) c| ≤ (b.dyUpper : ℝ))
    (hp : p ∈ hemisphereCell c (b.radius : ℝ)) :
    0 < realAxis u ⬝ᵥ haldaneD 1 1 (Real.pi / 2) m p :=
  cellDirection_pos hAccepts (haldaneDirectionalCertificate m c hCenter hX hY) hp

section Controls

private def chartAxis : Fin 3 → ℚ := ![0, 0, 1]

@[simp] private theorem chartAxis_zero : chartAxis 0 = 0 := rfl
@[simp] private theorem chartAxis_one : chartAxis 1 = 0 := rfl
@[simp] private theorem chartAxis_two : chartAxis 2 = 1 := rfl

private def chartBounds : DirectionalBounds := ⟨1 / 2, 2, 0, 0⟩

-- The third-axis projection at the chart origin is the mass, and both slopes vanish.
-- At mass 2 and half-width 1/2 the exact margin is 1/2.
example : chartBounds.margin chartAxis = 1 / 2 := by
  norm_num [DirectionalBounds.margin, chartBounds]

example (p : ℝ × ℝ) (hp : p ∈ hemisphereCell (0, 0) ((chartBounds.radius : ℚ) : ℝ)) :
    0 < realAxis chartAxis ⬝ᵥ haldaneD 1 1 (Real.pi / 2) 2 p := by
  apply haldane_cellDirection_pos (b := chartBounds) (c := (0, 0)) (hp := hp)
  · norm_num [DirectionalBounds.accepts, DirectionalBounds.margin, chartBounds]
  · norm_num [chartBounds, haldaneProjection, realAxis]
  · norm_num [chartBounds, haldaneSlopeX, realAxis]
  · norm_num [chartBounds, haldaneSlopeY, realAxis]

end Controls

end

end SKEFTHawking.TopologicalBand
