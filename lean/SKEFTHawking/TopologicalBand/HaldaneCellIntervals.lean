import SKEFTHawking.TopologicalBand.HaldaneDirectionalBounds
import SKEFTHawking.TopologicalBand.HaldaneRationalTrig

/-!
# Checked rational inputs for Haldane cells

The three phase coefficients specify the two center coordinates and their difference.
A receipt checks a sine and cosine approximation at each phase using the rational
Maclaurin polynomials. Exact scalar arithmetic then bounds the center projection
and both directional slopes for any rational axis.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix SKEFTHawking.GrapheneBand

/-- The representative of a rational coefficient of π in `[-1, 1)`. -/
def reduceHaldanePhase (q : ℚ) : ℚ := q - 2 * (⌊(q + 1) / 2⌋ : ℤ)

theorem reduceHaldanePhase_mem_Ico (q : ℚ) : reduceHaldanePhase q ∈ Set.Ico (-1 : ℚ) 1 := by
  have hlo := Int.floor_le ((q + 1) / 2)
  have hhi := Int.lt_floor_add_one ((q + 1) / 2)
  unfold reduceHaldanePhase
  constructor <;> linarith only [hlo, hhi]

theorem abs_reduceHaldanePhase_le (q : ℚ) : |reduceHaldanePhase q| ≤ 1 :=
  abs_le.mpr ⟨(reduceHaldanePhase_mem_Ico q).1, (reduceHaldanePhase_mem_Ico q).2.le⟩

private theorem reduceHaldanePhase_mul_pi (q : ℚ) :
    (reduceHaldanePhase q : ℝ) * Real.pi =
      (q : ℝ) * Real.pi - ((⌊(q + 1) / 2⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
  unfold reduceHaldanePhase
  push_cast
  ring

theorem sin_reduceHaldanePhase (q : ℚ) :
    Real.sin ((reduceHaldanePhase q : ℝ) * Real.pi) = Real.sin ((q : ℝ) * Real.pi) := by
  rw [reduceHaldanePhase_mul_pi, Real.sin_sub_int_mul_two_pi]

theorem cos_reduceHaldanePhase (q : ℚ) :
    Real.cos ((reduceHaldanePhase q : ℝ) * Real.pi) = Real.cos ((q : ℝ) * Real.pi) := by
  rw [reduceHaldanePhase_mul_pi, Real.cos_sub_int_mul_two_pi]

/-- Rational sine and cosine values supplied for one chart phase. -/
structure HaldaneTrigPair where
  sine : ℚ
  cosine : ℚ

/-- Exact check of the two rounding errors against the Taylor polynomials. -/
def HaldaneTrigPair.accepts (t : HaldaneTrigPair) (q : ℚ) : Bool :=
  decide (|haldaneSinPiApprox (reduceHaldanePhase q) - t.sine| ≤ 1 / 10 ^ 12 ∧
    |haldaneCosPiApprox (reduceHaldanePhase q) - t.cosine| ≤ 1 / 10 ^ 12)

theorem HaldaneTrigPair.errors {t : HaldaneTrigPair} {q : ℚ} (h : t.accepts q = true) :
    |Real.sin ((q : ℝ) * Real.pi) - (t.sine : ℝ)| ≤ 1 / 10 ^ 9 ∧
      |Real.cos ((q : ℝ) * Real.pi) - (t.cosine : ℝ)| ≤ 1 / 10 ^ 9 := by
  have hErrors : |haldaneSinPiApprox (reduceHaldanePhase q) - t.sine| ≤ 1 / 10 ^ 12 ∧
      |haldaneCosPiApprox (reduceHaldanePhase q) - t.cosine| ≤ 1 / 10 ^ 12 :=
    of_decide_eq_true h
  rw [← sin_reduceHaldanePhase q, ← cos_reduceHaldanePhase q]
  exact ⟨abs_sin_sub_haldaneSinPiApprox_le (abs_reduceHaldanePhase_le q) hErrors.1,
    abs_cos_sub_haldaneCosPiApprox_le (abs_reduceHaldanePhase_le q) hErrors.2⟩

/-- Six rational trigonometric values at the two center coordinates and their difference. -/
structure HaldaneCellTrig where
  x : HaldaneTrigPair
  y : HaldaneTrigPair
  difference : HaldaneTrigPair

/-- Verify each entry against the same two input chart coefficients. -/
def HaldaneCellTrig.accepts (t : HaldaneCellTrig) (qx qy : ℚ) : Bool :=
  t.x.accepts qx && t.y.accepts qy && t.difference.accepts (qy - qx)

/-- Chart center with phases `qxπ` and `qyπ`. -/
noncomputable def haldaneChartCenter (qx qy : ℚ) : ℝ × ℝ :=
  ((qx : ℝ) * Real.pi, (qy : ℝ) * Real.pi)

/-- Rational approximation of the three components of the Haldane field at the center.
It can also be used as the rational axis. -/
def HaldaneCellTrig.approxField (t : HaldaneCellTrig) (m : ℚ) : Fin 3 → ℚ :=
  ![1 + t.x.cosine + t.y.cosine, -(t.x.sine + t.y.sine),
    m - 2 * (t.x.sine + t.difference.sine - t.y.sine)]

/-- Rational approximation of the three first-coordinate derivative components. -/
def HaldaneCellTrig.approxSlopeX (t : HaldaneCellTrig) : Fin 3 → ℚ :=
  ![-t.x.sine, -t.x.cosine, -2 * (t.x.cosine - t.difference.cosine)]

/-- Rational approximation of the three second-coordinate derivative components. -/
def HaldaneCellTrig.approxSlopeY (t : HaldaneCellTrig) : Fin 3 → ℚ :=
  ![-t.y.sine, -t.y.cosine, -2 * (t.difference.cosine - t.y.cosine)]

/-- Assemble the directed center and absolute slope bounds, including the propagated
absolute trigonometric errors. -/
def HaldaneCellTrig.bounds (t : HaldaneCellTrig) (m radius : ℚ) (u : Fin 3 → ℚ) :
    DirectionalBounds :=
  let centerError := (1 / 10 ^ 9) * (2 * |u 0| + 2 * |u 1| + 6 * |u 2|)
  let slopeError := (1 / 10 ^ 9) * (|u 0| + |u 1| + 4 * |u 2|)
  ⟨radius, (u ⬝ᵥ t.approxField m) - centerError,
    |u ⬝ᵥ t.approxSlopeX| + slopeError, |u ⬝ᵥ t.approxSlopeY| + slopeError⟩

private theorem abs_linear_three_le (u : Fin 3 → ℝ)
    {x y z xBound yBound zBound : ℝ} (hx : |x| ≤ xBound) (hy : |y| ≤ yBound) (hz : |z| ≤ zBound) :
    |u 0 * x + u 1 * y + u 2 * z| ≤ |u 0| * xBound + |u 1| * yBound + |u 2| * zBound := by
  calc
    _ ≤ |u 0 * x| + |u 1 * y| + |u 2 * z| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [abs_mul]
      gcongr

private theorem abs_neg_two_mul_sub_le {a b ε : ℝ} (ha : |a| ≤ ε) (hb : |b| ≤ ε) :
    |(-2) * (a - b)| ≤ 4 * ε := by
  have h := abs_sub a b
  rw [abs_mul]
  norm_num
  linarith only [h, ha, hb]

private theorem abs_neg_two_mul_add_sub_le {a b c ε : ℝ}
    (ha : |a| ≤ ε) (hb : |b| ≤ ε) (hc : |c| ≤ ε) :
    |(-2) * (a + b - c)| ≤ 6 * ε := by
  have hab := abs_add_le a b
  have hc' := abs_sub (a + b) c
  rw [abs_mul]
  norm_num
  linarith only [hab, hc', ha, hb, hc]

/-- A checked trigonometric receipt supplies the analytic Haldane directional
certificate for the exact scalar bounds assembled from the receipt. -/
theorem HaldaneCellTrig.directionalCertificate {t : HaldaneCellTrig} {qx qy : ℚ}
    (h : t.accepts qx qy = true) (m radius : ℚ) (u : Fin 3 → ℚ) :
    DirectionalCertificate (t.bounds m radius u) u (haldaneD 1 1 (Real.pi / 2) m)
      (haldaneChartCenter qx qy)
      (haldaneSlopeX (realAxis u) (haldaneChartCenter qx qy))
      (haldaneSlopeY (realAxis u) (haldaneChartCenter qx qy)) := by
  simp only [HaldaneCellTrig.accepts, Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, hd⟩ := h
  let c := haldaneChartCenter qx qy
  let ε : ℝ := 1 / 10 ^ 9
  let sx := Real.sin c.1 - (t.x.sine : ℝ)
  let cx := Real.cos c.1 - (t.x.cosine : ℝ)
  let sy := Real.sin c.2 - (t.y.sine : ℝ)
  let cy := Real.cos c.2 - (t.y.cosine : ℝ)
  let sd := Real.sin (c.2 - c.1) - (t.difference.sine : ℝ)
  let cd := Real.cos (c.2 - c.1) - (t.difference.cosine : ℝ)
  obtain ⟨hsx, hcx⟩ : |sx| ≤ ε ∧ |cx| ≤ ε := HaldaneTrigPair.errors hx
  obtain ⟨hsy, hcy⟩ : |sy| ≤ ε ∧ |cy| ≤ ε := HaldaneTrigPair.errors hy
  have hphase : ((qy - qx : ℚ) : ℝ) * Real.pi = c.2 - c.1 := by
    unfold c haldaneChartCenter
    push_cast
    ring
  obtain ⟨hsd, hcd⟩ : |sd| ≤ ε ∧ |cd| ≤ ε := by
    unfold sd cd
    rw [← hphase]
    exact HaldaneTrigPair.errors hd
  have hCenter : haldaneProjection (realAxis u) m c - ((u ⬝ᵥ t.approxField m : ℚ) : ℝ) =
      realAxis u 0 * (cx + cy) + realAxis u 1 * (-(sx + sy)) +
        realAxis u 2 * (-2 * (sx + sd - sy)) := by
    simp only [haldaneProjection, HaldaneCellTrig.approxField, dotProduct, Fin.sum_univ_three,
      realAxis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sx, sy, sd, cx, cy]
    push_cast
    ring
  have hX : haldaneSlopeX (realAxis u) c - ((u ⬝ᵥ t.approxSlopeX : ℚ) : ℝ) =
      realAxis u 0 * (-sx) + realAxis u 1 * (-cx) + realAxis u 2 * (-2 * (cx - cd)) := by
    simp only [haldaneSlopeX, HaldaneCellTrig.approxSlopeX, dotProduct, Fin.sum_univ_three,
      realAxis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sx, cx, cd]
    push_cast
    ring
  have hY : haldaneSlopeY (realAxis u) c - ((u ⬝ᵥ t.approxSlopeY : ℚ) : ℝ) =
      realAxis u 0 * (-sy) + realAxis u 1 * (-cy) + realAxis u 2 * (-2 * (cd - cy)) := by
    simp only [haldaneSlopeY, HaldaneCellTrig.approxSlopeY, dotProduct, Fin.sum_univ_three,
      realAxis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sy, cy, cd]
    push_cast
    ring
  have hCbound : |cx + cy| ≤ 2 * ε := (abs_add_le _ _).trans (by linarith only [hcx, hcy])
  have hSbound : |-(sx + sy)| ≤ 2 * ε := by
    rw [abs_neg]
    exact (abs_add_le _ _).trans (by linarith only [hsx, hsy])
  have hcErr := abs_linear_three_le (realAxis u) hCbound hSbound
    (abs_neg_two_mul_add_sub_le hsx hsd hsy)
  have hxErr := abs_linear_three_le (realAxis u) (x := -sx) (y := -cx)
    (by simpa only [abs_neg] using hsx)
    (by simpa only [abs_neg] using hcx) (abs_neg_two_mul_sub_le hcx hcd)
  have hyErr := abs_linear_three_le (realAxis u) (x := -sy) (y := -cy)
    (by simpa only [abs_neg] using hsy)
    (by simpa only [abs_neg] using hcy) (abs_neg_two_mul_sub_le hcd hcy)
  rw [← hCenter] at hcErr
  rw [← hX] at hxErr
  rw [← hY] at hyErr
  refine haldaneDirectionalCertificate m c ?_ ?_ ?_
  · have hlow := (abs_le.mp hcErr).1
    simp only [HaldaneCellTrig.bounds]
    push_cast
    simp only [ε, realAxis] at hlow
    linarith only [hlow]
  · have hs := abs_sub_abs_le_abs_sub (haldaneSlopeX (realAxis u) c)
      ((u ⬝ᵥ t.approxSlopeX : ℚ) : ℝ)
    simp only [HaldaneCellTrig.bounds]
    push_cast
    simp only [ε, realAxis] at hxErr
    linarith only [hs, hxErr]
  · have hs := abs_sub_abs_le_abs_sub (haldaneSlopeY (realAxis u) c)
      ((u ⬝ᵥ t.approxSlopeY : ℚ) : ℝ)
    simp only [HaldaneCellTrig.bounds]
    push_cast
    simp only [ε, realAxis] at hyErr
    linarith only [hs, hyErr]

/-- Validate all six entries and require a positive rational directional margin. -/
def HaldaneCellTrig.admits (t : HaldaneCellTrig) (qx qy m radius : ℚ)
    (u : Fin 3 → ℚ) : Bool :=
  t.accepts qx qy && (t.bounds m radius u).accepts u

/-- Acceptance certifies a positive projection of the actual Haldane field at
every point in the closed chart cell. -/
theorem HaldaneCellTrig.cellDirection_pos {t : HaldaneCellTrig} {qx qy m radius : ℚ}
    {u : Fin 3 → ℚ} {p : ℝ × ℝ}
    (h : t.admits qx qy m radius u = true)
    (hp : p ∈ hemisphereCell (haldaneChartCenter qx qy) (radius : ℝ)) :
    0 < realAxis u ⬝ᵥ haldaneD 1 1 (Real.pi / 2) m p := by
  have hBoth : t.accepts qx qy = true ∧ (t.bounds m radius u).accepts u = true := by
    simpa only [HaldaneCellTrig.admits, Bool.and_eq_true] using h
  exact TopologicalBand.cellDirection_pos hBoth.2 (t.directionalCertificate hBoth.1 m radius u) hp

section Controls

private def zeroPhaseValues : HaldaneTrigPair := ⟨0, 1⟩
private def periodicValues : HaldaneCellTrig := ⟨zeroPhaseValues, zeroPhaseValues, zeroPhaseValues⟩
private def massAxis : Fin 3 → ℚ := ![0, 0, 1]

private theorem periodicReceipt_admits :
    periodicValues.admits 2 (-2) 2 (1 / 2) massAxis = true := by decide +kernel

-- Mass two at a translated chart origin uses the same trigonometric values.
example (p : ℝ × ℝ) (hp : p ∈ hemisphereCell (haldaneChartCenter 2 (-2)) (1 / 2)) :
    0 < realAxis massAxis ⬝ᵥ haldaneD 1 1 (Real.pi / 2) 2 p := by
  apply HaldaneCellTrig.cellDirection_pos periodicReceipt_admits
  norm_num
  exact hp

-- The same validated data do not give a positive margin for the larger cell.
example : periodicValues.admits 2 (-2) 2 1 massAxis = false := by decide +kernel

private def invalidDifference : HaldaneCellTrig := { periodicValues with difference := ⟨1 / 10, 1⟩ }

-- Changing only the sine of the difference leaves the raw margin positive.
example : (invalidDifference.bounds 2 (1 / 2) massAxis).accepts massAxis = true := by decide +kernel

example : invalidDifference.admits 2 (-2) 2 (1 / 2) massAxis = false := by decide +kernel

private def quarterTurnValues : HaldaneCellTrig :=
  ⟨⟨1, 0⟩, zeroPhaseValues, ⟨-1, 0⟩⟩

-- This center-derived axis has mixed signs. The raw slope projections are −2 and 5.
example : quarterTurnValues.admits (1 / 2) 0 2 (1 / 4) (quarterTurnValues.approxField 2) = true :=
  by decide +kernel

example : ((quarterTurnValues.bounds 2 (1 / 4) (quarterTurnValues.approxField 2)).margin
    (quarterTurnValues.approxField 2)) = 101 / 16 - 47 / (2 * 10 ^ 9) := by decide +kernel

end Controls

end SKEFTHawking.TopologicalBand
