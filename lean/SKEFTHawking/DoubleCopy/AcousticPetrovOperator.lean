import SKEFTHawking.DoubleCopy.AcousticChartLeviCivita
import SKEFTHawking.DoubleCopy.AcousticTetradMaxwell

/-!
# Raised Weyl operator of the acoustic chart

Raise the second pair of the actual ordered Weyl coefficients using the
Lorentzian pair metric. On the full `+i` eigenspace of the oriented Hodge
map, the operator has eigenvalues `(2K, −K, −K)`, with distinct eigenvalues
when the acoustic curvature scale is nonzero. In the same normalized
tetrad, the quartic is `−6K u²v²` with the two radial principal rays.

These are the chart coefficient and finite tetrad statements for the
specified coframe and spinor convention.
-/

noncomputable section

namespace SKEFTHawking.DoubleCopy.AcousticPetrovOperator

open AcousticCartanCurvature AcousticChartFrame AcousticChartLeviCivita
open AcousticCartanTetrad AcousticMaxwellAlignment AcousticTetradMaxwell FramePair

private def pairOrder : FramePair → Fin 6
  | p01 => 0
  | p02 => 1
  | p03 => 2
  | p12 => 3
  | p13 => 4
  | p23 => 5

private def applyRaisedPair (W : Fin 6 → Fin 6 → ℝ) (form : FrameTwoForm) (p : FramePair) : ℂ :=
  ([p01, p02, p03, p12, p13, p23].map fun q =>
    (W (pairOrder p) (pairOrder q) : ℂ) * pairNorm q * form q).sum

/-- The Cartan Weyl operator with its second pair of indices raised. The
sum runs once over each increasing pair. -/
def bivectorWeyl (a b w : ℝ) : FrameTwoForm → FrameTwoForm :=
  applyRaisedPair (orderedWeyl a b w)

/-- Scalar factor of the ordered Weyl table. -/
def weylScale (a b w : ℝ) : ℂ := ((2 * (a ^ 2 + b ^ 2) * w ^ 4 / 3 : ℝ) : ℂ)

/-- Raising the second pair gives weights `(2, −1, −1, −1, −1, 2)`. -/
theorem bivectorWeyl_apply (a b w : ℝ) (form : FrameTwoForm) (p : FramePair) :
    bivectorWeyl a b w form p =
      (if p = p01 ∨ p = p23 then 2 else -1) * weylScale a b w * form p := by
  have h01 : pairNorm p01 = -1 := by change (-1 : ℂ) * 1 = -1; simp
  have h02 : pairNorm p02 = -1 := by change (-1 : ℂ) * 1 = -1; simp
  have h03 : pairNorm p03 = -1 := by change (-1 : ℂ) * 1 = -1; simp
  have h12 : pairNorm p12 = 1 := by change (1 : ℂ) * 1 = 1; simp
  have h13 : pairNorm p13 = 1 := by change (1 : ℂ) * 1 = 1; simp
  have h23 : pairNorm p23 = 1 := by change (1 : ℂ) * 1 = 1; simp
  cases p <;>
    simp (config := { decide := true })
      [bivectorWeyl, applyRaisedPair, orderedWeylExpected, weyl_ordered_eq, pairOrder,
        weylScale, h01, h02, h03, h12, h13, h23, orderedWeight]

/-- Matrix of the raised Weyl restriction in the complete self-dual basis. -/
theorem diagonal_on_selfDual (a b w : ℝ) (f p q : ℂ) :
    bivectorWeyl a b w (maxwellForm f p q) =
      maxwellForm (2 * weylScale a b w * f) (-weylScale a b w * p) (-weylScale a b w * q) := by
  funext k
  cases k <;>
    simp (config := { decide := true }) [bivectorWeyl_apply, maxwellForm, alignedFrameForm,
      sigmaOne, sigmaTwo, basisForm, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The single and repeated eigenvalues are distinct in the nonflat model. -/
theorem eigenvalues_distinct (a b w : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (hw : w ≠ 0) :
    2 * weylScale a b w ≠ -weylScale a b w := by
  have hs : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  have hw4 : 0 < w ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hw) 2
  have hk : 0 < 2 * (a ^ 2 + b ^ 2) * w ^ 4 / 3 :=
    div_pos (mul_pos (mul_pos (by norm_num) hs) hw4) (by norm_num)
  have hk' : weylScale a b w ≠ 0 := by
    unfold weylScale
    exact_mod_cast (ne_of_gt hk)
  intro h
  apply hk'
  linear_combination (1 / 3 : ℂ) * h

/-- Frame curvature from the unique chart connection, the actual radial
derivatives, and the chart bracket. -/
def chartRiemann (c A B r : ℝ) (k l i j : Fin 4) : ℝ :=
  dualFrameMatrix c A B r 1 i * deriv (fun x => chartGamma c A B x k j l) r -
  dualFrameMatrix c A B r 1 j * deriv (fun x => chartGamma c A B x k i l) r +
  ∑ m : Fin 4, (chartGamma c A B r k i m * chartGamma c A B r m j l -
    chartGamma c A B r k j m * chartGamma c A B r m i l -
    chartCommutator c A B r m i j * chartGamma c A B r k m l)

private theorem chartRiemann_eq (c A B r : ℝ) (k l i j : Fin 4)
    (hc : 0 < c) (hr : 0 < r) :
    chartRiemann c A B r k l i j = curvature (A / c) (B / c) r⁻¹ k l i j :=
  (curvature_eq_chartGamma c A B r k l i j hc hr).symm

/-- Lower the first index and subtract the Ricci and scalar traces from
the chart curvature. -/
def chartWeyl (c A B r : ℝ) (k l i j : Fin 4) : ℝ :=
  let R := chartRiemann c A B r
  let Ric (i j : Fin 4) := ∑ m : Fin 4, R m i m j
  let S := ∑ m : Fin 4, frameSign m * Ric m m
  frameSign k * R k l i j -
    (metric k i * Ric l j - metric k j * Ric l i -
      metric l i * Ric k j + metric l j * Ric k i) / 2 +
    S * (metric k i * metric l j - metric k j * metric l i) / 6

theorem chartWeyl_eq (c A B r : ℝ) (k l i j : Fin 4) (hc : 0 < c) (hr : 0 < r) :
    chartWeyl c A B r k l i j = weyl (A / c) (B / c) r⁻¹ k l i j := by
  simp only [chartWeyl, chartRiemann_eq c A B r _ _ _ _ hc hr, weyl, ricci, scalar]

/-- Actual raised Weyl operator obtained from the chart connection. -/
def chartWeylOperator (c A B r : ℝ) : FrameTwoForm → FrameTwoForm :=
  applyRaisedPair (fun p q =>
    chartWeyl c A B r (orderedPair p).1 (orderedPair p).2 (orderedPair q).1 (orderedPair q).2)

theorem chartWeylOperator_eq (c A B r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    chartWeylOperator c A B r = bivectorWeyl (A / c) (B / c) r⁻¹ := by
  funext form p
  simp only [chartWeylOperator, bivectorWeyl, applyRaisedPair,
    chartWeyl_eq c A B r _ _ _ _ hc hr, orderedWeyl]

/-- On any `+i` Hodge form, the chart operator scales its unique leading
coordinates by the three eigenvalues. -/
theorem chartWeylOperator_on_selfDual (c A B r : ℝ) (hc : 0 < c) (hr : 0 < r)
    (form : FrameTwoForm) (h : hodgeStar form = Complex.I • form) :
    let K := weylScale (A / c) (B / c) r⁻¹
    chartWeylOperator c A B r form =
      maxwellForm (2 * K * form p01) (-K * form p02) (-K * form p03) := by
  dsimp only
  rw [chartWeylOperator_eq c A B r hc hr]
  calc
    _ = bivectorWeyl (A / c) (B / c) r⁻¹
        (maxwellForm (form p01) (form p02) (form p03)) :=
      congrArg (bivectorWeyl (A / c) (B / c) r⁻¹) (maxwellForm_of_hodge form h).symm
    _ = _ := diagonal_on_selfDual _ _ _ _ _ _

/-- The curvature scale in the original acoustic chart parameters. -/
theorem weylScale_chart_eq (c A B r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    weylScale (A / c) (B / c) r⁻¹ = ((2 * (A ^ 2 + B ^ 2) / (3 * c ^ 2 * r ^ 4) : ℝ) : ℂ) := by
  unfold weylScale
  congr 1
  field_simp [hc.ne', hr.ne']

/-- The raised Weyl restriction in the nonflat chart has one simple and
one double eigenvalue in its self-dual basis. -/
theorem chart_typeD (c A B r : ℝ) (hc : 0 < c) (hr : 0 < r) (hAB : A ≠ 0 ∨ B ≠ 0) :
    let K := weylScale (A / c) (B / c) r⁻¹
    (∀ f p q : ℂ, chartWeylOperator c A B r (maxwellForm f p q) =
      maxwellForm (2 * K * f) (-K * p) (-K * q)) ∧ (2 * K ≠ -K) := by
  dsimp only
  rw [chartWeylOperator_eq c A B r hc hr]
  exact ⟨diagonal_on_selfDual _ _ _, eigenvalues_distinct _ _ _
    (hAB.imp (fun h => div_ne_zero h hc.ne') (fun h => div_ne_zero h hc.ne')) (inv_ne_zero hr.ne')⟩

/-- The entire raised Weyl operator vanishes in the flat chart control. -/
theorem chartWeylOperator_flat (c r : ℝ) (hc : 0 < c) (hr : 0 < r) (form : FrameTwoForm) :
    chartWeylOperator c 0 0 r form = 0 := by
  rw [chartWeylOperator_eq c 0 0 r hc hr]
  funext p
  simp [bivectorWeyl_apply, weylScale]

/-- The ordered null-tetrad contraction uses the same scale as the raised
operator, with two factors of each homogeneous coordinate. -/
theorem tetradQuartic_eq_weylScale (a b w : ℝ) (u v : ℂ) :
    tetradQuartic a b w u v = -6 * weylScale a b w * u ^ 2 * v ^ 2 := by
  rw [tetradQuartic_eq, weylScale]
  push_cast
  ring

/-- The direction associated to the tetrad spinor coordinates, in frame
components. On the two axes these are the rays of `E₀ + E₁` and `E₀ − E₁`. -/
def principalVector (u v : ℂ) : FrameVector :=
  star u • (u • nullL + v • nullMBar) + star v • (u • nullM + v • nullN)

/-- The direction assigned to homogeneous spinor coordinates is null for
the complex extension of the acoustic frame metric. -/
theorem principalVector_null (u v : ℂ) :
    frameInner (principalVector u v) (principalVector u v) = 0 := by
  rw [principalVector, first_nullCombination, second_nullCombination]
  have hi : Complex.I ^ 2 = (-1 : ℂ) := by rw [pow_two, Complex.I_mul_I]
  simp (config := { decide := true })
    [frameInner, Fin.sum_univ_four, frameSign, quarticFirst, quarticSecond,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
  linear_combination (tetradScale ^ 2 * ((starRingEnd ℂ) u * v - (starRingEnd ℂ) v * u) ^ 2) * hi

/-- A nonzero homogeneous root in the nonflat chart gives exactly one of
the two radial null rays in the chosen tetrad convention. -/
theorem chart_principal_rays (c A B r : ℝ) (u v : ℂ)
    (hc : 0 < c) (hr : 0 < r) (hAB : A ≠ 0 ∨ B ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0) :
    tetradQuartic (A / c) (B / c) r⁻¹ u v = 0 ↔
      (v = 0 ∧ ∃ k : ℂ, k ≠ 0 ∧ principalVector u v = k • nullL) ∨
      (u = 0 ∧ ∃ k : ℂ, k ≠ 0 ∧ principalVector u v = k • nullN) := by
  rw [tetradQuartic_root_iff _ _ _ u v
    (hAB.imp (fun h => div_ne_zero h hc.ne') (fun h => div_ne_zero h hc.ne')) (inv_ne_zero hr.ne')]
  constructor
  · rintro (hu | hv)
    · subst u
      have h := huv.resolve_left (by simp)
      exact Or.inr ⟨rfl, star v * v,
        mul_ne_zero (star_ne_zero.mpr h) h, by simp [principalVector, smul_smul]⟩
    · subst v
      have h := huv.resolve_right (by simp)
      exact Or.inl ⟨rfl, star u * u,
        mul_ne_zero (star_ne_zero.mpr h) h, by simp [principalVector, smul_smul]⟩
  · rintro (⟨hv, _⟩ | ⟨hu, _⟩)
    · exact Or.inr hv
    · exact Or.inl hu

end SKEFTHawking.DoubleCopy.AcousticPetrovOperator
