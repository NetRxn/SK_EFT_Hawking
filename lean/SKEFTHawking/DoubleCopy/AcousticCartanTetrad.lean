import SKEFTHawking.DoubleCopy.AcousticCartanCurvature

/-!
# Null-tetrad contraction of the ordered acoustic Weyl coefficients

The complex bilinear frame has signature `(−+++)`. Use the normalized
tetrad `l = (E₀+E₁)/√2`, `n = (E₀−E₁)/√2`,
`m = (E₂+i E₃)/√2`, and `m̄ = (E₂−i E₃)/√2`.
The ordered matrix acts on the wedge of `u l + v m̄` with `u m + v n`.
The resulting quartic has its two projective coordinate-axis roots when
the coefficient is nonzero. Identification of this finite contraction with
a geometric Weyl spinor is a separate step.
-/

noncomputable section

namespace SKEFTHawking.DoubleCopy.AcousticCartanTetrad

open AcousticCartanCurvature

/-- Complex vector coefficients in the acoustic orthonormal frame. -/
abbrev FrameVector := Fin 4 → ℂ

/-- The scalar in each normalized null-tetrad vector. -/
def tetradScale : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- The radial null vector along `E₀ + E₁`. -/
def nullL : FrameVector := tetradScale • ![1, 1, 0, 0]

/-- The radial null vector along `E₀ - E₁`. -/
def nullN : FrameVector := tetradScale • ![1, -1, 0, 0]

/-- The complex transverse null vector. -/
def nullM : FrameVector := tetradScale • ![0, 0, 1, Complex.I]

/-- The complex conjugate transverse null vector. -/
def nullMBar : FrameVector := tetradScale • ![0, 0, 1, -Complex.I]

private theorem tetradScale_sq : tetradScale ^ 2 = 1 / 2 := by
  have hs : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp [tetradScale, inv_pow, hs, one_div]

/-- Complex-bilinear extension of the real frame metric. -/
def frameInner (x y : FrameVector) : ℂ :=
  ∑ i : Fin 4, (frameSign i : ℂ) * x i * y i

private theorem frameInner_smul_smul (z : ℂ) (x y : FrameVector) :
    frameInner (z • x) (z • y) = z ^ 2 * frameInner x y := by
  simp only [frameInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The four normalized vectors are null, with the only nonzero pairings
`⟨l,n⟩ = −1` and `⟨m,m̄⟩ = 1`. -/
theorem nullTetrad_pairings :
    frameInner nullL nullL = 0 ∧ frameInner nullN nullN = 0 ∧
    frameInner nullM nullM = 0 ∧ frameInner nullMBar nullMBar = 0 ∧
    frameInner nullL nullN = -1 ∧ frameInner nullM nullMBar = 1 ∧
    frameInner nullL nullM = 0 ∧ frameInner nullL nullMBar = 0 ∧
    frameInner nullN nullM = 0 ∧ frameInner nullN nullMBar = 0 := by
  unfold nullL nullN nullM nullMBar
  simp only [frameInner_smul_smul, tetradScale_sq]
  simp (config := { decide := true }) [frameInner, Fin.sum_univ_four, frameSign, Complex.I_mul_I,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num

/-- The coefficients of `√2 (u l + v m̄)` in the real frame. -/
def quarticFirst (u v : ℂ) : FrameVector := ![u, u, v, -Complex.I * v]

/-- The coefficients of `√2 (u m + v n)` in the real frame. -/
def quarticSecond (u v : ℂ) : FrameVector := ![v, -v, u, Complex.I * u]

theorem first_nullCombination (u v : ℂ) :
    u • nullL + v • nullMBar = tetradScale • quarticFirst u v := by
  funext i
  fin_cases i <;>
    simp [nullL, nullMBar, quarticFirst, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    ring

theorem second_nullCombination (u v : ℂ) :
    u • nullM + v • nullN = tetradScale • quarticSecond u v := by
  funext i
  fin_cases i <;>
    simp [nullM, nullN, quarticSecond, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    ring

/-- Coefficient of the wedge of two vectors at an increasing frame pair. -/
def pairWedge (x y : FrameVector) (p : Fin 6) : ℂ :=
  let (i, j) := orderedPair p
  x i * y j - x j * y i

private theorem pairWedge_smul_smul (z : ℂ) (x y : FrameVector) (p : Fin 6) :
    pairWedge (z • x) (z • y) p = z ^ 2 * pairWedge x y p := by
  simp only [pairWedge, Pi.smul_apply, smul_eq_mul]
  ring

/-- Evaluate the ordered Weyl matrix twice on the wedge of the input frame
vectors, extending the real coefficients complex-bilinearly. -/
def orderedWeylContraction (a b w : ℝ) (x y : FrameVector) : ℂ :=
  let s := pairWedge x y
  ∑ p : Fin 6, ∑ q : Fin 6, (orderedWeyl a b w p q : ℂ) * s p * s q

/-- Use the rescaled frame vectors in the polynomial calculation and
restore the four factors of `1/√2` by dividing by four. -/
def tetradQuartic (a b w : ℝ) (u v : ℂ) : ℂ :=
  orderedWeylContraction a b w (quarticFirst u v) (quarticSecond u v) / 4

/-- The rescaled quartic evaluates the ordered Weyl matrix on the wedge of
the two normalized null-tetrad combinations. -/
theorem tetradQuartic_eq_nullContraction (a b w : ℝ) (u v : ℂ) :
    tetradQuartic a b w u v =
      orderedWeylContraction a b w (u • nullL + v • nullMBar) (u • nullM + v • nullN) := by
  rw [first_nullCombination, second_nullCombination]
  simp only [tetradQuartic, orderedWeylContraction, pairWedge_smul_smul, tetradScale_sq]
  have h (x y z : ℂ) : x * (1 / 2 * y) * (1 / 2 * z) = (x * y * z) / 4 := by ring
  simp_rw [h, Finset.sum_div]

private theorem quarticWedgeSum (u v : ℂ) :
    ∑ p : Fin 6, (orderedWeight p : ℂ) *
      (pairWedge (quarticFirst u v) (quarticSecond u v) p)^2 = -24*u^2*v^2 := by
  have hi : Complex.I^2 = (-1 : ℂ) := by rw [pow_two, Complex.I_mul_I]
  simp (config := { decide := true })
    [Fin.sum_univ_succ, orderedWeight, pairWedge, orderedPair, quarticFirst, quarticSecond,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  linear_combination (12*u^2*v^2)*hi

/-- The normalized null-tetrad quartic is a scalar multiple of `u²v²`. -/
theorem tetradQuartic_eq (a b w : ℝ) (u v : ℂ) :
    tetradQuartic a b w u v = ((-4*(a^2+b^2)*w^4 : ℝ) : ℂ)*u^2*v^2 := by
  let s := pairWedge (quarticFirst u v) (quarticSecond u v)
  let k : ℂ := ((2*(a^2+b^2)*w^4/3 : ℝ) : ℂ)
  have hsum : ∀ p : Fin 6,
      (∑ q : Fin 6, ((orderedWeyl a b w p q : ℝ) : ℂ) * s p * s q) =
        k * ((orderedWeight p : ℂ) * s p ^ 2) := by
    intro p
    simp only [weyl_ordered_eq, orderedWeylExpected, apply_ite Complex.ofReal,
      Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Complex.ofReal_mul]
    change (orderedWeight p : ℂ) * k * s p * s p = k * ((orderedWeight p : ℂ) * s p ^ 2)
    ring
  change (∑ p : Fin 6, ∑ q : Fin 6, ((orderedWeyl a b w p q : ℝ) : ℂ) * s p * s q) / 4 = _
  simp_rw [hsum]
  rw [← Finset.mul_sum, quarticWedgeSum]
  unfold k
  push_cast
  ring

/-- A nonzero quartic coefficient gives exactly the coordinate-axis roots. -/
theorem tetradQuartic_root_iff (a b w : ℝ) (u v : ℂ)
    (hab : a ≠ 0 ∨ b ≠ 0) (hw : w ≠ 0) :
    tetradQuartic a b w u v = 0 ↔ u = 0 ∨ v = 0 := by
  have hab' : 0 < a^2 + b^2 := by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  have hK : ((-4*(a^2+b^2)*w^4 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num : (-4 : ℝ) ≠ 0)
      (ne_of_gt hab')) (pow_ne_zero _ hw)
  rw [tetradQuartic_eq]
  simp only [mul_eq_zero, hK, false_or, pow_eq_zero_iff (by decide : 2 ≠ 0)]

/-- On the chart `u = 1`, the only affine root is `v = 0`. -/
theorem tetradQuartic_leftAffine_root_iff (a b w : ℝ) (v : ℂ)
    (hab : a ≠ 0 ∨ b ≠ 0) (hw : w ≠ 0) :
    tetradQuartic a b w 1 v = 0 ↔ v = 0 := by
  rw [tetradQuartic_root_iff a b w 1 v hab hw, or_iff_right one_ne_zero]

/-- On the chart `v = 1`, the only affine root is `u = 0`. -/
theorem tetradQuartic_rightAffine_root_iff (a b w : ℝ) (u : ℂ)
    (hab : a ≠ 0 ∨ b ≠ 0) (hw : w ≠ 0) :
    tetradQuartic a b w u 1 = 0 ↔ u = 0 := by
  rw [tetradQuartic_root_iff a b w u 1 hab hw, or_iff_left one_ne_zero]

end SKEFTHawking.DoubleCopy.AcousticCartanTetrad
