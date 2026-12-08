import SKEFTHawking.TopologicalBand.PlaquettePhaseBranch

/-!
# Cleared occupied triangle trace bounds

Multiplying the Van Vleck number of the occupied vectors by their three
positive pre-normalization norms leaves the phase unchanged. The resulting
coordinates use the unnormalized dot products and the signed triple product
of the Haldane fields. A strictly positive real lower bound on each of two
triangle numerators suffices for the existing plaquette branch check.
-/

namespace SKEFTHawking.TopologicalBand
open Complex Matrix SKEFTHawking.Topological

noncomputable section

/-- The Van Vleck coordinates with the three input norms cleared. The minus
sign on the triple product comes from the occupied convention `n = -d / ‖d‖`. -/
def clearedOccupiedTrace (a b c : Fin 3 → ℝ) (ra rb rc : ℝ) : ℂ :=
  ((ra * rb * rc + rc * (a ⬝ᵥ b) + ra * (b ⬝ᵥ c) + rb * (c ⬝ᵥ a) : ℝ) : ℂ)
    - ((a ⬝ᵥ b ⨯₃ c : ℝ) : ℂ) * I

/-- Algebraic clearing holds for every choice of three nonzero denominators. -/
theorem clearedOccupiedTrace_eq (a b c : Fin 3 → ℝ) {ra rb rc : ℝ}
    (ha : ra ≠ 0) (hb : rb ≠ 0) (hc : rc ≠ 0) :
    clearedOccupiedTrace a b c ra rb rc = ((ra * rb * rc : ℝ) : ℂ) *
      vanVleckNumber ((-ra⁻¹) • a) ((-rb⁻¹) • b) ((-rc⁻¹) • c) := by
  apply Complex.ext <;>
    simp only [clearedOccupiedTrace, vanVleckNumber, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, dotProduct, Fin.sum_univ_three,
      cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul] <;> field_simp [ha, hb, hc] <;> ring

/-- Positive denominators preserve the principal phase under clearing. -/
theorem clearing_preserves_phase (a b c : Fin 3 → ℝ) {ra rb rc : ℝ}
    (ha : 0 < ra) (hb : 0 < rb) (hc : 0 < rc) :
    (clearedOccupiedTrace a b c ra rb rc).arg =
      (vanVleckNumber ((-ra⁻¹) • a) ((-rb⁻¹) • b) ((-rc⁻¹) • c)).arg := by
  rw [clearedOccupiedTrace_eq a b c ha.ne' hb.ne' hc.ne',
    Complex.arg_real_mul _ (mul_pos (mul_pos ha hb) hc)]

/-- Two strictly right-half-plane factors meet the exact principal-branch check. -/
theorem phaseBranchAccepts_of_positive_real (z w : ℂ) (hz : 0 < z.re) (hw : 0 < w.re) :
    complexPhaseBranchAccepts z w = true := by
  simp only [complexPhaseBranchAccepts, phaseBranchAccepts, decide_eq_true_eq, phaseBranchSigns]
  refine ⟨Or.inr hz, Or.inr hw, ?_⟩
  rcases le_or_gt z.im 0 with hzle | hzpos
  · rcases le_or_gt 0 w.im with hwge | hwneg
    · exact Or.inl ⟨hzle, hwge⟩
    · rcases lt_or_eq_of_le hzle with hzneg | hz0
      · exact Or.inr (Or.inr (Or.inr ⟨hzneg, hwneg,
          add_neg (mul_neg_of_pos_of_neg hz hwneg) (mul_neg_of_neg_of_pos hzneg hw)⟩))
      · exact Or.inr (Or.inl ⟨hz0.symm.le, hwneg.le⟩)
  · rcases le_or_gt w.im 0 with hwle | hwpos
    · exact Or.inr (Or.inl ⟨hzpos.le, hwle⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hzpos, hwpos,
        add_nonneg (mul_nonneg hz.le hwpos.le) (mul_nonneg hzpos.le hw.le)⟩))

/-- Cleared coordinates at the actual positive norms of the three Bloch fields. -/
def occupiedTriangleNumerator (a b c : Fin 3 → ℝ) : ℂ :=
  clearedOccupiedTrace a b c (Real.sqrt (dNormSq a)) (Real.sqrt (dNormSq b))
    (Real.sqrt (dNormSq c))

/-- At gapped vertices the numerator equals the ordered lower-band trace multiplied
by four and by the three norms. -/
theorem occupiedTriangleNumerator_eq_scale_blochProjTrace {a b c : Fin 3 → ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    occupiedTriangleNumerator a b c =
      ((4 * Real.sqrt (dNormSq a) * Real.sqrt (dNormSq b) * Real.sqrt (dNormSq c) : ℝ) : ℂ) *
        (blochProj a * blochProj b * blochProj c).trace := by
  unfold occupiedTriangleNumerator
  rw [clearedOccupiedTrace_eq a b c (blochPauli_gap_pos a ha).ne'
    (blochPauli_gap_pos b hb).ne' (blochPauli_gap_pos c hc).ne']
  change (↑(_ : ℝ) : ℂ) * vanVleckNumber (occupiedBlochVector a) (occupiedBlochVector b)
    (occupiedBlochVector c) = _
  rw [← four_mul_trace_sphereProjector_triangle, sphereProjector_occupiedBlochVector,
    sphereProjector_occupiedBlochVector, sphereProjector_occupiedBlochVector]
  push_cast
  ring

/-- The cleared numerator has the same principal phase as the actual occupied
projector trace. -/
theorem arg_occupiedTriangleNumerator_eq_arg_blochProjTrace {a b c : Fin 3 → ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (occupiedTriangleNumerator a b c).arg = (blochProj a * blochProj b * blochProj c).trace.arg := by
  rw [occupiedTriangleNumerator_eq_scale_blochProjTrace ha hb hc]
  exact Complex.arg_real_mul _ (mul_pos (mul_pos (mul_pos (by norm_num)
    (blochPauli_gap_pos a ha)) (blochPauli_gap_pos b hb)) (blochPauli_gap_pos c hc))

/-- Real part positivity transfers from the cleared numerator to the triangle of
the gap-normalized occupied vectors. -/
theorem occupiedTriangle_re_pos_iff {a b c : Fin 3 → ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    0 < (occupiedTriangleNumerator a b c).re ↔
      0 < (sphereTriangleTrace (occupiedBlochVector a) (occupiedBlochVector b)
        (occupiedBlochVector c)).re := by
  have hscale : 0 < 4 * Real.sqrt (dNormSq a) * Real.sqrt (dNormSq b) * Real.sqrt (dNormSq c) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (blochPauli_gap_pos a ha))
      (blochPauli_gap_pos b hb)) (blochPauli_gap_pos c hc)
  rw [occupiedTriangleNumerator_eq_scale_blochProjTrace ha hb hc]
  simp only [sphereTriangleTrace, sphereProjector_occupiedBlochVector, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos_iff_of_pos_left hscale

/-- Two positive real lower bounds on the cleared coordinates admit the branch
for the actual pair of occupied triangle traces. -/
theorem occupiedTriangles_accepts_of_cleared_re_pos {a b c d : Fin 3 → ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h₁ : 0 < (occupiedTriangleNumerator a b c).re)
    (h₂ : 0 < (occupiedTriangleNumerator a c d).re) :
    complexPhaseBranchAccepts
      (sphereTriangleTrace (occupiedBlochVector a) (occupiedBlochVector b) (occupiedBlochVector c))
      (sphereTriangleTrace (occupiedBlochVector a) (occupiedBlochVector c) (occupiedBlochVector d))
      = true :=
  phaseBranchAccepts_of_positive_real _ _ ((occupiedTriangle_re_pos_iff ha hb hc).mp h₁)
    ((occupiedTriangle_re_pos_iff ha hc hd).mp h₂)

-- Positive norms of 2, 3 and 4 give real and imaginary parts 24 and −24.
example : clearedOccupiedTrace ![2, 0, 0] ![0, 3, 0] ![0, 0, 4] 2 3 4 = 24 - 24 * I := by
  apply Complex.ext <;>
    norm_num [clearedOccupiedTrace, dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]

end

end SKEFTHawking.TopologicalBand
