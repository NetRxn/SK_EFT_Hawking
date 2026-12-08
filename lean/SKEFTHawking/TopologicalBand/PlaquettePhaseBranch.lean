import SKEFTHawking.TopologicalBand.BlochProjectorPhase

/-!
# Sign-based plaquette phase admission

An exact rational sign test certifies that the sum of the two triangle arguments
lies in the principal interval `(-π, π]`. Positive real factors act as zero-angle
factors. The test reserves zero and negative real factors. It uses the sign of the
product's imaginary part when both factors lie in the same strict half-plane.

The accepted branch composes with positive shared-diagonal cancellation for four
unit Bloch vectors. The conclusion concerns algebraic phases of projector traces.
-/

namespace SKEFTHawking.TopologicalBand

open Complex Matrix SKEFTHawking.Topological

/-- Sign conditions for two factors given as pairs `(real, imaginary)`.
The first two guards exclude zero and the negative real axis. -/
def phaseBranchSigns {R : Type*} [LinearOrder R] [Zero R] [Mul R] [Add R]
    (z w : R × R) : Prop :=
  (z.2 ≠ 0 ∨ 0 < z.1) ∧ (w.2 ≠ 0 ∨ 0 < w.1) ∧
    ((z.2 ≤ 0 ∧ 0 ≤ w.2) ∨
      (0 ≤ z.2 ∧ w.2 ≤ 0) ∨
      (0 < z.2 ∧ 0 < w.2 ∧ 0 ≤ z.1 * w.2 + z.2 * w.1) ∨
      (z.2 < 0 ∧ w.2 < 0 ∧ z.1 * w.2 + z.2 * w.1 < 0))

instance {R : Type*} [LinearOrder R] [Zero R] [Mul R] [Add R] (z w : R × R) :
    Decidable (phaseBranchSigns z w) := by
  unfold phaseBranchSigns
  infer_instance

/-- The sign test performs exact arithmetic when specialized to rational coordinates. -/
def phaseBranchAccepts {R : Type*} [LinearOrder R] [Zero R] [Mul R] [Add R]
    (z w : R × R) : Bool :=
  decide (phaseBranchSigns z w)

/-- Real-coordinate specialization to actual triangle traces. -/
noncomputable def complexPhaseBranchAccepts (z w : ℂ) : Bool :=
  phaseBranchAccepts (z.re, z.im) (w.re, w.im)

/-- Rational evaluation agrees exactly with evaluation on the corresponding complex inputs. -/
theorem complexPhaseBranchAccepts_rat (z w : ℚ × ℚ) :
    complexPhaseBranchAccepts ⟨z.1, z.2⟩ ⟨w.1, w.2⟩ = phaseBranchAccepts z w := by
  apply Bool.eq_iff_iff.mpr
  simp only [complexPhaseBranchAccepts, phaseBranchAccepts, decide_eq_true_eq, phaseBranchSigns,
    ← Rat.cast_mul, ← Rat.cast_add, ← Rat.cast_zero (α := ℝ), ne_eq, Rat.cast_inj, Rat.cast_lt,
    Rat.cast_le]

private theorem phase_factor_ne_zero {z : ℂ} (h : z.im ≠ 0 ∨ 0 < z.re) : z ≠ 0 := by
  intro hz
  simp [hz] at h

/-- Both factors in an accepted pair are nonzero. -/
theorem phaseBranch_factors_ne_zero {z w : ℂ} (h : complexPhaseBranchAccepts z w = true) :
    z ≠ 0 ∧ w ≠ 0 := by
  have hSigns : phaseBranchSigns (z.re, z.im) (w.re, w.im) := of_decide_eq_true h
  exact ⟨phase_factor_ne_zero hSigns.1, phase_factor_ne_zero hSigns.2.1⟩

private theorem arg_nonpos_of_im_nonpos {z : ℂ}
    (h : z.im ≠ 0 ∨ 0 < z.re) (him : z.im ≤ 0) : z.arg ≤ 0 := by
  rcases lt_or_eq_of_le him with hn | h0
  · exact (Complex.arg_neg_iff.mpr hn).le
  · exact (Complex.arg_eq_zero_iff.mpr ⟨(h.resolve_left (fun hn => hn h0)).le, h0⟩).le

private theorem sin_arg_sum (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    Real.sin (z.arg + w.arg) = (z * w).im / ‖z * w‖ := by
  rw [← Real.Angle.sin_coe, Real.Angle.coe_add, ← Complex.arg_mul_coe_angle hz hw,
    Real.Angle.sin_coe, Complex.sin_arg]

private theorem arg_sum_mem_of_upper {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) (hm : 0 ≤ (z * w).im) :
    z.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
  have hzpi : z.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi z) (fun h => hz.ne' (Complex.arg_eq_pi_iff.mp h).2)
  have hwpi : w.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi w) (fun h => hw.ne' (Complex.arg_eq_pi_iff.mp h).2)
  refine ⟨?_, le_of_not_gt ?_⟩
  · linarith only [Real.pi_pos, Complex.arg_nonneg_iff.mpr hz.le,
      Complex.arg_nonneg_iff.mpr hw.le]
  · intro h
    have hs := Real.sin_pos_of_pos_of_lt_pi (x := z.arg + w.arg - Real.pi)
      (by linarith only [h]) (by linarith only [hzpi, hwpi])
    rw [Real.sin_sub_pi, sin_arg_sum z w (phase_factor_ne_zero (Or.inl hz.ne'))
      (phase_factor_ne_zero (Or.inl hw.ne'))] at hs
    exact (not_lt_of_ge (div_nonneg hm (norm_nonneg _))) (neg_pos.mp hs)

private theorem arg_sum_mem_of_lower {z w : ℂ}
    (hz : z.im < 0) (hw : w.im < 0) (hm : (z * w).im < 0) :
    z.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
  have hzarg := Complex.arg_neg_iff.mpr hz
  have hwarg := Complex.arg_neg_iff.mpr hw
  have hzn := phase_factor_ne_zero (Or.inl hz.ne)
  have hwn := phase_factor_ne_zero (Or.inl hw.ne)
  refine ⟨lt_of_not_ge ?_, by linarith only [Real.pi_pos, hzarg, hwarg]⟩
  intro h
  have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := z.arg + w.arg + Real.pi)
    (by linarith only [h]) (by linarith only [Complex.neg_pi_lt_arg z, Complex.neg_pi_lt_arg w])
  rw [Real.sin_add_pi, sin_arg_sum z w hzn hwn] at hs
  exact (not_le_of_gt (neg_pos.mpr (div_neg_of_neg_of_pos hm (norm_pos_iff.mpr
    (mul_ne_zero hzn hwn))))) hs

/-- Acceptance puts the sum of arguments in the asymmetric principal interval. -/
theorem argSum_mem_Ioc_of_phaseBranchAccepts {z w : ℂ}
    (h : complexPhaseBranchAccepts z w = true) : z.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
  have hSigns : phaseBranchSigns (z.re, z.im) (w.re, w.im) := of_decide_eq_true h
  obtain ⟨hz, hw, hzw | hwz | hu | hl⟩ := hSigns
  · exact ⟨lt_of_lt_of_le (Complex.neg_pi_lt_arg z)
      (le_add_of_nonneg_right (Complex.arg_nonneg_iff.mpr hzw.2)),
      (add_le_of_nonpos_left (arg_nonpos_of_im_nonpos hz hzw.1)).trans (Complex.arg_le_pi w)⟩
  · exact ⟨lt_of_lt_of_le (Complex.neg_pi_lt_arg w)
      (le_add_of_nonneg_left (Complex.arg_nonneg_iff.mpr hwz.1)),
      (add_le_of_nonpos_right (arg_nonpos_of_im_nonpos hw hwz.2)).trans (Complex.arg_le_pi z)⟩
  · exact arg_sum_mem_of_upper hu.1 hu.2.1 (by simpa only [Complex.mul_im] using hu.2.2)
  · exact arg_sum_mem_of_lower hl.1 hl.2.1 (by simpa only [Complex.mul_im] using hl.2.2)

/-- An accepted product argument equals the unwrapped sum of the two arguments. -/
theorem arg_mul_eq_add_of_phaseBranchAccepts {z w : ℂ}
    (h : complexPhaseBranchAccepts z w = true) : (z * w).arg = z.arg + w.arg :=
  Complex.arg_mul (phaseBranch_factors_ne_zero h).1 (phaseBranch_factors_ne_zero h).2
    (argSum_mem_Ioc_of_phaseBranchAccepts h)

/-- The trace following the ordered triangle boundary. -/
noncomputable def sphereTriangleTrace (a b c : Fin 3 → ℝ) : ℂ :=
  (sphereProjector a * sphereProjector b * sphereProjector c).trace

/-- The trace following the ordered square boundary. -/
noncomputable def spherePlaquetteTrace (a b c d : Fin 3 → ℝ) : ℂ :=
  (sphereProjector a * sphereProjector b * sphereProjector c * sphereProjector d).trace

/-- Acceptance and the shared-diagonal factor force the square trace to be nonzero. -/
theorem spherePlaquetteTrace_ne_zero_of_phaseBranchAccepts {a b c d : Fin 3 → ℝ}
    (ha : dNormSq a = 1) (hb : dNormSq b = 1) (hc : dNormSq c = 1) (hd : dNormSq d = 1)
    (h : complexPhaseBranchAccepts (sphereTriangleTrace a b c) (sphereTriangleTrace a c d) = true) :
    spherePlaquetteTrace a b c d ≠ 0 := by
  intro h0
  obtain ⟨h1, h2⟩ := phaseBranch_factors_ne_zero h
  have hfactor := trace_sphereProjector_triangles_mul ha hb hc hd
  change sphereTriangleTrace a b c * sphereTriangleTrace a c d =
    (sphereProjector a * sphereProjector c).trace * spherePlaquetteTrace a b c d at hfactor
  rw [h0, mul_zero] at hfactor
  exact mul_ne_zero h1 h2 hfactor

/-- An admitted triangulation has the sum of the two principal triangle phases as
its principal square phase. Positivity at the shared-diagonal endpoints suffices
for the hemisphere input. -/
theorem arg_spherePlaquetteTrace_eq_sum_of_phaseBranchAccepts {u a b c d : Fin 3 → ℝ}
    (ha : dNormSq a = 1) (hb : dNormSq b = 1) (hc : dNormSq c = 1) (hd : dNormSq d = 1)
    (hua : 0 < u ⬝ᵥ a) (huc : 0 < u ⬝ᵥ c)
    (h : complexPhaseBranchAccepts (sphereTriangleTrace a b c) (sphereTriangleTrace a c d) = true) :
    (spherePlaquetteTrace a b c d).arg =
      (sphereTriangleTrace a b c).arg + (sphereTriangleTrace a c d).arg :=
  (arg_trace_sphereProjector_triangles_mul ha hb hc hd hua huc).symm.trans
    (arg_mul_eq_add_of_phaseBranchAccepts h)

section Controls

-- The rational evaluator admits the positive branch endpoint.
example : phaseBranchAccepts ((0, 1) : ℚ × ℚ) (0, 1) = true := by
  norm_num [phaseBranchAccepts, phaseBranchSigns]

-- The same zero product-imaginary test would be unsound at the negative endpoint.
example : phaseBranchAccepts ((0, -1) : ℚ × ℚ) (0, -1) = false := by
  norm_num [phaseBranchAccepts, phaseBranchSigns]

example : phaseBranchAccepts ((-1, 1) : ℚ × ℚ) (-1, 1) = false := by
  norm_num [phaseBranchAccepts, phaseBranchSigns]

example : phaseBranchAccepts ((-1, -1) : ℚ × ℚ) (-1, -1) = false := by
  norm_num [phaseBranchAccepts, phaseBranchSigns]

example : phaseBranchAccepts ((1, -1) : ℚ × ℚ) (2, -1) = true := by
  norm_num [phaseBranchAccepts, phaseBranchSigns]

example : phaseBranchAccepts ((-1, 2) : ℚ × ℚ) (-2, -1) = true := by
  norm_num [phaseBranchAccepts, phaseBranchSigns]

example : phaseBranchAccepts ((1, 0) : ℚ × ℚ) (-1, 2) = true := by
  norm_num [phaseBranchAccepts, phaseBranchSigns]

example : phaseBranchAccepts ((-1, 0) : ℚ × ℚ) (-2, -1) = false := by
  norm_num [phaseBranchAccepts, phaseBranchSigns]

example : phaseBranchAccepts ((0, 0) : ℚ × ℚ) (1, 0) = false := by
  norm_num [phaseBranchAccepts, phaseBranchSigns]

-- Replay the accepted endpoint through the complex principal-phase theorem.
example : (I * I).arg = Real.pi := by
  have hr : phaseBranchAccepts ((0, 1) : ℚ × ℚ) (0, 1) = true := by
    norm_num [phaseBranchAccepts, phaseBranchSigns]
  have h := (complexPhaseBranchAccepts_rat (0, 1) (0, 1)).trans hr
  have hI : (⟨((0 : ℚ) : ℝ), ((1 : ℚ) : ℝ)⟩ : ℂ) = I := by apply Complex.ext <;> norm_num
  change complexPhaseBranchAccepts ⟨((0 : ℚ) : ℝ), ((1 : ℚ) : ℝ)⟩
    ⟨((0 : ℚ) : ℝ), ((1 : ℚ) : ℝ)⟩ = true at h
  rw [hI] at h
  rw [arg_mul_eq_add_of_phaseBranchAccepts h, Complex.arg_I]
  ring

example : (-I).arg + (-I).arg ∉ Set.Ioc (-Real.pi) Real.pi := by
  rw [Complex.arg_neg_I]
  intro h
  have hlt := h.1
  linarith only [hlt]

private noncomputable def sampleA : Fin 3 → ℝ := ![0, 0, 1]
private noncomputable def sampleB : Fin 3 → ℝ := ![1, 0, 0]
private noncomputable def sampleC : Fin 3 → ℝ := ![0, 1, 0]
private noncomputable def sampleD : Fin 3 → ℝ := ![3 / 5, 0, 4 / 5]

private theorem sampleTrace₁ :
    sphereTriangleTrace sampleA sampleB sampleC = ⟨((1 / 4 : ℚ) : ℝ), ((1 / 4 : ℚ) : ℝ)⟩ := by
  unfold sphereTriangleTrace
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  rw [four_mul_trace_sphereProjector_triangle]
  apply Complex.ext <;>
    norm_num [vanVleckNumber, sampleA, sampleB, sampleC, dotProduct, Fin.sum_univ_three,
      cross_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.mul_re,
      Complex.mul_im]

private theorem sampleTrace₂ :
    sphereTriangleTrace sampleA sampleC sampleD = ⟨((9 / 20 : ℚ) : ℝ), ((-3 / 20 : ℚ) : ℝ)⟩ := by
  unfold sphereTriangleTrace
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  rw [four_mul_trace_sphereProjector_triangle]
  apply Complex.ext <;>
    norm_num [vanVleckNumber, sampleA, sampleC, sampleD, dotProduct, Fin.sum_univ_three,
      cross_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.mul_re,
      Complex.mul_im]

-- A nonconstant four-point control exercises the rational-to-projector phase bridge.
example : (spherePlaquetteTrace sampleA sampleB sampleC sampleD).arg =
    (sphereTriangleTrace sampleA sampleB sampleC).arg +
      (sphereTriangleTrace sampleA sampleC sampleD).arg := by
  apply arg_spherePlaquetteTrace_eq_sum_of_phaseBranchAccepts (u := ![1, 1, 1])
  · norm_num [dNormSq, sampleA, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · norm_num [dNormSq, sampleB, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · norm_num [dNormSq, sampleC, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · norm_num [dNormSq, sampleD, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · norm_num [dotProduct, Fin.sum_univ_three, sampleA, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · norm_num [dotProduct, Fin.sum_univ_three, sampleC, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · have h := complexPhaseBranchAccepts_rat (1 / 4, 1 / 4) (9 / 20, -3 / 20)
    rw [sampleTrace₁, sampleTrace₂, h]
    norm_num [phaseBranchAccepts, phaseBranchSigns]

end Controls

end SKEFTHawking.TopologicalBand
