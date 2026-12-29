import SKEFTHawking.TopologicalBand.PlaquettePhaseBranch

/-!
# FHS plaquette phases from rank-one projector traces

For the actual overlap links of an admissible frame, the FHS plaquette traverses the
vertices in the order `k → k+ê₀ → k+ê₀+ê₁ → k+ê₁ → k`. Its two inverse links
become phases of the reversed overlaps. Thus its field strength is the principal
argument of the ordered four-projector trace.

The local Bloch phase certificate applies when the four spinor projectors coincide
with the four given unit Bloch projectors. The diagonal condition and the sign test
then give the sum of the two oriented triangle phases.
-/

namespace SKEFTHawking.TopologicalBand

open Complex Matrix SKEFTHawking.Topological

private theorem frameOverlap_reverse {n : ℕ} (u v : Fin n → ℂ) :
    frameOverlap v u = (starRingEnd ℂ) (frameOverlap u v) := by
  simp [frameOverlap, map_sum, map_mul, mul_comm]

private theorem frameOverlap_reverse_ne_zero {n : ℕ} {u v : Fin n → ℂ}
    (h : frameOverlap u v ≠ 0) : frameOverlap v u ≠ 0 := by
  intro hz
  exact h (by rw [frameOverlap_reverse v u, hz, map_zero])

private theorem phase_frameOverlap_reverse {n : ℕ} {u v : Fin n → ℂ}
    (h : frameOverlap u v ≠ 0) :
    phase (frameOverlap v u) = (phase (frameOverlap u v))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, ← phase_mul _ _ h (frameOverlap_reverse_ne_zero h),
    frameOverlap_reverse u v, Complex.mul_conj, phase,
    Complex.arg_ofReal_of_nonneg (Complex.normSq_nonneg _), Circle.exp_zero]

/-- Trace of the four spinor projectors of a frame in the counterclockwise
FHS orientation, starting at `k`. -/
noncomputable def framePlaquetteTrace {N₁ N₂ n : ℕ} (F : AdmissibleBandFrame N₁ N₂ n)
    (k : Torus N₁ N₂) : ℂ :=
  let east := shift N₁ N₂ 0 k
  let northeast := shift N₁ N₂ 1 east
  let north := shift N₁ N₂ 1 k
  (spinorProjector (F.state k) * spinorProjector (F.state east) *
    spinorProjector (F.state northeast) * spinorProjector (F.state north)).trace

/-- The normalized FHS plaquette product is the phase of the ordered projector trace. -/
theorem plaquette_linkOfFrame_eq_phase_trace {N₁ N₂ n : ℕ}
    (F : AdmissibleBandFrame N₁ N₂ n) (k : Torus N₁ N₂) :
    plaquette N₁ N₂ (linkOfFrame F) k = phase (framePlaquetteTrace F k) := by
  let a := F.state k
  let b := F.state (shift N₁ N₂ 0 k)
  let c := F.state (shift N₁ N₂ 1 (shift N₁ N₂ 0 k))
  let d := F.state (shift N₁ N₂ 1 k)
  have hab : frameOverlap a b ≠ 0 := F.overlap_ne 0 k
  have hbc : frameOverlap b c ≠ 0 := F.overlap_ne 1 (shift N₁ N₂ 0 k)
  have hdc : frameOverlap d c ≠ 0 := by
    simpa only [d, c, shift_comm N₁ N₂ 0 1 k] using F.overlap_ne 0 (shift N₁ N₂ 1 k)
  have had : frameOverlap a d ≠ 0 := F.overlap_ne 1 k
  have hcd := frameOverlap_reverse_ne_zero hdc
  have hda := frameOverlap_reverse_ne_zero had
  unfold plaquette linkOfFrame
  rw [shift_comm N₁ N₂ 0 1 k]
  change phase (frameOverlap a b) * phase (frameOverlap b c) *
    (phase (frameOverlap d c))⁻¹ * (phase (frameOverlap a d))⁻¹ =
    phase (spinorProjector a * spinorProjector b * spinorProjector c * spinorProjector d).trace
  rw [← phase_frameOverlap_reverse hdc, ← phase_frameOverlap_reverse had,
    trace_spinorProjector_boundary, phase_mul _ _ (mul_ne_zero (mul_ne_zero hab hbc) hcd) hda,
    phase_mul _ _ (mul_ne_zero hab hbc) hcd, phase_mul _ _ hab hbc]

/-- The actual FHS field strength equals the principal phase of the oriented trace. -/
theorem plaquetteArg_linkOfFrame_eq_arg_trace {N₁ N₂ n : ℕ}
    (F : AdmissibleBandFrame N₁ N₂ n) (k : Torus N₁ N₂) :
    plaquetteArg N₁ N₂ (linkOfFrame F) k = (framePlaquetteTrace F k).arg := by
  rw [plaquetteArg, plaquette_linkOfFrame_eq_phase_trace, phase]
  exact Circle.arg_exp (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)

/-- An FHS plaquette with an admitted projector phase certificate equals the
unwrapped sum of the triangle phases. State–projector correspondence is supplied
at the four corners, and hemisphere positivity is required at the diagonal endpoints. -/
theorem plaquetteArg_linkOfFrame_eq_triangle_sum {N₁ N₂ : ℕ}
    (F : AdmissibleBandFrame N₁ N₂ 2) (k : Torus N₁ N₂)
    {u a b c d : Fin 3 → ℝ}
    (hA : spinorProjector (F.state k) = sphereProjector a)
    (hB : spinorProjector (F.state (shift N₁ N₂ 0 k)) = sphereProjector b)
    (hC : spinorProjector (F.state (shift N₁ N₂ 1 (shift N₁ N₂ 0 k))) = sphereProjector c)
    (hD : spinorProjector (F.state (shift N₁ N₂ 1 k)) = sphereProjector d)
    (ha : dNormSq a = 1) (hb : dNormSq b = 1) (hc : dNormSq c = 1) (hd : dNormSq d = 1)
    (hua : 0 < u ⬝ᵥ a) (huc : 0 < u ⬝ᵥ c)
    (h : complexPhaseBranchAccepts (sphereTriangleTrace a b c) (sphereTriangleTrace a c d) = true) :
    plaquetteArg N₁ N₂ (linkOfFrame F) k =
      (sphereTriangleTrace a b c).arg + (sphereTriangleTrace a c d).arg := by
  rw [plaquetteArg_linkOfFrame_eq_arg_trace]
  simp only [framePlaquetteTrace, hA, hB, hC, hD]
  exact arg_spherePlaquetteTrace_eq_sum_of_phaseBranchAccepts ha hb hc hd hua huc h

section Controls

private noncomputable def testState (k : Torus 2 2) : Fin 2 → ℂ :=
  if k.1 = 0 then
    if k.2 = 0 then ![1, 0] else ![(4 / 5 : ℝ), (-3 / 5 : ℝ)]
  else
    if k.2 = 0 then ![(4 / 5 : ℝ), (3 / 5 : ℝ)] else ![(4 / 5 : ℝ), (3 / 5 : ℝ) * I]

private theorem zmodTwo_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private noncomputable def testFrame : AdmissibleBandFrame 2 2 2 where
  state := testState
  normalized := by
    rintro ⟨x, y⟩
    rcases zmodTwo_cases x with rfl | rfl <;> rcases zmodTwo_cases y with rfl | rfl <;>
      apply Complex.ext <;>
      norm_num [testState, frameOverlap, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, map_ofNat,
        Complex.div_re, Complex.div_im, Complex.normSq_apply]
  overlap_ne := by
    rintro μ ⟨x, y⟩ h
    have hμ : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    have hwrap : (1 : ZMod 2) + 1 = 0 := by decide
    have hz := congrArg Complex.re h
    rcases hμ μ with rfl | rfl <;> rcases zmodTwo_cases x with rfl | rfl <;>
      rcases zmodTwo_cases y with rfl | rfl <;>
      simp only [shift_apply, shiftVec, Prod.mk_add_mk, add_zero, zero_add, hwrap] at hz <;>
      norm_num [testState, frameOverlap, Fin.sum_univ_two,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.conj_re, Complex.conj_im,
        map_ofNat, Complex.div_re, Complex.div_im, Complex.normSq_apply] at hz

private theorem testTrace_im :
    (framePlaquetteTrace testFrame (0, 0)).im = 4608 / 15625 := by
  unfold framePlaquetteTrace
  rw [trace_spinorProjector_boundary]
  norm_num [testFrame, testState, shift_apply, shiftVec, frameOverlap, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, map_ofNat, Complex.div_re, Complex.div_im,
    Complex.normSq_apply]

-- The actual counterclockwise FHS phase has positive argument for this non-real trace.
example : 0 < plaquetteArg 2 2 (linkOfFrame testFrame) (0, 0) := by
  rw [plaquetteArg_linkOfFrame_eq_arg_trace]
  have him : 0 < (framePlaquetteTrace testFrame (0, 0)).im := by rw [testTrace_im]; norm_num
  exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
    (fun h => him.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)

-- On the two-by-two torus the neighboring base vertex reverses the four-vertex cycle.
example : plaquetteArg 2 2 (linkOfFrame testFrame) (1, 0) < 0 := by
  rw [plaquetteArg_linkOfFrame_eq_arg_trace, Complex.arg_neg_iff]
  have hwrap : (1 : ZMod 2) + 1 = 0 := by decide
  unfold framePlaquetteTrace
  rw [trace_spinorProjector_boundary]
  simp only [shift_apply, shiftVec, Prod.mk_add_mk, add_zero, zero_add, hwrap]
  norm_num [testFrame, testState, frameOverlap, Fin.sum_univ_two, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
    map_ofNat, Complex.div_re, Complex.div_im, Complex.normSq_apply]

end Controls

end SKEFTHawking.TopologicalBand
