import SKEFTHawking.TopologicalBand.FHSSphericalArea
import SKEFTHawking.TopologicalBand.HaldaneDirectedPhase
import SKEFTHawking.TopologicalBand.HaldaneMeshCover

/-!
# Phase windows for the periodic sampled Haldane band

Closed-cell admission supplies a gapped lower-band frame on the periodic grid.
Exact field periodicity identifies unwrapped chart corners with the corresponding
torus samples. Two directed triangle receipts then enclose each plaquette phase.
The summed rational endpoints bound the actual finite FHS phase sum and can
select its lattice Chern integer.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix SKEFTHawking.GrapheneBand SKEFTHawking.Topological

noncomputable section

/-- Rational coefficient of π at an unwrapped grid vertex. -/
def haldaneVertexPhase (n i : ℕ) : ℚ := 2 * (i : ℚ) / (n : ℚ)

/-- Momentum coordinates before reducing the grid indices modulo the mesh size. -/
def haldaneChartVertex (n i j : ℕ) : ℝ × ℝ :=
  haldaneChartCenter (haldaneVertexPhase n i) (haldaneVertexPhase n j)

private theorem corner_phase_distance {n : ℕ} (hn : 0 < n) (i : Fin n) (e : Fin 2) :
    |((haldaneVertexPhase n (i.val + e.val) : ℚ) : ℝ) * Real.pi -
      ((haldaneMeshPhase i : ℚ) : ℝ) * Real.pi| = Real.pi / (n : ℝ) := by
  have hnr : 0 < (n : ℝ) := by positivity
  have hp : 0 ≤ Real.pi / (n : ℝ) := by positivity
  by_cases he : e.val = 0
  · rw [he, add_zero]
    rw [show ((haldaneVertexPhase n i.val : ℚ) : ℝ) * Real.pi -
        ((haldaneMeshPhase i : ℚ) : ℝ) * Real.pi = -(Real.pi / (n : ℝ)) from by
      unfold haldaneVertexPhase haldaneMeshPhase
      push_cast
      field_simp [hnr.ne']
      ring, abs_neg, abs_of_nonneg hp]
  · have he' : e.val = 1 := by omega
    rw [he']
    rw [show ((haldaneVertexPhase n (i.val + 1) : ℚ) : ℝ) * Real.pi -
        ((haldaneMeshPhase i : ℚ) : ℝ) * Real.pi = Real.pi / (n : ℝ) from by
      unfold haldaneVertexPhase haldaneMeshPhase
      push_cast
      field_simp [hnr.ne']
      ring, abs_of_nonneg hp]

theorem haldaneChartVertex_mem_meshCell {n : ℕ} (hn : 0 < n)
    (i j : Fin n) (e f : Fin 2) :
    haldaneChartVertex n (i.val + e.val) (j.val + f.val) ∈ haldaneMeshCell i j := by
  have hpi : Real.pi / (n : ℝ) ≤ (haldaneMeshRadius n : ℝ) := by
    unfold haldaneMeshRadius
    push_cast
    exact div_le_div_of_nonneg_right pi_lt_haldanePiUpper.le (by positivity)
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp ((corner_phase_distance hn i e).le.trans hpi)
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp ((corner_phase_distance hn j f).le.trans hpi)
  simp only [haldaneMeshCell, hemisphereCell, Set.mem_prod, Set.mem_Icc,
    haldaneChartVertex, haldaneChartCenter]
  exact ⟨⟨by linarith only [hx₁], by linarith only [hx₂]⟩,
    ⟨by linarith only [hy₁], by linarith only [hy₂]⟩⟩

private theorem occupied_axis_pos {u d : Fin 3 → ℝ} (h : 0 < u ⬝ᵥ d) :
    0 < (-u) ⬝ᵥ occupiedBlochVector d := by
  have hd : d ≠ 0 := by
    intro h0
    simp [h0] at h
  have hnorm := blochPauli_gap_pos d hd
  rw [occupiedBlochVector, dotProduct_smul, neg_dotProduct, smul_eq_mul, neg_mul_neg]
  exact mul_pos (inv_pos.mpr hnorm) h

/-- An admitted mesh cell puts all four occupied corners in the same open hemisphere. -/
theorem haldaneMesh_occupied_corners_in_hemisphere {n : ℕ} (hn : 0 < n)
    (i j : Fin n) (m : ℚ) (receipt : HaldaneCellTrig) (axis : Fin 3 → ℚ)
    (h : receipt.admits (haldaneMeshPhase i) (haldaneMeshPhase j) m
      (haldaneMeshRadius n) axis = true) (e f : Fin 2) :
    0 < (-realAxis axis) ⬝ᵥ occupiedBlochVector
      (haldaneD 1 1 (Real.pi / 2) m (haldaneChartVertex n (i.val + e.val) (j.val + f.val))) := by
  apply occupied_axis_pos
  exact HaldaneCellTrig.cellDirection_pos h (haldaneChartVertex_mem_meshCell hn i j e f)

/-- The analytic field sampled on the finite periodic torus. -/
def haldaneTorusField (n : ℕ) (m : ℚ) (k : Torus n n) : Fin 3 → ℝ :=
  haldaneD 1 1 (Real.pi / 2) m (haldaneChartVertex n k.1.val k.2.val)

private theorem chartVertex_wrapped_coordinate {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ((haldaneVertexPhase n i : ℚ) : ℝ) * Real.pi =
      ((haldaneVertexPhase n (i % n) : ℚ) : ℝ) * Real.pi + ((i / n : ℕ) : ℝ) * (2 * Real.pi) := by
  have hnr : 0 < (n : ℝ) := by positivity
  have hi : ((i % n : ℕ) : ℝ) + (n : ℝ) * ((i / n : ℕ) : ℝ) = (i : ℝ) := by
    exact_mod_cast Nat.mod_add_div i n
  simp only [haldaneVertexPhase, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  rw [← hi]
  field_simp [hnr.ne']

theorem haldaneTorusField_natCast {n : ℕ} [NeZero n] (m : ℚ) (i j : ℕ) :
    haldaneTorusField n m ((i : ZMod n), (j : ZMod n)) =
      haldaneD 1 1 (Real.pi / 2) m (haldaneChartVertex n i j) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  unfold haldaneTorusField
  simp only [ZMod.val_natCast]
  have hperiod := haldaneD_add_periods (m : ℝ) (haldaneChartVertex n (i % n) (j % n))
    (i / n : ℕ) (j / n : ℕ)
  simp only [haldaneChartVertex, haldaneChartCenter, Int.cast_natCast] at hperiod ⊢
  rw [chartVertex_wrapped_coordinate hn i, chartVertex_wrapped_coordinate hn j, hperiod]

private theorem haldaneTorusField_at_offset {n : ℕ} [NeZero n]
    (m : ℚ) (k : Torus n n) (e f : Fin 2) :
    haldaneTorusField n m (k + ((e.val : ZMod n), (f.val : ZMod n))) =
      haldaneD 1 1 (Real.pi / 2) m (haldaneChartVertex n (k.1.val + e.val) (k.2.val + f.val)) := by
  calc
    _ = haldaneTorusField n m (((k.1.val + e.val : ℕ) : ZMod n),
        ((k.2.val + f.val : ℕ) : ZMod n)) := by
      rcases k with ⟨x, y⟩
      simp only [Nat.cast_add, ZMod.natCast_zmod_val, Prod.mk_add_mk]
    _ = _ := haldaneTorusField_natCast m _ _

/-- A mesh receipt for a periodic plaquette gives one occupied hemisphere at
its four corners, including plaquettes crossing a periodic boundary. -/
theorem haldaneTorusCell_commonHemisphere {n : ℕ} [NeZero n] {m : ℚ}
    {receipts : Fin n → Fin n → HaldaneCellTrig} {axis : Fin n → Fin n → Fin 3 → ℚ}
    (h : ∀ i j, (receipts i j).admits (haldaneMeshPhase i) (haldaneMeshPhase j)
      m (haldaneMeshRadius n) (axis i j) = true) (k : Torus n n) :
    let v := occupiedBlochVector ∘ haldaneTorusField n m
    ∃ u, 0 < u ⬝ᵥ v k ∧ 0 < u ⬝ᵥ v (shift n n 0 k) ∧
      0 < u ⬝ᵥ v (shift n n 1 (shift n n 0 k)) ∧ 0 < u ⬝ᵥ v (shift n n 1 k) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let i : Fin n := ⟨k.1.val, ZMod.val_lt k.1⟩
  let j : Fin n := ⟨k.2.val, ZMod.val_lt k.2⟩
  let u := -realAxis (axis i j)
  have hcorner (e f : Fin 2) :
      0 < u ⬝ᵥ occupiedBlochVector
        (haldaneTorusField n m (k + ((e.val : ZMod n), (f.val : ZMod n)))) := by
    rw [haldaneTorusField_at_offset]
    exact haldaneMesh_occupied_corners_in_hemisphere hn i j m (receipts i j) (axis i j) (h i j) e f
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · have hzero : k + ((0 : ZMod n), (0 : ZMod n)) = k := by
      rcases k with ⟨x, y⟩
      simp [Prod.mk_add_mk]
    simpa [hzero] using hcorner 0 0
  · simpa [shiftVec] using hcorner 1 0
  · simpa [shiftVec, add_assoc, Prod.mk_add_mk] using hcorner 1 1
  · simpa [shiftVec] using hcorner 0 1

/-- Complete cell admission supplies a genuine gapped sampled lower-band frame. -/
theorem exists_haldaneFrame_of_mesh_receipts {n : ℕ} [NeZero n] {m : ℚ}
    {receipts : Fin n → Fin n → HaldaneCellTrig} {axis : Fin n → Fin n → Fin 3 → ℚ}
    (h : ∀ i j, (receipts i j).admits (haldaneMeshPhase i) (haldaneMeshPhase j)
      m (haldaneMeshRadius n) (axis i j) = true) :
    ∃ F : BlochLowerBandFrame n n, F.dField = haldaneTorusField n m := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hgap (k : Torus n n) : haldaneTorusField n m k ≠ 0 := by
    intro hzero
    have hpos := haldane_gap_pos_of_mesh_receipts hn h (haldaneChartVertex n k.1.val k.2.val)
    change 0 < Real.sqrt (dNormSq (haldaneTorusField n m k)) at hpos
    simp [hzero, dNormSq] at hpos
  apply exists_frame_of_projector_overlaps _ hgap
  intro μ k
  obtain ⟨u, hA, hB, _, hD⟩ := haldaneTorusCell_commonHemisphere h k
  have hK : 0 < u ⬝ᵥ occupiedBlochVector (haldaneTorusField n m k) := hA
  have hK' : 0 < u ⬝ᵥ occupiedBlochVector (haldaneTorusField n m (shift n n μ k)) := by
    have hmu : μ = 0 ∨ μ = 1 := by omega
    rcases hmu with rfl | rfl
    · exact hB
    · exact hD
  have hp := sphereProjector_diagonal_pos (dNormSq_occupiedBlochVector (hgap k))
    (dNormSq_occupiedBlochVector (hgap (shift n n μ k))) hK hK'
  rw [← sphereProjector_occupiedBlochVector, ← sphereProjector_occupiedBlochVector,
    trace_sphereProjector_pair, Complex.ofReal_re]
  exact hp

/-- The two directed triangle phase receipts enclose the actual plaquette phase
of a sampled lower-band frame, including the principal branch. -/
theorem haldanePlaquetteArg_bounds {N₁ N₂ : ℕ} (F : BlochLowerBandFrame N₁ N₂)
    (k : Torus N₁ N₂) {m R₁ R₂ : ℚ} {a b c d : HaldaneVertexReceipt}
    {u : Fin 3 → ℝ} {p q : HaldaneDirectedPhase}
    (ha : F.dField k = a.actual m)
    (hb : F.dField (shift N₁ N₂ 0 k) = b.actual m)
    (hc : F.dField (shift N₁ N₂ 1 (shift N₁ N₂ 0 k)) = c.actual m)
    (hd : F.dField (shift N₁ N₂ 1 k) = d.actual m)
    (hua : 0 < u ⬝ᵥ occupiedBlochVector (a.actual m))
    (huc : 0 < u ⬝ᵥ occupiedBlochVector (c.actual m))
    (hp : checkHaldaneTrianglePhase m R₁ a b c p = true)
    (hq : checkHaldaneTrianglePhase m R₂ a c d q = true) :
    (p.phaseLower : ℝ) + q.phaseLower ≤
      plaquetteArg N₁ N₂ (linkOfFrame F.toAdmissibleBandFrame) k ∧
      plaquetteArg N₁ N₂ (linkOfFrame F.toAdmissibleBandFrame) k ≤
        (p.phaseUpper : ℝ) + q.phaseUpper := by
  have proj (s : Torus N₁ N₂) : spinorProjector (F.state s) =
      sphereProjector (occupiedBlochVector (F.dField s)) :=
    (spinorProjector_lowerBandFrame F s).trans (sphereProjector_occupiedBlochVector _).symm
  have hgA : a.actual m ≠ 0 := ha ▸ F.gapped k
  have hgB : b.actual m ≠ 0 := hb ▸ F.gapped (shift N₁ N₂ 0 k)
  have hgC : c.actual m ≠ 0 := hc ▸ F.gapped (shift N₁ N₂ 1 (shift N₁ N₂ 0 k))
  have hgD : d.actual m ≠ 0 := hd ▸ F.gapped (shift N₁ N₂ 1 k)
  have hbranch := occupiedTriangles_accepts_of_cleared_re_pos hgA hgB hgC hgD
    (checkHaldaneTrianglePhase_real_positive hp) (checkHaldaneTrianglePhase_real_positive hq)
  have hsum := plaquetteArg_linkOfFrame_eq_triangle_sum F.toAdmissibleBandFrame k
    (ha ▸ proj k) (hb ▸ proj (shift N₁ N₂ 0 k)) (hc ▸ proj (shift N₁ N₂ 1 (shift N₁ N₂ 0 k)))
    (hd ▸ proj (shift N₁ N₂ 1 k))
    (dNormSq_occupiedBlochVector hgA) (dNormSq_occupiedBlochVector hgB)
    (dNormSq_occupiedBlochVector hgC) (dNormSq_occupiedBlochVector hgD) hua huc hbranch
  rw [hsum]
  have hP := checkHaldaneTrianglePhase_sound hp
  have hQ := checkHaldaneTrianglePhase_sound hq
  rw [arg_occupiedTriangleNumerator_eq_arg_blochProjTrace hgA hgB hgC] at hP
  rw [arg_occupiedTriangleNumerator_eq_arg_blochProjTrace hgA hgC hgD] at hQ
  simp only [sphereTriangleTrace, sphereProjector_occupiedBlochVector]
  exact ⟨add_le_add hP.1 hQ.1, add_le_add hP.2 hQ.2⟩

private def valFin {n : ℕ} [NeZero n] (i : ZMod n) : Fin n :=
  ⟨i.val, ZMod.val_lt i⟩

/-- Sum the directed phase endpoints in the exact order of the sampled plaquettes. -/
def haldaneTorusPhaseLower {n : ℕ} [NeZero n]
    (p q : Fin n → Fin n → HaldaneDirectedPhase) : ℚ :=
  ∑ k : Torus n n, ((p (valFin k.1) (valFin k.2)).phaseLower +
    (q (valFin k.1) (valFin k.2)).phaseLower)

def haldaneTorusPhaseUpper {n : ℕ} [NeZero n]
    (p q : Fin n → Fin n → HaldaneDirectedPhase) : ℚ :=
  ∑ k : Torus n n, ((p (valFin k.1) (valFin k.2)).phaseUpper +
    (q (valFin k.1) (valFin k.2)).phaseUpper)

/-- Verified center and triangle receipts enclose the total phase of a genuine
sampled Haldane lower band. Unwrapped chart vertices at `2π` are identified
with the zero vertex only through exact field periodicity. -/
theorem exists_haldaneFrame_of_phase_windows {n : ℕ} [NeZero n] {m : ℚ}
    {centers : Fin n → Fin n → HaldaneCellTrig} {axis : Fin n → Fin n → Fin 3 → ℚ}
    (hcenter : ∀ i j, (centers i j).admits (haldaneMeshPhase i) (haldaneMeshPhase j)
      m (haldaneMeshRadius n) (axis i j) = true)
    (vertices : ℕ → ℕ → HaldaneVertexReceipt)
    (hvertex : ∀ i j, i ≤ n → j ≤ n →
      (vertices i j).phaseX = haldaneVertexPhase n i ∧
        (vertices i j).phaseY = haldaneVertexPhase n j)
    (R₁ R₂ : Fin n → Fin n → ℚ) (p q : Fin n → Fin n → HaldaneDirectedPhase)
    (hp : ∀ i j : Fin n, checkHaldaneTrianglePhase m (R₁ i j)
      (vertices i.val j.val) (vertices (i.val + 1) j.val)
      (vertices (i.val + 1) (j.val + 1)) (p i j) = true)
    (hq : ∀ i j : Fin n, checkHaldaneTrianglePhase m (R₂ i j)
      (vertices i.val j.val) (vertices (i.val + 1) (j.val + 1))
      (vertices i.val (j.val + 1)) (q i j) = true) :
    ∃ F : BlochLowerBandFrame n n, F.dField = haldaneTorusField n m ∧
      (haldaneTorusPhaseLower p q : ℝ) ≤
        (∑ k, plaquetteArg n n (linkOfFrame F.toAdmissibleBandFrame) k) ∧
      (∑ k, plaquetteArg n n (linkOfFrame F.toAdmissibleBandFrame) k) ≤
        (haldaneTorusPhaseUpper p q : ℝ) := by
  obtain ⟨F, hF⟩ := exists_haldaneFrame_of_mesh_receipts hcenter
  have localBounds (k : Torus n n) :
      let i := valFin k.1
      let j := valFin k.2
      ((p i j).phaseLower : ℝ) + (q i j).phaseLower ≤
        plaquetteArg n n (linkOfFrame F.toAdmissibleBandFrame) k ∧
      plaquetteArg n n (linkOfFrame F.toAdmissibleBandFrame) k ≤
        ((p i j).phaseUpper : ℝ) + (q i j).phaseUpper := by
    let i := valFin k.1
    let j := valFin k.2
    have hcorner (e f : Fin 2) :
        F.dField (k + ((e.val : ZMod n), (f.val : ZMod n))) =
          (vertices (i.val + e.val) (j.val + f.val)).actual m := by
      have hi : i.val + e.val ≤ n := by have := i.isLt; have := e.isLt; omega
      have hj : j.val + f.val ≤ n := by have := j.isLt; have := f.isLt; omega
      obtain ⟨hx, hy⟩ := hvertex _ _ hi hj
      simp only [HaldaneVertexReceipt.actual, hx, hy, hF]
      exact haldaneTorusField_at_offset m k e f
    have hzero : k + ((0 : ZMod n), (0 : ZMod n)) = k := by
      rcases k with ⟨x, y⟩
      simp [Prod.mk_add_mk]
    have ha : F.dField k = (vertices i.val j.val).actual m := by
      simpa [hzero] using hcorner 0 0
    have hb : F.dField (shift n n 0 k) = (vertices (i.val + 1) j.val).actual m := by
      simpa [shiftVec] using hcorner 1 0
    have hc : F.dField (shift n n 1 (shift n n 0 k)) =
        (vertices (i.val + 1) (j.val + 1)).actual m := by
      simpa [shiftVec, add_assoc, Prod.mk_add_mk] using hcorner 1 1
    have hd : F.dField (shift n n 1 k) = (vertices i.val (j.val + 1)).actual m := by
      simpa [shiftVec] using hcorner 0 1
    obtain ⟨u, hUa, _, hUc, _⟩ := haldaneTorusCell_commonHemisphere hcenter k
    have hua : 0 < u ⬝ᵥ occupiedBlochVector ((vertices i.val j.val).actual m) := by
      rw [← ha, hF]
      exact hUa
    have huc : 0 < u ⬝ᵥ occupiedBlochVector ((vertices (i.val + 1) (j.val + 1)).actual m) := by
      rw [← hc, hF]
      exact hUc
    exact haldanePlaquetteArg_bounds F k ha hb hc hd hua huc (hp i j) (hq i j)
  refine ⟨F, hF, ?_, ?_⟩
  · push_cast [haldaneTorusPhaseLower]
    exact Finset.sum_le_sum (fun k _ => (localBounds k).1)
  · push_cast [haldaneTorusPhaseUpper]
    exact Finset.sum_le_sum (fun k _ => (localBounds k).2)

/-- A phase sum in this rational window forces the lattice integer to be minus one. -/
theorem blochLatticeChern_eq_neg_one_of_phase_window {N₁ N₂ n : ℕ}
    [NeZero N₁] [NeZero N₂] (F : AdmissibleBandFrame N₁ N₂ n)
    (hlo : -9 < ∑ k, plaquetteArg N₁ N₂ (linkOfFrame F) k)
    (hhi : (∑ k, plaquetteArg N₁ N₂ (linkOfFrame F) k) < -3) :
    blochLatticeChern F = -1 := by
  rw [blochLatticeChern_integrality] at hlo hhi
  have hp : 3 < Real.pi := by linarith only [Real.pi_gt_d20]
  have hIntLo : -1 ≤ blochLatticeChern F := by
    by_contra! h
    have hz : (blochLatticeChern F : ℝ) ≤ -2 := by
      exact_mod_cast (show blochLatticeChern F ≤ -2 by omega)
    have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * Real.pi by positivity)
    linarith only [hlo, hh, hp]
  have hIntHi : blochLatticeChern F ≤ -1 := by
    by_contra! h
    have hz : (0 : ℝ) ≤ (blochLatticeChern F : ℝ) := by
      exact_mod_cast (show 0 ≤ blochLatticeChern F by omega)
    have hh : 0 ≤ 2 * Real.pi * (blochLatticeChern F : ℝ) := by positivity
    linarith only [hhi, hh]
  omega

/-- The phase sum cannot reach the first nonzero lattice multiple inside this window. -/
theorem blochLatticeChern_eq_zero_of_phase_window {N₁ N₂ n : ℕ}
    [NeZero N₁] [NeZero N₂] (F : AdmissibleBandFrame N₁ N₂ n)
    (hlo : -3 < ∑ k, plaquetteArg N₁ N₂ (linkOfFrame F) k)
    (hhi : (∑ k, plaquetteArg N₁ N₂ (linkOfFrame F) k) < 3) :
    blochLatticeChern F = 0 := by
  rw [blochLatticeChern_integrality] at hlo hhi
  have hp : 3 < Real.pi := by linarith only [Real.pi_gt_d20]
  have hIntLo : 0 ≤ blochLatticeChern F := by
    by_contra! h
    have hz : (blochLatticeChern F : ℝ) ≤ -1 := by
      exact_mod_cast (show blochLatticeChern F ≤ -1 by omega)
    have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * Real.pi by positivity)
    linarith only [hlo, hh, hp]
  have hIntHi : blochLatticeChern F ≤ 0 := by
    by_contra! h
    have hz : (1 : ℝ) ≤ (blochLatticeChern F : ℝ) := by
      exact_mod_cast (show 1 ≤ blochLatticeChern F by omega)
    have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * Real.pi by positivity)
    linarith only [hhi, hh, hp]
  omega

-- The upper-right chart endpoint wraps to the zero torus sample in both coordinates.
example (m : ℚ) : haldaneTorusField 4 m (0, 0) =
    haldaneD 1 1 (Real.pi / 2) m (haldaneChartVertex 4 4 4) := by
  have hwrap : ((4 : ℕ) : ZMod 4) = 0 := by decide +kernel
  simpa only [hwrap] using (haldaneTorusField_natCast (n := 4) m 4 4)

end

end SKEFTHawking.TopologicalBand
