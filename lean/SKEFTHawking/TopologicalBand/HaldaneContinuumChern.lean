import SKEFTHawking.TopologicalBand.HaldaneContinuumField
import SKEFTHawking.TopologicalBand.SphereHemisphereAreaHomotopy
import SKEFTHawking.TopologicalBand.SphereAreaTorusFlux
import SKEFTHawking.TopologicalBand.FHSSphericalArea
import SKEFTHawking.TopologicalBand.OccupiedPauliArea

/-!
# Exact continuum comparison for the admitted rank-one Haldane mesh

The geometric plaquette areas use the unwrapped analytic corners. Local
triangle homotopies reduce their differences from the analytic cell areas
to edge fluxes. Exact periodicity cancels those fluxes on the finite torus.
Summing the analytic cells recovers the occupied sphere integral, and the
directed rational phase receipts certify the plaquette branch.
-/

namespace SKEFTHawking.TopologicalBand
open Function Matrix MeasureTheory Set SKEFTHawking.GrapheneBand SKEFTHawking.Topological
open scoped BigOperators
noncomputable section

private def meshWidth (n : ℕ) : ℝ := (2 * Real.pi) / n
private def meshCoordinate (n i : ℕ) : ℝ := meshWidth n * i

private theorem meshCoordinate_succ (n i : ℕ) :
    meshCoordinate n (i+1) = meshCoordinate n i + meshWidth n := by
  simp only [meshCoordinate, Nat.cast_add, Nat.cast_one]
  ring

private theorem haldaneChartVertex_meshCoordinates (n i j : ℕ) :
    haldaneChartVertex n i j = (meshCoordinate n i,meshCoordinate n j) := by
  ext <;>
    simp only [haldaneChartVertex, haldaneChartCenter, haldaneVertexPhase,
      meshCoordinate, meshWidth, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] <;> ring

private theorem haldaneOccupiedSample_at_offset {n : ℕ} [NeZero n] {m : ℚ}
    (F : BlochLowerBandFrame n n) (hF : F.dField = haldaneTorusField n m)
    (k : Torus n n) (e g : ℕ) :
    sampledOccupiedVector F (k + ((e : ZMod n),(g : ZMod n))) =
      haldaneOccupiedField m (haldaneChartVertex n (k.1.val+e) (k.2.val+g)) := by
  unfold sampledOccupiedVector haldaneOccupiedField
  rw [hF]
  apply congrArg occupiedBlochVector
  calc
    _ = haldaneTorusField n m
        (((k.1.val+e : ℕ) : ZMod n),((k.2.val+g : ℕ) : ZMod n)) := by
      rcases k with ⟨x,y⟩
      simp only [Nat.cast_add, ZMod.natCast_zmod_val, Prod.mk_add_mk]
    _ = _ := haldaneTorusField_natCast m _ _

/-- The geometric FHS plaquette area is exactly the two occupied triangles at
the unwrapped chart corners, including cells that reach a periodic seam. -/
theorem haldaneSampledPlaquetteArea_eq_chartCorners {n : ℕ} [NeZero n] {m : ℚ}
    (F : BlochLowerBandFrame n n) (hF : F.dField = haldaneTorusField n m) (k : Torus n n) :
    let f := haldaneOccupiedField m
    let i := k.1.val
    let j := k.2.val
    let p := haldaneChartVertex n i j
    let q := haldaneChartVertex n (i+1) j
    let r := haldaneChartVertex n (i+1) (j+1)
    let s := haldaneChartVertex n i (j+1)
    sampledOccupiedPlaquetteArea F k =
      orientedAffineTriangleArea (f p) (f q) (f r) +
        orientedAffineTriangleArea (f p) (f r) (f s) := by
  have h00 := haldaneOccupiedSample_at_offset F hF k 0 0
  have h10 := haldaneOccupiedSample_at_offset F hF k 1 0
  have h11 := haldaneOccupiedSample_at_offset F hF k 1 1
  have h01 := haldaneOccupiedSample_at_offset F hF k 0 1
  simp only [Nat.cast_zero, Nat.cast_one, Nat.add_zero] at h00 h10 h11 h01
  dsimp only [sampledOccupiedPlaquetteArea]
  have he0 : k + ((0 : ZMod n), 0) = k := by rcases k with ⟨x,y⟩; simp
  rw [he0] at h00
  have he1 : shift n n 1 (shift n n 0 k) = k + ((1 : ZMod n), 1) := by
    rw [shift_apply, shift_apply, add_assoc]
    rcases k with ⟨x,y⟩
    simp [shiftVec]
  rw [he1, shift_apply, shift_apply]
  simp only [shiftVec, h00, h10, h11, h01]

private def cellCartesianArea (n : ℕ) (m : ℚ) (k : Torus n n) : ℝ :=
  ∫ x in meshCoordinate n k.1.val..meshCoordinate n (k.1.val+1),
    ∫ y in meshCoordinate n k.2.val..meshCoordinate n (k.2.val+1),
      cartesianSphereDensity (haldaneOccupiedField m) (x,y)

private def horizontalFlux (n : ℕ) (m : ℚ) (i j : ℕ) : ℝ :=
  occupiedSphereEdgeFlux (haldaneOccupiedField m)
    (haldaneChartVertex n i j) (haldaneChartVertex n (i+1) j)

private def verticalFlux (n : ℕ) (m : ℚ) (i j : ℕ) : ℝ :=
  occupiedSphereEdgeFlux (haldaneOccupiedField m)
    (haldaneChartVertex n i j) (haldaneChartVertex n i (j+1))

theorem haldaneCell_area_sub_cartesian_of_receipts {n : ℕ} [NeZero n] {m : ℚ}
    {receipts : Fin n → Fin n → HaldaneCellTrig} {axis : Fin n → Fin n → Fin 3 → ℚ}
    (h : ∀ i j, (receipts i j).admits (haldaneMeshPhase i) (haldaneMeshPhase j)
      m (haldaneMeshRadius n) (axis i j) = true)
    (F : BlochLowerBandFrame n n) (hF : F.dField = haldaneTorusField n m) (k : Torus n n) :
    sampledOccupiedPlaquetteArea F k - cellCartesianArea n m k =
    horizontalFlux n m k.1.val k.2.val + verticalFlux n m (k.1.val+1) k.2.val -
      horizontalFlux n m k.1.val (k.2.val+1) - verticalFlux n m k.1.val k.2.val := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let i : Fin n := ⟨k.1.val, ZMod.val_lt _⟩
  let j : Fin n := ⟨k.2.val, ZMod.val_lt _⟩
  let f := haldaneOccupiedField (m : ℝ)
  have hG (p) := haldaneD_ne_zero_of_mesh_receipts hn h p
  have hf : ContDiff ℝ 2 f :=
    contDiff_iff_contDiffAt.mpr fun p =>
      (contDiffAt_haldane_occupied_field (hG p)).of_le le_top
  have hUnit (p) := dNormSq_haldane_occupied_field (hG p)
  have hw : 0 ≤ meshWidth n := by unfold meshWidth; positivity
  let a := meshCoordinate n k.1.val
  let b := meshCoordinate n k.2.val
  let w := meshWidth n
  have hPos (z) (hz : z ∈ Icc (a,b) (a+w,b+w)) :
      0 < (-realAxis (axis i j)) ⬝ᵥ f z := by
    apply haldaneChartRectangle_occupied_field_in_hemisphere hn (h i j)
    simpa only [haldaneChartVertex_meshCoordinates, meshCoordinate_succ, i,j,a,b,w] using hz
  have he := occupiedCell_area_sub_cartesianArea f a b w w (-realAxis (axis i j))
    hf hUnit hw hw hPos
  rw [haldaneSampledPlaquetteArea_eq_chartCorners F hF]
  unfold cellCartesianArea horizontalFlux verticalFlux
  simp only [haldaneChartVertex_meshCoordinates, meshCoordinate_succ]
  exact he

end
end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Function Matrix MeasureTheory Set SKEFTHawking.GrapheneBand SKEFTHawking.Topological
open scoped BigOperators
noncomputable section

private theorem verticalFlux_meshPeriod {n : ℕ} [NeZero n] (m : ℚ) (i j v : ℕ) :
    verticalFlux n m (i+v*n) j = verticalFlux n m i j := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let p : ℝ × ℝ := ((v : ℝ) * (2 * Real.pi), 0)
  have hcorner (j : ℕ) : haldaneChartVertex n (i+v*n) j = haldaneChartVertex n i j + p := by
    simpa [p] using haldaneChartVertex_add_periods hn i j v 0
  unfold verticalFlux
  rw [hcorner j, hcorner (j+1)]
  apply occupiedSphereEdgeFlux_translate
  intro q
  rcases q with ⟨x,y⟩
  simpa [p, Prod.mk_add_mk] using haldaneOccupiedField_add_periods (m : ℝ) (x,y) (v : ℤ) 0

private theorem horizontalFlux_meshPeriod {n : ℕ} [NeZero n] (m : ℚ) (i j v : ℕ) :
    horizontalFlux n m i (j+v*n) = horizontalFlux n m i j := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let p : ℝ × ℝ := (0, (v : ℝ) * (2 * Real.pi))
  have hcorner (i : ℕ) : haldaneChartVertex n i (j+v*n) = haldaneChartVertex n i j + p := by
    simpa [p] using haldaneChartVertex_add_periods hn i j 0 v
  unfold horizontalFlux
  rw [hcorner i, hcorner (i+1)]
  apply occupiedSphereEdgeFlux_translate
  intro q
  rcases q with ⟨x,y⟩
  simpa [p, Prod.mk_add_mk] using haldaneOccupiedField_add_periods (m : ℝ) (x,y) 0 (v : ℤ)

private theorem verticalFlux_shift {n : ℕ} [NeZero n] (m : ℚ) (k : Torus n n) :
    verticalFlux n m (k.1.val+1) k.2.val =
      verticalFlux n m (shift n n 0 k).1.val (shift n n 0 k).2.val := by
  let i := k.1.val+1
  have hv : (shift n n 0 k).1.val = i % n := by
    rw [show (shift n n 0 k).1 = (i : ZMod n) from by
      simp [i,shiftVec,Nat.cast_add]]
    exact ZMod.val_natCast _ _
  have hy : (shift n n 0 k).2.val = k.2.val := by simp [shiftVec]
  rw [hv, hy]
  have hi : i % n + i / n * n = i := by
    simpa [Nat.mul_comm] using Nat.mod_add_div i n
  conv_lhs => change verticalFlux n m i k.2.val; rw [← hi]
  exact verticalFlux_meshPeriod m _ _ _

private theorem horizontalFlux_shift {n : ℕ} [NeZero n] (m : ℚ) (k : Torus n n) :
    horizontalFlux n m k.1.val (k.2.val+1) =
      horizontalFlux n m (shift n n 1 k).1.val (shift n n 1 k).2.val := by
  let j := k.2.val+1
  have hv : (shift n n 1 k).2.val = j % n := by
    rw [show (shift n n 1 k).2 = (j : ZMod n) from by
      simp [j,shiftVec,Nat.cast_add]]
    exact ZMod.val_natCast _ _
  have hx : (shift n n 1 k).1.val = k.1.val := by simp [shiftVec]
  rw [hv,hx]
  have hj : j % n + j / n * n = j := by
    simpa [Nat.mul_comm] using Nat.mod_add_div j n
  conv_lhs => change horizontalFlux n m k.1.val j; rw [← hj]
  exact horizontalFlux_meshPeriod m _ _ _

theorem haldaneSampledArea_eq_sum_cartesianCell {n : ℕ} [NeZero n] {m : ℚ}
    {receipts : Fin n → Fin n → HaldaneCellTrig} {axis : Fin n → Fin n → Fin 3 → ℚ}
    (h : ∀ i j, (receipts i j).admits (haldaneMeshPhase i) (haldaneMeshPhase j)
      m (haldaneMeshRadius n) (axis i j) = true)
    (F : BlochLowerBandFrame n n) (hF : F.dField = haldaneTorusField n m) :
    (∑ k, sampledOccupiedPlaquetteArea F k) = ∑ k, cellCartesianArea n m k := by
  let V (k : Torus n n) := verticalFlux n m k.1.val k.2.val
  let H (k : Torus n n) := horizontalFlux n m k.1.val k.2.val
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ k, ((H k + V (shift n n 0 k) - 0) +
        (0 - H (shift n n 1 k) - V k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [haldaneCell_area_sub_cartesian_of_receipts h F hF,
        verticalFlux_shift m, horizontalFlux_shift m]
      dsimp [V,H]
      ring
    _ = 0 := sum_oriented_triangle_flux_zero n n H V (fun _ => 0)

end
end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Function Matrix MeasureTheory Set SKEFTHawking.GrapheneBand SKEFTHawking.Topological
open scoped BigOperators
noncomputable section

private theorem finEquiv_val_mesh {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact (Fin.elim0 i)
  | succ n => rfl

private theorem meshCoordinate_end {n : ℕ} [NeZero n] :
    meshCoordinate n n = 2 * Real.pi := by
  unfold meshCoordinate meshWidth
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact div_mul_cancel₀ _ hn

/-- Analytic occupied sphere area on the increasing fundamental momentum chart. -/
def haldaneAnalyticArea (m : ℚ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
    cartesianSphereDensity (haldaneOccupiedField m) (x,y)

theorem sum_cellCartesianArea_eq_haldaneAnalyticArea {n : ℕ} [NeZero n] {m : ℚ}
    (hG : ∀ p, haldaneD 1 1 (Real.pi / 2) (m : ℝ) p ≠ 0) :
    (∑ k, cellCartesianArea n m k) = haldaneAnalyticArea m := by
  let e : Fin n × Fin n ≃ Torus n n :=
    Equiv.prodCongr (ZMod.finEquiv n).toEquiv (ZMod.finEquiv n).toEquiv
  let area (i j : ℕ) :=
    ∫ x in meshCoordinate n i..meshCoordinate n (i+1),
      ∫ y in meshCoordinate n j..meshCoordinate n (j+1),
        cartesianSphereDensity (haldaneOccupiedField m) (x,y)
  have hf : ContDiff ℝ 2 (haldaneOccupiedField (m : ℝ)) :=
    contDiff_iff_contDiffAt.mpr fun p => (contDiffAt_haldane_occupied_field (hG p)).of_le le_top
  have hC := continuous_cartesianSphereDensity hf
  calc
    _ = ∑ ij : Fin n × Fin n, cellCartesianArea n m (e ij) :=
      (Equiv.sum_comp e (cellCartesianArea n m)).symm
    _ = ∑ i : Fin n, ∑ j : Fin n, area i.val j.val := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change cellCartesianArea n m (ZMod.finEquiv n i, ZMod.finEquiv n j) = area i.val j.val
      simp only [cellCartesianArea,area,finEquiv_val_mesh]
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, area i j := by
      simp_rw [Fin.sum_univ_eq_sum_range]
      exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, area i j) n
    _ = _ := by
      unfold area haldaneAnalyticArea
      rw [sum_rectangular_grid_integral
        (fun x y => cartesianSphereDensity (haldaneOccupiedField m) (x,y))
        hC (meshCoordinate n) (meshCoordinate n)]
      simp only [meshCoordinate_end, show meshCoordinate n 0 = 0 by simp [meshCoordinate]]

/-- The occupied analytic chart area agrees exactly with the sum of the
geometric FHS plaquette areas whenever all rational cell receipts admit. -/
theorem haldaneSampledPlaquetteArea_eq_analyticArea {n : ℕ} [NeZero n] {m : ℚ}
    {receipts : Fin n → Fin n → HaldaneCellTrig} {axis : Fin n → Fin n → Fin 3 → ℚ}
    (h : ∀ i j, (receipts i j).admits (haldaneMeshPhase i) (haldaneMeshPhase j)
      m (haldaneMeshRadius n) (axis i j) = true)
    (F : BlochLowerBandFrame n n) (hF : F.dField = haldaneTorusField n m) :
    (∑ k, sampledOccupiedPlaquetteArea F k) = haldaneAnalyticArea m := by
  rw [haldaneSampledArea_eq_sum_cartesianCell h F hF]
  exact sum_cellCartesianArea_eq_haldaneAnalyticArea
    (haldaneD_ne_zero_of_mesh_receipts (Nat.pos_of_ne_zero (NeZero.ne n)) h)

/-- The normalized occupied sphere integral in the increasing periodic chart. -/
def haldaneAnalyticChern (m : ℚ) : ℝ := haldaneAnalyticArea m / (4 * Real.pi)

/-- The analytic rank-one Chern integral equals the actual finite FHS Chern
number for an admitted periodic mesh with an accepted plaquette branch. -/
theorem haldaneAnalyticChern_eq_fhs {n : ℕ} [NeZero n] {m : ℚ}
    {receipts : Fin n → Fin n → HaldaneCellTrig} {axis : Fin n → Fin n → Fin 3 → ℚ}
    (h : ∀ i j, (receipts i j).admits (haldaneMeshPhase i) (haldaneMeshPhase j)
      m (haldaneMeshRadius n) (axis i j) = true)
    (F : BlochLowerBandFrame n n) (hF : F.dField = haldaneTorusField n m)
    (hbranch : ∀ k,
      let v := sampledOccupiedVector F
      let a := v k
      let b := v (shift n n 0 k)
      let c := v (shift n n 1 (shift n n 0 k))
      let d := v (shift n n 1 k)
      complexPhaseBranchAccepts (sphereTriangleTrace a b c) (sphereTriangleTrace a c d) = true) :
    haldaneAnalyticChern m = (blochLatticeChern F.toAdmissibleBandFrame : ℝ) := by
  have hArea := sum_sampledOccupiedPlaquetteArea_eq_four_pi_mul_chern F (fun k => by
    obtain ⟨u,h1,h2,h3,h4⟩ := haldaneTorusCell_commonHemisphere h k
    refine ⟨u, ?_, ?_, ?_, ?_, hbranch k⟩
    · simpa [sampledOccupiedVector,hF,Function.comp_def] using h1
    · simpa [sampledOccupiedVector,hF,Function.comp_def] using h2
    · simpa [sampledOccupiedVector,hF,Function.comp_def] using h3
    · simpa [sampledOccupiedVector,hF,Function.comp_def] using h4)
  rw [haldaneSampledPlaquetteArea_eq_analyticArea h F hF] at hArea
  unfold haldaneAnalyticChern
  rw [hArea]
  exact (mul_div_cancel_left₀ _ (by positivity : (4 * Real.pi) ≠ 0))

end
end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Function Matrix SKEFTHawking.GrapheneBand SKEFTHawking.Topological

/-- The rational directed phase receipts also certify the FHS plaquette branch
required by the continuum comparison. -/
theorem haldaneBranch_eq_true_of_phase_receipts {n : ℕ} [NeZero n] {m : ℚ}
    (F : BlochLowerBandFrame n n) (hF : F.dField = haldaneTorusField n m)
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
      (vertices i.val (j.val + 1)) (q i j) = true) (k : Torus n n) :
    let v := sampledOccupiedVector F
    let a := v k
    let b := v (shift n n 0 k)
    let c := v (shift n n 1 (shift n n 0 k))
    let d := v (shift n n 1 k)
    complexPhaseBranchAccepts (sphereTriangleTrace a b c) (sphereTriangleTrace a c d) = true := by
  let i : Fin n := ⟨k.1.val,ZMod.val_lt _⟩
  let j : Fin n := ⟨k.2.val,ZMod.val_lt _⟩
  have hcorner (e g : Fin 2) :
      F.dField (k + ((e.val : ZMod n), (g.val : ZMod n))) =
        (vertices (i.val+e.val) (j.val+g.val)).actual m := by
    have hi : i.val + e.val ≤ n := by
      have := i.isLt
      have := e.isLt
      omega
    have hj : j.val + g.val ≤ n := by
      have := j.isLt
      have := g.isLt
      omega
    obtain ⟨hx,hy⟩ := hvertex _ _ hi hj
    rw [hF]
    unfold HaldaneVertexReceipt.actual
    rw [hx,hy]
    change haldaneTorusField n m (k + ((e.val : ZMod n), (g.val : ZMod n))) =
      haldaneD 1 1 (Real.pi/2) m (haldaneChartVertex n (k.1.val+e.val) (k.2.val+g.val))
    calc
      _ = haldaneTorusField n m (((k.1.val+e.val : ℕ) : ZMod n),
          ((k.2.val+g.val : ℕ) : ZMod n)) := by
        rcases k with ⟨x,y⟩
        simp only [Nat.cast_add, ZMod.natCast_zmod_val, Prod.mk_add_mk]
      _ = _ := haldaneTorusField_natCast m _ _
  have hzero : k + ((0 : ZMod n), (0 : ZMod n)) = k := by
    rcases k with ⟨x,y⟩
    simp [Prod.mk_add_mk]
  have ha : F.dField k = (vertices i.val j.val).actual m := by
    simpa [hzero] using hcorner 0 0
  have hb : F.dField (shift n n 0 k) = (vertices (i.val+1) j.val).actual m := by
    simpa [shiftVec] using hcorner 1 0
  have hc : F.dField (shift n n 1 (shift n n 0 k)) =
      (vertices (i.val+1) (j.val+1)).actual m := by
    simpa [shiftVec,add_assoc,Prod.mk_add_mk] using hcorner 1 1
  have hd : F.dField (shift n n 1 k) = (vertices i.val (j.val+1)).actual m := by
    simpa [shiftVec] using hcorner 0 1
  have hA : (vertices i.val j.val).actual m ≠ 0 := ha ▸ F.gapped k
  have hB : (vertices (i.val+1) j.val).actual m ≠ 0 := hb ▸ F.gapped _
  have hC : (vertices (i.val+1) (j.val+1)).actual m ≠ 0 := hc ▸ F.gapped _
  have hD : (vertices i.val (j.val+1)).actual m ≠ 0 := hd ▸ F.gapped _
  have h := occupiedTriangles_accepts_of_cleared_re_pos hA hB hC hD
    (checkHaldaneTrianglePhase_real_positive (hp i j))
    (checkHaldaneTrianglePhase_real_positive (hq i j))
  simpa only [sampledOccupiedVector,ha,hb,hc,hd] using h

end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Matrix MeasureTheory Set SKEFTHawking.GrapheneBand SKEFTHawking.Topological

/-- The continuum invariant has the negative Pauli pullback normalization on
the increasing product chart `(0, 2π]²`. -/
theorem haldaneAnalyticChern_eq_pauli_integral {m : ℚ}
    (hg : ∀ p, haldaneD 1 1 (Real.pi / 2) (m : ℝ) p ≠ 0) :
    let d := haldaneD 1 1 (Real.pi / 2) (m : ℝ)
    haldaneAnalyticChern m =
      -((4 * Real.pi)⁻¹) * (∫ p in Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi),
        sphereAreaDensity (d p) (fun i => deriv (fun x => d (x,p.2) i) p.1)
          (fun i => deriv (fun y => d (p.1,y) i) p.2) / Real.sqrt (dNormSq (d p)) ^ 3) := by
  let d := haldaneD 1 1 (Real.pi / 2) (m : ℝ)
  let f := haldaneOccupiedField (m : ℝ)
  have hp : 0 ≤ 2 * Real.pi := by positivity
  have hf : ContDiff ℝ 2 f :=
    contDiff_iff_contDiffAt.mpr fun p => (contDiffAt_haldane_occupied_field (hg p)).of_le le_top
  have hC := continuous_cartesianSphereDensity hf
  have hdom : IntegrableOn (cartesianSphereDensity f)
      (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)) (volume.prod volume) :=
    (hC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hFubini : haldaneAnalyticArea m =
      ∫ p in Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi), occupiedAreaDensity d p := by
    unfold haldaneAnalyticArea
    simp_rw [intervalIntegral.integral_of_le hp]
    rw [← setIntegral_prod _ hdom]
    apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
    intro p _
    exact cartesianSphereDensity_occupied_eq (d := d) (hf.differentiable (by norm_num)).differentiableAt
  unfold haldaneAnalyticChern
  rw [hFubini]
  exact (div_eq_inv_mul _ _).trans (occupiedPauli_integral_coordinate_identity
    ((contDiff_haldane_chart_field m).of_le le_top) (fun p _ => hg p))

end SKEFTHawking.TopologicalBand
