import SKEFTHawking.TopologicalBand.HaldaneSampledPhase
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The continuum occupied field on the admitted Haldane cells

The normalized lower-band field is smooth wherever the pinned Haldane norm is
nonzero. Its exact chart periods and the containment of the unwrapped mesh
rectangles put the smooth field on those rectangles in the same hemispheres as
the sampled corners.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix SKEFTHawking.GrapheneBand SKEFTHawking.Topological

noncomputable section

/-- The normalized lower-band Bloch field for the pinned Haldane parameters. -/
def haldaneOccupiedField (m : ℝ) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  occupiedBlochVector (haldaneD 1 1 (Real.pi / 2) m p)

/-- The unnormalized pinned Haldane field is smooth on the momentum chart. -/
theorem contDiff_haldane_chart_field (m : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (haldaneD 1 1 (Real.pi / 2) m) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ _ (fun z : ℝ × ℝ => 1 * (structureFactor z).re)
    simp only [one_mul, structureFactor_re]
    fun_prop
  · change ContDiff ℝ _ (fun z : ℝ × ℝ => -(1 * (structureFactor z).im))
    simp only [one_mul, structureFactor_im]
    fun_prop
  · change ContDiff ℝ _ (fun z : ℝ × ℝ => m - 2 * 1 * Real.sin (Real.pi / 2) * haldaneNNN z)
    simp only [mul_one, Real.sin_pi_div_two, haldaneNNN]
    fun_prop

/-- The occupied field is smooth in a neighborhood of any gapped chart point. -/
theorem contDiffAt_haldane_occupied_field {m : ℝ} {p : ℝ × ℝ}
    (hg : haldaneD 1 1 (Real.pi / 2) m p ≠ 0) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (haldaneOccupiedField m) p := by
  let d := haldaneD 1 1 (Real.pi / 2) m
  have hd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) d p := (contDiff_haldane_chart_field m).contDiffAt
  have hcoord := contDiffAt_pi.mp hd
  have hsq : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun z => dNormSq (d z)) p :=
    (((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2)
  have hnorm := blochPauli_gap_pos (d p) hg
  have hroot := hsq.sqrt (Real.sqrt_pos.mp hnorm).ne'
  exact ((hroot.inv hnorm.ne').neg).smul hd

/-- The occupied Bloch vector has unit norm wherever its spectral gap is open. -/
theorem dNormSq_haldane_occupied_field {m : ℝ} {p : ℝ × ℝ}
    (hg : haldaneD 1 1 (Real.pi / 2) m p ≠ 0) :
    dNormSq (haldaneOccupiedField m p) = 1 :=
  dNormSq_occupiedBlochVector hg

/-- Admitting the whole mesh rules out a zero of the analytic field anywhere
on the chart, including its periodic translates. -/
theorem haldaneD_ne_zero_of_mesh_receipts {n : ℕ} (hn : 0 < n)
    {m : ℚ} {receipts : Fin n → Fin n → HaldaneCellTrig}
    {axis : Fin n → Fin n → Fin 3 → ℚ}
    (h : ∀ i j, (receipts i j).admits (haldaneMeshPhase i) (haldaneMeshPhase j)
      m (haldaneMeshRadius n) (axis i j) = true) (p : ℝ × ℝ) :
    haldaneD 1 1 (Real.pi / 2) (m : ℝ) p ≠ 0 := by
  have hnorm := haldane_gap_pos_of_mesh_receipts hn h p
  intro hzero
  simp [hzero, dNormSq] at hnorm

/-- Translating either momentum coordinate by an integral chart period leaves
the occupied Bloch vector unchanged. -/
theorem haldaneOccupiedField_add_periods (m : ℝ) (p : ℝ × ℝ) (i j : ℤ) :
    haldaneOccupiedField m
        (p.1 + (i : ℝ) * (2 * Real.pi), p.2 + (j : ℝ) * (2 * Real.pi)) =
      haldaneOccupiedField m p :=
  congrArg occupiedBlochVector (haldaneD_add_periods m p i j)

/-- The occupied field has period `2π` in the first chart coordinate. -/
theorem haldaneOccupiedField_periodic_x (m y : ℝ) :
    Function.Periodic (fun x => haldaneOccupiedField m (x, y)) (2 * Real.pi) := by
  intro x
  simpa using haldaneOccupiedField_add_periods m (x, y) 1 0

/-- The occupied field has period `2π` in the second chart coordinate. -/
theorem haldaneOccupiedField_periodic_y (m x : ℝ) :
    Function.Periodic (fun y => haldaneOccupiedField m (x, y)) (2 * Real.pi) := by
  intro y
  simpa using haldaneOccupiedField_add_periods m (x, y) 0 1

/-- Adding full mesh periods to the indices translates the unwrapped vertex by
the corresponding chart periods. -/
theorem haldaneChartVertex_add_periods {n : ℕ} (hn : 0 < n) (i j k l : ℕ) :
    haldaneChartVertex n (i + k * n) (j + l * n) =
      haldaneChartVertex n i j + ((k : ℝ) * (2 * Real.pi), (l : ℝ) * (2 * Real.pi)) := by
  have hnr : (n : ℝ) ≠ 0 := by positivity
  apply Prod.ext <;>
    simp only [haldaneChartVertex, haldaneChartCenter, haldaneVertexPhase, Prod.fst_add,
      Prod.snd_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] <;>
    push_cast <;> field_simp [hnr]

/-- The entire rectangle between the unwrapped diagonal vertices lies inside
the larger rationally admitted cell. -/
theorem haldaneChartRectangle_subset_meshCell {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    Set.Icc (haldaneChartVertex n i.val j.val)
        (haldaneChartVertex n (i.val + 1) (j.val + 1)) ⊆
      haldaneMeshCell i j := by
  have hlo : haldaneChartVertex n i.val j.val ∈ haldaneMeshCell i j := by
    simpa using haldaneChartVertex_mem_meshCell hn i j 0 0
  have hhi : haldaneChartVertex n (i.val + 1) (j.val + 1) ∈ haldaneMeshCell i j := by
    simpa using haldaneChartVertex_mem_meshCell hn i j 1 1
  intro p hp
  have hpLo := Prod.le_def.mp hp.1
  have hpHi := Prod.le_def.mp hp.2
  simp only [haldaneMeshCell, hemisphereCell, Set.mem_prod, Set.mem_Icc] at hlo hhi ⊢
  exact ⟨⟨hlo.1.1.trans hpLo.1, hpHi.1.trans hhi.1.2⟩,
    ⟨hlo.2.1.trans hpLo.2, hpHi.2.trans hhi.2.2⟩⟩

/-- A cell receipt places the occupied field throughout the unwrapped
rectangle in the open hemisphere of the occupied corner vectors. -/
theorem haldaneChartRectangle_occupied_field_in_hemisphere
    {n : ℕ} (hn : 0 < n) {i j : Fin n} {m : ℚ} {receipt : HaldaneCellTrig}
    {axis : Fin 3 → ℚ} {p : ℝ × ℝ}
    (h : receipt.admits (haldaneMeshPhase i) (haldaneMeshPhase j) m
      (haldaneMeshRadius n) axis = true)
    (hp : p ∈ Set.Icc (haldaneChartVertex n i.val j.val)
        (haldaneChartVertex n (i.val + 1) (j.val + 1))) :
    0 < (-realAxis axis) ⬝ᵥ haldaneOccupiedField (m : ℝ) p := by
  have hdir := HaldaneCellTrig.cellDirection_pos h
    (haldaneChartRectangle_subset_meshCell hn i j hp)
  let d := haldaneD 1 1 (Real.pi / 2) (m : ℝ) p
  have hd : d ≠ 0 := by
    intro h0
    change 0 < realAxis axis ⬝ᵥ d at hdir
    simp [h0] at hdir
  have hnorm := blochPauli_gap_pos d hd
  change 0 < (-realAxis axis) ⬝ᵥ occupiedBlochVector d
  rw [occupiedBlochVector, dotProduct_smul, neg_dotProduct, smul_eq_mul, neg_mul_neg]
  exact mul_pos (inv_pos.mpr hnorm) hdir

-- The sixteen-cell seams match in both directions at every transverse vertex.
example (m : ℝ) (j : ℕ) :
    haldaneOccupiedField m (haldaneChartVertex 16 16 j) =
      haldaneOccupiedField m (haldaneChartVertex 16 0 j) := by
  have h := haldaneChartVertex_add_periods (n := 16) (by norm_num) 0 j 1 0
  simp only [one_mul, zero_mul, zero_add, add_zero] at h
  rw [h]
  generalize haldaneChartVertex 16 0 j = p
  rcases p with ⟨x, y⟩
  simpa using haldaneOccupiedField_periodic_x m y x

example (m : ℝ) (i : ℕ) :
    haldaneOccupiedField m (haldaneChartVertex 16 i 16) =
      haldaneOccupiedField m (haldaneChartVertex 16 i 0) := by
  have h := haldaneChartVertex_add_periods (n := 16) (by norm_num) i 0 0 1
  simp only [one_mul, zero_mul, zero_add, add_zero] at h
  rw [h]
  generalize haldaneChartVertex 16 i 0 = p
  rcases p with ⟨x, y⟩
  simpa using haldaneOccupiedField_periodic_y m x y

end

end SKEFTHawking.TopologicalBand
