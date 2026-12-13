import SKEFTHawking.TopologicalBand.HaldaneCellIntervals

/-!
# Closed-cell coverage of the Haldane momentum rectangle

The regular square grid uses rational phase coefficients `(2i+1)/n` at cell
centers and the rational upper bound on π divided by `n` for its closed
half-width. The covering proof includes both endpoints in each coordinate.
An accepted receipt at each grid cell then guarantees a nonzero field and
a positive spectral gap on the closed fundamental rectangle.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix SKEFTHawking.GrapheneBand SKEFTHawking.Topological

/-- The exact 20-decimal upper bound on π used in the rational mesh radius. -/
def haldanePiUpper : ℚ := 314159265358979323847 / 10 ^ 20

theorem pi_lt_haldanePiUpper : Real.pi < (haldanePiUpper : ℝ) := by
  have h : (haldanePiUpper : ℝ) = 3.14159265358979323847 := by
    norm_num [haldanePiUpper]
  rw [h]
  exact Real.pi_lt_d20

/-- The rational phase coefficient at a grid cell center in one coordinate. -/
def haldaneMeshPhase {n : ℕ} (i : Fin n) : ℚ := (2 * (i.val : ℚ) + 1) / (n : ℚ)

/-- Rational outer half-width of an `n × n` mesh cell. -/
def haldaneMeshRadius (n : ℕ) : ℚ := haldanePiUpper / (n : ℚ)

/-- Closed fundamental momentum rectangle in the Haldane chart. -/
noncomputable def haldaneFundamentalRectangle : Set (ℝ × ℝ) :=
  Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)

/-- Closed mesh cell centered at the indicated regular grid point. -/
noncomputable def haldaneMeshCell {n : ℕ} (i j : Fin n) : Set (ℝ × ℝ) :=
  hemisphereCell (haldaneChartCenter (haldaneMeshPhase i) (haldaneMeshPhase j))
    (haldaneMeshRadius n : ℝ)

private theorem exists_fin_closed_unit_interval {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx0 : 0 ≤ x) (hxn : x ≤ (n : ℝ)) :
    ∃ i : Fin n, (i.val : ℝ) ≤ x ∧ x ≤ (i.val : ℝ) + 1 := by
  by_cases htop : x = n
  · let i : Fin n := ⟨n - 1, Nat.sub_lt hn (by decide)⟩
    have hlast : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn
    have hlastReal := congrArg (fun k : ℕ => (k : ℝ)) hlast
    push_cast at hlastReal
    refine ⟨i, ?_⟩
    change ((n - 1 : ℕ) : ℝ) ≤ x ∧ x ≤ ((n - 1 : ℕ) : ℝ) + 1
    constructor <;> linarith only [htop, hlastReal]
  · let k : ℤ := ⌊x⌋
    have hk0 : 0 ≤ k := Int.floor_nonneg.mpr hx0
    have hkn : k < (n : ℤ) := Int.floor_lt.mpr (by
      rw [Int.cast_natCast]
      exact lt_of_le_of_ne hxn htop)
    let i : Fin n := ⟨k.toNat, (Int.toNat_lt hk0).mpr hkn⟩
    have hkcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
    refine ⟨i, ?_⟩
    change (k.toNat : ℝ) ≤ x ∧ x ≤ (k.toNat : ℝ) + 1
    rw [hkcast]
    exact ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩

private theorem exists_haldaneMeshPhase_near {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    ∃ i : Fin n, |x - (haldaneMeshPhase i : ℝ) * Real.pi| ≤ (haldaneMeshRadius n : ℝ) := by
  let width : ℝ := 2 * Real.pi / (n : ℝ)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hwidth : 0 < width := div_pos (by positivity) hnR
  have hnwidth : (n : ℝ) * width = 2 * Real.pi := by
    dsimp [width]
    field_simp
  obtain ⟨i, hlo, hhi⟩ := exists_fin_closed_unit_interval hn (x := x / width)
    (div_nonneg hx.1 hwidth.le) ((div_le_iff₀ hwidth).mpr (hnwidth ▸ hx.2))
  have hleft := (le_div_iff₀ hwidth).mp hlo
  have hright := (div_le_iff₀ hwidth).mp hhi
  have hcenter : (haldaneMeshPhase i : ℝ) * Real.pi = ((i.val : ℝ) + 1 / 2) * width := by
    dsimp [haldaneMeshPhase, width]
    push_cast
    field_simp
  have hdistance : |x - (haldaneMeshPhase i : ℝ) * Real.pi| ≤ width / 2 := by
    rw [hcenter, abs_le]
    constructor <;> nlinarith only [hleft, hright]
  refine ⟨i, hdistance.trans ?_⟩
  have hhalf : width / 2 = Real.pi / (n : ℝ) := by dsimp [width]; ring
  rw [hhalf]
  unfold haldaneMeshRadius
  push_cast
  exact div_le_div_of_nonneg_right pi_lt_haldanePiUpper.le hnR.le

/-- Every point of the closed fundamental rectangle lies in a registered closed
mesh cell, including points on its upper and right edges. -/
theorem exists_haldaneMeshCell_of_mem {n : ℕ} (hn : 0 < n) {p : ℝ × ℝ}
    (hp : p ∈ haldaneFundamentalRectangle) : ∃ i j : Fin n, p ∈ haldaneMeshCell i j := by
  obtain ⟨hx, hy⟩ := hp
  obtain ⟨i, hi⟩ := exists_haldaneMeshPhase_near hn hx
  obtain ⟨j, hj⟩ := exists_haldaneMeshPhase_near hn hy
  obtain ⟨hilo, hihi⟩ := abs_le.mp hi
  obtain ⟨hjlo, hjhi⟩ := abs_le.mp hj
  refine ⟨i, j, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;>
    simp only [haldaneChartCenter] <;> linarith only [hilo, hihi, hjlo, hjhi]

/-- Accepting a receipt at every registered cell implies a positive gap in the
actual Haldane field on the entire closed fundamental rectangle. -/
theorem haldane_gap_pos_on_fundamentalRectangle {n : ℕ} (hn : 0 < n)
    {m : ℚ} {receipts : Fin n → Fin n → HaldaneCellTrig}
    {axis : Fin n → Fin n → Fin 3 → ℚ}
    (h : ∀ i j, (receipts i j).admits (haldaneMeshPhase i) (haldaneMeshPhase j)
      m (haldaneMeshRadius n) (axis i j) = true)
    {p : ℝ × ℝ} (hp : p ∈ haldaneFundamentalRectangle) :
    0 < Real.sqrt (dNormSq (haldaneD 1 1 (Real.pi / 2) m p)) := by
  obtain ⟨i, j, hcell⟩ := exists_haldaneMeshCell_of_mem hn hp
  have hpos := HaldaneCellTrig.cellDirection_pos (h i j) hcell
  apply blochPauli_gap_pos
  intro hz
  simp [hz] at hpos

/-- Translating either momentum coordinate by integer multiples of `2π`
preserves the pinned Haldane field. -/
theorem haldaneD_add_periods (m : ℝ) (p : ℝ × ℝ) (i j : ℤ) :
    haldaneD 1 1 (Real.pi / 2) m
      (p.1 + (i : ℝ) * (2 * Real.pi), p.2 + (j : ℝ) * (2 * Real.pi)) =
      haldaneD 1 1 (Real.pi / 2) m p := by
  have hdiff : (p.2 + (j : ℝ) * (2 * Real.pi)) - (p.1 + (i : ℝ) * (2 * Real.pi)) =
      p.2 - p.1 + ((j - i : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  simp [haldaneD, structureFactor_re, structureFactor_im, haldaneNNN, hdiff,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  simpa only [Int.cast_sub] using Real.sin_add_int_mul_two_pi (p.2 - p.1) (j - i)

private theorem exists_period_representative (x : ℝ) :
    ∃ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∃ i : ℤ, x = y + (i : ℝ) * (2 * Real.pi) := by
  let i := ⌊x / (2 * Real.pi)⌋
  have hlo : (i : ℝ) * (2 * Real.pi) ≤ x :=
    (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)
  have hhi : x < ((i : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _)
  exact ⟨x - (i : ℝ) * (2 * Real.pi), ⟨by linarith only [hlo], by linarith only [hhi]⟩, i,
    by ring⟩

/-- Accepting the mesh receipts also ensures a positive gap in every periodic
copy of the fundamental rectangle. -/
theorem haldane_gap_pos_of_mesh_receipts {n : ℕ} (hn : 0 < n)
    {m : ℚ} {receipts : Fin n → Fin n → HaldaneCellTrig}
    {axis : Fin n → Fin n → Fin 3 → ℚ}
    (h : ∀ i j, (receipts i j).admits (haldaneMeshPhase i) (haldaneMeshPhase j)
      m (haldaneMeshRadius n) (axis i j) = true)
    (p : ℝ × ℝ) : 0 < Real.sqrt (dNormSq (haldaneD 1 1 (Real.pi / 2) m p)) := by
  obtain ⟨x, hx, i, hi⟩ := exists_period_representative p.1
  obtain ⟨y, hy, j, hj⟩ := exists_period_representative p.2
  have hp : p = (x + (i : ℝ) * (2 * Real.pi), y + (j : ℝ) * (2 * Real.pi)) := Prod.ext hi hj
  rw [hp, haldaneD_add_periods m (x, y) i j]
  exact haldane_gap_pos_on_fundamentalRectangle hn h ⟨hx, hy⟩

-- The top-right endpoint belongs to the single grid cell when n = 1.
example : (2 * Real.pi, 2 * Real.pi) ∈ haldaneMeshCell (0 : Fin 1) 0 := by
  have hp : (2 * Real.pi, 2 * Real.pi) ∈ haldaneFundamentalRectangle :=
    ⟨⟨by positivity, le_rfl⟩, ⟨by positivity, le_rfl⟩⟩
  obtain ⟨i, j, hij⟩ := exists_haldaneMeshCell_of_mem (by decide : 0 < (1 : ℕ)) hp
  simpa only [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)] using hij

end SKEFTHawking.TopologicalBand
