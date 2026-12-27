import SKEFTHawking.TopologicalBand.HaldaneContinuumChern

/-!
# Finite certificates for the continuum Haldane Chern number

`HaldaneContinuumChern` equates the lattice and continuum Chern numbers under rational receipts
for every cell and triangle of a mesh. This module packages those receipts as integer tables and
separates the trigonometric checks from the arithmetic ones. An `n × n` mesh only samples the
`2n` phases `kπ/n`, so each sine and cosine is checked once; everything else is a small
rational inequality per cell or per triangle.

The tables are untrusted input. `HaldaneMeshTables.chern_eq` turns accepted tables into the
unconditional equality of the continuum invariant with the lattice integer.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix SKEFTHawking.GrapheneBand SKEFTHawking.Topological

open private fieldError lengthError rationalNormSq clearedTriangleImag
  from SKEFTHawking.TopologicalBand.HaldaneDirectedPhase

/-- Directed data for one triangle: a radius in tenths, then slope and phase endpoints in
thousandths. -/
structure HaldaneTriangleRow where
  radius : ℤ
  slopeLower : ℤ
  slopeUpper : ℤ
  phaseLower : ℤ
  phaseUpper : ℤ

/-- The integer axis of one cell and the data of its two triangles. -/
structure HaldaneCellRow where
  axis₀ : ℤ
  axis₁ : ℤ
  axis₂ : ℤ
  first : HaldaneTriangleRow
  second : HaldaneTriangleRow

instance : Inhabited HaldaneTriangleRow := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : Inhabited HaldaneCellRow := ⟨⟨0, 0, 0, default, default⟩⟩

/-- Integer tables for an `n × n` mesh: sines and cosines of `kπ/n` for `k < 2n` in units of
`10⁻¹³`, vertex norms in units of `10⁻⁸`, and one row per cell. -/
structure HaldaneMeshTables where
  trig : List (ℤ × ℤ)
  norms : List (List ℤ)
  cells : List (List HaldaneCellRow)

namespace HaldaneMeshTables

variable (T : HaldaneMeshTables) (n : ℕ)

/-- The tabulated sine and cosine of `kπ/n`. -/
def pair (k : ℕ) : HaldaneTrigPair :=
  let p := T.trig.getD k (0, 0)
  ⟨(p.1 : ℚ) / 10 ^ 13, (p.2 : ℚ) / 10 ^ 13⟩

/-- The six tabulated values at the chart point `(aπ/n, bπ/n)`. -/
def trigAt (a b : ℕ) : HaldaneCellTrig :=
  ⟨T.pair (a % (2 * n)), T.pair (b % (2 * n)), T.pair ((b + (2 * n - a % (2 * n))) % (2 * n))⟩

/-- The row of a cell. -/
def row (i j : ℕ) : HaldaneCellRow := (T.cells.getD i []).getD j default

/-- The rational axis of a cell. -/
def axis (i j : Fin n) : Fin 3 → ℚ :=
  let r := T.row i.val j.val
  ![(r.axis₀ : ℚ), (r.axis₁ : ℚ), (r.axis₂ : ℚ)]

/-- The receipt at an unwrapped vertex. -/
def vertex (i j : ℕ) : HaldaneVertexReceipt :=
  ⟨haldaneVertexPhase n i, haldaneVertexPhase n j, T.trigAt n (2 * i) (2 * j),
    (((T.norms.getD (i % n) []).getD (j % n) 0 : ℤ) : ℚ) / 10 ^ 8⟩

end HaldaneMeshTables

/-- The radius of a triangle row. -/
def HaldaneTriangleRow.bound (t : HaldaneTriangleRow) : ℚ := (t.radius : ℚ) / 10

/-- The directed phase of a triangle row. -/
def HaldaneTriangleRow.phase (t : HaldaneTriangleRow) : HaldaneDirectedPhase :=
  ⟨(t.slopeLower : ℚ) / 1000, (t.slopeUpper : ℚ) / 1000,
    (t.phaseLower : ℚ) / 1000, (t.phaseUpper : ℚ) / 1000⟩

/-! ## Separating the trigonometric checks -/

/-- The vertex check without its trigonometric part. -/
def HaldaneVertexReceipt.arithmeticAccepts (v : HaldaneVertexReceipt) (m R : ℚ) : Bool :=
  decide ((∀ i, |v.trig.approxField m i| + fieldError ≤ R) ∧ 0 ≤ v.norm ∧ v.norm + lengthError ≤ R ∧
    (v.norm - lengthError) ^ 2 ≤ rationalNormSq (v.trig.approxField m) - 6 * R * fieldError ∧
    rationalNormSq (v.trig.approxField m) + 6 * R * fieldError ≤ (v.norm + lengthError) ^ 2)

/-- The triangle check without its trigonometric part. -/
def checkHaldaneTriangleArithmetic (m R : ℚ) (a b c : HaldaneVertexReceipt)
    (phase : HaldaneDirectedPhase) : Bool :=
  let x := clearedTriangleReal (a.trig.approxField m) (b.trig.approxField m) (c.trig.approxField m) a.norm b.norm c.norm
  let y := clearedTriangleImag (a.trig.approxField m) (b.trig.approxField m) (c.trig.approxField m)
  let ex := 30 * lengthError * R ^ 2
  let ey := 18 * lengthError * R ^ 2
  decide (0 ≤ R) && a.arithmeticAccepts m R && b.arithmeticAccepts m R &&
    c.arithmeticAccepts m R &&
    decide (0 < x - ex ∧
      phase.slopeLower * x + |phase.slopeLower| * ex ≤ y - ey ∧
      y + ey ≤ phase.slopeUpper * x - |phase.slopeUpper| * ex ∧
      phase.phaseLower ≤ (checkedArctanBounds phase.slopeLower).1 ∧
      (checkedArctanBounds phase.slopeUpper).2 ≤ phase.phaseUpper)

theorem checkHaldaneTrianglePhase_of_arithmetic {m R : ℚ} {a b c : HaldaneVertexReceipt}
    {phase : HaldaneDirectedPhase}
    (ha : a.trig.accepts a.phaseX a.phaseY = true) (hb : b.trig.accepts b.phaseX b.phaseY = true)
    (hc : c.trig.accepts c.phaseX c.phaseY = true)
    (h : checkHaldaneTriangleArithmetic m R a b c phase = true) :
    checkHaldaneTrianglePhase m R a b c phase = true := by
  unfold checkHaldaneTrianglePhase HaldaneVertexReceipt.accepts
  rw [ha, hb, hc]
  simp only [Bool.true_and]
  exact h

private theorem reduceHaldanePhase_add_two_mul (q : ℚ) (z : ℤ) :
    reduceHaldanePhase (q + 2 * z) = reduceHaldanePhase q := by
  unfold reduceHaldanePhase
  rw [show (q + 2 * z + 1) / 2 = (q + 1) / 2 + z by ring, Int.floor_add_intCast]
  push_cast
  ring

private theorem HaldaneTrigPair.accepts_add_two_mul (t : HaldaneTrigPair) (q : ℚ) (z : ℤ) :
    t.accepts (q + 2 * z) = t.accepts q := by
  unfold HaldaneTrigPair.accepts
  rw [reduceHaldanePhase_add_two_mul]

namespace HaldaneMeshTables

variable {T : HaldaneMeshTables} {n : ℕ} {m : ℚ}

private theorem pair_accepts_mod (hn : 0 < n)
    (h : ∀ k < 2 * n, (T.pair k).accepts ((k : ℚ) / n) = true) (a : ℕ) :
    (T.pair (a % (2 * n))).accepts ((a : ℚ) / n) = true := by
  have hnq : (n : ℚ) ≠ 0 := by positivity
  have hdecomp : (a : ℚ) = ((a % (2 * n) : ℕ) : ℚ) + 2 * n * ((a / (2 * n) : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mod_add_div a (2 * n)).symm
  have hq : (a : ℚ) / n = ((a % (2 * n) : ℕ) : ℚ) / n + 2 * ((a / (2 * n) : ℕ) : ℤ) := by
    rw [hdecomp, Int.cast_natCast]
    field_simp
  rw [hq, HaldaneTrigPair.accepts_add_two_mul]
  exact h _ (Nat.mod_lt _ (by positivity))

/-- Checking the `2n` tabulated phases validates every cell center and every vertex. -/
theorem trigAt_accepts (hn : 0 < n)
    (h : ∀ k < 2 * n, (T.pair k).accepts ((k : ℚ) / n) = true) (a b : ℕ) :
    (T.trigAt n a b).accepts ((a : ℚ) / n) ((b : ℚ) / n) = true := by
  have hnq : (n : ℚ) ≠ 0 := by positivity
  have hlt : a % (2 * n) ≤ 2 * n := (Nat.mod_lt _ (by positivity)).le
  have hdiff : (b : ℚ) / n - (a : ℚ) / n =
      ((b + (2 * n - a % (2 * n)) : ℕ) : ℚ) / n + 2 * ((-1 - (a / (2 * n) : ℕ) : ℤ) : ℚ) := by
    have hdecomp : (a : ℚ) = ((a % (2 * n) : ℕ) : ℚ) + 2 * n * ((a / (2 * n) : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mod_add_div a (2 * n)).symm
    rw [Nat.cast_add, Nat.cast_sub hlt]
    generalize ((a % (2 * n) : ℕ) : ℚ) = r at *
    generalize a / (2 * n) = s at *
    rw [hdecomp]
    push_cast
    field_simp
    ring
  simp only [HaldaneCellTrig.accepts, trigAt, Bool.and_eq_true]
  refine ⟨⟨pair_accepts_mod hn h a, pair_accepts_mod hn h b⟩, ?_⟩
  rw [hdiff, HaldaneTrigPair.accepts_add_two_mul]
  exact pair_accepts_mod hn h _

/-- The three finite checks on a table. -/
structure Accepted (T : HaldaneMeshTables) (n : ℕ) (m : ℚ) : Prop where
  /-- Every tabulated sine and cosine is within the Taylor tolerance. -/
  trig : ∀ k < 2 * n, (T.pair k).accepts ((k : ℚ) / n) = true
  /-- Every closed cell has a positive directional margin along its axis. -/
  cell : ∀ i j : Fin n, ((T.trigAt n (2 * i.val + 1) (2 * j.val + 1)).bounds m
    (haldaneMeshRadius n) (T.axis n i j)).accepts (T.axis n i j) = true
  /-- The first triangle of every cell passes the directed phase arithmetic. -/
  first : ∀ i j : Fin n, checkHaldaneTriangleArithmetic m (T.row i.val j.val).first.bound
    (T.vertex n i.val j.val) (T.vertex n (i.val + 1) j.val) (T.vertex n (i.val + 1) (j.val + 1))
    (T.row i.val j.val).first.phase = true
  /-- The second triangle of every cell passes the directed phase arithmetic. -/
  second : ∀ i j : Fin n, checkHaldaneTriangleArithmetic m (T.row i.val j.val).second.bound
    (T.vertex n i.val j.val) (T.vertex n (i.val + 1) (j.val + 1)) (T.vertex n i.val (j.val + 1))
    (T.row i.val j.val).second.phase = true

theorem Accepted.admits (hn : 0 < n) (h : T.Accepted n m) (i j : Fin n) :
    (T.trigAt n (2 * i.val + 1) (2 * j.val + 1)).admits (haldaneMeshPhase i) (haldaneMeshPhase j)
      m (haldaneMeshRadius n) (T.axis n i j) = true := by
  have ht := trigAt_accepts hn h.trig (2 * i.val + 1) (2 * j.val + 1)
  push_cast at ht
  simp only [HaldaneCellTrig.admits, haldaneMeshPhase, Bool.and_eq_true]
  exact ⟨ht, h.cell i j⟩

private theorem vertex_accepts (hn : 0 < n)
    (h : ∀ k < 2 * n, (T.pair k).accepts ((k : ℚ) / n) = true) (i j : ℕ) :
    (T.vertex n i j).trig.accepts (T.vertex n i j).phaseX (T.vertex n i j).phaseY = true := by
  have ht := trigAt_accepts hn h (2 * i) (2 * j)
  push_cast at ht
  exact ht

/-- Accepted tables exclude a zero of the analytic field on the whole chart. -/
theorem Accepted.field_ne_zero (hn : 0 < n) (h : T.Accepted n m) (p : ℝ × ℝ) :
    haldaneD 1 1 (Real.pi / 2) (m : ℝ) p ≠ 0 :=
  haldaneD_ne_zero_of_mesh_receipts hn (h.admits hn) p

/-- Accepted tables equate the continuum invariant with the lattice integer of every lower-band
frame that samples the field on the mesh. -/
theorem Accepted.analyticChern_eq [NeZero n] (h : T.Accepted n m) (F : BlochLowerBandFrame n n)
    (hF : F.dField = haldaneTorusField n m) :
    haldaneAnalyticChern m = (blochLatticeChern F.toAdmissibleBandFrame : ℝ) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hv := vertex_accepts hn h.trig
  exact haldaneAnalyticChern_eq_fhs (h.admits hn) F hF
    (haldaneBranch_eq_true_of_phase_receipts F hF (T.vertex n) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      (fun i j => (T.row i.val j.val).first.bound) (fun i j => (T.row i.val j.val).second.bound)
      (fun i j => (T.row i.val j.val).first.phase) (fun i j => (T.row i.val j.val).second.phase)
      (fun i j => checkHaldaneTrianglePhase_of_arithmetic (hv _ _) (hv _ _) (hv _ _) (h.first i j))
      (fun i j =>
        checkHaldaneTrianglePhase_of_arithmetic (hv _ _) (hv _ _) (hv _ _) (h.second i j)))

private theorem Accepted.exists_frame [NeZero n] (h : T.Accepted n m) :
    ∃ F : BlochLowerBandFrame n n, F.dField = haldaneTorusField n m ∧
      (haldaneTorusPhaseLower (n := n) (fun i j => (T.row i.val j.val).first.phase)
          (fun i j => (T.row i.val j.val).second.phase) : ℝ) ≤
        (∑ k, plaquetteArg n n (linkOfFrame F.toAdmissibleBandFrame) k) ∧
      (∑ k, plaquetteArg n n (linkOfFrame F.toAdmissibleBandFrame) k) ≤
        (haldaneTorusPhaseUpper (n := n) (fun i j => (T.row i.val j.val).first.phase)
          (fun i j => (T.row i.val j.val).second.phase) : ℝ) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hv := vertex_accepts hn h.trig
  exact exists_haldaneFrame_of_phase_windows (h.admits hn) (T.vertex n)
    (fun _ _ _ _ => ⟨rfl, rfl⟩) _ _ _ _
    (fun i j => checkHaldaneTrianglePhase_of_arithmetic (hv _ _) (hv _ _) (hv _ _) (h.first i j))
    (fun i j => checkHaldaneTrianglePhase_of_arithmetic (hv _ _) (hv _ _) (hv _ _) (h.second i j))

/-- The summed lower phase endpoints, in thousandths. -/
def lowerSum (T : HaldaneMeshTables) (n : ℕ) [NeZero n] : ℤ :=
  ∑ k : Torus n n, ((T.row k.1.val k.2.val).first.phaseLower +
    (T.row k.1.val k.2.val).second.phaseLower)

/-- The summed upper phase endpoints, in thousandths. -/
def upperSum (T : HaldaneMeshTables) (n : ℕ) [NeZero n] : ℤ :=
  ∑ k : Torus n n, ((T.row k.1.val k.2.val).first.phaseUpper +
    (T.row k.1.val k.2.val).second.phaseUpper)

private theorem torusPhaseLower_eq [NeZero n] :
    haldaneTorusPhaseLower (n := n) (fun i j => (T.row i.val j.val).first.phase)
      (fun i j => (T.row i.val j.val).second.phase) = (T.lowerSum n : ℚ) / 1000 := by
  unfold lowerSum
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => (add_div _ _ _).symm

private theorem torusPhaseUpper_eq [NeZero n] :
    haldaneTorusPhaseUpper (n := n) (fun i j => (T.row i.val j.val).first.phase)
      (fun i j => (T.row i.val j.val).second.phase) = (T.upperSum n : ℚ) / 1000 := by
  unfold upperSum
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => (add_div _ _ _).symm

/-- Accepted tables provide a sampled lower-band frame whose phase sum lies between the summed
table endpoints. -/
theorem Accepted.exists_frame_sum_bounds [NeZero n] (h : T.Accepted n m) :
    ∃ F : BlochLowerBandFrame n n, F.dField = haldaneTorusField n m ∧
      (T.lowerSum n : ℝ) / 1000 ≤
        (∑ k, plaquetteArg n n (linkOfFrame F.toAdmissibleBandFrame) k) ∧
      (∑ k, plaquetteArg n n (linkOfFrame F.toAdmissibleBandFrame) k) ≤
        (T.upperSum n : ℝ) / 1000 := by
  obtain ⟨F, hF, h₁, h₂⟩ := h.exists_frame
  rw [torusPhaseLower_eq] at h₁
  rw [torusPhaseUpper_eq] at h₂
  push_cast at h₁ h₂
  exact ⟨F, hF, h₁, h₂⟩

/-- Accepted tables with total phase in `(-9, -3)` give continuum Chern number minus one. -/
theorem Accepted.analyticChern_eq_neg_one [NeZero n] (h : T.Accepted n m)
    (hlo : -9000 < T.lowerSum n) (hhi : T.upperSum n < -3000) : haldaneAnalyticChern m = -1 := by
  obtain ⟨F, hF, h₁, h₂⟩ := h.exists_frame_sum_bounds
  have hlo' : (-9000 : ℝ) < T.lowerSum n := by exact_mod_cast hlo
  have hhi' : (T.upperSum n : ℝ) < -3000 := by exact_mod_cast hhi
  rw [h.analyticChern_eq F hF, blochLatticeChern_eq_neg_one_of_phase_window _
    (by linarith only [h₁, hlo']) (by linarith only [h₂, hhi'])]
  norm_num

/-- Accepted tables with total phase in `(-3, 3)` give continuum Chern number zero. -/
theorem Accepted.analyticChern_eq_zero [NeZero n] (h : T.Accepted n m)
    (hlo : -3000 < T.lowerSum n) (hhi : T.upperSum n < 3000) : haldaneAnalyticChern m = 0 := by
  obtain ⟨F, hF, h₁, h₂⟩ := h.exists_frame_sum_bounds
  have hlo' : (-3000 : ℝ) < T.lowerSum n := by exact_mod_cast hlo
  have hhi' : (T.upperSum n : ℝ) < 3000 := by exact_mod_cast hhi
  rw [h.analyticChern_eq F hF, blochLatticeChern_eq_zero_of_phase_window _
    (by linarith only [h₁, hlo']) (by linarith only [h₂, hhi'])]
  norm_num

end HaldaneMeshTables

end SKEFTHawking.TopologicalBand
