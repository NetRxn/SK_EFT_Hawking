import SKEFTHawking.FigureEightKnot
import SKEFTHawking.PolyQuotQCharacterisation
import SKEFTHawking.SU2kSMatrix

/-!
# Ising Hopf traces in the cyclotomic coefficient representation

Labels are ordered as vacuum, σ, ψ. For each ordered pair we trace the two consecutive
braids, weighting each allowed fusion channel by its quantum dimension. Kitaev,
Ann. Phys. 321 (2006), Appendix E, gives the modular data and ribbon conventions.
-/

namespace SKEFTHawking.IsingHopfTrace

open QCyc16 IsingBraiding

private def reducedPower (m : ℕ) (k : Fin 8) : ℚ :=
  if m < 8 then (if k.val = m then 1 else 0) else (if k.val = m - 8 then -1 else 0)

/-- All powers occurring in a product have degree at most fourteen. -/
private theorem power_table : ∀ (m : Fin 15) (k : Fin 8),
    ((PolyQuotQ.buildPowerTable reduction)[m.val]!)[k.val]! = reducedPower m.val k := by
  let table := PolyQuotQ.buildPowerTable reduction
  have base (m : ℕ) (hm : m < 8) (k : Fin 8) :
      (table[m]!)[k.val]! = reducedPower m k := by
    simpa [reducedPower, hm, table] using PolyQuotQ.buildPowerTable_getElem!_lt reduction m hm k
  have shifted (m : Fin 14) (k : Fin 8) :
      (if k.val = 0 then 0 else reducedPower m ⟨k.val - 1, by omega⟩) +
        reducedPower m 7 * reduction k = reducedPower (m.val + 1) k := by
    revert m k
    decide +kernel
  have next (m : Fin 14) (h : ∀ k : Fin 8, (table[m.val]!)[k.val]! = reducedPower m k)
      (heq : table[m.val + 1]! = PolyQuotQ.shiftByXArr reduction table[m.val]!) (k : Fin 8) :
      (table[m.val + 1]!)[k.val]! = reducedPower (m.val + 1) k := by
    rw [heq]
    simp only [PolyQuotQ.shiftByXArr, show 0 < 8 by decide, ↓reduceDIte, Array.getElem!_ofFn]
    have htop : (table[m.val]!)[8 - 1]! = reducedPower m 7 := h 7
    have hprev : (table[m.val]!)[k.val - 1]! = reducedPower m ⟨k.val - 1, by omega⟩ :=
      h ⟨k.val - 1, by omega⟩
    rw [htop, hprev]
    exact shifted m k
  intro m k
  suffices hall : ∀ (j : ℕ), j < 15 → ∀ i : Fin 8, (table[j]!)[i.val]! = reducedPower j i by
    exact hall m.val m.isLt k
  intro j
  induction j with
  | zero => exact fun _ ↦ base 0 (by decide)
  | succ j ih =>
    intro hj
    by_cases hlow : j + 1 < 8
    · exact base _ hlow
    apply next ⟨j, by omega⟩ (ih (by omega))
    by_cases hb : j = 7
    · subst j
      exact PolyQuotQ.buildPowerTable_getElem!_boundary reduction (by decide)
    · obtain ⟨d, rfl⟩ : ∃ d, j = 8 + d := ⟨j - 8, by omega⟩
      exact PolyQuotQ.buildPowerTable_getElem!_step reduction d (by omega)

private theorem product_coeff (x y : QCyc16) (k : Fin 8) :
    (x * y).toPoly.coeffs k = ∑ p : Fin 8, ∑ q : Fin 8,
      x.toPoly.coeffs p * y.toPoly.coeffs q * reducedPower (p.val + q.val) k := by
  have h (v : PolyQuotQ 8) : (ofPoly v).toPoly.coeffs k = v.coeffs k := by
    fin_cases k <;> rfl
  rw [show x * y = ofPoly (PolyQuotQ.mulReduce 8 reduction x.toPoly y.toPoly) from rfl,
    h, PolyQuotQ.mulReduce_coeffs]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [power_table ⟨p.val + q.val, by omega⟩ k]

private theorem ext_coeff {x y : QCyc16} (h : ∀ k, x.toPoly.coeffs k = y.toPoly.coeffs k) :
    x = y := by
  exact QCyc16.ext (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7)

private def sum8 (f : Fin 8 → ℚ) : ℚ :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7))))))

private theorem sum8_spec (f : Fin 8 → ℚ) : ∑ i, f i = sum8 f := by
  simp [Fin.sum_univ_succ, sum8]

private def weighted (a b : ℚ) := if a = 0 then 0 else a * b

private theorem certify {x y z : QCyc16}
    (h : ∀ k : Fin 8, (sum8 fun p ↦ weighted (x.toPoly.coeffs p)
      (sum8 fun q ↦ weighted (y.toPoly.coeffs q) (reducedPower (p.val + q.val) k))) =
        z.toPoly.coeffs k) : x * y = z := by
  apply ext_coeff
  intro k
  rw [product_coeff, ← h]
  have hw (a b : ℚ) : weighted a b = a * b := by by_cases ha : a = 0 <;> simp [weighted, ha]
  simp only [hw, ← sum8_spec, Finset.mul_sum, mul_assoc]

private def certMul (x y : QCyc16) : QCyc16 :=
  ofPoly ⟨fun k ↦ sum8 fun p ↦ weighted (x.toPoly.coeffs p)
    (sum8 fun q ↦ weighted (y.toPoly.coeffs q) (reducedPower (p.val + q.val) k))⟩

private theorem certMul_spec (x y : QCyc16) : x * y = certMul x y := by
  apply certify
  intro k
  fin_cases k <;> rfl

/-- Ising quantum dimensions in the ordered basis (1, σ, ψ). -/
def dimension (c : Fin 3) : QCyc16 := ![1, sqrt2, 1] c

/-- Ordered R symbols on multiplicity-one channels, with zero on absent channels.
The mixed σψ and ψσ entries use the symmetric gauge of `IsingBraiding.R_sigma_psi`. -/
def braid (a b c : Fin 3) : QCyc16 :=
  match a.val, b.val, c.val with
  | 0, j, k | j, 0, k => if j = k then 1 else 0
  | 1, 1, 0 => R1_sigma
  | 1, 1, 2 => Rpsi_sigma
  | 1, 2, 1 | 2, 1, 1 => R_sigma_psi
  | 2, 2, 0 => R_psi_psi
  | _, _, _ => 0

private def copies : ℕ → QCyc16 → QCyc16
  | 0, _ => 0
  | n + 1, x => x + copies n x

/-- Quantum trace with explicit fusion multiplicities, object dimensions and both ordered
braids. The three summands exhaust the level-two simple objects. -/
def fusionTrace (multiplicity : Fin 3 → ℕ) (d forward backward : Fin 3 → QCyc16) : QCyc16 :=
  let term c := copies (multiplicity c) (d c * (forward c * backward c))
  term 0 + term 1 + term 2

/-- Rational coordinates of the independently tabulated unnormalized Ising matrix.
An entry (u,v) represents u + v√2. -/
def twiceSCoordinates : Matrix (Fin 3) (Fin 3) (ℚ × ℚ) :=
  !![(1,0), (0,1), (1,0); (0,1), (0,0), (0,-1); (1,0), (0,-1), (1,0)]

/-- u + v√2 in the ordered basis 1,ζ,…,ζ⁷, using √2 = ζ² − ζ⁶. -/
def cyclotomicValue (p : ℚ × ℚ) : QCyc16 := ⟨p.1, 0, p.2, 0, 0, 0, -p.2, 0⟩

/-- The same two rational coordinates in the real embedding with positive √2. -/
noncomputable def realValue (p : ℚ × ℚ) : ℝ := p.1 + p.2 * Real.sqrt 2

/-- All nine fusion-weighted oriented Hopf traces in the shipped cyclotomic arithmetic. -/
theorem oriented_trace_table (a b : Fin 3) :
    fusionTrace (su2kFusion 2 a b) dimension (braid a b) (braid b a) =
      cyclotomicValue (twiceSCoordinates a b) := by
  unfold fusionTrace
  simp only [certMul_spec]
  fin_cases a <;> fin_cases b <;> decide +kernel

/-- The coefficient table independently represents twice the existing real level-two S-matrix. -/
theorem coordinates_match_modular_S (a b : Fin 3) :
    realValue (twiceSCoordinates a b) = 2 * S_k2 a b := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  fin_cases a <;> fin_cases b <;> norm_num [realValue, twiceSCoordinates, S_k2] <;>
    field_simp <;> norm_num [← sq]

/-- In each entry the cyclotomic trace and 2S share the same exact coordinates in ℚ(√2).
The two equalities compare the entire cyclotomic value, including all eight coefficients. -/
theorem hopf_trace_matches_modular_S (a b : Fin 3) :
    ∃ p : ℚ × ℚ, fusionTrace (su2kFusion 2 a b) dimension (braid a b) (braid b a) =
      cyclotomicValue p ∧ realValue p = 2 * S_k2 a b :=
  ⟨_, oriented_trace_table a b, coordinates_match_modular_S a b⟩

/-- The two σσ monodromies are opposite, nonidentity phases. Their vanishing trace
records cancellation between the vacuum and ψ channels. -/
theorem sigma_channel_cancellation :
    let u := braid 1 1 0 * braid 1 1 0
    let v := braid 1 1 2 * braid 1 1 2
    u = ⟨0, 0, 0, 0, 0, 0, -1, 0⟩ ∧ v = ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ ∧
    u = -v ∧ u ≠ 1 ∧ v ≠ 1 ∧ u ≠ 0 ∧ v ≠ 0 := by
  simp only [certMul_spec]
  decide +kernel

/-- The previously computed scalar trace is the σσ entry of the full ordered comparison. -/
theorem shipped_sigma_trace :
    quantum_trace_R2 = fusionTrace (su2kFusion 2 1 1) dimension (braid 1 1) (braid 1 1) := by
  rw [oriented_trace_table]
  unfold quantum_trace_R2
  simp only [certMul_spec]
  decide +kernel

/-- Replacing the ψ-channel braid ζ³ with ζ² destroys the vanishing σσ entry. -/
theorem changed_psi_phase_breaks_trace :
    let changed (c : Fin 3) := if c = 2 then (⟨0, 0, 1, 0, 0, 0, 0, 0⟩ : QCyc16) else braid 1 1 c
    fusionTrace (su2kFusion 2 1 1) dimension changed changed ≠
      cyclotomicValue (twiceSCoordinates 1 1) := by
  unfold fusionTrace
  simp only [certMul_spec]
  decide +kernel

/-- In the figure-eight recoupling matrix the leading F-entry is 1/dσ. The total dimension
of the Ising model is 2. These are the distinct normalizations used by the two calculations. -/
theorem figure_eight_normalization :
    FigureEightKnot.F_matrix.a00 * dimension 1 = 1 ∧
    Real.sqrt ((1 : ℝ) * 1 + Real.sqrt 2 * Real.sqrt 2 + 1 * 1) = 2 := by
  constructor
  · rw [certMul_spec]
    decide +kernel
  · rw [SU2kMTC.ising_global_dim_sq]
    norm_num

open FigureEightKnot

/-- Number of three-σ paths through intermediate charge `m` to final charge `c`. -/
def threeSigmaPaths (m c : Fin 3) : ℕ := su2kFusion 2 1 1 m * su2kFusion 2 m 1 c

/-- Both paths end at σ. Their intermediate charges are the vacuum and ψ. -/
theorem three_sigma_path_table (m c : Fin 3) :
    threeSigmaPaths m c = !![0,1,0; 0,0,0; 0,1,0] m c := by
  fin_cases m <;> fin_cases c <;> decide

/-- The block sizes, indexed by final charge, are (0,2,0). -/
theorem three_sigma_multiplicities (c : Fin 3) :
    (∑ m : Fin 3, threeSigmaPaths m c) = ![0,2,0] c := by
  simp_rw [three_sigma_path_table]
  fin_cases c <;> decide

/-- Close the braid by weighting the trace of each final-charge block by its dimension.
The two diagonal entries correspond to the intermediate vacuum and ψ paths. -/
def threeSigmaBlockTrace (M : Mat2) : QCyc16 :=
  let block (c : Fin 3) := copies (threeSigmaPaths 0 c) M.a00 + copies (threeSigmaPaths 2 c) M.a11
  dimension 0 * block 0 + dimension 1 * block 1 + dimension 2 * block 2

private theorem add_zero_cyc (x : QCyc16) : x + 0 = x := by
  ext <;> change _ + (0 : ℚ) = _ <;> exact add_zero _

private theorem zero_add_cyc (x : QCyc16) : 0 + x = x := by
  ext <;> change (0 : ℚ) + _ = _ <;> exact zero_add _

/-- The fusion table makes the full block closure equal to dσ times the ordinary trace. -/
theorem three_sigma_block_trace_eq (M : Mat2) :
    threeSigmaBlockTrace M = dimension 1 * Mat2.tr M := by
  have h0 : dimension 0 * 0 = 0 := by rw [certMul_spec]; decide +kernel
  have h2 : dimension 2 * 0 = 0 := by rw [certMul_spec]; decide +kernel
  simp [threeSigmaBlockTrace, three_sigma_path_table, copies, Mat2.tr, add_zero_cyc,
    zero_add_cyc, h0, h2]

private def certMatMul (A B : Mat2) : Mat2 :=
  ⟨certMul A.a00 B.a00 + certMul A.a01 B.a10, certMul A.a00 B.a01 + certMul A.a01 B.a11,
   certMul A.a10 B.a00 + certMul A.a11 B.a10, certMul A.a10 B.a01 + certMul A.a11 B.a11⟩

private theorem certMatMul_spec (A B : Mat2) : A * B = certMatMul A B := by
  change Mat2.mul A B = _
  simp only [Mat2.mul, certMatMul, certMul_spec]

/-- Ordinary trace on the two-dimensional outgoing σ block of the shipped braid word. -/
theorem figure_eight_block_ordinary_trace : Mat2.tr figure_eight_matrix = -1 := by
  unfold figure_eight_matrix sigma2_inv
  simp only [certMatMul_spec]
  decide +kernel

/-- With writhe zero the figure-eight closure is −dσ. Reducing by the unknot dimension
with the shipped reciprocal F₀₀ gives −1. -/
theorem figure_eight_block_closure :
    threeSigmaBlockTrace figure_eight_matrix = -dimension 1 ∧
    threeSigmaBlockTrace figure_eight_matrix * F_matrix.a00 = -1 := by
  rw [three_sigma_block_trace_eq, figure_eight_block_ordinary_trace]
  simp only [certMul_spec]
  decide +kernel

/-- Closing three identity strands yields 2dσ = dσ³, the dimension of three σ objects. -/
theorem three_sigma_identity_closure :
    threeSigmaBlockTrace Mat2.one = dimension 1 + dimension 1 ∧
    threeSigmaBlockTrace Mat2.one = dimension 1 * dimension 1 * dimension 1 := by
  rw [three_sigma_block_trace_eq]
  simp only [certMul_spec]
  constructor <;> ext <;> decide +kernel

end SKEFTHawking.IsingHopfTrace
