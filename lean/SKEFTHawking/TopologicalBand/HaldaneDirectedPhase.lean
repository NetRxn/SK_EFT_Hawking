import SKEFTHawking.TopologicalBand.HaldaneCellIntervals
import SKEFTHawking.TopologicalBand.HaldaneTriangleTraceBounds
import SKEFTHawking.TopologicalBand.RationalArctanBounds

/-!
# Directed phase enclosures for Haldane triangles

Exact rational checks combine the vertex trigonometry and norm inputs, bound
the real and imaginary parts of the norm-cleared occupied triangle trace, and
enclose its principal phase through the imaginary-to-real ratio. An accepted
enclosure applies to the actual chart field at the three supplied vertices.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix SKEFTHawking.GrapheneBand SKEFTHawking.Topological

private structure ScalarError (R δ actual approx : ℝ) : Prop where
  actual_bound : |actual| ≤ R
  approx_bound : |approx| ≤ R
  error : |actual - approx| ≤ δ

private theorem product_lower {R δ x y z X Y Z : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hx : ScalarError R δ x X) (hy : ScalarError R δ y Y) (hz : ScalarError R δ z Z) :
    X * Y * Z - 3 * δ * R ^ 2 ≤ x * y * z := by
  have hterm (a b c : ℝ) (ha : |a| ≤ δ) (hb : |b| ≤ R) (hc : |c| ≤ R) :
      |a * b * c| ≤ δ * R * R := by
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hδ) hc (abs_nonneg _)
      (mul_nonneg hδ hR)
  have h₁ := hterm (x - X) y z hx.error hy.actual_bound hz.actual_bound
  have h₂ : |X * (y - Y) * z| ≤ δ * R * R := by
    rw [mul_comm X]
    exact hterm _ _ _ hy.error hx.approx_bound hz.actual_bound
  have h₃ : |X * Y * (z - Z)| ≤ δ * R * R := by
    rw [mul_comm (X * Y), ← mul_assoc]
    exact hterm _ _ _ hz.error hx.approx_bound hy.approx_bound
  have heq : x * y * z - X * Y * Z =
      (x - X) * y * z + X * (y - Y) * z + X * Y * (z - Z) := by ring
  have herr : |x * y * z - X * Y * Z| ≤ 3 * δ * R ^ 2 := by
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    have hadd := abs_add_le ((x - X) * y * z) (X * (y - Y) * z)
    linarith only [h₁, h₂, h₃, hadd]
  linarith only [(abs_le.mp herr).1]

/-- Real part of the norm-cleared triangle expression, evaluated over rationals or reals. -/
def clearedTriangleReal {α : Type*} [CommRing α]
    (a b c : Fin 3 → α) (ra rb rc : α) : α :=
  ra * rb * rc + rc * (a ⬝ᵥ b) + ra * (b ⬝ᵥ c) + rb * (c ⬝ᵥ a)

private theorem triangleReal_lower {R δ : ℝ} {a b c A B C : Fin 3 → ℝ}
    {ra rb rc rA rB rC : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (ha : ∀ i, ScalarError R δ (a i) (A i)) (hb : ∀ i, ScalarError R δ (b i) (B i))
    (hc : ∀ i, ScalarError R δ (c i) (C i))
    (hN₁ : ScalarError R δ ra rA) (hN₂ : ScalarError R δ rb rB)
    (hN₃ : ScalarError R δ rc rC) :
    clearedTriangleReal A B C rA rB rC - 30 * δ * R ^ 2 ≤
      clearedTriangleReal a b c ra rb rc := by
  have n := product_lower hR hδ hN₁ hN₂ hN₃
  have ab i := product_lower hR hδ hN₃ (ha i) (hb i)
  have bc i := product_lower hR hδ hN₁ (hb i) (hc i)
  have ca i := product_lower hR hδ hN₂ (hc i) (ha i)
  simp only [clearedTriangleReal, dotProduct, Fin.sum_univ_three]
  linarith only [n, ab 0, ab 1, ab 2, bc 0, bc 1, bc 2, ca 0, ca 1, ca 2]

private theorem normSq_errors {R δ : ℝ} {actual approx : Fin 3 → ℝ}
    (hR : 0 ≤ R)
    (h : ∀ i, ScalarError R δ (actual i) (approx i)) :
    |dNormSq actual - dNormSq approx| ≤ 6 * R * δ := by
  have term (i : Fin 3) : |actual i ^ 2 - approx i ^ 2| ≤ 2 * R * δ := by
    rw [show actual i ^ 2 - approx i ^ 2 = (actual i + approx i) * (actual i - approx i) by ring,
      abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) (h i).error (abs_nonneg _) (by positivity)
    linarith only [(h i).actual_bound, (h i).approx_bound]
  simp only [dNormSq]
  rw [show actual 0 ^ 2 + actual 1 ^ 2 + actual 2 ^ 2 -
      (approx 0 ^ 2 + approx 1 ^ 2 + approx 2 ^ 2) =
      (actual 0 ^ 2 - approx 0 ^ 2) + (actual 1 ^ 2 - approx 1 ^ 2) +
        (actual 2 ^ 2 - approx 2 ^ 2) by ring]
  refine (abs_add_le _ _).trans ?_
  have hadd := abs_add_le (actual 0 ^ 2 - approx 0 ^ 2) (actual 1 ^ 2 - approx 1 ^ 2)
  linarith only [term 0, term 1, term 2, hadd]

private theorem norm_error_of_sq_bounds {R ε δ r : ℝ} {a A : Fin 3 → ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (ha : ∀ i, ScalarError R ε (a i) (A i))
    (hlo : (r - δ) ^ 2 ≤ dNormSq A - 6 * R * ε)
    (hhi : dNormSq A + 6 * R * ε ≤ (r + δ) ^ 2)
    (hn : 0 ≤ r) (hbound : r + δ ≤ R) :
    ScalarError R δ (Real.sqrt (dNormSq a)) r := by
  have hsq := abs_le.mp (normSq_errors hR ha)
  have below : r - δ ≤ Real.sqrt (dNormSq a) := Real.le_sqrt_of_sq_le (by linarith)
  have above : Real.sqrt (dNormSq a) ≤ r + δ :=
    (Real.sqrt_le_left (by positivity)).mpr (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact above.trans hbound
  · rw [abs_of_nonneg hn]
    linarith only [hδ, hbound]
  · rw [abs_le]
    constructor <;> linarith only [below, above]

private def fieldError : ℚ := 6 / 10 ^ 9
private def lengthError : ℚ := 1 / 10 ^ 6

private theorem HaldaneCellTrig.coordinate_error {t : HaldaneCellTrig} {qx qy : ℚ}
    (h : t.accepts qx qy = true) (m : ℚ) (i : Fin 3) :
    |haldaneD 1 1 (Real.pi / 2) m (haldaneChartCenter qx qy) i -
      (t.approxField m i : ℝ)| ≤ (fieldError : ℝ) := by
  simp only [HaldaneCellTrig.accepts, Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, hdiff⟩ := h
  obtain ⟨hsx, hcx⟩ := HaldaneTrigPair.errors hx
  obtain ⟨hsy, hcy⟩ := HaldaneTrigPair.errors hy
  obtain ⟨hsd, _⟩ := HaldaneTrigPair.errors hdiff
  let p := haldaneChartCenter qx qy
  have hphase : ((qy - qx : ℚ) : ℝ) * Real.pi = p.2 - p.1 := by
    unfold p haldaneChartCenter
    push_cast
    ring
  change |Real.sin (p.1) - (t.x.sine : ℝ)| ≤ _ at hsx
  change |Real.cos (p.1) - (t.x.cosine : ℝ)| ≤ _ at hcx
  change |Real.sin (p.2) - (t.y.sine : ℝ)| ≤ _ at hsy
  change |Real.cos (p.2) - (t.y.cosine : ℝ)| ≤ _ at hcy
  rw [hphase] at hsd
  change |haldaneD 1 1 (Real.pi / 2) m p i - (t.approxField m i : ℝ)| ≤ _
  fin_cases i <;>
    simp [haldaneD, structureFactor_re, structureFactor_im, haldaneNNN, Real.sin_pi_div_two,
      HaldaneCellTrig.approxField, fieldError, abs_le] <;>
    constructor <;>
    linarith only [(abs_le.mp hsx).1, (abs_le.mp hsx).2, (abs_le.mp hcx).1, (abs_le.mp hcx).2,
      (abs_le.mp hsy).1, (abs_le.mp hsy).2, (abs_le.mp hcy).1, (abs_le.mp hcy).2,
      (abs_le.mp hsd).1, (abs_le.mp hsd).2]

/-- The rational input supplies a verified trigonometric field and a proposed norm. -/
structure HaldaneVertexReceipt where
  phaseX : ℚ
  phaseY : ℚ
  trig : HaldaneCellTrig
  norm : ℚ

private def rationalNormSq (d : Fin 3 → ℚ) : ℚ := d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2

private def HaldaneVertexReceipt.field (v : HaldaneVertexReceipt) (m : ℚ) : Fin 3 → ℚ :=
  v.trig.approxField m

noncomputable def HaldaneVertexReceipt.actual (v : HaldaneVertexReceipt) (m : ℚ) : Fin 3 → ℝ :=
  haldaneD 1 1 (Real.pi / 2) m (haldaneChartCenter v.phaseX v.phaseY)

def HaldaneVertexReceipt.accepts (v : HaldaneVertexReceipt) (m R : ℚ) : Bool :=
  v.trig.accepts v.phaseX v.phaseY &&
    decide ((∀ i, |v.field m i| + fieldError ≤ R) ∧ 0 ≤ v.norm ∧ v.norm + lengthError ≤ R ∧
      (v.norm - lengthError) ^ 2 ≤ rationalNormSq (v.field m) - 6 * R * fieldError ∧
      rationalNormSq (v.field m) + 6 * R * fieldError ≤ (v.norm + lengthError) ^ 2)

private theorem HaldaneVertexReceipt.enclosures {v : HaldaneVertexReceipt} {m R : ℚ}
    (hR : 0 ≤ R) (h : v.accepts m R = true) :
    (∀ i, ScalarError R lengthError (v.actual m i) (v.field m i)) ∧
      ScalarError R lengthError (Real.sqrt (dNormSq (v.actual m))) v.norm := by
  simp only [HaldaneVertexReceipt.accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htrig, hfield, hnorm, hbound, hlo, hhi⟩ := h
  have field_le (i : Fin 3) : |(v.field m i : ℝ)| + (fieldError : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast hfield i
  have he (i : Fin 3) : ScalarError R fieldError (v.actual m i) (v.field m i) := by
    have herr := HaldaneCellTrig.coordinate_error htrig m i
    change |v.actual m i - (v.field m i : ℝ)| ≤ _ at herr
    have hactual := calc
      |v.actual m i| ≤ |v.actual m i - (v.field m i : ℝ)| + |(v.field m i : ℝ)| := by
        simpa only [sub_add_cancel] using abs_add_le (v.actual m i - (v.field m i : ℝ))
          (v.field m i : ℝ)
      _ ≤ R := by linarith only [herr, field_le i]
    refine ⟨hactual, ?_, herr⟩
    linarith only [field_le i, show (0 : ℝ) ≤ (fieldError : ℝ) by norm_num [fieldError]]
  have hd : (fieldError : ℝ) ≤ (lengthError : ℝ) := by norm_num [fieldError, lengthError]
  refine ⟨fun i => ⟨(he i).actual_bound, (he i).approx_bound, ((he i).error).trans hd⟩, ?_⟩
  apply norm_error_of_sq_bounds (by exact_mod_cast hR) (by norm_num [lengthError]) he
  · simp only [dNormSq]
    exact_mod_cast hlo
  · simp only [dNormSq]
    exact_mod_cast hhi
  · exact_mod_cast hnorm
  · exact_mod_cast hbound

/-- A single rational radius bounds the twelve scalar entries in the cleared real part. -/
def checkHaldaneTriangleReal (m R : ℚ) (a b c : HaldaneVertexReceipt) : Bool :=
  decide (0 ≤ R) && a.accepts m R && b.accepts m R && c.accepts m R &&
    decide (30 * lengthError * R ^ 2 <
      clearedTriangleReal (a.field m) (b.field m) (c.field m) a.norm b.norm c.norm)

theorem checkHaldaneTriangleReal_sound {m R : ℚ} {a b c : HaldaneVertexReceipt}
    (h : checkHaldaneTriangleReal m R a b c = true) :
    0 < (occupiedTriangleNumerator (a.actual m) (b.actual m) (c.actual m)).re := by
  simp only [checkHaldaneTriangleReal, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hR, ha⟩, hb⟩, hc⟩, hmargin⟩ := h
  obtain ⟨hA, hNA⟩ := HaldaneVertexReceipt.enclosures hR ha
  obtain ⟨hB, hNB⟩ := HaldaneVertexReceipt.enclosures hR hb
  obtain ⟨hC, hNC⟩ := HaldaneVertexReceipt.enclosures hR hc
  have hlow := triangleReal_lower (by exact_mod_cast hR) (by norm_num [lengthError])
    hA hB hC hNA hNB hNC
  have hmargin' : 30 * (lengthError : ℝ) * (R : ℝ) ^ 2 <
      clearedTriangleReal (fun i => (a.field m i : ℝ)) (fun i => (b.field m i : ℝ))
        (fun i => (c.field m i : ℝ)) (a.norm : ℝ) (b.norm : ℝ) (c.norm : ℝ) := by
    simp only [clearedTriangleReal, dotProduct, Fin.sum_univ_three] at hmargin ⊢
    exact_mod_cast hmargin
  simp only [occupiedTriangleNumerator, clearedOccupiedTrace, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    clearedTriangleReal] at hlow hmargin' ⊢
  linarith only [hlow, hmargin']

private theorem ScalarError.symm {R δ a A : ℝ} (h : ScalarError R δ a A) :
    ScalarError R δ A a :=
  ⟨h.approx_bound, h.actual_bound, (abs_sub_comm A a).le.trans h.error⟩

private theorem ScalarError.neg {R δ a A : ℝ} (h : ScalarError R δ a A) :
    ScalarError R δ (-a) (-A) :=
  ⟨by simpa using h.actual_bound, by simpa using h.approx_bound, by
    rw [neg_sub_neg, abs_sub_comm A a]
    exact h.error⟩

private def clearedTriangleImag {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  -(a ⬝ᵥ (b ⨯₃ c))

private theorem triangleImag_lower {R δ : ℝ} {a b c A B C : Fin 3 → ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (ha : ∀ i, ScalarError R δ (a i) (A i)) (hb : ∀ i, ScalarError R δ (b i) (B i))
    (hc : ∀ i, ScalarError R δ (c i) (C i)) :
    clearedTriangleImag A B C - 18 * δ * R ^ 2 ≤ clearedTriangleImag a b c := by
  have h01 := product_lower hR hδ (ha 0).neg (hb 1) (hc 2)
  have h02 := product_lower hR hδ (ha 0) (hb 2) (hc 1)
  have h11 := product_lower hR hδ (ha 1).neg (hb 2) (hc 0)
  have h12 := product_lower hR hδ (ha 1) (hb 0) (hc 2)
  have h21 := product_lower hR hδ (ha 2).neg (hb 0) (hc 1)
  have h22 := product_lower hR hδ (ha 2) (hb 1) (hc 0)
  simp only [clearedTriangleImag, dotProduct, Fin.sum_univ_three, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linarith only [h01, h02, h11, h12, h21, h22]

private theorem scaled_error {a A e q : ℝ} (h : |a - A| ≤ e) :
    q * A - |q| * e ≤ q * a ∧ q * a ≤ q * A + |q| * e := by
  have h' : |q * a - q * A| ≤ |q| * e := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg q)
  obtain ⟨lo, hi⟩ := abs_le.mp h'
  constructor <;> linarith only [lo, hi]

private theorem arg_bounds_of_directed_slope {z : ℂ} {x y ex ey qlo qhi : ℝ}
    (hre : |z.re - x| ≤ ex) (him : |z.im - y| ≤ ey)
    (hpos : 0 < x - ex)
    (hlo : qlo * x + |qlo| * ex ≤ y - ey)
    (hhi : y + ey ≤ qhi * x - |qhi| * ex) :
    Real.arctan qlo ≤ z.arg ∧ z.arg ≤ Real.arctan qhi := by
  have hz : 0 < z.re := by linarith only [hpos, (abs_le.mp hre).1]
  have hLo : qlo * z.re ≤ z.im := by
    linarith only [hlo, (scaled_error (q := qlo) hre).2, (abs_le.mp him).1]
  have hHi : z.im ≤ qhi * z.re := by
    linarith only [hhi, (scaled_error (q := qhi) hre).1, (abs_le.mp him).2]
  rw [arg_eq_arctan_of_positive_real hz]
  exact ⟨Real.arctan_mono ((le_div_iff₀ hz).mpr hLo),
    Real.arctan_mono ((div_le_iff₀ hz).mpr hHi)⟩

/-- Rounded endpoints for the tangent of the phase and for the phase itself. -/
structure HaldaneDirectedPhase where
  slopeLower : ℚ
  slopeUpper : ℚ
  phaseLower : ℚ
  phaseUpper : ℚ

/-- Check the full occupied-triangle phase enclosure with rational arithmetic. -/
def checkHaldaneTrianglePhase (m R : ℚ) (a b c : HaldaneVertexReceipt)
    (phase : HaldaneDirectedPhase) : Bool :=
  let x := clearedTriangleReal (a.field m) (b.field m) (c.field m) a.norm b.norm c.norm
  let y := clearedTriangleImag (a.field m) (b.field m) (c.field m)
  let ex := 30 * lengthError * R ^ 2
  let ey := 18 * lengthError * R ^ 2
  decide (0 ≤ R) && a.accepts m R && b.accepts m R && c.accepts m R &&
    decide (0 < x - ex ∧
      phase.slopeLower * x + |phase.slopeLower| * ex ≤ y - ey ∧
      y + ey ≤ phase.slopeUpper * x - |phase.slopeUpper| * ex ∧
      phase.phaseLower ≤ (checkedArctanBounds phase.slopeLower).1 ∧
      (checkedArctanBounds phase.slopeUpper).2 ≤ phase.phaseUpper)

/-- The phase receipt also certifies that the actual triangle is in the right half-plane. -/
theorem checkHaldaneTrianglePhase_real_positive {m R : ℚ} {a b c : HaldaneVertexReceipt}
    {phase : HaldaneDirectedPhase} (h : checkHaldaneTrianglePhase m R a b c phase = true) :
    0 < (occupiedTriangleNumerator (a.actual m) (b.actual m) (c.actual m)).re := by
  apply checkHaldaneTriangleReal_sound (R := R)
  simp only [checkHaldaneTrianglePhase, checkHaldaneTriangleReal, Bool.and_eq_true,
    decide_eq_true_eq, sub_pos] at h ⊢
  exact ⟨h.1, h.2.1⟩

theorem checkHaldaneTrianglePhase_sound {m R : ℚ} {a b c : HaldaneVertexReceipt}
    {phase : HaldaneDirectedPhase} (h : checkHaldaneTrianglePhase m R a b c phase = true) :
    (phase.phaseLower : ℝ) ≤ (occupiedTriangleNumerator (a.actual m) (b.actual m) (c.actual m)).arg ∧
      (occupiedTriangleNumerator (a.actual m) (b.actual m) (c.actual m)).arg ≤ (phase.phaseUpper : ℝ) := by
  simp only [checkHaldaneTrianglePhase, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hR, ha⟩, hb⟩, hc⟩, hpos, hlo, hhi, hangLo, hangHi⟩ := h
  obtain ⟨hA, hNA⟩ := HaldaneVertexReceipt.enclosures hR ha
  obtain ⟨hB, hNB⟩ := HaldaneVertexReceipt.enclosures hR hb
  obtain ⟨hC, hNC⟩ := HaldaneVertexReceipt.enclosures hR hc
  have hR' : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hδ : (0 : ℝ) ≤ (lengthError : ℝ) := by norm_num [lengthError]
  let z := occupiedTriangleNumerator (a.actual m) (b.actual m) (c.actual m)
  let x := clearedTriangleReal (fun i => (a.field m i : ℝ)) (fun i => (b.field m i : ℝ))
    (fun i => (c.field m i : ℝ)) (a.norm : ℝ) (b.norm : ℝ) (c.norm : ℝ)
  let y := clearedTriangleImag (fun i => (a.field m i : ℝ)) (fun i => (b.field m i : ℝ))
    (fun i => (c.field m i : ℝ))
  let ex := 30 * (lengthError : ℝ) * (R : ℝ) ^ 2
  let ey := 18 * (lengthError : ℝ) * (R : ℝ) ^ 2
  have hx : |z.re - x| ≤ ex := by
    have hl := triangleReal_lower hR' hδ hA hB hC hNA hNB hNC
    have hu := triangleReal_lower hR' hδ (fun i => (hA i).symm) (fun i => (hB i).symm)
      (fun i => (hC i).symm) hNA.symm hNB.symm hNC.symm
    have he : z.re = clearedTriangleReal (a.actual m) (b.actual m) (c.actual m)
        (Real.sqrt (dNormSq (a.actual m))) (Real.sqrt (dNormSq (b.actual m)))
        (Real.sqrt (dNormSq (c.actual m))) := by
      simp [z, occupiedTriangleNumerator, clearedOccupiedTrace, clearedTriangleReal, Complex.mul_re]
    rw [← he] at hl hu
    change x - ex ≤ z.re at hl
    change z.re - ex ≤ x at hu
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have hy : |z.im - y| ≤ ey := by
    have hl := triangleImag_lower hR' hδ hA hB hC
    have hu := triangleImag_lower hR' hδ (fun i => (hA i).symm) (fun i => (hB i).symm)
      (fun i => (hC i).symm)
    have he : z.im = clearedTriangleImag (a.actual m) (b.actual m) (c.actual m) := by
      simp [z, occupiedTriangleNumerator, clearedOccupiedTrace, clearedTriangleImag, Complex.mul_im]
    rw [← he] at hl hu
    change y - ey ≤ z.im at hl
    change z.im - ey ≤ y at hu
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have hcastRe : ((clearedTriangleReal (a.field m) (b.field m) (c.field m)
      a.norm b.norm c.norm : ℚ) : ℝ) = x := by
    simp [x, clearedTriangleReal, dotProduct, Fin.sum_univ_three]
  have hcastIm : ((clearedTriangleImag (a.field m) (b.field m) (c.field m) : ℚ) : ℝ) = y := by
    simp [y, clearedTriangleImag, dotProduct, Fin.sum_univ_three, cross_apply]
  have hpos' : 0 < x - ex := by
    rw [← hcastRe]
    dsimp only [ex]
    exact_mod_cast hpos
  have hlo' : (phase.slopeLower : ℝ) * x + |(phase.slopeLower : ℝ)| * ex ≤ y - ey := by
    rw [← hcastRe, ← hcastIm]
    dsimp only [ex, ey]
    exact_mod_cast hlo
  have hhi' : y + ey ≤ (phase.slopeUpper : ℝ) * x - |(phase.slopeUpper : ℝ)| * ex := by
    rw [← hcastRe, ← hcastIm]
    dsimp only [ex, ey]
    exact_mod_cast hhi
  obtain ⟨hAngleLo, hAngleHi⟩ := arg_bounds_of_directed_slope hx hy hpos' hlo' hhi'
  have hL : (phase.phaseLower : ℝ) ≤ ((checkedArctanBounds phase.slopeLower).1 : ℝ) := by
    exact_mod_cast hangLo
  have hU : ((checkedArctanBounds phase.slopeUpper).2 : ℝ) ≤ (phase.phaseUpper : ℝ) := by
    exact_mod_cast hangHi
  exact ⟨hL.trans ((checkedArctanBounds_sound _).1.trans hAngleLo),
    hAngleHi.trans ((checkedArctanBounds_sound _).2.trans hU)⟩

private def phaseControlVertex : HaldaneVertexReceipt :=
  ⟨0, 0, ⟨⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩, 5⟩

private def phaseControlBounds : HaldaneDirectedPhase :=
  ⟨-1 / 100, 1 / 100, -1 / 10, 1 / 10⟩

-- At mass 4 the repeated center has field (3, 0, 4) and phase zero.
example : checkHaldaneTrianglePhase 4 6 phaseControlVertex phaseControlVertex
    phaseControlVertex phaseControlBounds = true := by
  decide +kernel

example : checkHaldaneTrianglePhase 4 6 phaseControlVertex phaseControlVertex
    phaseControlVertex { phaseControlBounds with phaseUpper := -1 / 10 } = false := by
  decide +kernel

end SKEFTHawking.TopologicalBand
