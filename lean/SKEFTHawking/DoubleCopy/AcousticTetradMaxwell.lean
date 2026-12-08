import SKEFTHawking.DoubleCopy.AcousticCartanTetrad
import SKEFTHawking.DoubleCopy.AcousticCoframeTransfer
import SKEFTHawking.DoubleCopy.AcousticMaxwellSmoothness

/-!
# Maxwell evaluation in the acoustic null tetrad

Use the `+i` Hodge branch and evaluate the complex-bilinear two-form on the
same pair of null-tetrad combinations as the ordered Weyl contraction.
In this explicit local representation, a single scaled Maxwell square
matching the nonzero Cartan quartic forces the aligned frame form.
-/

noncomputable section

namespace SKEFTHawking.DoubleCopy.AcousticTetradMaxwell

open AcousticCartanTetrad AcousticMaxwellAlignment AcousticCoframeTransfer FramePair
open Filter
open scoped ContDiff Topology

/-- The second `+i` Hodge eigenform, with leading coefficient on `e⁰∧e²`. -/
def sigmaOne : FrameTwoForm := basisForm p02 - Complex.I • basisForm p13

/-- The third `+i` Hodge eigenform, with leading coefficient on `e⁰∧e³`. -/
def sigmaTwo : FrameTwoForm := basisForm p03 + Complex.I • basisForm p12

private theorem hodgeWeight (p : FramePair) :
    volumeSign p * pairNorm p =
      match p with
      | p01 | p03 | p13 => (-1 : ℂ)
      | p02 | p12 | p23 => 1 := by
  cases p
  · change (-1 : ℂ)^0 * (-1 * 1) = -1
    norm_num
  · change (-1 : ℂ)^1 * (-1 * 1) = 1
    norm_num
  · change (-1 : ℂ)^2 * (-1 * 1) = -1
    norm_num
  · change (-1 : ℂ)^2 * (1 * 1) = 1
    norm_num
  · change (-1 : ℂ)^3 * (1 * 1) = -1
    norm_num
  · change (-1 : ℂ)^4 * (1 * 1) = 1
    norm_num

theorem hodgeStar_sigmaOne : hodgeStar sigmaOne = Complex.I • sigmaOne := by
  funext p
  cases p <;> simp (config := { decide := true })
    [sigmaOne, hodgeStar, hodgeWeight, basisForm, complement, Complex.I_mul_I]

theorem hodgeStar_sigmaTwo : hodgeStar sigmaTwo = Complex.I • sigmaTwo := by
  funext p
  cases p <;> simp (config := { decide := true })
    [sigmaTwo, hodgeStar, hodgeWeight, basisForm, complement, Complex.I_mul_I]

/-- The explicitly represented complex Maxwell form in the `+i` branch. -/
def maxwellForm (f p q : ℂ) : FrameTwoForm :=
  f • alignedFrameForm + p • sigmaOne + q • sigmaTwo

/-- Each admitted form is in the `+i` Hodge eigenspace. -/
theorem hodgeStar_maxwellForm (f p q : ℂ) :
    hodgeStar (maxwellForm f p q) = Complex.I • maxwellForm f p q := by
  simp only [maxwellForm, map_add, map_smul, hodgeStar_aligned, hodgeStar_sigmaOne,
    hodgeStar_sigmaTwo, smul_add, smul_smul]
  rw [mul_comm f Complex.I, mul_comm p Complex.I, mul_comm q Complex.I]

/-- The three leading components read off the coordinates of the form in
the chosen self-dual basis. -/
theorem maxwellForm_leading (f p q : ℂ) :
    (maxwellForm f p q p01, maxwellForm f p q p02, maxwellForm f p q p03) = (f, p, q) := by
  simp (config := { decide := true })
    [maxwellForm, alignedFrameForm, sigmaOne, sigmaTwo, basisForm, Pi.smul_apply, smul_eq_mul]

/-- Every `+i` Hodge eigenform is reconstructed from its three leading
components by the Maxwell basis. -/
theorem maxwellForm_of_hodge (form : FrameTwoForm)
    (h : hodgeStar form = Complex.I • form) :
    maxwellForm (form p01) (form p02) (form p03) = form := by
  have h23 := congrFun h p01
  have h13 := congrFun h p02
  have h12 := congrFun h p03
  change volumeSign p23 * pairNorm p23 * form p23 = Complex.I * form p01 at h23
  change volumeSign p13 * pairNorm p13 * form p13 = Complex.I * form p02 at h13
  change volumeSign p12 * pairNorm p12 * form p12 = Complex.I * form p03 at h12
  norm_num [hodgeWeight] at h23 h13 h12
  funext p
  cases p <;> simp (config := { decide := true })
    [maxwellForm, alignedFrameForm, sigmaOne, sigmaTwo, basisForm, Pi.smul_apply, smul_eq_mul] <;>
    first | linear_combination -h23 | linear_combination h13 | linear_combination -h12

/-- The chosen basis parametrizes the `+i` eigenspace uniquely. -/
theorem selfDual_iff_existsUnique_coordinates (form : FrameTwoForm) :
    hodgeStar form = Complex.I • form ↔
      ∃! x : ℂ × ℂ × ℂ, maxwellForm x.1 x.2.1 x.2.2 = form := by
  constructor
  · intro h
    refine ⟨(form p01, form p02, form p03), maxwellForm_of_hodge form h, ?_⟩
    intro x hx
    simpa only [hx] using (maxwellForm_leading x.1 x.2.1 x.2.2).symm
  · rintro ⟨x, hx, _⟩
    rw [← hx]
    exact hodgeStar_maxwellForm x.1 x.2.1 x.2.2

private def orderedFramePair (k : Fin 6) : FramePair :=
  match k.val with
  | 0 => p01
  | 1 => p02
  | 2 => p03
  | 3 => p12
  | 4 => p13
  | _ => p23

/-- Complex-bilinear evaluation on the two normalized vectors in the Weyl
tetrad contraction. -/
def maxwellEvaluation (form : FrameTwoForm) (u v : ℂ) : ℂ :=
  ∑ k : Fin 6, form (orderedFramePair k) *
    pairWedge (u • nullL + v • nullMBar) (u • nullM + v • nullN) k

private theorem normalizedPairWedge (u v : ℂ) (k : Fin 6) :
    pairWedge (u • nullL + v • nullMBar) (u • nullM + v • nullN) k =
      (1 / 2) * pairWedge (quarticFirst u v) (quarticSecond u v) k := by
  rw [first_nullCombination, second_nullCombination]
  have hs : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hScale : tetradScale ^ 2 = 1 / 2 := by
    simp [tetradScale, inv_pow, hs, one_div]
  calc
    _ = tetradScale ^ 2 * pairWedge (quarticFirst u v) (quarticSecond u v) k := by
      simp only [pairWedge, Pi.smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [hScale]

/-- The quadratic obtained by evaluating the admitted frame form in the
normalized acoustic null tetrad. -/
theorem maxwellEvaluation_eq (f p q u v : ℂ) :
    maxwellEvaluation (maxwellForm f p q) u v =
      -2 * f * u * v + p * (u ^ 2 - v ^ 2) + Complex.I * q * (u ^ 2 + v ^ 2) := by
  have hi : Complex.I ^ 2 = (-1 : ℂ) := by rw [pow_two, Complex.I_mul_I]
  simp only [maxwellEvaluation, normalizedPairWedge]
  simp (config := { decide := true })
    [Fin.sum_univ_succ, orderedFramePair, pairWedge, AcousticCartanCurvature.orderedPair,
      quarticFirst, quarticSecond, maxwellForm, alignedFrameForm, sigmaOne, sigmaTwo,
      basisForm, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
  linear_combination (f * u * v - p * (u ^ 2 - v ^ 2) / 2) * hi

private theorem maxwellEvaluation_eq_binaryQuadratic (f p q u v : ℂ) :
    maxwellEvaluation (maxwellForm f p q) u v =
      binaryQuadratic (p + Complex.I * q) (-2 * f) (-p + Complex.I * q) u v := by
  rw [maxwellEvaluation_eq, binaryQuadratic]
  ring

/-- A single scaled square matching the nonzero Cartan quartic forces both
transverse Maxwell coefficients to vanish and the aligned coefficient to be
nonzero. -/
theorem scaled_square_forces_alignment (a b w : ℝ) (scale f p q : ℂ)
    (hab : a ≠ 0 ∨ b ≠ 0) (hw : w ≠ 0)
    (hSquare : ∀ u v : ℂ, scale * maxwellEvaluation (maxwellForm f p q) u v ^ 2 =
      tetradQuartic a b w u v) : p = 0 ∧ q = 0 ∧ f ≠ 0 := by
  let K : ℂ := ((-4 * (a ^ 2 + b ^ 2) * w ^ 4 : ℝ) : ℂ)
  have hK : K ≠ 0 := by
    intro h
    have h11 : tetradQuartic a b w 1 1 = 0 := by
      rw [tetradQuartic_eq]
      change K * 1 ^ 2 * 1 ^ 2 = 0
      simp [h]
    simpa using (tetradQuartic_root_iff a b w 1 1 hab hw).mp h11
  have hMatch (u v : ℂ) :
      scale * binaryQuadratic (p + Complex.I * q) (-2 * f) (-p + Complex.I * q) u v ^ 2 =
        K * u ^ 2 * v ^ 2 := by
    simpa only [maxwellEvaluation_eq_binaryQuadratic, tetradQuartic_eq, K] using hSquare u v
  obtain ⟨ha, hc, hb, _⟩ :=
    (squared_quadratic_eq_middle_iff scale _ _ _ K hK).mp hMatch
  have hp : p = 0 := by linear_combination (ha - hc) / 2
  have hq : Complex.I * q = 0 := by linear_combination (ha + hc) / 2
  refine ⟨hp, (mul_eq_zero.mp hq).resolve_left Complex.I_ne_zero, ?_⟩
  intro hf
  exact hb (by simp [hf])

/-- Chart order is `(t,r,θ,z)`. -/
abbrev ChartPoint := ℝ × ℝ × ℝ × ℝ

/-- A chart field specified by its orthonormal-frame two-form coefficients. -/
abbrev FrameField := ChartPoint → FrameTwoForm

private def coordinateLine (x : ChartPoint) (i : AcousticMaxwell.Coordinate) : ℝ → ChartPoint :=
  match i with
  | .time => fun s => (s, x.2.1, x.2.2.1, x.2.2.2)
  | .radial => fun s => (x.1, s, x.2.2.1, x.2.2.2)
  | .angular => fun s => (x.1, x.2.1, s, x.2.2.2)
  | .axial => fun s => (x.1, x.2.1, x.2.2.1, s)

private def coordinateValue (x : ChartPoint) : AcousticMaxwell.Coordinate → ℝ
  | .time => x.1
  | .radial => x.2.1
  | .angular => x.2.2.1
  | .axial => x.2.2.2

private def chartPartial (g : ChartPoint → ℂ) (x : ChartPoint)
    (i : AcousticMaxwell.Coordinate) : ℂ :=
  deriv (fun s => g (coordinateLine x i s)) (coordinateValue x i)

/-- Coordinate exterior closedness of the transported frame field. The four
equations use increasing coordinate triples in order `trθ,trz,tθz,rθz`. -/
def ClosedFrameFieldAt (c A B : ℝ) (F : FrameField) (x : ChartPoint) : Prop :=
  let d (i : AcousticMaxwell.Coordinate) (k : FramePair) :=
    chartPartial (fun y => toCoordinates c A B y.2.1 (F y) (chartPair k).1 (chartPair k).2) x i
  (d .time p12 - d .radial p02 + d .angular p01 = 0) ∧
  (d .time p13 - d .radial p03 + d .axial p01 = 0) ∧
  (d .time p23 - d .angular p03 + d .axial p02 = 0) ∧
  (d .radial p23 - d .angular p13 + d .axial p12 = 0)

private theorem continuous_coordinateLine (x : ChartPoint) (i : AcousticMaxwell.Coordinate) :
    Continuous (coordinateLine x i) := by
  cases i
  · exact continuous_id.prodMk continuous_const
  · exact continuous_const.prodMk (continuous_id.prodMk continuous_const)
  · exact continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  · exact continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))

private theorem chartPartial_congr (g h : ChartPoint → ℂ) (U : Set ChartPoint)
    (hU : IsOpen U) (x : ChartPoint) (hx : x ∈ U) (i : AcousticMaxwell.Coordinate)
    (hAgree : Set.EqOn g h U) : chartPartial g x i = chartPartial h x i := by
  unfold chartPartial
  apply Filter.EventuallyEq.deriv_eq
  have hAt : coordinateLine x i (coordinateValue x i) = x := by
    rcases x with ⟨t, r, θ, z⟩
    cases i <;> rfl
  have hNear : ∀ᶠ s in 𝓝 (coordinateValue x i), coordinateLine x i s ∈ U :=
    (continuous_coordinateLine x i).continuousAt (by rw [hAt]; exact hU.mem_nhds hx)
  filter_upwards [hNear] with s hs
  exact hAgree hs

/-- Fields that agree on an open neighborhood have the same local chart
closedness equations. -/
theorem closedFrameFieldAt_congr (c A B : ℝ) (F G : FrameField) (U : Set ChartPoint)
    (hU : IsOpen U) (x : ChartPoint) (hx : x ∈ U) (hAgree : Set.EqOn F G U) :
    ClosedFrameFieldAt c A B F x ↔ ClosedFrameFieldAt c A B G x := by
  have hPartial (i : AcousticMaxwell.Coordinate) (k : FramePair) :
      chartPartial (fun y => toCoordinates c A B y.2.1 (F y) (chartPair k).1 (chartPair k).2) x i =
      chartPartial (fun y => toCoordinates c A B y.2.1 (G y) (chartPair k).1 (chartPair k).2) x i := by
    apply chartPartial_congr _ _ U hU x hx i
    intro y hy
    dsimp only
    rw [hAgree hy]
  simp only [ClosedFrameFieldAt, hPartial]

/-- Agreement with the aligned representative on an open neighborhood
identifies the coordinate closedness equations at that point. -/
theorem closedFrameFieldAt_iff_of_eqOn (c A B : ℝ) (F : FrameField) (f : ChartPoint → ℂ)
    (U : Set ChartPoint) (hU : IsOpen U) (x : ChartPoint) (hx : x ∈ U)
    (hAgree : ∀ y ∈ U, F y = f y • alignedFrameForm) :
    ClosedFrameFieldAt c A B F x ↔
      AcousticMaxwell.ClosedAt c A B (fun t r θ z => f (t, r, θ, z))
        x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hPartial (i : AcousticMaxwell.Coordinate) (k : FramePair) :
      chartPartial (fun y => toCoordinates c A B y.2.1 (F y) (chartPair k).1 (chartPair k).2) x i =
      chartPartial (fun y =>
        AcousticMaxwell.alignedComponent c A B y.2.1 (f y) (chartPair k).1 (chartPair k).2) x i := by
    apply chartPartial_congr _ _ U hU x hx i
    intro y hy
    dsimp only
    rw [hAgree y hy, toCoordinates_smul, toCoordinates_aligned]
    unfold AcousticMaxwell.alignedComponent
    ring
  rcases x with ⟨t, r, θ, z⟩
  simp only [ClosedFrameFieldAt]
  rw [hPartial .time p12, hPartial .radial p02, hPartial .angular p01,
    hPartial .time p13, hPartial .radial p03, hPartial .axial p01,
    hPartial .time p23, hPartial .angular p03, hPartial .axial p02,
    hPartial .radial p23, hPartial .angular p13, hPartial .axial p12]
  rfl

/-- On a rotating patch, coordinate closedness and a single scaled square
matching the Cartan quartic force the patch to be empty for this explicit
Maxwell representation with locally `C²` aligned coefficient. -/
theorem rotating_closed_square_patch_empty (c A B : ℝ) (U : Set ChartPoint)
    (f p q scale : ChartPoint → ℂ) (hc : 0 < c) (hB : B ≠ 0) (hU : IsOpen U)
    (hSmooth : ∀ x ∈ U, ContDiffAt ℝ 2 f x)
    (hClosed : ∀ x ∈ U, 0 < x.2.1 ∧
      ClosedFrameFieldAt c A B (fun y => maxwellForm (f y) (p y) (q y)) x)
    (hSquare : ∀ x ∈ U, ∀ u v : ℂ, scale x *
      maxwellEvaluation (maxwellForm (f x) (p x) (q x)) u v ^ 2 =
      tetradQuartic (A / c) (B / c) x.2.1⁻¹ u v) :
    U = ∅ := by
  have hAlignment (x : ChartPoint) (hx : x ∈ U) : p x = 0 ∧ q x = 0 ∧ f x ≠ 0 :=
    scaled_square_forces_alignment _ _ _ _ _ _ _ (Or.inr (div_ne_zero hB hc.ne'))
      (inv_ne_zero (hClosed x hx).1.ne') (hSquare x hx)
  have hAgree (x : ChartPoint) (hx : x ∈ U) :
      maxwellForm (f x) (p x) (q x) = f x • alignedFrameForm := by
    simp [maxwellForm, (hAlignment x hx).1, (hAlignment x hx).2.1]
  have hZero : ∀ {t r θ z : ℝ}, (t, r, θ, z) ∈ U → f (t, r, θ, z) = 0 :=
    AcousticMaxwell.rotating_eq_zero_on_open_of_contDiffAt c A B
      (fun t r θ z => f (t, r, θ, z)) U hc hB hU hSmooth (by
        intro t r θ z hx
        exact ⟨(hClosed _ hx).1, (closedFrameFieldAt_iff_of_eqOn c A B _ f U hU _ hx hAgree).mp
          (hClosed _ hx).2⟩)
  ext x
  constructor
  · intro hx
    rcases x with ⟨t, r, θ, z⟩
    exact ((hAlignment _ hx).2.2 (hZero hx)).elim
  · simp

/-- With zero circulation, the inverse-radius amplitude gives a closed,
nonzero chart form and a matching single square in the same representation. -/
theorem nonrotating_inverse_radius_witness (c A t r θ z : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ClosedFrameFieldAt c A 0 (fun x => maxwellForm (1 / (x.2.1 : ℂ)) 0 0) (t, r, θ, z) ∧
      toCoordinates c A 0 r (maxwellForm (1 / (r : ℂ)) 0 0) .time .radial ≠ 0 ∧
      ∀ u v : ℂ, ((-(A / c) ^ 2 * r⁻¹ ^ 2 : ℝ) : ℂ) *
        maxwellEvaluation (maxwellForm (1 / (r : ℂ)) 0 0) u v ^ 2 =
          tetradQuartic (A / c) 0 r⁻¹ u v := by
  obtain ⟨hC, hTr⟩ := AcousticMaxwell.nonrotating_inverse_radius c A t r θ z hc hr
  have hAgree (x : ChartPoint) (_ : x ∈ (Set.univ : Set ChartPoint)) :
      maxwellForm (1 / (x.2.1 : ℂ)) 0 0 = (1 / (x.2.1 : ℂ)) • alignedFrameForm := by
    simp [maxwellForm]
  refine ⟨(closedFrameFieldAt_iff_of_eqOn c A 0 _ _ Set.univ isOpen_univ _
    (Set.mem_univ _) hAgree).mpr hC, ?_, ?_⟩
  · have h01 := toCoordinates_aligned c A 0 r p01
    change toCoordinates c A 0 r alignedFrameForm .time .radial =
      AcousticMaxwell.alignedComponent c A 0 r 1 .time .radial at h01
    rw [hAgree (t, r, θ, z) (Set.mem_univ _), toCoordinates_smul, h01]
    simpa [AcousticMaxwell.alignedComponent] using hTr
  · intro u v
    rw [maxwellEvaluation_eq, tetradQuartic_eq]
    push_cast
    simp only [zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), one_div]
    ring

/-- The rotating obstruction applies to every `+i` field in the explicit
acoustic chart under local `C²` regularity of its leading coefficient. -/
theorem rotating_closed_selfDual_square_patch_empty (c A B : ℝ) (U : Set ChartPoint)
    (F : FrameField) (scale : ChartPoint → ℂ) (hc : 0 < c) (hB : B ≠ 0) (hU : IsOpen U)
    (hDual : ∀ x ∈ U, hodgeStar (F x) = Complex.I • F x)
    (hSmooth : ∀ x ∈ U, ContDiffAt ℝ 2 (fun y => F y p01) x)
    (hClosed : ∀ x ∈ U, 0 < x.2.1 ∧ ClosedFrameFieldAt c A B F x)
    (hSquare : ∀ x ∈ U, ∀ u v : ℂ, scale x * maxwellEvaluation (F x) u v ^ 2 =
      tetradQuartic (A / c) (B / c) x.2.1⁻¹ u v) :
    U = ∅ := by
  let G : FrameField := fun x => maxwellForm (F x p01) (F x p02) (F x p03)
  have hAgree : Set.EqOn G F U := fun x hx => maxwellForm_of_hodge (F x) (hDual x hx)
  refine rotating_closed_square_patch_empty c A B U
    (fun x => F x p01) (fun x => F x p02) (fun x => F x p03) scale hc hB hU hSmooth ?_ ?_
  · intro x hx
    exact ⟨(hClosed x hx).1, (closedFrameFieldAt_congr c A B G F U hU x hx hAgree).mpr
      (hClosed x hx).2⟩
  · intro x hx u v
    change scale x * maxwellEvaluation (G x) u v ^ 2 = _
    rw [hAgree hx]
    exact hSquare x hx u v

/-- Constant complex scaling preserves coordinate closedness of the
transported frame field. -/
theorem closedFrameFieldAt_const_smul (c A B : ℝ) (F : FrameField) (x : ChartPoint) (z : ℂ)
    (hClosed : ClosedFrameFieldAt c A B F x) :
    ClosedFrameFieldAt c A B (fun y => z • F y) x := by
  have hPartial (i : AcousticMaxwell.Coordinate) (k : FramePair) :
      chartPartial
        (fun y => toCoordinates c A B y.2.1 (z • F y) (chartPair k).1 (chartPair k).2) x i =
      z * chartPartial
        (fun y => toCoordinates c A B y.2.1 (F y) (chartPair k).1 (chartPair k).2) x i := by
    simp only [chartPartial, toCoordinates_smul, deriv_const_mul_field]
  obtain ⟨h1, h2, h3, h4⟩ := hClosed
  simp only [ClosedFrameFieldAt, hPartial, ← mul_sub, ← mul_add, h1, h2, h3, h4, mul_zero,
    and_self]

/-- The chart Hodge image of the nonrotating inverse-radius witness is
closed, since it is the constant complex multiple `i F`. -/
theorem nonrotating_inverse_radius_star_closed (c A t r θ z : ℝ)
    (hc : 0 < c) (hr : 0 < r) :
    ClosedFrameFieldAt c A 0
      (fun x => hodgeStar (maxwellForm (1 / (x.2.1 : ℂ)) 0 0)) (t, r, θ, z) := by
  simp_rw [hodgeStar_maxwellForm]
  exact closedFrameFieldAt_const_smul c A 0 _ _ Complex.I
    (nonrotating_inverse_radius_witness c A t r θ z hc hr).1

end SKEFTHawking.DoubleCopy.AcousticTetradMaxwell
