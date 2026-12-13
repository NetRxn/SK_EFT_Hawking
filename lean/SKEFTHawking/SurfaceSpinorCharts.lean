import SKEFTHawking.SurfaceOverlapSelection
import SKEFTHawking.PinPlusProjectiveAtlas

/-!
# Spinor charts on the equatorial projective plane

The moving frame implements the radial and tangent columns of `northFrame` while
fixing the normal generators. It is smooth in stereographic coordinates away
from the south pole and preserves the given bilinear pairing.

Each chart identifies its spinor coordinates with the set-theoretic fibre of
the ambient antipodal quotient. The coordinate change from chart `i` to chart
`j` is the lift `lifts l i j p`. The two meridian descriptions use the initial and
returned coordinates on the respective representatives. They agree through the
deck action on the overlap and together include both semicircle endpoints.

At each point the established lowest-mode evaluation theorem supplies every
input spinor. Thus the action on signed modes of eigenvalue ±2 determines
the entire coordinate change there. This uses the given spectral construction
and makes no assertion about the physical field content.
-/

namespace SKEFTHawking.SurfaceNormalOrientation
open SurfaceDoubleLift SurfaceComparison SurfacePinReturn SurfaceStableFrame PinPlusSymbol
open RP2PointSet RP2EquatorialInclusion PinPlusSpinorTower Matrix ADW.SimplicialSelection
noncomputable section

/-- The nonnegative half-angle cosine used by the moving frame. -/
def meridianHalfCos (x : S2) := Real.sqrt ((1 + x.val 0) / 2)

/-- Spinor matrix for the sphere frame on the chart away from the south pole. -/
def movingFrame (x : S2) : Mat :=
  (meridianHalfCos x : ℂ) • (1 : Mat) + (meridianHalfCos (-x) : ℂ) • overlapReference x

private theorem meridianHalfCos_sq (x : S2) : meridianHalfCos x ^ 2 = (1 + x.val 0) / 2 := by
  apply Real.sq_sqrt
  nlinarith [coords_sq x, sq_nonneg (x.val 1), sq_nonneg (x.val 2)]

private theorem overlapReference_neg (x : S2) : overlapReference (-x) = -overlapReference x := by
  simp [overlapReference, lift, rho, neg_div]
  module

private theorem overlapReference_sq (x : S2) (p : rho x ≠ 0) :
    overlapReference x * overlapReference x = -1 :=
  square _ _ (across x p).unit

private theorem overlapReference_intertwine (x : S2) (p : rho x ≠ 0) :
    movingFrame (-x) * overlapReference x = movingFrame x := by
  rw [movingFrame, neg_neg, overlapReference_neg, add_mul, smul_mul_assoc, one_mul,
    smul_mul_assoc, neg_mul, overlapReference_sq x p, neg_neg, add_comm, movingFrame]

private def movingFrameInverse (x : S2) : Mat :=
  (meridianHalfCos x : ℂ) • (1 : Mat) - (meridianHalfCos (-x) : ℂ) • overlapReference x

private theorem movingFrame_leftInverse (x : S2) (h : 1 + x.val 0 ≠ 0) :
    movingFrameInverse x * movingFrame x = 1 := by
  have hu : (meridianHalfCos x : ℂ) ^ 2 + (meridianHalfCos (-x) : ℂ) ^ 2 = 1 := by
    have hs : meridianHalfCos x ^ 2 + meridianHalfCos (-x) ^ 2 = 1 := by
      rw [meridianHalfCos_sq, meridianHalfCos_sq, RP2Manifold.coe_neg_S2, PiLp.neg_apply]; ring
    exact_mod_cast hs
  by_cases k : 1 + (-x).val 0 = 0
  · have hz : meridianHalfCos (-x) = 0 := by rw [meridianHalfCos, k]; simp
    have one : (meridianHalfCos x : ℂ) ^ 2 = 1 := by simpa [hz] using hu
    simp only [movingFrameInverse, movingFrame, hz, Complex.ofReal_zero, zero_smul,
      sub_zero, add_zero]
    rw [smul_mul_assoc, one_mul, smul_smul, ← pow_two, one, one_smul]
  · have hp := rho_ne x h k
    rw [movingFrameInverse, movingFrame, sub_eq_add_neg, ← smul_neg]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, neg_mul, one_mul, mul_one,
      overlapReference_sq x hp]
    calc
      _ = ((meridianHalfCos x : ℂ) ^ 2 + (meridianHalfCos (-x) : ℂ) ^ 2) • (1 : Mat) := by module
      _ = _ := by rw [hu, one_smul]

/-- The lift from `x` to `-x` implements the ambient deck action on spinors. -/
theorem movingFrame_deck_compat (l : Deck.Sign) (x : S2) (p : rho x ≠ 0) (v : Spinor) :
    movingFrame (-x) *ᵥ (flip l x *ᵥ v) = Deck.action l (movingFrame x *ᵥ v) := by
  change movingFrame (-x) *ᵥ (((-(l.firstSign : ℂ)) • overlapReference x) *ᵥ v) = _
  rw [mulVec_mulVec, mul_smul_comm, overlapReference_intertwine x p, smul_mulVec]
  rfl

private theorem equatorialInclusion_neg (x : S2) : embS2 (-x) = -embS2 x := by
  apply Subtype.ext
  change euclIncl (-x.val) = -euclIncl x.val
  simpa using euclIncl_smul (-1) x.val

private def equatorialSheetProjection (x : S2) := SymTFT.S4.toRP4 (embS2 x)

private theorem equatorialSheetProjection_eq {x y : S2}
    (h : (Quotient.mk'' x : RP2) = Quotient.mk'' y) :
    equatorialSheetProjection x = equatorialSheetProjection y := by
  rcases orbit_pair h with rfl | he
  · rfl
  · rw [he, equatorialSheetProjection, equatorialSheetProjection, equatorialInclusion_neg]
    apply Quotient.sound
    exact Or.inr (neg_neg _).symm

private def spinorChartPlace (l : Deck.Sign) {p : SymTFT.RP4} (x : S2)
    (e : equatorialSheetProjection x = p) (v : Spinor) :=
  Deck.place l (x := p) ⟨embS2 x, e⟩ (movingFrame x *ᵥ v)

private theorem spinorChartPlace_change (l : Deck.Sign) {p : SymTFT.RP4} (x y : S2)
    (hx : 1 + x.val 0 ≠ 0) (hy : 1 + y.val 0 ≠ 0)
    (h : (Quotient.mk'' x : RP2) = Quotient.mk'' y)
    (a : equatorialSheetProjection x = p) (b : equatorialSheetProjection y = p) (v : Spinor) :
    spinorChartPlace l y b (changeLift l x y *ᵥ v) = spinorChartPlace l x a v := by
  rw [changeLift]
  split_ifs with he
  · subst y
    rw [one_mulVec]
  · have hyx := (orbit_pair h).resolve_left he
    subst y
    let s : Deck.Sheet p := ⟨embS2 x, a⟩
    have hs : (⟨embS2 (-x), b⟩ : Deck.Sheet p) = Deck.swap s :=
      Subtype.ext (equatorialInclusion_neg x)
    rw [spinorChartPlace, hs, movingFrame_deck_compat _ _ (rho_ne x hx hy), Deck.place_swap]
    rfl

/-- Equatorial projection into the ambient antipodal quotient used by the spectral construction. -/
def equatorialSpinorBase : RP2 → SymTFT.RP4 :=
  Quotient.lift equatorialSheetProjection
    (fun _ _ h ↦ equatorialSheetProjection_eq (Quotient.sound h))

private theorem equatorialSpinorBase_sheet {i : S2} {p : RP2} (h : p ∈ region i) :
    equatorialSheetProjection (sheet i p) = equatorialSpinorBase p :=
  congrArg equatorialSpinorBase (sheet_info h).2.1

/-- Multiplication by the moving frame is a bijection of spinors on the sphere chart. -/
theorem movingFrame_bijective (x : S2) (h : 1 + x.val 0 ≠ 0) :
    Function.Bijective (fun v : Spinor ↦ movingFrame x *ᵥ v) := by
  have e := movingFrame_leftInverse x h
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun v ↦ movingFrameInverse x *ᵥ v, fun v ↦ ?_, fun v ↦ ?_⟩
  · dsimp only
    rw [mulVec_mulVec, e, one_mulVec]
  · dsimp only
    rw [mulVec_mulVec, mul_eq_one_comm.mp e, one_mulVec]

/-- Identify spinor coordinates on chart `i` with the set-theoretic deck fibre over `p`. -/
def equatorialSpinorCoordinates (l : Deck.Sign) {i : S2} {p : RP2} (h : p ∈ region i) :
    Spinor ≃ Deck.Fibre l (equatorialSpinorBase p) := by
  refine Equiv.ofBijective (spinorChartPlace l (sheet i p) (equatorialSpinorBase_sheet h)) ?_
  exact (Deck.place_bijective l (x := equatorialSpinorBase p)
    ⟨embS2 (sheet i p), equatorialSpinorBase_sheet h⟩).comp
    (movingFrame_bijective (sheet i p) (sheet_info h).2.2)

/-- Changing spinor coordinates from chart `i` to chart `j` acts by `lifts l i j p`.
The plane change used for conjugation has direction `j` to `i`. -/
theorem equatorialSpinorCoordinates_change (l : Deck.Sign) {i j : S2} {p : RP2}
    (hi : p ∈ region i) (hj : p ∈ region j) (v : Spinor) :
    (equatorialSpinorCoordinates l hj).symm (equatorialSpinorCoordinates l hi v) =
      lifts l i j p *ᵥ v := by
  apply (equatorialSpinorCoordinates l hj).injective
  rw [Equiv.apply_symm_apply]
  exact (spinorChartPlace_change l (sheet i p) (sheet j p) (sheet_info hi).2.2 (sheet_info hj).2.2
    ((sheet_info hi).2.1.trans (sheet_info hj).2.1.symm)
    (equatorialSpinorBase_sheet hi) (equatorialSpinorBase_sheet hj) v).symm

private theorem meridianHalfCos_mul (x : S2) :
    2 * meridianHalfCos x * meridianHalfCos (-x) = rho x := by
  apply (sq_eq_sq₀ (by unfold meridianHalfCos; positivity) (by unfold rho; positivity)).mp
  rw [mul_pow, mul_pow, meridianHalfCos_sq, meridianHalfCos_sq, rho_sq,
    RP2Manifold.coe_neg_S2, PiLp.neg_apply]
  linarith [coords_sq x]

private theorem meridianHalfCos_ne_zero (x : S2) (h : 1 + x.val 0 ≠ 0) : meridianHalfCos x ≠ 0 := by
  intro he
  have hs := meridianHalfCos_sq x
  rw [he] at hs
  exact h (by linarith)

/-- The bivector in the numerator of the moving frame has no transverse-radius denominator. -/
def movingFrameBivector (x : S2) := lift (-x.val 2) (x.val 1)

/-- The formula for the moving frame with its half-angle denominator cleared,
valid even at the north pole where the transverse radius vanishes. -/
theorem movingFrame_clear_denominator (x : S2) :
    ((2 : ℂ) * meridianHalfCos x) • movingFrame x =
      ((1 : ℂ) + x.val 0) • (1 : Mat) + movingFrameBivector x := by
  rw [movingFrame, smul_add, smul_smul, smul_smul, mul_assoc, ← pow_two, ← Complex.ofReal_pow,
    meridianHalfCos_sq,
    show (2 : ℂ) * meridianHalfCos x * meridianHalfCos (-x) = (rho x : ℂ) by
      exact_mod_cast meridianHalfCos_mul x]
  congr 1
  · simp; ring
  · by_cases he : rho x = 0
    · have hs := rho_sq x
      rw [he] at hs
      have ha : x.val 1 = 0 := by nlinarith [sq_nonneg (x.val 2)]
      have hb : x.val 2 = 0 := by nlinarith [sq_nonneg (x.val 1)]
      simp [movingFrameBivector, lift, he, ha, hb]
    · simp only [movingFrameBivector, overlapReference, lift, smul_add, smul_smul,
        Complex.ofReal_div]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr he),
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr he)]

open ADW.FiniteGrassmannCoframe

private theorem gamma5_eq_gamma0_mul_triple : gamma5 = gamma 0 * triple := by
  simpa only [triple, mul_assoc] using gamma_order_chirality.symm

private theorem gamma5_eq_neg_gamma1_mul_detAxis : gamma5 = -(gamma 1 * detAxis) := by
  have he : gamma 0 * gamma 1 = -(gamma 1 * gamma 0) := axisZero_anticommutes 0
  rw [gamma5_eq_gamma0_mul_triple, triple, detAxis, ← mul_assoc, he, neg_mul, mul_assoc]

private theorem movingFrameBivector_mul_gamma5 (x : S2) :
    movingFrameBivector x * gamma5 = tangent ![x.val 1, x.val 2] := by
  have hj : triple * gamma5 = gamma 0 := by
    rw [gamma5_eq_gamma0_mul_triple, ← mul_assoc, triple_anticommutes_zero, neg_mul, mul_assoc,
      triple_sq]
    simp
  have hk : detAxis * gamma5 = -gamma 1 := by
    rw [← side_triple, mul_assoc, hj, side, mul_assoc,
      show gamma 1 * gamma 0 = -(gamma 0 * gamma 1) from by
        rw [show gamma 0 * gamma 1 = -(gamma 1 * gamma 0) from axisZero_anticommutes 0, neg_neg],
      mul_neg, ← mul_assoc, axis_sq, one_mul]
  rw [movingFrameBivector, lift, add_mul, smul_mul_assoc, smul_mul_assoc, hj, hk]
  simp [tangent, add_comm]

private theorem gamma5_mul_movingFrameBivector (x : S2) :
    gamma5 * movingFrameBivector x = -tangent ![x.val 1, x.val 2] := by
  have hj : gamma5 * triple = -gamma 0 := by
    rw [gamma5_eq_gamma0_mul_triple, mul_assoc, triple_sq, mul_neg, mul_one]
  have hk : gamma5 * detAxis = gamma 1 := by
    rw [gamma5_eq_neg_gamma1_mul_detAxis, neg_mul, mul_assoc, det_sq, mul_neg, mul_one, neg_neg]
  rw [movingFrameBivector, lift, mul_add, mul_smul_comm, mul_smul_comm, hj, hk]
  simp [tangent, add_comm]

private theorem movingFrameBivector_sq (x : S2) :
    movingFrameBivector x * movingFrameBivector x = ((x.val 0 : ℂ) ^ 2 - 1) • (1 : Mat) := by
  have h : (x.val 0 : ℂ) ^ 2 + (x.val 1 : ℂ) ^ 2 + (x.val 2 : ℂ) ^ 2 = 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg Complex.ofReal (coords_sq x)
  rw [show (x.val 0 : ℂ) ^ 2 - 1 = -(x.val 1 : ℂ) ^ 2 - (x.val 2 : ℂ) ^ 2 by linear_combination h]
  simp only [movingFrameBivector, lift, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, det_sq,
    triple_sq, det_triple, triple_det, Complex.ofReal_neg]
  module

private def northFrameRadialGenerator (x : S2) : Mat :=
  (x.val 0 : ℂ) • gamma5 + tangent ![x.val 1, x.val 2]

private theorem movingFrame_implements_radial (x : S2) (h : 1 + x.val 0 ≠ 0) :
    movingFrame x * gamma5 = northFrameRadialGenerator x * movingFrame x := by
  apply smul_right_injective Mat (show (2 : ℂ) * meridianHalfCos x ≠ 0 from
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (meridianHalfCos_ne_zero x h)))
  have hv : tangent ![x.val 1, x.val 2] * movingFrameBivector x =
      (1 - (x.val 0 : ℂ) ^ 2) • gamma5 := by
    calc
      _ = movingFrameBivector x * (gamma5 * movingFrameBivector x) := by
        rw [← mul_assoc, movingFrameBivector_mul_gamma5]
      _ = -(movingFrameBivector x * movingFrameBivector x * gamma5) := by
        rw [gamma5_mul_movingFrameBivector, mul_neg, mul_assoc, movingFrameBivector_mul_gamma5]
      _ = _ := by rw [movingFrameBivector_sq, smul_mul_assoc, one_mul, ← neg_smul, neg_sub]
  dsimp only
  rw [← smul_mul_assoc, ← mul_smul_comm, movingFrame_clear_denominator, add_mul, smul_mul_assoc,
    one_mul, movingFrameBivector_mul_gamma5, northFrameRadialGenerator, add_mul, mul_add, mul_add,
    mul_smul_comm, mul_smul_comm, mul_one, mul_one, smul_mul_assoc,
    gamma5_mul_movingFrameBivector, hv]
  module

private theorem movingFrameBivector_sub_comm (x : S2) (i : Fin 2) :
    movingFrameBivector x * gamma (Fin.castSucc (Fin.castSucc i)) -
        gamma (Fin.castSucc (Fin.castSucc i)) * movingFrameBivector x =
      (-2 * (x.val i.succ : ℂ)) • gamma5 := by
  have h0 : detAxis * gamma 0 = gamma 0 * detAxis := by
    rw [← side_triple, mul_assoc, triple_anticommutes_zero, mul_neg, ← mul_assoc, side]
    rw [mul_assoc (gamma 0) (gamma 1) (gamma 0),
      show gamma 1 * gamma 0 = -(gamma 0 * gamma 1) by
      rw [show gamma 0 * gamma 1 = -(gamma 1 * gamma 0) from axisZero_anticommutes 0, neg_neg]]
    simp [mul_assoc]
  have h1 : detAxis * gamma 1 = gamma5 := by
    rw [← side_triple, mul_assoc, show triple * gamma 1 = gamma 1 * triple from
      (triple_commutes_succ 0).eq, ← mul_assoc, side, mul_assoc (gamma 0) (gamma 1) (gamma 1),
      axis_sq, mul_one, gamma5_eq_gamma0_mul_triple]
  fin_cases i
  · change movingFrameBivector x * gamma 0 - gamma 0 * movingFrameBivector x =
      (-2 * (x.val 1 : ℂ)) • gamma5
    simp only [movingFrameBivector, lift, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h0,
      triple_anticommutes_zero, gamma5_eq_gamma0_mul_triple]
    module
  · change movingFrameBivector x * gamma 1 - gamma 1 * movingFrameBivector x =
      (-2 * (x.val 2 : ℂ)) • gamma5
    have hc : triple * gamma 1 = gamma 1 * triple := (triple_commutes_succ 0).eq
    simp only [movingFrameBivector, lift, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, hc,
      gamma5_eq_neg_gamma1_mul_detAxis, Complex.ofReal_neg]
    module

private theorem movingFrame_implements_tangent (x : S2) (h : 1 + x.val 0 ≠ 0) (i : Fin 2) :
    let G := gamma (Fin.castSucc (Fin.castSucc i))
    movingFrame x * G =
      (G - ((x.val i.succ : ℂ) / (1 + x.val 0)) • (gamma5 + northFrameRadialGenerator x)) *
        movingFrame x := by
  let G := gamma (Fin.castSucc (Fin.castSucc i))
  let a : ℂ := (x.val i.succ : ℂ)
  let t : ℂ := 1 + (x.val 0 : ℂ)
  have ht : t ≠ 0 := by simpa [t] using Complex.ofReal_ne_zero.mpr h
  have hr : (gamma5 + northFrameRadialGenerator x) * movingFrame x =
      gamma5 * movingFrame x + movingFrame x * gamma5 := by
    rw [add_mul, movingFrame_implements_radial x h]
  have hm : movingFrameBivector x * G - G * movingFrameBivector x = (-2 * a) • gamma5 :=
    movingFrameBivector_sub_comm x i
  change movingFrame x * G = (G - (a / t) • (gamma5 + northFrameRadialGenerator x)) * movingFrame x
  rw [sub_mul, smul_mul_assoc, hr]
  apply smul_right_injective Mat (show (2 : ℂ) * meridianHalfCos x ≠ 0 from
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (meridianHalfCos_ne_zero x h)))
  dsimp only
  rw [smul_sub, smul_comm _ (a / t), smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm,
    ← smul_mul_assoc, movingFrame_clear_denominator]
  have eq : gamma5 * (t • (1 : Mat) + movingFrameBivector x) +
      (t • (1 : Mat) + movingFrameBivector x) * gamma5 =
      (2 * t) • gamma5 := by
    rw [mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
      gamma5_mul_movingFrameBivector, movingFrameBivector_mul_gamma5]
    module
  rw [eq, smul_smul, show a / t * (2 * t) = 2 * a by field_simp,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  linear_combination (norm := module) hm

/-- The moving frame commutes with both normal generators `gamma 2` and `gamma 3`. -/
theorem movingFrame_commutes_normals (x : S2) (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    Commute (movingFrame x) (gamma i) := by
  have hc : triple * gamma i = gamma i * triple := by
    rcases hi with rfl | rfl
    · exact (triple_commutes_succ 1).eq
    · exact (triple_commutes_succ 2).eq
  change movingFrame x * gamma i = gamma i * movingFrame x
  simp only [movingFrame, overlapReference, lift, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, normal_commutes i hi, hc]

/-- The Clifford matrix for a column of `northFrame`, in radial and then tangent order. -/
def northFrameGenerator (x : S2) (h : 1 + x.val 0 ≠ 0) (i : Fin 3) : Mat :=
  (((northFrame x h).basis 0 i : ℂ) • gamma5 +
   ((northFrame x h).basis 1 i : ℂ) • gamma 0 +
   ((northFrame x h).basis 2 i : ℂ) • gamma 1)

/-- The moving frame intertwines the three reference Clifford generators with their
frame columns. Invertibility gives the corresponding conjugation on the chart. -/
theorem movingFrame_implements_northFrame (x : S2) (h : 1 + x.val 0 ≠ 0) (i : Fin 3) :
    movingFrame x * ![gamma5, gamma 0, gamma 1] i = northFrameGenerator x h i * movingFrame x := by
  fin_cases i
  · simpa [northFrameRadialGenerator, northFrameGenerator, northFrame, northMatrix, tangent,
      add_assoc] using movingFrame_implements_radial x h
  · have he := movingFrame_implements_tangent x h 0
    refine he.trans ?_
    apply congrArg (fun m : Mat ↦ m * movingFrame x)
    simp [northFrameGenerator, northFrame, northMatrix, northFrameRadialGenerator, tangent]
    have ht : 1 + (x.val 0 : ℂ) ≠ 0 := by simpa using Complex.ofReal_ne_zero.mpr h
    match_scalars <;> field_simp <;> ring!
  · have he := movingFrame_implements_tangent x h 1
    refine he.trans ?_
    apply congrArg (fun m : Mat ↦ m * movingFrame x)
    simp [northFrameGenerator, northFrame, northMatrix, northFrameRadialGenerator, tangent]
    have ht : 1 + (x.val 0 : ℂ) ≠ 0 := by simpa using Complex.ofReal_ne_zero.mpr h
    match_scalars <;> field_simp <;> ring!

private theorem sharp_movingFrameBivector (x : S2) :
    sharp (movingFrameBivector x) = -movingFrameBivector x := by
  have hl (r : Mirror) : sharp (lift r.a r.b) = -lift r.a r.b := by
    simpa [word, undo] using sharp_word [r]
  have hk : sharp detAxis = -detAxis := by
    simpa [lift] using hl ⟨1, 0, by norm_num⟩
  have hj : sharp triple = -triple := by simpa [seam_lift] using hl seam
  simp only [movingFrameBivector, lift, sharp_add, sharp_smul, hk, hj, smul_neg, neg_add]

/-- The moving frame is normalized for the bilinear pairing represented by `sharp`. -/
theorem movingFrame_preservesPairing (x : S2) (h : 1 + x.val 0 ≠ 0) :
    movingFrame x * sharp (movingFrame x) = 1 := by
  have hr : sharp (movingFrame x) = movingFrameInverse x := by
    apply smul_right_injective Mat (show (2 : ℂ) * meridianHalfCos x ≠ 0 from
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (meridianHalfCos_ne_zero x h)))
    dsimp only
    have he : ((2 : ℂ) * meridianHalfCos x) • movingFrameInverse x =
        ((1 : ℂ) + x.val 0) • (1 : Mat) - movingFrameBivector x := by
      have eq := movingFrame_clear_denominator x
      rw [movingFrame, smul_add, smul_smul, mul_assoc, ← pow_two, ← Complex.ofReal_pow,
        meridianHalfCos_sq,
        show (2 : ℂ) * ↑((1 + x.val 0) / 2) = 1 + x.val 0 by push_cast; ring] at eq
      rw [movingFrameInverse, smul_sub, smul_smul, mul_assoc, ← pow_two, ← Complex.ofReal_pow,
        meridianHalfCos_sq,
        show (2 : ℂ) * ↑((1 + x.val 0) / 2) = 1 + x.val 0 by push_cast; ring, add_left_cancel eq]
    rw [← sharp_smul, movingFrame_clear_denominator, sharp_add, sharp_smul, sharp_one,
      sharp_movingFrameBivector, he, sub_eq_add_neg]
  rw [hr]
  exact mul_eq_one_comm.mp (movingFrame_leftInverse x h)

open scoped Matrix.Norms.Elementwise
open RP2Manifold

/-- The moving frame is smooth in stereographic coordinates, including at the north pole,
on the domain `1 + x.val 0 ≠ 0`. -/
theorem movingFrame_smooth (i : S2) (u : E2) (h : 1 + ((Φ i).symm u).val 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (fun v ↦ movingFrame ((Φ i).symm v)) u := by
  let f := fun v ↦ (Φ i).symm v
  have hc (a : Fin 3) : ContDiff ℝ ⊤ (fun v ↦ (f v).val a) :=
    (EuclideanSpace.proj a).contDiff.comp (contDiff_chartSymm_coe_S2 i)
  have hv (a : Fin 3) : ContDiffAt ℝ ⊤ (fun v ↦ ((f v).val a : ℂ)) u :=
    (Complex.ofRealCLM.contDiff.comp (hc a)).contDiffAt
  have hh : ContDiffAt ℝ ⊤ (fun v ↦ meridianHalfCos (f v)) u :=
    ((contDiffAt_const.add (hc 0).contDiffAt).div_const 2).sqrt
      (div_ne_zero h (by norm_num))
  have hd : ContDiffAt ℝ ⊤ (fun v ↦ (2 : ℂ) * meridianHalfCos (f v)) u :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp u hh)
  have hz : (2 : ℂ) * meridianHalfCos (f u) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (meridianHalfCos_ne_zero _ h))
  have hr : ContDiffAt ℝ ⊤ (fun v ↦ movingFrameBivector (f v)) u := by
    simp only [movingFrameBivector, lift, Complex.ofReal_neg]
    exact ((hv 2).neg.smul (contDiffAt_const (c := detAxis))).add
      ((hv 1).smul (contDiffAt_const (c := triple)))
  have hs := (hd.inv hz).smul (((contDiffAt_const (c := (1 : ℂ))).add (hv 0) |>.smul
    (contDiffAt_const (c := (1 : Mat)))).add hr)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually_ne hz] with v hv'
  change movingFrame (f v) = ((2 : ℂ) * meridianHalfCos (f v))⁻¹ •
      (((1 : ℂ) + (f v).val 0) • (1 : Mat) + movingFrameBivector (f v))
  rw [← movingFrame_clear_denominator, inv_smul_smul₀ hv']

open SurfaceMeridian

/-- On the signed meridian chart `-π < t < π`, the moving frame equals the semicircle turn. -/
theorem movingFrame_along_meridian (t : ℝ) (h : -Real.pi < t) (k : t < Real.pi) :
    movingFrame (curve t) = turn triple t := by
  have hp : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    simpa only [mul_div_cancel₀ t (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (t / 2)
  have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    simpa only [mul_div_cancel₀ t (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (t / 2)
  have hh : meridianHalfCos (curve t) = Real.cos (t / 2) := by
    apply (sq_eq_sq₀ (by unfold meridianHalfCos; positivity) hp.le).mp
    rw [meridianHalfCos_sq]
    change (1 + Real.cos t) / 2 = _
    linarith
  apply smul_right_injective Mat (show (2 : ℂ) * meridianHalfCos (curve t) ≠ 0 from
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (hh.symm ▸ hp.ne')))
  dsimp only
  have hr : movingFrameBivector (curve t) = (Real.sin t : ℂ) • triple := by
    simp [movingFrameBivector, curve, lift]
  rw [movingFrame_clear_denominator, hh, turn, hr]
  change (1 + (Real.cos t : ℂ)) • (1 : Mat) + (Real.sin t : ℂ) • triple = _
  rw [ht, hs]
  push_cast
  module

private theorem turn_apply_meridianSpinor (t : ℝ) (v : Spinor) :
    turn triple t *ᵥ v = Semicircle.meridianSpinor 0 v t := by
  have hc : PinPlusSymbol.C 0 v = (-triple) *ᵥ v := by
    rw [symbol_matrix, gamma5_eq_gamma0_mul_triple, mul_assoc,
      show triple * gamma 0 = -(gamma 0 * triple) from triple_anticommutes_zero,
      mul_neg, ← mul_assoc, axis_sq, one_mul]
  rw [turn, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, Semicircle.meridianSpinor, hc,
    neg_mulVec, smul_neg, sub_neg_eq_add]

/-- On the outgoing representative, the initial coordinates give the solved meridian spinor
for `0 ≤ t < π`, including the initial endpoint. -/
theorem movingFrame_meridian_outgoingChart (v : Spinor) (t : ℝ) (h : 0 ≤ t)
    (k : t < Real.pi) :
    movingFrame (curve t) *ᵥ v = Semicircle.meridianSpinor 0 v t := by
  rw [movingFrame_along_meridian t (by linarith [Real.pi_pos]) k, turn_apply_meridianSpinor]

/-- On the interior of the outgoing semicircle, changing sheets in chart coordinates
gives the ambient deck sign times the original turn. -/
theorem movingFrame_meridian_overlap (l : Deck.Sign) (t : ℝ) (h : 0 < t) (k : t < Real.pi) :
    movingFrame (curve (t - Real.pi)) * flip l (curve t) =
      (-(l.firstSign : ℂ)) • turn triple t := by
  have he : curve (t - Real.pi) = -curve t := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [curve]
  have hr : rho (curve t) ≠ 0 := by
    simp [rho, curve, Real.sqrt_sq (Real.sin_pos_of_pos_of_lt_pi h k).le,
      (Real.sin_pos_of_pos_of_lt_pi h k).ne']
  rw [he, ← movingFrame_along_meridian t (by linarith) k]
  change movingFrame (-(curve t)) * ((-(l.firstSign : ℂ)) • overlapReference (curve t)) = _
  rw [mul_smul_comm, overlapReference_intertwine _ hr]

/-- On the opposite representative `curve (t - π)`, the constant returned coordinates give
the deck action on the solved meridian spinor for `0 < t ≤ π`, including the endpoint. -/
theorem movingFrame_meridian_returnChart (l : Deck.Sign) (v : Spinor) (t : ℝ)
    (h : 0 < t) (k : t ≤ Real.pi) :
    movingFrame (curve (t - Real.pi)) *ᵥ Semicircle.returned l 0 v =
      Deck.action l (Semicircle.meridianSpinor 0 v t) := by
  rcases k.eq_or_lt with rfl | hk
  · rw [sub_self, movingFrame_along_meridian 0 (by linarith [Real.pi_pos]) Real.pi_pos]
    simp [turn, Semicircle.returned]
  have hs := Real.sin_pos_of_pos_of_lt_pi h hk
  have hf : flip l (curve t) = flip l (curve (Real.pi / 2)) := by
    rw [equatorial_flip]
    simp [flip, rho, lift, curve, Real.sqrt_sq hs.le, div_self hs.ne']
  rw [← midpoint_return, ← hf, mulVec_mulVec, movingFrame_meridian_overlap l t h hk,
    smul_mulVec, turn_apply_meridianSpinor]
  rfl

/-- The projected point is exactly the existing inclusion followed by the deck homeomorphism. -/
theorem equatorialSpinorBase_eq : equatorialSpinorBase = Deck.toDeckBase ∘ embRP2 := by
  funext p
  induction p using Quotient.inductionOn
  rfl

/-- The base of the coordinate comparison is continuous. -/
theorem equatorialSpinorBase_continuous : Continuous equatorialSpinorBase := by
  rw [equatorialSpinorBase_eq]
  exact Deck.toDeckBase.continuous.comp continuous_embRP2

/-- Distinct points of the equatorial projective plane remain distinct on the base. -/
theorem equatorialSpinorBase_injective : Function.Injective equatorialSpinorBase := by
  rw [equatorialSpinorBase_eq]
  exact Deck.toDeckBase.injective.comp embRP2_injective

variable {l : Deck.Sign} {i j : S2} {p : RP2}

/-- The coordinate of the ambient signed section in a given surface chart. -/
def movingSection (f : Deck.Signed l) (h : p ∈ region i) : Spinor :=
  (equatorialSpinorCoordinates l h).symm (Deck.sectionValue f (equatorialSpinorBase p))

/-- Evaluate on the chosen sheet and apply the inverse moving matrix. -/
theorem movingSection_value (f : Deck.Signed l) (h : p ∈ region i) :
    movingSection f h =
      sharp (movingFrame (sheet i p)) *ᵥ f.val.val (Deck.splitSphere (embS2 (sheet i p))) := by
  let x := sheet i p
  have e : SymTFT.S4.toRP4 (embS2 x) = equatorialSpinorBase p :=
    congrArg equatorialSpinorBase (sheet_info h).2.1
  let y : Deck.Sheet (equatorialSpinorBase p) := ⟨embS2 x, e⟩
  apply (equatorialSpinorCoordinates l h).injective
  rw [movingSection, Equiv.apply_symm_apply, Deck.section_at f y]
  change Deck.place l y _ = Deck.place l y (movingFrame x *ᵥ (sharp (movingFrame x) *ᵥ _))
  rw [mulVec_mulVec, movingFrame_preservesPairing x (sheet_info h).2.2, one_mulVec]

/-- A single section obeys the transition law on every overlap. -/
theorem movingSection_change (f : Deck.Signed l) (hi : p ∈ region i) (hj : p ∈ region j) :
    movingSection f hj = lifts l i j p *ᵥ movingSection f hi := by
  rw [← equatorialSpinorCoordinates_change l hi hj, movingSection, movingSection,
    Equiv.apply_symm_apply]

/-- For each specified input spinor at one point of the overlap, a signed eigenfield
of eigenvalue ±2 realizes that input and its transformed output simultaneously. -/
theorem lowest_mode_spans_overlap (l : Deck.Sign) (hi : p ∈ region i) (hj : p ∈ region j) (v : Spinor) :
    ∃ f : Deck.Signed l, (Deck.dirac f).val = ((l.firstSign : ℂ) * 2) • f.val ∧
      movingSection f hi = v ∧ movingSection f hj = lifts l i j p *ᵥ v := by
  obtain ⟨f, h, he⟩ := Deck.lowest_evaluation l _ (equatorialSpinorCoordinates l hi v)
  have hv : movingSection f hi = v := by
    rw [movingSection, h, Equiv.symm_apply_apply]
  exact ⟨f, he, hv, by rw [movingSection_change f hi hj, hv]⟩

/-- Testing on all signed lowest modes at a point determines the transition there,
even among arbitrary functions on the spinor space. -/
theorem transitions_detected_on_lowest (l : Deck.Sign) (hi : p ∈ region i) (hj : p ∈ region j)
    (T : Spinor → Spinor)
    (hT : ∀ f : Deck.Signed l, (Deck.dirac f).val = ((l.firstSign : ℂ) * 2) • f.val →
      T (movingSection f hi) = movingSection f hj) :
    T = (fun v ↦ lifts l i j p *ᵥ v) := by
  funext v
  obtain ⟨f, he, hv, hw⟩ := lowest_mode_spans_overlap l hi hj v
  exact (congrArg T hv.symm).trans ((hT f he).trans hw)

end
end SKEFTHawking.SurfaceNormalOrientation
