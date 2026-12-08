import SKEFTHawking.DoubleCopy.AcousticMaxwell
import SKEFTHawking.DoubleCopy.AcousticMaxwellAlignment

/-!
# Coordinate coefficients of the oriented acoustic frame form

Expand the pullback of each frame two-form coefficient through the given
coframe matrix. For the aligned form, the coordinate components agree with
the amplitude used in the closure equations. The transport uses the
finite-dimensional frame Hodge map.
-/

noncomputable section

namespace SKEFTHawking.DoubleCopy.AcousticCoframeTransfer

open AcousticMaxwellAlignment
open FramePair

/-- Index of a coordinate covector in the acoustic chart. -/
def chartIndex : AcousticMaxwell.Coordinate → Fin 4
  | .time => 0
  | .radial => 1
  | .angular => 2
  | .axial => 3

/-- The increasing coordinate pair in the same order as the frame pairs. -/
def chartPair : FramePair → AcousticMaxwell.Coordinate × AcousticMaxwell.Coordinate
  | p01 => (.time, .radial)
  | p02 => (.time, .angular)
  | p03 => (.time, .axial)
  | p12 => (.radial, .angular)
  | p13 => (.radial, .axial)
  | p23 => (.angular, .axial)

/-- The two coframe row indices of an increasing frame pair. -/
def framePairIndex : FramePair → Fin 4 × Fin 4
  | p01 => (0, 1)
  | p02 => (0, 2)
  | p03 => (0, 3)
  | p12 => (1, 2)
  | p13 => (1, 3)
  | p23 => (2, 3)

/-- A coordinate component of a frame two-form, computed from the
two-by-two minors of the acoustic coframe matrix. -/
def toCoordinates (c A B r : ℝ) (ω : FrameTwoForm)
    (i j : AcousticMaxwell.Coordinate) : ℂ :=
  let C := coframeMatrix c A B r
  ([p01, p02, p03, p12, p13, p23].map fun p =>
    let (a, b) := framePairIndex p
    ω p * (((C a (chartIndex i) * C b (chartIndex j) -
       C a (chartIndex j) * C b (chartIndex i) : ℝ) : ℂ))).sum

/-- Transport of a frame two-form commutes with complex scaling. -/
theorem toCoordinates_smul (c A B r : ℝ) (z : ℂ) (ω : FrameTwoForm)
    (i j : AcousticMaxwell.Coordinate) :
    toCoordinates c A B r (z • ω) i j = z * toCoordinates c A B r ω i j := by
  simp only [toCoordinates, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The six increasing coordinate components of the aligned frame form
agree with the unit-amplitude form in `AcousticMaxwell.ClosedAt`. -/
theorem toCoordinates_aligned (c A B r : ℝ) (p : FramePair) :
    toCoordinates c A B r alignedFrameForm (chartPair p).1 (chartPair p).2 =
      AcousticMaxwell.alignedComponent c A B r 1 (chartPair p).1 (chartPair p).2 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := AcousticMaxwell.aligned_components c A B r 1
  cases p <;>
    simp (config := { decide := true })
      [toCoordinates, alignedFrameForm, chartIndex, chartPair, framePairIndex, basisForm,
       coframeMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
       Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Pi.smul_apply,
       smul_eq_mul, h01, h02, h03, h12, h13, h23, div_eq_mul_inv]
  ring

/-- The transported frame Hodge image has coefficient `i` times the
explicit chart form at every increasing coordinate pair. -/
theorem star_of_aligned_toCoordinates (c A B r : ℝ) (f : ℂ) (p : FramePair) :
    toCoordinates c A B r (hodgeStar (f • alignedFrameForm)) (chartPair p).1 (chartPair p).2 =
      Complex.I * AcousticMaxwell.alignedComponent c A B r f (chartPair p).1 (chartPair p).2 := by
  rw [map_smul, hodgeStar_aligned, toCoordinates_smul, toCoordinates_smul, toCoordinates_aligned]
  unfold AcousticMaxwell.alignedComponent
  ring

end SKEFTHawking.DoubleCopy.AcousticCoframeTransfer
