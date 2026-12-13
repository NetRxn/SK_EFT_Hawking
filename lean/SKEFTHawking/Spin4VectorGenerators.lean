import SKEFTHawking.Spin4VectorCarrier
import SKEFTHawking.Spin10CarrierTests
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quaternion vector generators from the ADW chiral blocks

Differentiate the two imaginary coordinate circles in each factor of Spin(4).
The ordered basis is the unit followed by the three ADW sigma-minus blocks.
The embedding of this real four-space into the internal axes remains an input.
-/

namespace SKEFTHawking.ADW.Spin4VectorCarrier
open FiniteGrassmannCoframe QuaternionSU2Sphere FiniteDiracQuaternionSpecialization
open Spin10.Exterior Matrix

noncomputable section

/-- Switch between the plus-i executable coordinates and the sigma-minus basis. -/
def changeSigns (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 0, -x 1, -x 2, -x 3]

/-- Real coordinates with the unit first, followed by the ADW imaginary axes. -/
def sourceBlock (x : Fin 4 → ℝ) : Block := realBlock (changeSigns x)

theorem sourceBlock_basis (j : Fin 4) :
    sourceBlock (Pi.single j 1) = q (j + 3) := by
  rw [q_eq_realBlock]
  unfold sourceBlock
  congr 1
  funext i
  fin_cases j <;> fin_cases i <;> simp [changeSigns] <;> rfl

/-- The two great circles in the left and right SU(2) factors. -/
inductive Turn
  | leftI | rightI | leftJ | rightJ

private def circleI (t : ℝ) : SU2 :=
  quaternionSU2 ![Real.cos t, -Real.sin t, 0, 0] (by
    simp [UnitQuaternion])

private def circleJ (t : ℝ) : SU2 :=
  quaternionSU2 ![Real.cos t, 0, -Real.sin t, 0] (by
    simp [UnitQuaternion])

def curve (r : Turn) (t : ℝ) : Spin4 :=
  match r with
  | .leftI => (circleI t, 1)
  | .rightI => (1, circleI t)
  | .leftJ => (circleJ t, 1)
  | .rightJ => (1, circleJ t)

theorem curve_zero (r : Turn) : curve r 0 = 1 := by
  have hi : circleI 0 = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [circleI, quaternionSU2, quaternionBlock]
  have hj : circleJ 0 = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [circleJ, quaternionSU2, quaternionBlock]
  cases r <;> simp [curve, hi, hj]

/-- Read the actual chiral block action in source coordinates. -/
def orbit (r : Turn) (x : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  changeSigns (coordinates (vectorAction (curve r t) (sourceBlock x)))

/-- Recover the full matrix from the orbit without projecting out other components. -/
theorem sourceBlock_orbit (r : Turn) (x : Fin 4 → ℝ) (t : ℝ) :
    sourceBlock (orbit r x t) = vectorAction (curve r t) (sourceBlock x) := by
  have invol (y : Fin 4 → ℝ) : changeSigns (changeSigns y) = y := by
    funext i
    fin_cases i <;> simp [changeSigns]
  rw [sourceBlock, orbit, invol]
  have hmem : sourceBlock x ∈ quaternionBlocks := ⟨changeSigns x, rfl⟩
  obtain ⟨y, hy⟩ := quaternionBlocks_stable (curve r t) ⟨sourceBlock x, hmem⟩
  change realBlock y = vectorAction (curve r t) (sourceBlock x) at hy
  rw [← hy, coordinates_block]

/-- Signed coordinate velocities for the four circles. -/
def velocity (r : Turn) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  match r with
  | .leftI => ![-x 1, x 0, -x 3, x 2]
  | .rightI => ![x 1, -x 0, -x 3, x 2]
  | .leftJ => ![-x 2, x 3, x 0, -x 1]
  | .rightJ => ![x 2, x 3, -x 0, -x 1]

private theorem orbit_eq (r : Turn) (x : Fin 4 → ℝ) (t : ℝ) :
    orbit r x t = Real.cos t • x + Real.sin t • velocity r x := by
  funext i
  cases r <;> fin_cases i <;>
    simp [orbit, changeSigns, coordinates, vectorAction, curve, sourceBlock, circleI,
      circleJ, quaternionSU2, velocity, quaternionBlock, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im,
      -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

theorem orbit_deriv (r : Turn) (x : Fin 4 → ℝ) :
    HasDerivAt (orbit r x) (velocity r x) 0 := by
  rw [funext (orbit_eq r x)]
  simpa using! ((Real.hasDerivAt_cos 0).smul_const x).add
    ((Real.hasDerivAt_sin 0).smul_const (velocity r x))

/-- Columns are derivatives in the ADW basis, extended by zero off the chosen axes. -/
def generator (e : Fin 4 ↪ Axis) (r : Turn) : Matrix Axis Axis ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    Matrix.single (e i) (e j) (deriv (orbit r (Pi.single j 1)) 0 i)

theorem generator_leftI (e : Fin 4 ↪ Axis) :
    generator e .leftI = -(planeRotation (e 0) (e 1) + planeRotation (e 2) (e 3)) := by
  simp +decide [generator, (orbit_deriv _ _).deriv, velocity, Fin.sum_univ_four,
    Pi.single_apply, ← Matrix.single_neg, planeRotation]
  abel

theorem generator_rightI (e : Fin 4 ↪ Axis) :
    generator e .rightI = planeRotation (e 0) (e 1) - planeRotation (e 2) (e 3) := by
  simp +decide [generator, (orbit_deriv _ _).deriv, velocity, Fin.sum_univ_four,
    Pi.single_apply, ← Matrix.single_neg, planeRotation]
  abel

theorem generator_leftJ (e : Fin 4 ↪ Axis) :
    generator e .leftJ = -(planeRotation (e 0) (e 2) - planeRotation (e 1) (e 3)) := by
  simp +decide [generator, (orbit_deriv _ _).deriv, velocity, Fin.sum_univ_four,
    Pi.single_apply, ← Matrix.single_neg, planeRotation]
  abel

theorem generator_rightJ (e : Fin 4 ↪ Axis) :
    generator e .rightJ = planeRotation (e 0) (e 2) + planeRotation (e 1) (e 3) := by
  simp +decide [generator, (orbit_deriv _ _).deriv, velocity, Fin.sum_univ_four,
    Pi.single_apply, ← Matrix.single_neg, planeRotation]
  abel

theorem generator_skew (e : Fin 4 ↪ Axis) (r : Turn) (x y : Axis) :
    generator e r x y = -generator e r y x := by
  cases r <;>
    simp only [generator_leftI, generator_rightI, generator_leftJ, generator_rightJ,
      Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, planeRotation_skew _ _ x y] <;> abel

/-- Conditional exterior consequence of the four differentiated actions. The common
embedding and stability under the combined operators are still hypotheses. -/
theorem top_of_quaternion_orbits (e : Fin 4 ↪ Axis)
    {W : Submodule ℂ State} (hw : visible ≤ W)
    (T : Turn → Module.End ℂ State) (hT : ∀ r, ∀ v ∈ visible, T r v ∈ visible)
    (stable : ∀ r, ∀ v ∈ W, (T r + spinGenerator (generator e r)) v ∈ W) :
    W = ⊤ :=
  top_of_vector_generators (generator e) hw (generator_skew e) T hT stable e
    ⟨.leftI, generator_leftI e⟩ ⟨.rightI, generator_rightI e⟩
    ⟨.leftJ, generator_leftJ e⟩ ⟨.rightJ, generator_rightJ e⟩

end
end SKEFTHawking.ADW.Spin4VectorCarrier
