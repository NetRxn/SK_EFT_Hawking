import SKEFTHawking.SurfaceMeridian
import SKEFTHawking.SurfaceLoopClass
import SKEFTHawking.SurfaceNormal
import SKEFTHawking.SurfacePinReturn
import SKEFTHawking.PinPlusAmbientOrbit

/-!
# A frame-dependent test on the equatorial projective generator

The meridian is detected by the ambient class and is dual to the surface generator.
Use the ordered triple (surface transverse axis, two normal axes) as a reference
for one half turn. The comparison with the actual spinor return then singles out
one of the two refinements of the surface form. Negating the reference exchanges
the answers. This is a test in the specified frame, not a construction of an
induced Pin⁻ bundle or an identification with an intrinsic framing convention.
-/
namespace SKEFTHawking.SurfaceComparison
open SurfaceLoopClass SurfaceMeridian SurfacePinReturn PinPlusSymbol PinPlusSpinorRestriction
open PinPlusSpectralResponse Matrix RP4CharSurfacePushforward RP4CharSurfaceSmithNat
open SingularFunctoriality PinPlusSpinorTower
open SingularHomologyMod2 SingularCohomologyMod2 SingularCohomologyFunctoriality
open RP2IntersectionForm RP4CharPairWitness Brown Brown.Z4Quadratic
noncomputable section

theorem embedded_generator :
    kroneckerH 1 (RP4CohomologyLadder.xpow 1) (Homology.map embRP2C 1 (loopClass p)) = 1 := by
  rw [← kroneckerH_cohomologyPullback, cruxPullbackGen]
  exact kroneckerH_xRP2_loopClass p

/-- Evaluate refinements on the dual of this particular projected path. -/
def testVector : Fin 1 → ZMod 2 := fun _ ↦ kroneckerH 1 xRP2 (loopClass p)

theorem loop_coordinate (a : Cohomology (TopCat.of RP2PointSet.RP2) 1) :
    rp2H1EquivFun a = fun _ ↦ kroneckerH 1 a (loopClass p) := by
  obtain ⟨c, rfl⟩ := h1_eq_smul_xRP2 a
  rw [map_smul, rp2H1EquivFun_xRP2]
  funext i
  rw [map_smul, LinearMap.smul_apply, kroneckerH_xRP2_loopClass]
  rfl

theorem testVector_eq : testVector = rp2H1EquivFun xRP2 := by
  exact (loop_coordinate xRP2).symm

theorem testVector_one : testVector = 1 := testVector_eq.trans rp2H1EquivFun_xRP2

/-- On this meridian axis 1 stays in the equator, while the ordered remaining axes
are the two normal vectors dual to the defining coordinates. -/
theorem transverse_split (t : ℝ) :
    SurfaceNormal.cut (Semicircle.frame 0 1 t) = 0 ∧
    Semicircle.frame 0 2 t = SurfaceNormal.normal (1, 0) ∧
    Semicircle.frame 0 3 t = SurfaceNormal.normal (0, 1) := by
  refine ⟨by simp [Semicircle.frame, SurfaceNormal.cut], ?_, ?_⟩
  · simp [SurfaceNormal.normal_frame t (1, 0)]
  · simp [SurfaceNormal.normal_frame t (0, 1)]

/-- Factor the reference along the embedded lift in this normal order. -/
theorem reference (s : unitInterval) (v : Spinor) :
    Deck.splitSphere (RP2EquatorialInclusion.embS2 (p s)) =
        Semicircle.path 0 ((s : ℝ) * Real.pi) ∧
    triple *ᵥ v =
      clifford (PinPlusAngularOperator.complexify (Semicircle.frame 0 1 ((s : ℝ) * Real.pi)))
        (clifford (PinPlusAngularOperator.complexify (SurfaceNormal.normal (1, 0)))
          (clifford (PinPlusAngularOperator.complexify (SurfaceNormal.normal (0, 1))) v)) := by
  refine ⟨split_embS2_p s, ?_⟩
  obtain ⟨_, h₂, h₃⟩ := transverse_split ((s : ℝ) * Real.pi)
  rw [triple_frame ((s : ℝ) * Real.pi), h₂, h₃]

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

/-- A continuous matrix comparison parametrized by angle. -/
def turn (J : Mat) (t : ℝ) : Mat :=
  (Real.cos (t / 2) : ℂ) • (1 : Mat) + (Real.sin (t / 2) : ℂ) • J

theorem continuous_turn (J : Mat) : Continuous (turn J) := by unfold turn; fun_prop

theorem turn_pi_add (J : Mat) (h : J * J = -1) (t : ℝ) :
    turn J (t + Real.pi) = turn J t * J := by
  unfold turn
  rw [add_div, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
    add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, h]
  simp [add_comm]

theorem turn_mul_pi (J : Mat) (h : J * J = -1) (n : ℕ) :
    turn J (n * Real.pi) = J ^ n := by
  induction n with
  | zero => simp [turn]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, turn_pi_add J h, ih, pow_succ]

/-- Odd compensation means the combined endpoint is minus the identity. -/
def compensates (J : Mat) (l : Deck.Sign) (Q : Z4Quadratic (Fin 1)) : Prop :=
  ∀ v : Spinor, Semicircle.returned l 0 (turn J ((Q.q testVector).val * Real.pi) *ᵥ v) = -v

def candidate : Deck.Sign → Z4Quadratic (Fin 1)
  | .negative => stdQuadratic 1
  | .positive => neg (stdQuadratic 1)

/-- Any enhancement of the projective form is standard or its negative. -/
theorem alternatives (Q : Z4Quadratic (Fin 1)) (h : Q.B = (stdQuadratic 1).B) :
    Q = stdQuadratic 1 ∨ Q = neg (stdQuadratic 1) := by
  obtain ⟨w, hw⟩ := PinTorsor.exists_shift_of_B_eq (Q₁ := stdQuadratic 1) (Q₂ := Q) h.symm
  rcases (show ∀ w : Fin 1 → ZMod 2, w = 0 ∨ w = 1 by decide) w with rfl | rfl
  · left
    rw [← hw, shift_zero]
  · right
    rw [← hw]
    apply Z4Quadratic.ext
    exact funext (by decide)

/-- The combined endpoint is odd exactly when the turn matches the computed return. -/
theorem compensation_iff_return (J : Mat) (hJ : J * J = -1) (l : Deck.Sign)
    (Q : Z4Quadratic (Fin 1)) :
    compensates J l Q ↔ J ^ (Q.q testVector).val = (l.firstSign : ℂ) • (-triple) := by
  unfold compensates
  rw [turn_mul_pi J hJ]
  constructor
  · intro h
    apply Matrix.mulVec_injective
    funext v
    rw [smul_mulVec, ← returned_zero]
    apply neg_injective
    rw [← Semicircle.twice l 0, h, Semicircle.return_formula, map_neg,
      smul_neg, ← Semicircle.return_formula]
  · intro h v
    rw [h, smul_mulVec, ← returned_zero, Semicircle.twice]

private theorem triple_ne : triple ≠ -triple := by
  intro h
  have he := congrArg (fun X ↦ X * triple) h
  change triple * triple = -triple * triple at he
  rw [neg_mul, triple_sq, neg_neg] at he
  have e := congrArg (fun X : Mat ↦ X 0 0) he
  norm_num at e

private theorem refinements_ne : stdQuadratic 1 ≠ neg (stdQuadratic 1) := by
  intro h
  exact (show (stdQuadratic 1).q 1 ≠ (neg (stdQuadratic 1)).q 1 by decide)
    (congrArg (fun Q ↦ Q.q 1) h)

/-- The return test distinguishes the entire refinement, given its polar form. -/
theorem selects (l : Deck.Sign) (Q : Z4Quadratic (Fin 1)) (h : Q.B = (stdQuadratic 1).B) :
    compensates triple l Q ↔ Q = candidate l := by
  rw [compensation_iff_return triple triple_sq, testVector_one]
  rcases alternatives Q h with rfl | rfl <;> cases l <;>
    simp [candidate, Lift.firstSign, show ((stdQuadratic 1).q 1).val = 1 by decide,
      show ((neg (stdQuadratic 1)).q 1).val = 3 by decide, pow_succ, triple_sq, triple_ne,
      Ne.symm triple_ne, refinements_ne, Ne.symm refinements_ne]

/-- Negating the matrix reference exchanges the two answers. -/
theorem reversed (l : Deck.Sign) (Q : Z4Quadratic (Fin 1)) (h : Q.B = (stdQuadratic 1).B) :
    compensates (-triple) l Q ↔ Q = neg (candidate l) := by
  rw [compensation_iff_return _ (by rw [neg_mul_neg, triple_sq]), testVector_one]
  have hn : neg (neg (stdQuadratic 1)) = stdQuadratic 1 := by
    apply Z4Quadratic.ext
    exact funext (by decide)
  rcases alternatives Q h with rfl | rfl <;> cases l <;>
    simp [candidate, Lift.firstSign, show ((stdQuadratic 1).q 1).val = 1 by decide,
      show ((neg (stdQuadratic 1)).q 1).val = 3 by decide, pow_succ, triple_sq, triple_ne,
      Ne.symm triple_ne, refinements_ne, Ne.symm refinements_ne, hn]

/-- A unique enhancement passes the test among those with the actual projective form. -/
theorem unique (l : Deck.Sign) :
    ∃! Q : Z4Quadratic (Fin 1), Q.B = (stdQuadratic 1).B ∧ compensates triple l Q := by
  have h : (candidate l).B = (stdQuadratic 1).B := by cases l <;> rfl
  exact ⟨candidate l, ⟨h, (selects l _ h).mpr rfl⟩, fun Q hQ ↦ (selects l Q hQ.1).mp hQ.2⟩

/-- Restricting the ambient generator exchanges the two endpoint choices. -/
theorem ambient_exchange (k : WithTop ℕ∞) :
    (candidate .negative).shift (PinPlusAmbientOrbit.restriction (rp4CharPairK k)
      (RP4CohomologyLadder.xpow 1)) = candidate .positive := by
  exact PinPlusAmbientOrbit.rp4_reverse.{0} k

/-- Compare the endpoint choice to the signed one-field calculation only after selection. -/
theorem phase_test (l : Deck.Sign) (Q : Z4Quadratic (Fin 1)) (h : Q.B = (stdQuadratic 1).B)
    (hc : compensates triple l Q) :
    oneFieldPhase l = AnomalyPhase.isingPhase ↔ Q.q testVector = 1 := by
  rw [oneFieldPhase_eq_isingPhase_iff, (selects l Q h).mp hc, testVector_one]
  cases l
  · simp [candidate, show (neg (stdQuadratic 1)).q 1 ≠ 1 by decide]
  · simp [candidate, show (stdQuadratic 1).q 1 = 1 by decide]

end
end SKEFTHawking.SurfaceComparison
