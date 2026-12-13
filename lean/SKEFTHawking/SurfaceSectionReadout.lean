import SKEFTHawking.SurfaceSpinorCharts
import SKEFTHawking.SurfaceFrameSigns
import SKEFTHawking.PinPlusSmoothSection

/-!
# Smooth section readout on the equatorial projective plane

Signed ambient sections have a smooth local coordinate formula in the
moving frame away from the south pole. Reading the ambient Dirac output in
that frame uses all four ambient derivatives at the equatorial lift.

Testing only the positive signed +2 eigenspace already obstructs a
continuous, pointwise nonzero matrix family commuting with all four
ambient Clifford generators from giving compatible negative-lift values.
-/

namespace SKEFTHawking.SurfaceNormalOrientation
open RP2PointSet RP2Manifold RP2EquatorialInclusion PinPlusSymbol PinPlusSpinorTower Matrix
open PinPlusAngularOperator PinPlusPolynomialSpan PinPlusSmoothSection SurfaceComparison
open ADW.SimplicialSelection
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
variable {l : Deck.Sign}

/-- Evaluate the signed ambient field on the equatorial lift of the inverse chart
and express it in the moving frame. -/
def movingSectionInChart (f : Deck.Signed l) (i : S2) (u : E2) : Spinor :=
  let x := (Φ i).symm u
  sharp (movingFrame x) *ᵥ f.val.val (Deck.splitSphere (embS2 x))

/-- The explicit chart formula agrees with the quotient fibre readout on its region. -/
theorem movingSection_eq_inChart (f : Deck.Signed l) {i : S2} {p : RP2} (h : p ∈ region i) :
    movingSection f h = movingSectionInChart f i (rp2Chart i p) := movingSection_value f h

/-- The moving-frame coordinates of the ambient Dirac output at the equatorial
lift. The local expression uses all four directional derivatives in the ambient
chart centred at that lift. -/
theorem movingSection_ambientDirac (f : Deck.Signed l) {i : S2} {p : RP2} (h : p ∈ region i) :
    movingSection (Deck.dirac f) h =
      sharp (movingFrame (sheet i p)) *ᵥ localDirac f (embS2 (sheet i p)) := by
  rw [movingSection_value, localDirac_eq, Deck.chartField, chart_origin]

/-- Split the ambient real coordinates into the leading coordinate and the remaining four. -/
private def splitAmbientCoordinates : RP4Manifold.E5 →L[ℝ] R5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (p 0, fun i ↦ p i.succ)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

/-- Ambient field evaluation along the equatorial inverse chart is smooth before
applying the moving frame. -/
theorem equatorialEvaluation_smooth (f : Deck.Signed l) (i : S2) :
    ContDiff ℝ ∞ (fun u ↦ f.val.val (Deck.splitSphere (embS2 ((Φ i).symm u)))) := by
  obtain ⟨F, hF, eF⟩ := tower_extends f.val.property
  have he : (fun u ↦ f.val.val (Deck.splitSphere (embS2 ((Φ i).symm u)))) =
      F ∘ complexCLM ∘ splitAmbientCoordinates ∘ euclIncl ∘ (fun u ↦ ((Φ i).symm u).val) :=
    funext fun u ↦ (eF _).symm
  rw [he]
  exact hF.comp (complexCLM.contDiff.comp (splitAmbientCoordinates.contDiff.comp
    (contDiff_euclIncl.comp (contDiff_chartSymm_coe_S2 i))))

/-- The adjoint for the bilinear pairing as a continuous complex-linear map. -/
private def sharpContinuousLinearMap : Mat →L[ℂ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := sharp
      map_add' := sharp_add
      map_smul' := fun c m ↦ sharp_smul c m }

/-- The moving-frame coordinate formula is smooth wherever the inverse chart
avoids the south pole of the moving frame. -/
theorem movingSectionInChart_smooth (f : Deck.Signed l) (i : S2) (u : E2)
    (h : 1 + ((Φ i).symm u).val 0 ≠ 0) : ContDiffAt ℝ ∞ (movingSectionInChart f i) u := by
  have hm : ContDiffAt ℝ ∞ (fun v ↦ sharp (movingFrame ((Φ i).symm v))) u :=
    ((sharpContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt.comp u
      (movingFrame_smooth i u h)).of_le le_top
  apply contDiffAt_pi.mpr
  intro a
  simp only [movingSectionInChart, mulVec, dotProduct]
  apply ContDiffAt.sum
  intro b _
  apply ContDiffAt.mul
  · exact (contDiffAt_pi.mp (contDiffAt_pi.mp hm a) b)
  · exact (contDiffAt_pi.mp (equatorialEvaluation_smooth f i).contDiffAt b)

open ADW.FiniteGrassmannCoframe

/-- A continuous, pointwise nonzero family commuting with the ambient Clifford
generators cannot send every positive signed +2 field to compatible negative-lift
values. The candidate target fibre value may depend on both the field and the
point, and it need only agree across charts at that point. -/
theorem no_commuting_lowest_lift_exchange (G : S2 → RP2 → Mat)
    (hc : ∀ i, ContinuousOn (G i) (region i))
    (hn : ∀ i p, p ∈ region i → G i p ≠ 0)
    (ha : ∀ i p, p ∈ region i → ∀ a, Commute (G i p) (gamma a))
    (hs : ∀ f : Deck.Signed .positive, (Deck.dirac f).val = (2 : ℂ) • f.val →
      ∀ p : RP2, ∃ y : Deck.Fibre .negative (equatorialSpinorBase p),
        ∀ i : S2, ∀ hi : p ∈ region i,
          equatorialSpinorCoordinates .negative hi (G i p *ᵥ movingSection f hi) = y) : False := by
  apply no_commuting_lift_exchange G hc hn ha
  intro i j p hi hj
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨f, he, hv, hw⟩ := lowest_mode_spans_overlap .positive hi hj v
  have he' : (Deck.dirac f).val = (2 : ℂ) • f.val := by
    simpa [PinPlusSpectralResponse.Lift.firstSign] using he
  obtain ⟨y, hy⟩ := hs f he' p
  have e := equatorialSpinorCoordinates_change .negative hi hj (G i p *ᵥ movingSection f hi)
  rw [hy i hi, ← hy j hj, Equiv.symm_apply_apply, hv, hw, mulVec_mulVec, mulVec_mulVec] at e
  exact e

end
end SKEFTHawking.SurfaceNormalOrientation
