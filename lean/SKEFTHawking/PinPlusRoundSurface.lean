import SKEFTHawking.PinPlusPolynomialSpan
import SKEFTHawking.PinPlusGaussDeck

/-!
# The signed mode span for the round surface measure

Transport the sphere measure from the Euclidean sphere defining RP⁴ to
the split coordinates of the analytic model. The measure has full support
and is invariant under the deck transformation. Each algebraic signed
sector injects densely into the corresponding closed Hilbert subspace.
No operator extension or eta regularization is assumed or constructed.
-/

namespace SKEFTHawking.PinPlusPolynomialSpan
open PinPlusSymbol.Deck PinPlusSpinorRestriction PinPlusSpinorTower SymTFT MeasureTheory
open scoped Pointwise
noncomputable section
attribute [local instance] sphere_compact

abbrev E5 := EuclideanSpace ℝ (Fin 5)
abbrev round : Measure S4 := (volume : Measure E5).toSphere

theorem split_continuous : Continuous splitSphere := by
  change Continuous (fun p : S4 ↦ (⟨(p.val 0, fun i ↦ p.val i.succ),_⟩ : UnitSphere))
  fun_prop

theorem round_neg : MeasurePreserving (fun x : S4 ↦ -x) round round := by
  have hn : Measurable (fun x : S4 ↦ -x) := continuous_neg.measurable
  refine ⟨hn, ?_⟩
  ext s hs
  rw [Measure.map_apply hn hs,Measure.toSphere_apply' _ (hn hs),Measure.toSphere_apply' _ hs]
  congr 1
  let A := Set.Ioo (0:ℝ) 1
  have he : A • (Subtype.val '' ((fun x : S4 ↦ -x) ⁻¹' s)) =
      Neg.neg ⁻¹' (A • (Subtype.val '' s) : Set E5) := by
    ext y
    constructor
    · rintro ⟨t,ht,_,⟨z,hz,rfl⟩,rfl⟩
      exact Set.mem_smul.mpr ⟨t,ht,(-z).val,⟨-z,hz,rfl⟩,by simp⟩
    · intro h
      obtain ⟨t,ht,_,⟨z,hz,rfl⟩,he⟩ := Set.mem_smul.mp h
      exact Set.mem_smul.mpr ⟨t,ht,(-z).val,⟨-z,by simpa using hz,rfl⟩,by
        change t • -z.val = y
        rw [smul_neg,he,neg_neg]⟩
  rw [he,Measure.measure_preimage_neg]

def surface : Measure UnitSphere := round.map splitSphere

instance : IsFiniteMeasure surface := by unfold surface;infer_instance
instance : surface.IsOpenPosMeasure := split_continuous.isOpenPosMeasure_map splitSphere.surjective

theorem surface_antipode : MeasurePreserving antipode surface surface := by
  have ha : Measurable antipode := (show Continuous antipode by unfold antipode;fun_prop).measurable
  refine ⟨ha, ?_⟩
  unfold surface
  rw [Measure.map_map ha split_continuous.measurable]
  have he : antipode ∘ splitSphere = splitSphere ∘ (fun x : S4 ↦ -x) :=
    funext fun p ↦ (split_neg p).symm
  rw [he,← Measure.map_map split_continuous.measurable round_neg.measurable,round_neg.map_eq]


open PinPlusSpectralRealization

abbrev Hilbert := Lp (EuclideanSpace ℂ (Fin 4)) 2 surface

/-- The realized polynomial fields, with the Euclidean spinor norm. -/
def includeMode : tower →ₗ[ℂ] Hilbert where
  toFun f := ContinuousMap.toLp 2 surface ℂ (euclidean ⟨f.val,continuous_of_mem f.property⟩)
  map_add' f g := by
    rw [← map_add]
    rfl
  map_smul' a f := by
    rw [RingHom.id_apply,← map_smul]
    rfl

theorem includeMode_injective : Function.Injective includeMode := by
  intro f g h
  have he := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (Fin 4)) surface h
  exact Subtype.ext (funext fun p ↦ congrArg (fun F : C(UnitSphere, EuclideanSpace ℂ (Fin 4)) ↦
    (F p).ofLp) he)

theorem includeMode_dense : DenseRange includeMode := by
  intro f
  apply closure_mono _ (dense_L2 surface f)
  rintro _ ⟨g,rfl⟩
  exact ⟨⟨g.val,g.property⟩,rfl⟩

def sector (l : Sign) : Set Hilbert :=
  {f | -(l.firstSign : ℂ) • Lp.compMeasurePreserving antipode surface_antipode f = f}

theorem sector_closed (l : Sign) : IsClosed (sector l) :=
  isClosed_eq
    ((Lp.isometry_compMeasurePreserving surface_antipode :
      Isometry (Lp.compMeasurePreserving antipode surface_antipode : Hilbert → Hilbert)).continuous.const_smul
        (-(l.firstSign : ℂ))) continuous_id

theorem include_signed (l : Sign) (g : Signed l) : includeMode g.val ∈ sector l := by
  have he := congrArg includeMode (fixed g)
  rw [LinearMap.smul_apply,map_smul] at he
  exact he

theorem signed_closure (l : Sign) :
    closure (Set.range (fun g : Signed l ↦ includeMode g.val)) = sector l := by
  refine le_antisymm (closure_minimal ?_ (sector_closed l)) ?_
  · rintro _ ⟨g,rfl⟩
    exact include_signed l g
  · intro f hf
    have hs : -(l.firstSign : ℂ) * -(l.firstSign : ℂ) = 1 := by
      cases l <;> simp [PinPlusSpectralResponse.Lift.firstSign]
    apply closure_mono _ (dense_signed_L2 surface surface_antipode _ hs f hf)
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨⟨⟨g.val,g.property⟩,hg⟩,rfl⟩

end
end SKEFTHawking.PinPlusPolynomialSpan
