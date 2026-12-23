import SKEFTHawking.SurfaceSpinorCharts
import SKEFTHawking.PinPlusClosedSpectrum

/-!
# Reading the round signed spectrum in spinor charts

Each closed eigenmode has a unique polynomial representative satisfying the contracted
equation in every orthonormal tangent frame. For eigenvalue ±2 with the matching lift,
evaluation at one chart point determines this representative. The opposite lift kills the
same field under averaging and fails the chart transition on every nonzero lowest mode
when the sheets differ.

The operators and frames are those of the round ambient model. The comparison does not
identify an independently constructed intrinsic operator or select a physical lift.
-/

namespace SKEFTHawking.PinPlusChartSpectrum
open SurfaceNormalOrientation SurfaceDoubleLift SurfaceComparison SurfacePinReturn
open PinPlusSymbol PinPlusSymbol.Deck PinPlusPolynomialSpan PinPlusSpinorTower
open PinPlusAngularOperator PinPlusSpectralRealization PinPlusSpinorRestriction
open RP2PointSet RP2EquatorialInclusion Matrix ADW.SimplicialSelection
noncomputable section

/-- Frequency of the first allowed spherical mode in the chosen deck sector. -/
def lowest (l : Sign) : ℂ := (l.firstSign : ℂ) * 2

/-- Recover the unique polynomial representative before evaluating an L² class. -/
def representative (l : Sign) (z : ℂ) :
    closedModes l z ≃ₗ[ℂ] algebraic l z :=
  (LinearEquiv.ofEq _ _ (closedModes_eq l z)).trans
    (Submodule.equivMapOfInjective (includeSector l) (includeSector_injective l)
      (algebraic l z)).symm

theorem representative_spec (l : Sign) (z : ℂ) (u : closedModes l z) :
    includeSector l (representative l z u).val = u.val := by
  let E := Submodule.equivMapOfInjective (includeSector l) (includeSector_injective l)
    (algebraic l z)
  exact congrArg Subtype.val (E.apply_symm_apply
    (LinearEquiv.ofEq _ _ (closedModes_eq l z) u))

/-- Every closed mode has a pointwise version solving the contracted spin equation.
No pointwise evaluation on arbitrary Hilbert vectors is required. -/
theorem representative_contraction (l : Sign) (z : ℂ) (u : closedModes l z)
    (x : UnitSphere) (e : Fin 4 → R5) (ht : ∀ k, dot x.val (e k) = 0)
    (ho : ∀ k m, dot (e k) (e m) = if k = m then 1 else 0) :
    let f := (representative l z u).val.val.val
    ∑ k, symbol x (e k) (covariant f x (e k)) = z • f x := by
  let g := representative l z u
  have he : signedAngular l g.val = z • g.val := Module.End.mem_eigenspace_iff.mp g.property
  exact (frame_value g.val.val x e ht ho).symm.trans
    ((contracted_on_tower g.val.val x).trans (congrArg (fun v : signedTower l ↦ v.val.val x) he))

private theorem rank_bound (l : Sign) :
    Module.finrank ℂ (closedModes l (lowest l)) ≤ Module.finrank ℂ Spinor := by
  let b : Bool := match l with
    | .positive => true
    | .negative => false
  have hz : lowest l = frequency (b, 0) := by
    cases l <;> simp [b, lowest, frequency, PinPlusSpectralResponse.Lift.firstSign]
  rw [closedModes_rank, hz, eigenspace_eq operator implements]
  let := Module.Finite.of_injective _ (restrict_injective diracMatrices 0)
  have hm := (multiplicity_eq_finrank diracMatrices 0).symm.trans
    (PinPlusSpectralResponse.multiplicity_eq_choose 0)
  norm_num at hm
  refine (Submodule.finrank_mono inf_le_left).trans
    ((LinearMap.finrank_range_le (mode (b, 0))).trans ?_)
  change Module.finrank ℂ (solutions diracMatrices 0) ≤ Module.finrank ℂ (Fin 4 → ℂ)
  have hr : Module.finrank ℂ (solutions diracMatrices 0) = 4 := by exact_mod_cast hm
  simp [hr]

variable {i j : S2} {p : RP2}

/-- Evaluate the unique polynomial representative in a moving spinor frame. -/
def evaluate (l : Sign) (_hi : p ∈ region i) :
    closedModes l (lowest l) →ₗ[ℂ] Spinor :=
  (sharp (movingFrame (sheet i p))).mulVecLin.comp
    ((LinearMap.proj (splitSphere (embS2 (sheet i p)))).comp
      (tower.subtype.comp ((signedTower l).subtype.comp
        ((algebraic l (lowest l)).subtype.comp (representative l (lowest l)).toLinearMap))))

theorem evaluate_eq (l : Sign) (hi : p ∈ region i) (u : closedModes l (lowest l)) :
    evaluate l hi u = movingSection (l := l) (representative l (lowest l) u).val hi :=
  (movingSection_value _ _).symm

theorem evaluate_surjective (l : Sign) (hi : p ∈ region i) :
    Function.Surjective (evaluate l hi) := by
  intro v
  obtain ⟨f, hf, hv, _⟩ := lowest_mode_spans_overlap l hi hi v
  let g : algebraic l (lowest l) := ⟨f, Module.End.mem_eigenspace_iff.mpr (Subtype.ext hf)⟩
  refine ⟨(representative l (lowest l)).symm g, ?_⟩
  rw [evaluate_eq, LinearEquiv.apply_symm_apply]
  exact hv

private theorem bijective_of_dim {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Submodule ℂ E) (e : Module.Finite ℂ U)
    (h : Module.finrank ℂ U ≤ Module.finrank ℂ Spinor) (T : U →ₗ[ℂ] Spinor)
    (hs : Function.Surjective T) : Function.Bijective T := by
  have he := h.antisymm (LinearMap.finrank_le_finrank_of_surjective hs)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs, hs⟩

private theorem evaluate_bijective (l : Sign) (hi : p ∈ region i) :
    Function.Bijective (evaluate l hi) :=
  bijective_of_dim (closedModes l (lowest l)) (closedModes_finite l (lowest l))
    (rank_bound l) (evaluate l hi) (evaluate_surjective l hi)

/-- The chart reading at a single point determines the entire closed lowest mode. -/
def chart (l : Sign) (hi : p ∈ region i) :
    closedModes l (lowest l) ≃ₗ[ℂ] Spinor :=
  LinearEquiv.ofBijective (evaluate l hi) (evaluate_bijective l hi)

/-- Opposite chart readout for a single eigenvector of the closed round operator. -/
theorem chart_change (l : Sign) (hi : p ∈ region i) (hj : p ∈ region j)
    (u : closedModes l (lowest l)) :
    chart l hj u = lifts l i j p *ᵥ chart l hi u := by
  change evaluate l hj u = lifts l i j p *ᵥ evaluate l hi u
  rw [evaluate_eq, evaluate_eq]
  exact movingSection_change (l := l) (representative l (lowest l) u).val hi hj

/-- Independently change only the lift, keeping the point and both frames fixed. -/
def opposite : Sign → Sign
  | .positive => .negative
  | .negative => .positive

theorem opposite_lifts (l : Sign) (hop : sheet j p = -sheet i p) :
    lifts (opposite l) i j p = -lifts l i j p := by
  rw [lifts, lifts, hop, changeLift, changeLift,
    ite_eq_right (Ne.symm (ne_neg_of_mem_unit_sphere ℝ _)),
    ite_eq_right (Ne.symm (ne_neg_of_mem_unit_sphere ℝ _))]
  cases l <;> simp [opposite, SurfaceNormalOrientation.flip, PinPlusSpectralResponse.Lift.firstSign]

theorem wrong_lift_iff_zero (l : Sign) (hi : p ∈ region i) (hj : p ∈ region j)
    (hop : sheet j p = -sheet i p) (u : closedModes l (lowest l)) :
    lifts (opposite l) i j p *ᵥ chart l hi u = chart l hj u ↔ u = 0 := by
  rw [opposite_lifts l hop, neg_mulVec, ← chart_change l hi hj, neg_eq_self,
    LinearEquiv.map_eq_zero_iff]

/-- Signed deck average on the polynomial representative, in the common ambient tower. -/
def deckAverage (l : Sign) (f : tower) : tower :=
  (2 : ℂ)⁻¹ • (f + (-(l.firstSign : ℂ) • deckOp) f)

theorem average_test (l : Sign) (z : ℂ) (u : closedModes l z) :
    let f := (representative l z u).val.val
    deckAverage l f = f ∧ deckAverage (opposite l) f = 0 := by
  let g := (representative l z u).val
  have hn : -((opposite l).firstSign : ℂ) = -(-(l.firstSign : ℂ)) := by
    cases l <;> simp [opposite, PinPlusSpectralResponse.Lift.firstSign]
  change deckAverage l g.val = g.val ∧ deckAverage (opposite l) g.val = 0
  have hf := fixed (l := l) g
  constructor
  · rw [deckAverage, hf, ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]
  · rw [deckAverage, hn]
    have hneg : (-(-(l.firstSign : ℂ)) • deckOp) g.val = -g.val := by
      simp only [LinearMap.smul_apply] at hf ⊢
      rw [neg_smul, hf]
    rw [hneg, add_neg_cancel, smul_zero]

/-- The actual meridian midpoint supplies opposite charts. Every nonzero initial
spinor is realized by a closed mode that distinguishes the two semicircle returns. -/
theorem meridian_test (l : Sign) (v : Spinor) (hv : v ≠ 0) :
    let x := SurfaceMeridian.curve (Real.pi / 2)
    let p := (Quotient.mk'' x : RP2)
    ∃ (hi : p ∈ region x) (hj : p ∈ region (-x)) (u : closedModes l (lowest l)),
      chart l hi u = v ∧ chart l hj u = Semicircle.returned l 0 v ∧
        chart l hj u ≠ Semicircle.returned (opposite l) 0 v := by
  let x := SurfaceMeridian.curve (Real.pi / 2)
  let p := (Quotient.mk'' x : RP2)
  obtain ⟨⟨hi, hj⟩, h⟩ := meridian_overlap l
  have hop : sheet (-x) p = -sheet x p := by
    have hx : sheet x p = x := sheet_mk _ (mem_hemi_self _)
    rw [hx]
    exact (congrArg (sheet (-x)) (RP2Manifold.mk_neg x).symm).trans
      (sheet_mk _ (mem_hemi_self _))
  obtain ⟨u, hu⟩ := (chart l hi).surjective v
  refine ⟨hi, hj, u, hu, ?_, ?_⟩
  · rw [chart_change l hi hj, hu]
    exact h v
  · intro he
    have hb := (meridian_overlap (opposite l)).2 v
    have hz := (wrong_lift_iff_zero l hi hj hop u).mp
      (by rw [hu]; exact hb.trans he.symm)
    exact hv (hu.symm.trans ((chart l hi).map_eq_zero_iff.mpr hz))

end
end SKEFTHawking.PinPlusChartSpectrum
