import SKEFTHawking.PinPlusRoundSurface

/-!
# Integration by parts along measure-preserving sphere motions

Extend tower fields to smooth functions on ambient complex
coordinates. Differentiating their pairing under the integral gives the angular
integration by parts identity for a motion with the given tangent velocity.
-/

namespace SKEFTHawking.PinPlusPolynomialSpan
open PinPlusSpectralRealization PinPlusSpinorRestriction PinPlusAngularOperator
open PinPlusSpinorTower PinPlusSymbol MeasureTheory
open scoped ContDiff
noncomputable section

private def ExtendsSmooth (f : UnitSphere → Spinor) : Prop :=
  ∃ F : C5 → Spinor, ContDiff ℝ ∞ F ∧ ∀ p, F (coords p) = f p

private theorem extends_add {f g : UnitSphere → Spinor} (hf : ExtendsSmooth f) (hg : ExtendsSmooth g) :
    ExtendsSmooth (f + g) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨F + G, hF.add hG, fun p ↦ by simp [eF,eG]⟩

/-- Every tower field has a smooth extension to the ambient complex coordinates. -/
theorem tower_extends {f : UnitSphere → Spinor} (hf : f ∈ tower) :
    ∃ F : C5 → Spinor, ContDiff ℝ ∞ F ∧ ∀ p, F (coords p) = f p := by
  change ExtendsSmooth f
  have hz : ExtendsSmooth 0 := ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ rfl⟩
  rw [tower_eq] at hf
  refine Submodule.iSup_induction homogeneous (motive := ExtendsSmooth) hf ?_ hz
    (fun _ _ ↦ extends_add)
  intro n g hg
  refine Submodule.span_induction (p := fun x _ ↦ ExtendsSmooth x) ?_ hz
    (fun _ _ _ _ ↦ extends_add) ?_ hg
  · rintro _ ⟨k,m,s,u,_,rfl⟩
    have hprod (l : Multiset (Fin 4)) :
        ContDiff ℝ ∞ (fun z : C5 ↦ (l.map z.2).prod) := by
      induction l using Multiset.induction_on with
      | empty => simp; exact contDiff_const
      | cons i l ih =>
        simp only [Multiset.map_cons,Multiset.prod_cons]
        exact (show ContDiff ℝ ∞ (fun z : C5 ↦ z.2 i) by fun_prop).mul ih
    refine ⟨fun z ↦ (z.1 ^ k * ((s : Multiset (Fin 4)).map z.2).prod) • u, ?_, fun _ ↦ rfl⟩
    exact ((show ContDiff ℝ ∞ (fun z : C5 ↦ z.1 ^ k) by fun_prop).mul (hprod s)).smul
      contDiff_const
  · rintro c _ _ ⟨F,hF,eF⟩
    exact ⟨fun z ↦ c • F z, hF.const_smul c, fun p ↦ by simp [eF]⟩

/-- Real-linear inclusion of the split coordinates into complex ambient space. -/
def complexCLM : R5 →L[ℝ] C5 :=
  LinearMap.toContinuousLinearMap
    { toFun := complexify
      map_add' := by intros; ext <;> simp [complexify]
      map_smul' := by intros; ext <;> simp [complexify, Complex.real_smul] }

private theorem regular_motion (r : ℝ → UnitSphere → UnitSphere) (v : ℝ → UnitSphere → R5)
    (hr : Continuous (Function.uncurry r)) (hv : Continuous (Function.uncurry v))
    (hd : ∀ p t, HasDerivAt (fun s ↦ (r s p).val) (v t p) t)
    (h0 : ∀ p, r 0 p = p) (htan : ∀ p, dot p.val (v 0 p) = 0) (f : tower) :
    ∃ D : ℝ → UnitSphere → Spinor, Continuous (Function.uncurry D) ∧
      (∀ p t, HasDerivAt (fun s ↦ f.val (r s p)) (D t p) t) ∧
      ∀ p, D 0 p = diff f.val p (v 0 p) := by
  obtain ⟨F,hF,eF⟩ := tower_extends f.property
  refine ⟨fun t p ↦ fderiv ℝ F (coords (r t p)) (complexify (v t p)), ?_, ?_, ?_⟩
  · have hc : Continuous coords := by unfold coords; fun_prop
    exact ((hF.continuous_fderiv (by simp)).comp (hc.comp hr)).clm_apply
      (complexCLM.continuous.comp hv)
  · intro p t
    have hc : HasDerivAt (fun s ↦ coords (r s p)) (complexify (v t p)) t :=
      complexCLM.hasFDerivAt.comp_hasDerivAt t (hd p t)
    simpa only [Function.comp_def, eF] using
      ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hc)
  · intro p
    have he : tangent p (v 0 p) = v 0 p := by simp [tangent, htan]
    have hc : HasDerivAt (fun t ↦ coords (curve p (v 0 p) t)) (complexify (v 0 p)) 0 := by
      simpa only [curve, he] using velocity p _ (orthogonal p (v 0 p))
    have h := (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hc
    simpa only [diff, Function.comp_def, eF, curve, path_zero, h0] using h.deriv.symm

private theorem motion_integral (r : ℝ → UnitSphere → UnitSphere)
    (hpres : ∀ t, MeasurePreserving (r t) surface surface)
    (hr : Continuous (Function.uncurry r))
    (F : UnitSphere → ℂ) (hF : Continuous F)
    (D : ℝ → UnitSphere → ℂ) (hD : Continuous (Function.uncurry D))
    (hd : ∀ p t, HasDerivAt (fun s ↦ F (r s p)) (D t p) t) :
    Integrable (D 0) surface ∧ (∫ p, D 0 p ∂surface) = 0 := by
  have : CompactSpace UnitSphere := sphere_compact
  have hc : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set UnitSphere)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hD.continuousOn
  have ht (t : ℝ) : Continuous (fun p ↦ F (r t p)) :=
    hF.comp (hr.comp (continuous_const.prodMk continuous_id))
  have hD0 : Continuous (D 0) := hD.comp (continuous_const.prodMk continuous_id)
  obtain ⟨hint,hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := surface) (F := fun t p ↦ F (r t p)) (F' := D) (x₀ := (0 : ℝ))
    (bound := fun _ ↦ C) (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦ (ht t).aestronglyMeasurable)
    ((ht 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hD0.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p t h ↦ hC (t,p) ⟨h,Set.mem_univ _⟩)
    (integrable_const C) (Filter.Eventually.of_forall fun p t _ ↦ hd p t)
  have he (t : ℝ) : (∫ p, F (r t p) ∂surface) = ∫ p, F p ∂surface := by
    rw [← integral_map (hpres t).measurable.aemeasurable hF.aestronglyMeasurable,
      (hpres t).map_eq]
  simp only [he] at hder
  exact ⟨hint, hder.unique (hasDerivAt_const _ _)⟩

private theorem continuous_pairing {X : Type*} [TopologicalSpace X] {f g : X → Spinor}
    (hf : Continuous f) (hg : Continuous g) (A : Module.End ℂ Spinor) :
    Continuous (fun x ↦ pairing (A (f x)) (g x)) := by
  have ha : Continuous (fun x ↦ A (f x)) := A.continuous_of_finiteDimensional.comp hf
  unfold pairing
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp ha).star.mul ((continuous_apply i).comp hg)

private theorem deriv_pairing {f g : ℝ → Spinor} {f' g' : Spinor} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (A : Module.End ℂ Spinor) :
    HasDerivAt (fun s ↦ pairing (A (f s)) (g s))
      (pairing (A f') (g t) + pairing (A (f t)) g') t := by
  have ha : HasDerivAt (fun s ↦ A (f s)) (A f') t :=
    ((LinearMap.toContinuousLinearMap A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf
  unfold pairing
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact (hasDerivAt_pi.mp ha i).star.mul (hasDerivAt_pi.mp hg i)

/-- Integration by parts for any measure-preserving motion starting at the identity.
The motion and its time derivative are jointly continuous. Tangency at zero
is explicit and follows from `vector_tangent` for the coordinate rotations.
The endomorphism is constant, with no symmetry requirement. -/
theorem surface_ibp (r : ℝ → UnitSphere → UnitSphere) (v : ℝ → UnitSphere → R5)
    (h0 : ∀ p, r 0 p = p) (hpres : ∀ t, MeasurePreserving (r t) surface surface)
    (hr : Continuous (Function.uncurry r)) (hv : Continuous (Function.uncurry v))
    (hd : ∀ p t, HasDerivAt (fun s ↦ (r s p).val) (v t p) t)
    (htan : ∀ p, dot p.val (v 0 p) = 0) (f g : tower) (A : Module.End ℂ Spinor) :
    Integrable (fun p ↦ pairing (A (diff f.val p (v 0 p))) (g.val p) +
      pairing (A (f.val p)) (diff g.val p (v 0 p))) surface ∧
    (∫ p, pairing (A (diff f.val p (v 0 p))) (g.val p) +
      pairing (A (f.val p)) (diff g.val p (v 0 p)) ∂surface) = 0 := by
  obtain ⟨D,hD,hdD,hD0⟩ := regular_motion r v hr hv hd h0 htan f
  obtain ⟨E,hE,hdE,hE0⟩ := regular_motion r v hr hv hd h0 htan g
  have hf := continuous_of_mem f.property
  have hg := continuous_of_mem g.property
  have h := motion_integral r hpres hr _ (continuous_pairing hf hg A)
    (fun t p ↦ pairing (A (D t p)) (g.val (r t p)) + pairing (A (f.val (r t p))) (E t p))
    ((continuous_pairing hD (hg.comp hr) A).add (continuous_pairing (hf.comp hr) hE A))
    (fun p t ↦ deriv_pairing (hdD p t) (hdE p t) A)
  simpa only [hD0, hE0, h0] using h

end
end SKEFTHawking.PinPlusPolynomialSpan
