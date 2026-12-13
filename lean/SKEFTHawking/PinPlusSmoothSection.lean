import SKEFTHawking.PinPlusClosedSpectrum
import SKEFTHawking.PinPlusProjectiveAtlas

/-!
# The signed round eigenvalue equation in projective charts

On the hemisphere atlas, the signed polynomial fields are smooth and their
derivatives transform by the locally constant sheet change. The differential
of the inverse chart at its centre supplies an orthonormal frame for Clifford
contraction. The resulting local equation tests the closed eigenspaces by
their unique polynomial representatives.

The connection is still the projected ambient one. An identification of
the signed construction with an independently specified Pin bundle, a
physical lift and a bordism descent theorem are separate questions.
-/

namespace SKEFTHawking.PinPlusSmoothSection
open PinPlusSpinorTower PinPlusSpinorRestriction PinPlusSymbol PinPlusSymbol.Deck
open PinPlusAngularOperator PinPlusSpectralRealization PinPlusPolynomialSpan
open RP4Manifold RP4PointSet
open scoped ContDiff RealInnerProductSpace
noncomputable section


def chartPoint (x : S4) (t : E4) := splitSphere ((Φ x).symm t)

private def splitLinear : RP4Manifold.E5 →L[ℝ] R5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (p 0,fun i ↦ p i.succ)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem point_smooth (x : S4) :
    ContDiff ℝ ∞ (fun t ↦ (chartPoint x t).val) :=
  splitLinear.contDiff.comp (contDiff_chartSymm_coe_S4 x)

def chartVelocity (x : S4) (t : E4) : E4 →L[ℝ] R5 :=
  fderiv ℝ (fun w ↦ (chartPoint x w).val) t


private theorem split_dot (p q : RP4Manifold.E5) :
    dot (splitLinear p) (splitLinear q) = inner ℝ p q := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
  have evalSplit (v : RP4Manifold.E5) : splitLinear v = (v 0, fun i ↦ v i.succ) := rfl
  simp [dot,evalSplit,mul_comm]

private theorem point_deriv (x : S4) (t : E4) :
    HasFDerivAt (fun w ↦ (chartPoint x w).val) (chartVelocity x t) t :=
  ((point_smooth x).differentiable (by simp) t).hasFDerivAt

theorem chartVelocity_tangent (x : S4) (t u : E4) :
    dot (chartPoint x t).val (chartVelocity x t u) = 0 := by
  let q : E4 → RP4Manifold.E5 := fun w ↦ ((Φ x).symm w).val
  have hq : HasFDerivAt q (fderiv ℝ q t) t :=
    ((contDiff_chartSymm_coe_S4 (k := ∞) x).differentiable (by simp) t).hasFDerivAt
  have he : chartVelocity x t = splitLinear.comp (fderiv ℝ q t) :=
    (point_deriv x t).unique (splitLinear.hasFDerivAt.comp t hq)
  have hh := hq.inner ℝ hq
  have hc : (fun w ↦ inner ℝ (q w) (q w)) = fun _ ↦ (1 : ℝ) := by
    funext w
    rw [← split_dot]
    exact dot_self (chartPoint x w)
  rw [hc] at hh
  have hz := DFunLike.congr_fun (hh.unique (hasFDerivAt_const (1:ℝ) t)) u
  rw [he,ContinuousLinearMap.comp_apply]
  change dot (splitLinear (q t)) _ = _
  rw [split_dot]
  change inner ℝ (q t) (fderiv ℝ q t u) + inner ℝ (fderiv ℝ q t u) (q t) = 0 at hz
  rw [real_inner_comm (q t)] at hz
  linarith

variable {l : Sign}

theorem chartField_smooth (f : Signed l) (x : S4) : ContDiff ℝ ∞ (chartField f x) := by
  obtain ⟨F,hF,eF⟩ := tower_extends f.val.property
  have he : chartField f x = F ∘ complexCLM ∘ (fun t ↦ (chartPoint x t).val) :=
    funext fun t ↦ (eF (chartPoint x t)).symm
  rw [he]
  exact hF.comp (complexCLM.contDiff.comp (point_smooth x))

/-- The chart representations are smooth for the actual lifted sections. -/
theorem smooth_readout (f : Signed l) (x : S4) :
    ∃ F : E4 → Spinor, ContDiff ℝ ∞ F ∧ ∀ t, ∀ ht : t ∈ (rp4Chart x).target,
      F t = readAt l (chartSheet x ht) (sectionValue f (toDeckBase ((rp4Chart x).symm t))) :=
  ⟨chartField f x,chartField_smooth f x,fun _ ht ↦ (readAt_chartSheet f x ht).symm⟩

/-- The chart derivative agrees with the intrinsic curve derivative of the sphere field. -/
theorem chartField_deriv (f : Signed l) (x : S4) (t u : E4) :
    fderiv ℝ (chartField f x) t u =
      diff f.val.val (chartPoint x t) (chartVelocity x t u) := by
  obtain ⟨F,hF,eF⟩ := tower_extends f.val.property
  have he : chartField f x = F ∘ complexCLM ∘ (fun w ↦ (chartPoint x w).val) :=
    funext fun w ↦ (eF (chartPoint x w)).symm
  let p := chartPoint x t
  let v := chartVelocity x t u
  have ht : tangent p v = v := by
    have hv : dot p.val v = 0 := chartVelocity_tangent x t u
    simp [tangent,hv]
  have hc : HasDerivAt (fun s ↦ coords (curve p v s)) (complexify v) 0 := by
    simpa only [curve,ht] using velocity p _ (orthogonal p v)
  have hf := (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hc
  rw [he,((hF.differentiable (by simp) _).hasFDerivAt.comp t
    (complexCLM.hasFDerivAt.comp t (point_deriv x t))).fderiv]
  change fderiv ℝ F (coords p) (complexify v) = diff f.val.val p v
  simpa only [diff,Function.comp_def,eF,curve,path_zero] using hf.deriv.symm

/-- Direction in the quotient above the given lift of a chart point. -/
def chartDirection (x : S4) {t : E4} (ht : t ∈ (rp4Chart x).target) (u : E4) :
    Direction (toDeckBase ((rp4Chart x).symm t)) :=
  ⟨(chartSheet x ht, chartVelocity x t u), chartVelocity_tangent x t u⟩

theorem chart_nabla (f : Signed l) (x : S4) {t : E4} (ht : t ∈ (rp4Chart x).target) (u : E4) :
    readAt l (chartSheet x ht)
      (nabla f _ (Quotient.mk _ (chartDirection x ht u))) =
      fderiv ℝ (chartField f x) t u + (1/2 : ℂ) •
        symbol (chartPoint x t) (chartVelocity x t u) (chartField f x t) := by
  rw [chartField_deriv]
  exact (Equiv.ofBijective _ (place_bijective l
    (chartSheet x ht))).symm_apply_apply
      (covariant f.val.val (chartPoint x t) (chartVelocity x t u))

open scoped InnerProductSpace
open Metric

theorem chart_origin (x : S4) : (Φ x).symm 0 = x := by
  apply Subtype.ext
  change ((stereographic' 4 (-x)).symm 0 : RP4Manifold.E5) = x.val
  rw [stereographic'_symm_apply]
  norm_num [← mul_smul]

theorem velocity_inner (x : S4) (u v : E4) :
    dot (chartVelocity x 0 u) (chartVelocity x 0 v) = inner ℝ u v := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 4
    (ne_zero_of_mem_unit_sphere (-x))).repr
  have hh : HasFDerivAt (stereoInvFunAux (-x : RP4Manifold.E5) ∘
      (Subtype.val : (ℝ ∙ (↑(-x) : RP4Manifold.E5))ᗮ → RP4Manifold.E5))
      (ℝ ∙ (↑(-x) : RP4Manifold.E5))ᗮ.subtypeL (U.symm 0) := by
    rw [map_zero]
    exact hasFDerivAt_stereoInvFunAux_comp_coe ((-x : S4).val)
  have hd := hh.comp 0 U.symm.toContinuousLinearEquiv.hasFDerivAt
  have he (w : E4) : chartVelocity x 0 w = splitLinear (U.symm w).val := by
    exact DFunLike.congr_fun ((point_deriv x 0).unique (splitLinear.hasFDerivAt.comp 0 hd)) w
  rw [he,he,split_dot]
  exact U.symm.inner_map_map u v

def basis (i : Fin 4) : E4 := EuclideanSpace.single i 1

theorem chart_frame (x : S4) (i j : Fin 4) :
    dot (chartVelocity x 0 (basis i)) (chartVelocity x 0 (basis j)) =
      if i = j then 1 else 0 := by
  rw [velocity_inner]
  simp [basis,EuclideanSpace.inner_single_left]

def localDirac (f : Signed l) (x : S4) : Spinor :=
  ∑ i, symbol (splitSphere x) (chartVelocity x 0 (basis i))
    (fderiv ℝ (chartField f x) 0 (basis i) +
      (1/2 : ℂ) • symbol (splitSphere x) (chartVelocity x 0 (basis i)) (chartField f x 0))

theorem localDirac_eq (f : Signed l) (x : S4) :
    localDirac f x = chartField (dirac f) x 0 := by
  have he : chartPoint x 0 = splitSphere x := by rw [chartPoint,chart_origin]
  change _ = (operator f.val).val (chartPoint x 0)
  rw [← contracted_on_tower, frame_value f.val _ _ (fun i ↦ chartVelocity_tangent x 0 (basis i))
    (chart_frame x)]
  simp only [localDirac,chartField_deriv,covariant,← he]
  rfl

theorem center_mem (x : S4) : (0 : E4) ∈ (rp4Chart x).target := by
  have hx : Φ x x = 0 := by
    have h : (0 : E4) ∈ (Φ x).target := by
      change (0 : E4) ∈ (stereographic' 4 (-x)).target
      rw [stereographic'_target];trivial
    simpa only [chart_origin] using (Φ x).right_inv h
  have hy := RP4PointSet.mem_hemi_self x
  have hm := (rp4Chart x).map_source (show Quotient.mk (MulAction.orbitRel ℤˣ RP4PointSet.S4) x ∈
    (rp4Chart x).source by rw [rp4Chart_source]; exact ⟨x,hy,rfl⟩)
  rwa [rp4Chart_apply_mk x hy,hx] at hm

theorem localDirac_section (f : Signed l) (x : S4) :
    localDirac f x = readAt l (chartSheet x (center_mem x))
      (sectionValue (dirac f) (toDeckBase ((rp4Chart x).symm 0))) := by
  rw [localDirac_eq,readAt_chartSheet]

set_option backward.isDefEq.respectTransparency false in
theorem local_eigen_iff (f : signedTower l) (z : ℂ) :
    (∀ x : S4, localDirac (l := l) f x = z • chartField (l := l) f x 0) ↔
      signedAngular l f = z • f := by
  simp only [localDirac_eq,chartField,chart_origin]
  constructor
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    funext p
    obtain ⟨x,rfl⟩ := splitSphere.surjective p
    exact h x
  · intro he x
    exact congrArg (fun g : signedTower l ↦ g.val.val (splitSphere x)) he

/-- For every complex frequency, the closed graph selects exactly the signed
tower representatives satisfying the chart equation at every chart centre.
Uniqueness here is among polynomial representatives of the L² class. -/
theorem closedModes_iff (l : Sign) (z : ℂ) (v : sectorSpace l) :
    v ∈ closedModes l z ↔
    ∃! f : signedTower l, includeSector l f = v ∧
      ∀ x : S4, ContDiff ℝ ∞ (chartField (l := l) f x) ∧
        localDirac (l := l) f x = z • chartField (l := l) f x 0 := by
  rw [closedModes_eq]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,⟨rfl,fun x ↦ ⟨chartField_smooth f x,
      (local_eigen_iff f z).mpr (Module.End.mem_eigenspace_iff.mp hf) x⟩⟩,
      fun g hg ↦ includeSector_injective l hg.1⟩
  · rintro ⟨f,⟨hv,h⟩,_⟩
    exact ⟨f,Module.End.mem_eigenspace_iff.mpr ((local_eigen_iff f z).mp fun x ↦ (h x).2),hv⟩

/-- Differentiate the transition after pulling both chart fields back to the same
coordinates. The choice of sign is uniform in the section and the direction. -/
theorem chart_derivative_transition (x y : S4) {t : E4}
    (ht : t ∈ (rp4Chart x).target) (hy : (rp4Chart x).symm t ∈ (rp4Chart y).source) :
    let changeCoord := fun w ↦ rp4Chart y ((rp4Chart x).symm w)
    (∀ (l : Sign) (f : Signed l) (u : E4),
      fderiv ℝ (chartField f y ∘ changeCoord) t u = fderiv ℝ (chartField f x) t u) ∨
    (∀ (l : Sign) (f : Signed l) (u : E4),
      fderiv ℝ (chartField f y ∘ changeCoord) t u = action l (fderiv ℝ (chartField f x) t u)) := by
  intro changeCoord
  rcases chartField_transition_local x y ht hy with he|he
  · left
    intro l f u
    have h : chartField f y ∘ changeCoord =ᶠ[nhds t] chartField f x :=
      he.mono fun _ h ↦ h l f
    rw [h.fderiv_eq]
  · right
    intro l f u
    let A := (LinearMap.toContinuousLinearMap (action l)).restrictScalars ℝ
    have h : chartField f y ∘ changeCoord =ᶠ[nhds t] A ∘ chartField f x :=
      he.mono fun _ h ↦ h l f
    rw [h.fderiv_eq,(A.hasFDerivAt.comp t
      ((chartField_smooth f x).differentiable (by simp) t).hasFDerivAt).fderiv]
    rfl

end
end SKEFTHawking.PinPlusSmoothSection
