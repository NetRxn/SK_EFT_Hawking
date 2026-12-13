import SKEFTHawking.PinPlusRimRegular
import SKEFTHawking.RP4Manifold

/-!
# The quadratic attaching region of the five-ball

For an orthogonal involution `J`, the null level of `⟪x, J x⟫` on the unit sphere
is regular. At a null point `p`, the tangent direction `J p` gives derivative two.
This supplies the level hypotheses of `PinPlusRimChart.exists_regular_boundary_chart`.
The spatial extension of the attachment is separate.
-/

namespace SKEFTHawking.PinPlusRimQuadratic
open Set Topology Metric DiskChartGeneric PinPlusTraceDiskSphereCycle PinPlusRimChart
open RP4Manifold
open scoped RealInnerProductSpace Manifold
noncomputable section

variable (J : E5 ≃ₗᵢ[ℝ] E5)

/-- The closed spherical part of the handle on the nonnegative side. -/
def side : Set D5 := Ssph ∩ {x : D5 | 0 ≤ ⟪(x : E5), J x⟫}

theorem side_subset_sphere : side J ⊆ Ssph := inter_subset_left

theorem isClosed_side : IsClosed (side J) := by
  have h : Continuous (fun x : D5 ↦ (x : E5)) := continuous_subtype_val
  exact (isClosed_eq h.norm continuous_const).inter
    (isClosed_le continuous_const (h.inner (J.continuous.comp h)))

/-- Defining function in the ordinary sphere chart at `p`. -/
def level (p : NSphere 4) (w : RimModel) : ℝ :=
  ⟪((Φ p).symm w : E5), J ((Φ p).symm w)⟫

theorem level_chart (p q : NSphere 4) (hq : q ∈ (Φ p).source) :
    level J p (Φ p q) = ⟪(q : E5), J q⟫ := by
  rw [level, (Φ p).left_inv hq]

/-- The inverse sphere chart differentiates onto the orthogonal complement of its centre. -/
theorem tangent_range (p : NSphere 4) :
    (fderiv ℝ (fun w : RimModel ↦ ((Φ p).symm w : E5)) (Φ p p)).range =
      (ℝ ∙ (p : E5))ᗮ := by
  have h := range_mfderiv_coe_sphere (n := 4) p
  rw [((contMDiff_coe_sphere p).mdifferentiableAt one_ne_zero).mfderiv] at h
  simp only [fderivWithin_univ, mfld_simps] at h
  exact h

/-- A unit tangent direction in ambient space realizes the slope two. -/
theorem exists_slope_two (hJ : Function.Involutive J) (p : NSphere 4)
    (hp : ⟪(p : E5), J p⟫ = 0) :
    ∃ v : RimModel, fderiv ℝ (fun w : RimModel ↦ ((Φ p).symm w : E5)) (Φ p p) v = J p ∧
      fderiv ℝ (level J p) (Φ p p) v = 2 := by
  let g : RimModel → E5 := fun w ↦ (Φ p).symm w
  let u := Φ p p
  have hg : g u = p := congrArg Subtype.val ((Φ p).left_inv (mem_chart_source _ p))
  have ht : J p ∈ (fderiv ℝ g u).range := by
    rw [tangent_range p]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hp
  obtain ⟨v, hv⟩ := ht
  change fderiv ℝ g u v = J p at hv
  have hd : HasFDerivAt g (fderiv ℝ g u) u :=
    ((contDiff_chartSymm_coe_S4 (k := 1) p).differentiable one_ne_zero u).hasFDerivAt
  have h := hd.inner ℝ (J.toContinuousLinearEquiv.hasFDerivAt.comp u hd)
  refine ⟨v, hv, ?_⟩
  change fderiv ℝ (fun t ↦ ⟪g t, J (g t)⟫) u v = 2
  erw [h.fderiv]
  change ⟪g u, J (fderiv ℝ g u v)⟫ + ⟪fderiv ℝ g u v, J (g u)⟫ = 2
  rw [hv, hg, hJ p, J.inner_map_map, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp p.property]
  norm_num

/-- All defining-level inputs to the local rim chart at a null point. -/
theorem regular_level (hJ : Function.Involutive J) (p : NSphere 4)
    (hp : ⟪(p : E5), J p⟫ = 0) :
    let u := chartAt RimModel p p
    let L := fderiv ℝ (level J p) u
    level J p u = 0 ∧ HasStrictFDerivAt (level J p) L u ∧ L.range = ⊤ ∧
      ∀ᶠ q in 𝓝 p, rimInclusion q ∈ side J ↔ 0 ≤ level J p (chartAt RimModel p q) := by
  intro u L
  refine ⟨(level_chart J p p (mem_chart_source _ p)).trans hp, ?_, ?_, ?_⟩
  · have hg := contDiff_chartSymm_coe_S4 (k := 1) p
    have hf : ContDiff ℝ 1 (level J p) :=
      hg.inner ℝ (J.toContinuousLinearEquiv.contDiff.comp hg)
    exact hf.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
  · obtain ⟨v, _, hv⟩ := exists_slope_two J hJ p hp
    change L v = 2 at hv
    apply LinearMap.range_eq_top.mpr
    intro r
    refine ⟨(r / 2) • v, ?_⟩
    change L ((r / 2) • v) = r
    rw [map_smul, hv, smul_eq_mul]
    ring
  · filter_upwards [(Φ p).open_source.mem_nhds (mem_chart_source _ p)] with q hq
    change rimInclusion q ∈ Ssph ∧ 0 ≤ ⟪(q : E5), J q⟫ ↔ 0 ≤ level J p (Φ p q)
    rw [level_chart J p q hq, and_iff_right (show rimInclusion q ∈ Ssph from
      mem_sphere_zero_iff_norm.mp q.property)]

/-- The diagonal involution for the two positive and three negative coordinates. -/
def splitSign : E5 ≃ₗᵢ[ℝ] E5 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 5 ↦
    if i.val < 2 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

theorem splitSign_apply (x : E5) (i : Fin 5) :
    splitSign x i = if i.val < 2 then x i else -x i := by
  simp only [splitSign, LinearIsometryEquiv.piLpCongrRight_apply]
  split <;> rfl

theorem splitSign_involutive : Function.Involutive splitSign := by
  intro x
  ext i
  rw [splitSign_apply, splitSign_apply]
  split <;> simp

/-- The quadratic level for the concrete `(++---)` splitting. -/
theorem splitSign_inner (x : E5) :
    ⟪x, splitSign x⟫ = x 0 ^ 2 + x 1 ^ 2 - (x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  norm_num [splitSign_apply, Real.inner_apply]
  ring

/-- The two signed blocks can balance on the sphere. -/
theorem splitSign_has_null_point : ∃ p : NSphere 4, ⟪(p : E5), splitSign p⟫ = 0 := by
  let x : E5 := WithLp.toLp 2 (fun i ↦ if i.val < 4 then 1 / 2 else 0)
  have hx : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    norm_num [x]
  refine ⟨⟨x, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg x])⟩, ?_⟩
  change ⟪x, splitSign x⟫ = 0
  rw [splitSign_inner]
  norm_num [x]

open SurgeryFoundation

/-- On the quadratic side the defining function and its regularity are consequences
of the involution. The actual spatial attachment still needs a compatible local
extension with invertible derivative on the specified manifold. -/
theorem boundary_chart (hJ : Function.Involutive J)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {φ : side J → M × Icc (0 : ℝ) 1}
    (hφ : Continuous φ) (hi : Function.Injective φ) (htop : ∀ a, (φ a).2.val = 1)
    (p : NSphere 4) (hp : ⟪(p : E5), J p⟫ = 0)
    (m : OpenPartialHomeomorph M RimModel) (F : RimModel → RimModel)
    {A : RimModel ≃L[ℝ] RimModel}
    (hF : HasStrictFDerivAt F (A : RimModel →L[ℝ] RimModel) (Φ p p))
    (ha : ∀ᶠ q in 𝓝 p, ∀ h : rimInclusion q ∈ side J,
      (φ ⟨_, h⟩).1 ∈ m.source ∧ m (φ ⟨_, h⟩).1 = F (Φ p q)) :
    let H := ktHandleAttachment M D5 (side J) (isClosed_side J) φ hφ hi
    ∃ c : OpenPartialHomeomorph H.carrier KTModel,
      H.fromHandle (rimInclusion p) ∈ c.source ∧
      (c (H.fromHandle (rimInclusion p))).2.val 0 = 0 := by
  obtain ⟨hf0,hf,hL,hU⟩ := regular_level J hJ p hp
  exact exists_regular_boundary_chart (isClosed_side J) hφ hi htop (side_subset_sphere J)
    p (level J p) hf0 hf hL hU m F hF ha

end
end SKEFTHawking.PinPlusRimQuadratic
