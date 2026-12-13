/-
Copyright (c) 2026 SK_EFT_Hawking contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import SKEFTHawking.PinPlusTorusSphere

/-!
# The product of unit circles in stereographic coordinates

Recover the two ordered plane coordinates of the torus embedding in the four-sphere.
In these coordinates the sum and difference of the squared radii define the torus.
Their differential distinguishes the two radial directions and is surjective on the torus.
-/

noncomputable section

namespace SKEFTHawking.SurfaceAdapted

open scoped RealInnerProductSpace
open PinPlusTorusSphere (emb torusSM)
open SphereWitnessTowerInt (SphereFour)
open SpinSigmaRoute (E2 Lmerge)

variable {k : WithTop ℕ∞}

/-- Undo the linear merge in the stereographic chart used to embed the torus. -/
def torusProductChart : SphereFour → E2 × E2 :=
  Lmerge.symm ∘ stereographic' 4 (SingularSphereBottom.basePoint 4)

/-- The embedded torus is contained in the source of the stereographic chart. -/
theorem torusEmb_mem_stereographicSource (x : (torusSM (k := k)).M) :
    emb (k := k) x ∈ (stereographic' 4 (SingularSphereBottom.basePoint 4)).source := by
  change (stereographic' 4 (SingularSphereBottom.basePoint 4)).symm
    (Lmerge (x.1.val, x.2.val)) ∈ _
  exact (stereographic' 4 (SingularSphereBottom.basePoint 4)).map_target (by simp)

/-- Stereographic projection followed by the inverse merge recovers the two circle coordinates. -/
theorem torusProductChart_emb (x : (torusSM (k := k)).M) :
    torusProductChart (emb (k := k) x) = (x.1.val, x.2.val) := by
  let chart := stereographic' 4 (SingularSphereBottom.basePoint 4)
  change Lmerge.symm (chart (chart.symm (Lmerge (x.1.val, x.2.val)))) = _
  rw [chart.right_inv (by simp [chart]), Lmerge.symm_apply_apply]

/-- The squared-radius sum minus two and the squared-radius difference in product coordinates. -/
def torusCut (p : E2 × E2) : ℝ × ℝ :=
  (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 - 2, ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2)

/-- The cut vanishes exactly when both coordinate vectors lie on their unit circles. -/
theorem torusCut_eq_zero_iff (p : E2 × E2) :
    torusCut p = 0 ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 := by
  constructor
  · intro h
    have hsum : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 - 2 = 0 := congrArg Prod.fst h
    have hdiff : ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 = 0 := congrArg Prod.snd h
    have h₁ : ‖p.1‖ ^ 2 = 1 := by linarith
    have h₂ : ‖p.2‖ ^ 2 = 1 := by linarith
    exact ⟨by nlinarith [norm_nonneg p.1], by nlinarith [norm_nonneg p.2]⟩
  · rintro ⟨h₁, h₂⟩
    change (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 - 2, ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) = (0, 0)
    norm_num [h₁, h₂]

/-- The zero locus is the image of the given torus embedding in product coordinates. -/
theorem torusCut_eq_zero_iff_in_embedded_product (p : E2 × E2) :
    torusCut p = 0 ↔ p ∈ Set.range (torusProductChart ∘ emb (k := k)) := by
  rw [torusCut_eq_zero_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    let x : (torusSM (k := k)).M :=
      (⟨p.1, mem_sphere_zero_iff_norm.mpr h₁⟩, ⟨p.2, mem_sphere_zero_iff_norm.mpr h₂⟩)
    exact ⟨x, torusProductChart_emb x⟩
  · rintro ⟨x, rfl⟩
    change ‖(torusProductChart (emb (k := k) x)).1‖ = 1 ∧
      ‖(torusProductChart (emb (k := k) x)).2‖ = 1
    rw [torusProductChart_emb x]
    exact ⟨mem_sphere_zero_iff_norm.mp x.1.property, mem_sphere_zero_iff_norm.mp x.2.property⟩

/-- The cut is smooth on the entire product of the two coordinate planes. -/
theorem torusCut_contDiff : ContDiff ℝ ⊤ torusCut := by
  have h₁ : ContDiff ℝ ⊤ (fun p : E2 × E2 ↦ ‖p.1‖ ^ 2) := contDiff_fst.norm_sq ℝ
  have h₂ : ContDiff ℝ ⊤ (fun p : E2 × E2 ↦ ‖p.2‖ ^ 2) := contDiff_snd.norm_sq ℝ
  exact ((h₁.add h₂).sub contDiff_const).prodMk (h₁.sub h₂)

/-- The differential adds and subtracts the two squared-radius differentials. -/
theorem torusCut_fderiv_apply (p v : E2 × E2) :
    fderiv ℝ torusCut p v =
      (2 * ⟪p.1, v.1⟫ + 2 * ⟪p.2, v.2⟫, 2 * ⟪p.1, v.1⟫ - 2 * ⟪p.2, v.2⟫) := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).norm_sq
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).norm_sq
  have h : fderiv ℝ torusCut p = _ :=
    (((h₁.add h₂).sub_const (2 : ℝ)).prodMk (h₁.sub h₂)).fderiv
  rw [h]
  simp

private theorem torusCut_radial_hasDerivAt (p : E2 × E2) (h : torusCut p = 0) (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ torusCut ((1 + a * t) • p.1, (1 + b * t) • p.2))
      (2 * a + 2 * b, 2 * a - 2 * b) 0 := by
  have ha : HasDerivAt (fun t : ℝ ↦ (1 + a * t) • p.1) (a • p.1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul a).const_add 1).smul_const p.1
  have hb : HasDerivAt (fun t : ℝ ↦ (1 + b * t) • p.2) (b • p.2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add 1).smul_const p.2
  obtain ⟨h₁, h₂⟩ := (torusCut_eq_zero_iff p).mp h
  have hc := (torusCut_contDiff.differentiable (by simp)
    ((1 + a * 0) • p.1, (1 + b * 0) • p.2)).hasFDerivAt
  simpa [Function.comp_def, torusCut_fderiv_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h₁, h₂] using hc.comp_hasDerivAt 0 (ha.prodMk hb)

/-- Scaling both circles in the same direction changes only the squared-radius sum. -/
theorem torusCut_radialSum_hasDerivAt (p : E2 × E2) (h : torusCut p = 0) :
    HasDerivAt (fun t : ℝ ↦ torusCut ((1 + t) • p.1, (1 + t) • p.2)) (4, 0) 0 := by
  have hr := torusCut_radial_hasDerivAt p h 1 1
  norm_num at hr
  exact hr

/-- Scaling the circles in opposite directions changes only the squared-radius difference. -/
theorem torusCut_radialDifference_hasDerivAt (p : E2 × E2) (h : torusCut p = 0) :
    HasDerivAt (fun t : ℝ ↦ torusCut ((1 + t) • p.1, (1 - t) • p.2)) (0, 4) 0 := by
  have hr := torusCut_radial_hasDerivAt p h 1 (-1)
  norm_num at hr
  simpa [sub_eq_add_neg] using hr

/-- Every cut velocity is obtained by a radial velocity at a point of the torus. -/
theorem torusCut_fderiv_surjective (p : E2 × E2) (h : torusCut p = 0) :
    Function.Surjective (fderiv ℝ torusCut p) := by
  obtain ⟨h₁, h₂⟩ := (torusCut_eq_zero_iff p).mp h
  intro y
  refine ⟨(((y.1 + y.2) / 4) • p.1, ((y.1 - y.2) / 4) • p.2), ?_⟩
  rw [torusCut_fderiv_apply]
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, h₁, h₂, one_pow, mul_one]
  exact Prod.ext (by ring) (by ring)

end SKEFTHawking.SurfaceAdapted
