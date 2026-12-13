import SKEFTHawking.SurfaceOverlapSelection

/-!
# Directed meridian velocity and the ordered overlap reference

The increasing polar angle runs from the north pole towards the south pole.
At every nonpolar representative the velocity of this unit-speed meridian has
north-frame components given by the normalized radial projection. Multiplying
its Clifford vector on the right by ambient chirality gives the reference
used on opposite sheets. This calculation fixes both orientation choices in
the given frame.
-/

namespace SKEFTHawking.SurfaceNormalOrientation

open RP2PointSet Matrix SurfaceDoubleLift SurfacePinReturn SurfaceStableFrame
open ADW.FiniteGrassmannCoframe

noncomputable section

/-- Direction of the meridian in the tangent plane at the north pole. -/
def meridianDirection (x : S2) : Fin 2 → ℝ := ![x.val 1 / rho x, x.val 2 / rho x]

theorem meridianDirection_unit (x : S2) (p : rho x ≠ 0) :
    meridianDirection x 0 ^ 2 + meridianDirection x 1 ^ 2 = 1 := by
  change (x.val 1 / rho x) ^ 2 + (x.val 2 / rho x) ^ 2 = 1
  rw [div_pow, div_pow, ← add_div, ← rho_sq, div_self (pow_ne_zero _ p)]

/-- Ambient velocity for increasing polar angle at a nonpolar point. -/
def meridianVelocity (x : S2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-rho x, x.val 0 * meridianDirection x 0, x.val 0 * meridianDirection x 1]

theorem meridianVelocity_norm (x : S2) (p : rho x ≠ 0) : ‖meridianVelocity x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [meridianVelocity, Real.norm_eq_abs, mul_pow, rho_sq]
  linear_combination coords_sq x + x.val 0 ^ 2 * meridianDirection_unit x p

/-- The two tangent columns of the north frame resolve the velocity, with zero radial part. -/
theorem northFrame_meridianVelocity (x : S2) (h : 1 + x.val 0 ≠ 0) (p : rho x ≠ 0) :
    (northFrame x h).basis *ᵥ ![0, meridianDirection x 0, meridianDirection x 1] =
      (meridianVelocity x).ofLp := by
  funext i
  fin_cases i <;>
    simp [northFrame, northMatrix, mulVec, dotProduct, Fin.sum_univ_three,
      meridianDirection, meridianVelocity] <;> field_simp
  · linear_combination rho_sq x
  · linear_combination -x.val 1 * coords_sq x
  · linear_combination -x.val 2 * coords_sq x

/-- The great circle with the given unit azimuth. -/
def directedMeridian (a b : ℝ) (u : a ^ 2 + b ^ 2 = 1) (t : ℝ) : S2 :=
  ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t * a, Real.sin t * b], by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, mul_pow]
    linear_combination Real.sin t ^ 2 * u + Real.cos_sq_add_sin_sq t⟩

/-- Increasing the polar angle selects the indicated velocity on the open semicircle. -/
theorem directedMeridian_hasDerivAt (a b : ℝ) (u : a ^ 2 + b ^ 2 = 1)
    (t : ℝ) (ht : 0 < t) (kt : t < Real.pi) :
    HasDerivAt (fun s ↦ (directedMeridian a b u s).val)
      (meridianVelocity (directedMeridian a b u t)) t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht kt
  have hr : rho (directedMeridian a b u t) = Real.sin t := by
    simp [rho, directedMeridian, mul_pow, ← mul_add, u, Real.sqrt_sq hs.le]
  have hd : HasDerivAt (fun s ↦ ![Real.cos s, Real.sin s * a, Real.sin s * b])
      ![-Real.sin t, Real.cos t * a, Real.cos t * b] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cos t
    · exact (Real.hasDerivAt_sin t).mul_const a
    · exact (Real.hasDerivAt_sin t).mul_const b
  simp only [meridianVelocity, meridianDirection, hr]
  simp [directedMeridian, mul_div_cancel_left₀ _ hs.ne']
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t hd

/-- Both polar chart denominators are nonzero at a nonpolar point. -/
theorem polar_angle_bounds (x : S2) (p : rho x ≠ 0) :
    -1 < x.val 0 ∧ x.val 0 < 1 := by
  have hs : x.val 0 ^ 2 < 1 := by linarith [coords_sq x, rho_sq x, sq_pos_of_ne_zero p]
  constructor <;> nlinarith [sq_nonneg (x.val 0 + 1), sq_nonneg (x.val 0 - 1)]

/-- The directed meridian at the polar angle of a nonpolar point passes through that point. -/
theorem directedMeridian_arccos (x : S2) (p : rho x ≠ 0) :
    directedMeridian (meridianDirection x 0) (meridianDirection x 1)
      (meridianDirection_unit x p) (Real.arccos (x.val 0)) = x := by
  obtain ⟨h, k⟩ := polar_angle_bounds x p
  have hr : Real.sin (Real.arccos (x.val 0)) = rho x := by
    rw [Real.sin_arccos, rho, show 1 - x.val 0 ^ 2 = x.val 1 ^ 2 + x.val 2 ^ 2 by
      linarith [coords_sq x]]
  apply Subtype.ext
  ext i
  fin_cases i <;>
    simp [directedMeridian, Real.cos_arccos h.le k.le, hr, meridianDirection,
      mul_div_cancel₀ _ p]

/-- At every nonpolar point this velocity is the derivative along its outgoing meridian. -/
theorem meridianVelocity_hasDerivAt (x : S2) (p : rho x ≠ 0) :
    HasDerivAt (fun t ↦ (directedMeridian (meridianDirection x 0) (meridianDirection x 1)
      (meridianDirection_unit x p) t).val) (meridianVelocity x) (Real.arccos (x.val 0)) := by
  obtain ⟨h, k⟩ := polar_angle_bounds x p
  have hd := directedMeridian_hasDerivAt _ _ (meridianDirection_unit x p) _
    (Real.arccos_pos.mpr k) (Real.arccos_lt_pi.mpr h)
  rwa [directedMeridian_arccos x p] at hd

/-- The ordered lift of the positive quarter turn equals the tangent times chirality. -/
theorem overlapReference_eq_tangent_mul_gamma5 (x : S2) :
    overlapReference x = tangent (meridianDirection x) * gamma5 := by
  have hg : gamma5 = gamma 0 * triple := by
    simpa only [triple, mul_assoc] using gamma_order_chirality.symm
  have h₀ : gamma 0 * gamma5 = triple := by rw [hg, ← mul_assoc, axis_sq, one_mul]
  have h₁ : gamma 1 * gamma5 = -detAxis := by
    have he : gamma 0 * gamma 1 = -(gamma 1 * gamma 0) := axisZero_anticommutes 0
    rw [hg, ← mul_assoc, ← side_triple, side, he, neg_mul, neg_neg]
  rw [tangent, add_mul, smul_mul_assoc, smul_mul_assoc, h₀, h₁]
  simp [meridianDirection, overlapReference, lift, neg_div, add_comm]

/-- Projecting the actual derivative onto the two north-frame tangent columns recovers
the ordered reference after right multiplication by ambient chirality. -/
theorem overlapReference_of_meridian_deriv (x : S2) (h : 1 + x.val 0 ≠ 0) (p : rho x ≠ 0) :
    let c := directedMeridian (meridianDirection x 0) (meridianDirection x 1)
      (meridianDirection_unit x p)
    let v := deriv (fun t ↦ (c t).val) (Real.arccos (x.val 0))
    overlapReference x = tangent (fun i ↦ ((northFrame x h).basisᵀ *ᵥ v.ofLp) i.succ) * gamma5 := by
  dsimp only
  rw [(meridianVelocity_hasDerivAt x p).deriv, ← northFrame_meridianVelocity x h p,
    mulVec_mulVec, (northFrame x h).orthogonal, one_mulVec, overlapReference_eq_tangent_mul_gamma5]
  rfl

/-- Reversing the meridian while keeping chirality fixed negates the reference. -/
theorem reversed_meridian_reference (x : S2) :
    tangent (-meridianDirection x) * gamma5 = -overlapReference x := by
  rw [overlapReference_eq_tangent_mul_gamma5, ← neg_mul]
  simp [tangent, add_comm]

/-- Reversing ambient orientation while keeping the meridian fixed has the same effect. -/
theorem reversed_orientation_reference (x : S2) :
    tangent (meridianDirection x) * (-gamma5) = -overlapReference x := by
  rw [mul_neg, overlapReference_eq_tangent_mul_gamma5]

/-- The two signs are distinct everywhere on the nonpolar domain. -/
theorem overlapReference_ne_neg (x : S2) (p : rho x ≠ 0) :
    overlapReference x ≠ -overlapReference x := by
  intro he
  have hs : overlapReference x * overlapReference x = -1 := square _ _ (across x p).unit
  have h := congrArg (fun A ↦ A * overlapReference x) he
  simp only [neg_mul, hs, neg_neg] at h
  have e := congrArg (fun A ↦ A 0 0) h
  norm_num at e

end
end SKEFTHawking.SurfaceNormalOrientation
