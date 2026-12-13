import SKEFTHawking.SurfaceComparison

/-!
# The stabilized plane in the equatorial Clifford model

Use axis 0 as a common input factor. Conjugation by the comparison matrices
need not fix that factor. In the ambient grading `side` is even and `detAxis` is
odd. The latter is an auxiliary model direction built from the normal pair.
The actual frame return fixes that product while the ordinary odd endpoint
conjugation negates it. Thus this encoding does not give the surface determinant
line with its required return. No intrinsic Pin⁻ identification is claimed.
-/
namespace SKEFTHawking.SurfaceStableFrame
open Brown Brown.Z4Quadratic
open PinPlusSymbol PinPlusSpinorTower ADW.FiniteGrassmannCoframe SurfacePinReturn SurfaceComparison Matrix
noncomputable section

def side : Mat := gamma 0 * gamma 1

def detAxis : Mat := gamma 0 * (gamma 2 * gamma 3)

theorem side_sq : side * side = -1 := by
  have ha : gamma 0 * gamma 1 = -(gamma 1 * gamma 0) := axisZero_anticommutes 0
  have hr : gamma 1 * gamma 0 = -(gamma 0 * gamma 1) := by rw [ha, neg_neg]
  unfold side
  rw [mul_assoc, ← mul_assoc (gamma 1), hr, neg_mul,
    mul_assoc, axis_sq, mul_one, mul_neg, axis_sq]

theorem side_triple : side * triple = detAxis := by
  unfold side triple detAxis
  rw [mul_assoc, ← mul_assoc (gamma 1), axis_sq, one_mul]

theorem triple_side : triple * side = -detAxis := by
  have hc : triple * gamma 1 = gamma 1 * triple := (triple_commutes_succ 0).eq
  rw [← side_triple, side, ← mul_assoc, triple_anticommutes_zero, neg_mul, mul_assoc,
    hc, mul_assoc]

theorem det_triple : detAxis * triple = -side := by
  rw [← side_triple, mul_assoc, triple_sq, mul_neg, mul_one]

theorem triple_det : triple * detAxis = side := by
  rw [← side_triple, ← mul_assoc, triple_side, neg_mul, det_triple, neg_neg]

theorem det_sq : detAxis * detAxis = -1 := by
  calc
    _ = side * (triple * detAxis) := by rw [← mul_assoc, side_triple]
    _ = -1 := by rw [triple_det, side_sq]

theorem det_side : detAxis * side = triple := by
  rw [← side_triple, mul_assoc, triple_side, ← side_triple, mul_neg, ← mul_assoc, side_sq,
    neg_mul, one_mul, neg_neg]

theorem side_det : side * detAxis = -triple := by
  rw [← side_triple, ← mul_assoc, side_sq, neg_mul, one_mul]

/-- In the rotating model, the relative action on `side` is the linear combination
of `side` and `detAxis` with coefficients `cos t` and `sin t`, respectively. -/
theorem relative (t : ℝ) :
    side * turn triple t =
      turn triple t * ((Real.cos t : ℂ) • side + (Real.sin t : ℂ) • detAxis) := by
  unfold turn
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, side_triple,
    add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_add triple,
    mul_smul_comm, mul_smul_comm, triple_side, triple_det]
  have hc := Real.cos_sub t (t / 2)
  have hs := Real.sin_sub t (t / 2)
  rw [show t - t / 2 = t / 2 by ring] at hc hs
  conv_lhs => lhs; rw [hc]
  conv_lhs => rhs; rw [hs]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  module

theorem turn_add (s t : ℝ) :
    turn triple (s + t) = turn triple s * turn triple t := by
  unfold turn
  rw [add_div, Real.cos_add, Real.sin_add, add_mul, smul_mul_assoc, smul_mul_assoc,
    one_mul, mul_add triple, mul_smul_comm, mul_smul_comm, mul_one, triple_sq]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  module

theorem turn_cancel (t : ℝ) : turn triple (-t) * turn triple t = 1 := by
  rw [← turn_add, neg_add_cancel]
  simp [turn]

theorem moving_plane (t : ℝ) :
    turn triple (-t) * side * turn triple t =
      (Real.cos t : ℂ) • side + (Real.sin t : ℂ) • detAxis := by
  rw [mul_assoc, relative, ← mul_assoc, turn_cancel, one_mul]

theorem moving_det (t : ℝ) :
    turn triple (-t) * detAxis * turn triple t =
      -(Real.sin t : ℂ) • side + (Real.cos t : ℂ) • detAxis := by
  have h : triple * turn triple t = turn triple t * triple := by
    simp [turn, mul_add, add_mul]
  rw [← side_triple, ← mul_assoc, mul_assoc _ triple, h, ← mul_assoc, moving_plane,
    add_mul, smul_mul_assoc, smul_mul_assoc, side_triple, det_triple]
  simp [add_comm]

/-- Anticommuting square-minus-one matrices give two independent directions. -/
theorem axes_independent (a b : ℂ) (h : a • side + b • detAxis = 0) : a = 0 ∧ b = 0 := by
  have hs := congrArg (fun X : Mat ↦ X * side + side * X) h
  have hd := congrArg (fun X : Mat ↦ X * detAxis + detAxis * X) h
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, side_sq, det_sq, side_det,
    det_side, zero_mul, mul_zero] at hs hd
  have hs' := congrArg (fun X : Mat ↦ X 0 0) hs
  have hd' := congrArg (fun X : Mat ↦ X 0 0) hd
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply_eq,
    Matrix.zero_apply, smul_eq_mul] at hs' hd'
  constructor
  · linear_combination -hs' / 2
  · linear_combination -hd' / 2

theorem turn_one_iff (t : ℝ) :
    turn triple t = 1 ↔ ∃ n : ℤ, t = n * (4 * Real.pi) := by
  constructor
  · intro h
    have hv := congrArg (fun X : Mat ↦ side * X) h
    simp only [turn, mul_add, mul_smul_comm, mul_one, side_triple] at hv
    have hc := (axes_independent ((Real.cos (t / 2) : ℂ) - 1)
      (Real.sin (t / 2)) (by rw [sub_smul, one_smul, sub_add_eq_add_sub, hv, sub_self])).1
    have hc' : Real.cos (t / 2) = 1 := by exact_mod_cast sub_eq_zero.mp hc
    obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp hc'
    exact ⟨n, by linear_combination -2 * hn⟩
  · rintro ⟨n,rfl⟩
    have hs : Real.sin (n * (2 * Real.pi)) = 0 := by simpa using Real.sin_int_mul_two_pi_sub 0 n
    rw [turn, show (n : ℝ) * (4 * Real.pi) / 2 = n * (2 * Real.pi) by ring,
      Real.cos_int_mul_two_pi, hs]
    simp

/-- Two comparison angles give the same lift exactly modulo four half turns. -/
theorem turn_eq_iff (s t : ℝ) :
    turn triple s = turn triple t ↔ ∃ n : ℤ, s - t = n * (4 * Real.pi) := by
  rw [← turn_one_iff, sub_eq_add_neg, turn_add]
  constructor
  · intro h
    rw [h, ← turn_add, add_neg_cancel]
    simp [turn]
  · intro h
    have hh := congrArg (fun X : Mat ↦ X * turn triple t) h
    simpa only [mul_assoc, turn_cancel, mul_one, one_mul] using hh

/-- The odd endpoint equation in the explicit angle model, with no a priori
restriction to an integral number of half turns. -/
theorem odd_iff (l : Deck.Sign) (t : ℝ) :
    (∀ v : Spinor, Semicircle.returned l 0 (turn triple t *ᵥ v) = -v) ↔
      ∃ n : ℤ, t - ((candidate l).q testVector).val * Real.pi = n * (4 * Real.pi) := by
  rw [← turn_eq_iff]
  have hb : (candidate l).B = (stdQuadratic 1).B := by cases l <;> rfl
  have hc := (selects l _ hb).mpr rfl
  constructor
  · intro h
    apply Matrix.mulVec_injective
    funext v
    apply neg_injective
    rw [← Semicircle.twice l 0, h, ← Semicircle.twice l 0
      (turn triple (((candidate l).q testVector).val * Real.pi) *ᵥ v), hc]
  · intro h
    rw [h]
    exact hc

/-- At an odd endpoint ordinary inverse conjugation negates both model directions. -/
theorem odd_flips_model_axes (l : Deck.Sign) (t : ℝ)
    (h : ∀ v : Spinor, Semicircle.returned l 0 (turn triple t *ᵥ v) = -v) :
    turn triple (-t) * side * turn triple t = -side ∧
    turn triple (-t) * detAxis * turn triple t = -detAxis := by
  have hT : turn triple t = (l.firstSign : ℂ) • (-triple) := by
    have hb : (candidate l).B = (stdQuadratic 1).B := by cases l <;> rfl
    rw [(turn_eq_iff t _).mpr ((odd_iff l t).mp h), turn_mul_pi _ triple_sq]
    exact (compensation_iff_return _ triple_sq l _).mp ((selects l _ hb).mpr rfl)
  have close (X : Mat) (hx : X * triple = -(triple * X)) :
      turn triple (-t) * X * turn triple t = -X := by
    have ha : X * turn triple t = -(turn triple t * X) := by
      rw [hT, mul_smul_comm, smul_mul_assoc, neg_mul, mul_neg, hx, neg_neg, smul_neg, neg_neg]
    rw [mul_assoc, ha, mul_neg, ← mul_assoc, turn_cancel, one_mul]
  exact ⟨close side (by rw [side_triple, triple_side, neg_neg]),
    close detAxis (by rw [det_triple, triple_det])⟩

/-- Substitute the meridian frame return on each ambient generator. -/
def frameGamma (i : Fin 4) : Mat :=
  ∑ j, (((-Semicircle.frame 0 i Real.pi).2 j : ℝ) : ℂ) • gamma j

theorem frameGamma_sign (i : Fin 4) :
    frameGamma i = if i = 0 then gamma i else -gamma i := by
  rw [frameGamma, Semicircle.frame_return]
  by_cases h : i = 0
  · subst i
    simp [Semicircle.frame, Semicircle.speed, Pi.single_apply]
  · simp [Semicircle.frame, h, Pi.single_apply]

/-- The actual frame substitution preserves the auxiliary normal-pair direction. -/
theorem frame_substitution :
    frameGamma 0 * frameGamma 1 = -side ∧
    frameGamma 0 * (frameGamma 2 * frameGamma 3) = detAxis := by
  simp [frameGamma_sign, side, detAxis]

/-- The two actions disagree even on this one meridian. -/
theorem endpoint_mismatch (l : Deck.Sign) (t : ℝ)
    (h : ∀ v : Spinor, Semicircle.returned l 0 (turn triple t *ᵥ v) = -v) :
    turn triple (-t) * detAxis * turn triple t ≠
      frameGamma 0 * (frameGamma 2 * frameGamma 3) := by
  rw [(odd_flips_model_axes l t h).2, frame_substitution.2]
  intro he
  have hn : (2 : ℂ) = 0 := (axes_independent 0 2 (by
    rw [zero_smul, zero_add, two_smul, ← sub_neg_eq_add, he, sub_self])).2
  norm_num at hn

/-- A different longitudinal generator for the three-dimensional model. -/
def longitudinal : Mat := Complex.I • triple

def transverse : Mat := (-Complex.I) • detAxis

def auxiliary : Mat := Complex.I • side

theorem model_products :
    longitudinal * longitudinal = 1 ∧ transverse * transverse = 1 ∧
    auxiliary * auxiliary = 1 ∧
    longitudinal * transverse = side ∧ transverse * longitudinal = -side ∧
    longitudinal * auxiliary = detAxis ∧ auxiliary * longitudinal = -detAxis ∧
    transverse * auxiliary = triple ∧ auxiliary * transverse = -triple := by
  simp only [longitudinal, transverse, auxiliary, smul_mul_assoc, mul_smul_comm, smul_smul,
    triple_sq, side_sq, det_sq, triple_det, det_triple, triple_side, side_triple,
    det_side, side_det, neg_mul, mul_neg, Complex.I_mul_I]
  simp

theorem model_longitudinal_fixed (t : ℝ) :
    turn triple (-t) * longitudinal * turn triple t = longitudinal := by
  have h : triple * turn triple t = turn triple t * triple := by simp [turn, mul_add, add_mul]
  rw [longitudinal, mul_smul_comm, smul_mul_assoc, mul_assoc, h, ← mul_assoc, turn_cancel, one_mul]

/-- Ordinary conjugation on the distinct model generators, with the model
longitudinal axis fixed. This does not use the ambient tangent substitution. -/
theorem model_rotation (t : ℝ) :
    turn triple (-t) * transverse * turn triple t =
      (Real.cos t : ℂ) • transverse + (Real.sin t : ℂ) • auxiliary ∧
    turn triple (-t) * auxiliary * turn triple t =
      -(Real.sin t : ℂ) • transverse + (Real.cos t : ℂ) • auxiliary := by
  unfold transverse auxiliary
  rw [mul_smul_comm, smul_mul_assoc, moving_det, mul_smul_comm, smul_mul_assoc, moving_plane]
  constructor <;> module

end
end SKEFTHawking.SurfaceStableFrame
