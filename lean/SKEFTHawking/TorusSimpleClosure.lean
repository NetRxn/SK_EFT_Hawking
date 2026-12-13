import SKEFTHawking.SimpleCurveWinding
import SKEFTHawking.TorusChartVelocity
import SKEFTHawking.TorusEdgePairing
import SKEFTHawking.TorusAngularPeriod
import SKEFTHawking.TorusTangentWinding
import SKEFTHawking.SingularSimplexCoordinates

/-!
# Ordered closure for simple regular loops in the product angular chart

The real and imaginary parts of the lift are the two angular coordinates.
Simplicity is tested after projecting onto the torus. The winding vector
comes from the same integral cochains as the torus cup calculation.
We take the direction of the actual angular derivative. The conclusions
concern this product chart, without identifying a general Pin⁻ induction.
-/
namespace SKEFTHawking.SurfaceAdapted
open CategoryTheory Opposite CircleWindingCocycle KummerHomologyT2 KummerT4GramCross
open SurfaceComparison ADW.SimplicialSelection
noncomputable section

theorem project_shift {z w : ℂ} (m n : ℤ) (hx : w.re = m * (2 * Real.pi))
    (hy : w.im = n * (2 * Real.pi)) : torusAngularProjection (z+w) = torusAngularProjection z := by
  unfold torusAngularProjection
  simp only [Complex.add_re,Complex.add_im,hx,hy]
  rw [Circle.exp_eq_exp.mpr ⟨m,rfl⟩, Circle.exp_eq_exp.mpr ⟨n,rfl⟩]

def SimpleProjection (γ : ℝ → ℂ) : Prop :=
  ∀ t s : ℝ, 0 < s → s < 1 → torusAngularProjection (γ (t+s)) ≠ torusAngularProjection (γ t)

variable {γ : ℝ → ℂ} {w : ℂ}

theorem simple_displacement (hc : Continuous γ) (hp : ∀ t, γ (t+1) = γ t + w)
    (hs : SimpleProjection γ) {m n : ℤ} (hx : w.re = m * (2 * Real.pi))
    (hy : w.im = n * (2 * Real.pi)) :
    w = 0 ↔ (![m,n] : Fin 2 → ZMod 2) = 0 := by
  constructor
  · rintro rfl
    have hm : (m : ℝ) = 0 := (mul_eq_zero.mp hx.symm).resolve_right (by positivity)
    have hn : (n : ℝ) = 0 := (mul_eq_zero.mp hy.symm).resolve_right (by positivity)
    have h1 : m = 0 := by exact_mod_cast hm
    have h2 : n = 0 := by exact_mod_cast hn
    subst m n
    simp
  intro h
  obtain ⟨a,ha⟩ := ZMod.intCast_eq_zero_iff_even.mp (show (m : ZMod 2) = 0 from congrFun h 0)
  obtain ⟨b,hb⟩ := ZMod.intCast_eq_zero_iff_even.mp (show (n : ZMod 2) = 0 from congrFun h 1)
  apply half_displacement hc hp
  intro t s h0 h1 he
  apply hs t s h0 h1
  rw [sub_eq_iff_eq_add.mp he, add_comm]
  apply project_shift a b
  · rw [Complex.div_ofNat_re, hx,ha,Int.cast_add]; ring
  · rw [Complex.div_ofNat_im, hy,hb,Int.cast_add]; ring

def angularEdge (γ : ℝ → ℂ) (hc : Continuous γ) : Edge :=
  (TwoTorus.toSSetObjEquivStd (op (SimplexCategory.mk 1))).symm
    ⟨fun d ↦ torusAngularProjection (γ (d.val 1)), by
      have h : Continuous (fun d : Parameter ↦ γ (d.val 1)) :=
        hc.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)
      exact (c2s.continuous.comp (Circle.exp.continuous.comp (Complex.continuous_re.comp h))).prodMk
        (c2s.continuous.comp (Circle.exp.continuous.comp (Complex.continuous_im.comp h)))⟩

theorem angular_apply (hc : Continuous γ) (d : Parameter) :
    rl (X := TwoTorus) (angularEdge γ hc) d = torusAngularProjection (γ (d.val 1)) := by
  rw [rl,angularEdge,Equiv.apply_symm_apply]; rfl

theorem angular_wind (hc : Continuous γ) (hp : ∀ t, γ (t+1) = γ t + w)
    {m n : ℤ} (hx : w.re = m * (2 * Real.pi)) (hy : w.im = n * (2 * Real.pi)) :
    windVector (angularEdge γ hc) = ![(m : ZMod 2),(n : ZMod 2)] := by
  let x := fun t ↦ Circle.exp (γ t).re
  let y := fun t ↦ Circle.exp (γ t).im
  have cx : Continuous x := Circle.exp.continuous.comp (Complex.continuous_re.comp hc)
  have cy : Continuous y := Circle.exp.continuous.comp (Complex.continuous_im.comp hc)
  have h : firstCircle (angularEdge γ hc) = sampleCircle x cx := by
    ext d : 1
    change s2c (rl (X := TwoTorus) (angularEdge γ hc) d).1 = _
    rw [angular_apply]; exact s2c_c2s _
  have k : secondCircle (angularEdge γ hc) = sampleCircle y cy := by
    ext d : 1
    change s2c (rl (X := TwoTorus) (angularEdge γ hc) d).2 = _
    rw [angular_apply]; exact s2c_c2s _
  have xp (t : ℝ) : x (t+1) = x t := by
    unfold x; rw [hp,Complex.add_re,hx]; exact Circle.exp_eq_exp.mpr ⟨m,rfl⟩
  have yp (t : ℝ) : y (t+1) = y t := by
    unfold y; rw [hp,Complex.add_im,hy]; exact Circle.exp_eq_exp.mpr ⟨n,rfl⟩
  have h1 : γ 1 = γ 0 + w := by simpa using hp 0
  have wx := period_wind x cx xp _ (Complex.continuous_re.comp hc) (fun _ ↦ rfl)
  have wy := period_wind y cy yp _ (Complex.continuous_im.comp hc) (fun _ ↦ rfl)
  change _ = (γ 1).re - (γ 0).re at wx
  change _ = (γ 1).im - (γ 0).im at wy
  rw [h1,Complex.add_re,add_sub_cancel_left,hx] at wx
  rw [h1,Complex.add_im,add_sub_cancel_left,hy] at wy
  have hn : 2 * Real.pi ≠ 0 := by positivity
  have ax : windMap (sampleCircle x cx) = m := by exact_mod_cast mul_right_cancel₀ hn wx
  have ay : windMap (sampleCircle y cy) = n := by exact_mod_cast mul_right_cancel₀ hn wy
  rw [windVector,← first_wind,← second_wind,h,k,ax,ay]

/-- These are homological coordinates on the closed edge, computed using the
same two classes that enter the mod-two cup table. -/
theorem angular_pairing (hc : Continuous γ) (hp : ∀ t, γ (t+1) = γ t + w)
    {m n : ℤ} (hx : w.re = m * (2 * Real.pi)) (hy : w.im = n * (2 * Real.pi))
    (he : rl (X := TwoTorus) (angularEdge γ hc) v1 = rl (angularEdge γ hc) v0) :
    let c := edgeClass (angularEdge γ hc) he
    ![SingularHomologyMod2.kroneckerH 1 PinPlusTorusCup.a c,
      SingularHomologyMod2.kroneckerH 1 PinPlusTorusCup.b c] = ![(m : ZMod 2),(n : ZMod 2)] :=
  (windVector_eq_kroneckerH _ he).symm.trans (angular_wind hc hp hx hy)

def velocityDirection (γ : ℝ → ℂ) (hc : ContDiff ℝ 1 γ) (hr : ∀ t, deriv γ t ≠ 0) :
    C(Parameter, Circle) :=
  sampleCircle (fun t ↦ direction _ (hr t)) (direction_cont (hc.continuous_deriv le_rfl) hr)

/-- The velocity of the recovered plane points lies along the first rotated
tangent axis, with positive coefficient given by the angular speed. -/
theorem tangent_velocity (hc : ContDiff ℝ 1 γ) (hr : ∀ t, deriv γ t ≠ 0) (d : Parameter) :
    let p := fun t ↦ ((torusAngularProjection (γ t)).1.val, (torusAngularProjection (γ t)).2.val)
    productVector (deriv p (d.val 1)) =
      (‖deriv γ (d.val 1)‖ : ℂ) •
      tangentAxes (productAxes (coords (angularEdge γ hc.continuous) d))
        (velocityDirection γ hc hr d) 1 := by
  let t := d.val 1
  have hd := (hc.differentiable (by simp) t).hasDerivAt
  have hx : HasDerivAt (fun s ↦ (γ s).re) (deriv γ t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hy : HasDerivAt (fun s ↦ (γ s).im) (deriv γ t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have h := productVector_deriv_angularPath hx.differentiableAt hy.differentiableAt
  dsimp only at h ⊢
  rw [hx.deriv,hy.deriv] at h
  refine h.trans ?_
  rw [coords, angular_apply]
  have hn : (‖deriv γ t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hr t))
  have hv : (velocityDirection γ hc hr d : ℂ) = deriv γ t / (‖deriv γ t‖ : ℂ) := rfl
  simp [tangentAxes, hv, torusAngularProjection, smul_add, smul_smul,
    ← show t = d.val 1 from rfl, mul_div_cancel₀ _ hn]

/-- For every normalized lift of the velocity-adapted frame, the unique
closing label is the product form evaluated on the actual edge class. -/
theorem closes_simple (hc : ContDiff ℝ 1 γ)
    (hper : Function.Periodic (torusAngularProjection ∘ γ) 1)
    (hr : ∀ t, deriv γ t ≠ 0) (hs : SimpleProjection γ)
    (A : Parameter → Mat) (ca : Continuous A)
    (ha : ∀ d, Carries (A d) (tangentAxes (productAxes (coords (angularEdge γ hc.continuous) d))
      (velocityDirection γ hc hr d)))
    (U V : Matˣ) (q : ZMod 4) :
    Closes U V (A v1 * sharp (A v0))
      (productReference (coords (angularEdge γ hc.continuous) v0)
        (-(velocityDirection γ hc hr v0 : ℂ).im) (velocityDirection γ hc hr v0 : ℂ).re)
      q ↔ q = productForm.q (windVector (angularEdge γ hc.continuous)) := by
  obtain ⟨w,m,n,hp,hx,hy⟩ := torusAngularPeriod γ hc.continuous hper
  have he : rl (X := TwoTorus) (angularEdge γ hc.continuous) v1 =
      rl (angularEdge γ hc.continuous) v0 := by
    rw [angular_apply,angular_apply,
      show v1.val 1 = 1 from coe_v1_one, show v0.val 1 = 0 from coe_v0_one,
      show γ 1 = γ 0 + w by simpa using hp 0]
    exact project_shift m n hx hy
  have hf : velocityDirection γ hc hr v1 = velocityDirection γ hc hr v0 := by
    have h : deriv γ 1 = deriv γ 0 := by simpa using velocity_period hc hp 0
    simp [velocityDirection,sampleCircle,show v1.val 1 = 1 from coe_v1_one, show v0.val 1 = 0 from coe_v0_one,h]
  let e := angularEdge γ hc.continuous
  let f := velocityDirection γ hc hr
  have hw : Odd (windMap f) ↔ windVector e = 0 := by
    rw [angular_wind hc.continuous hp hx hy, ← simple_displacement hc.continuous hp hs hx hy]
    exact simple_velocity_parity hc hp hr (fun t s h0 h1 heq ↦ hs t s h0 h1 (congrArg _ heq))
  have hpass := (directed_criterion e he f hf A ca ha U V).mpr hw
  have hj := productReference_sq e v0 (-(f v0 : ℂ).im) (f v0 : ℂ).re (by
    rw [neg_sq,add_comm,sq,sq]
    exact (Complex.normSq_apply (f v0 : ℂ)).symm.trans (Circle.normSq_coe _))
  constructor
  · intro h
    have hh : A v1 * sharp (A v0) = -1 ∨ A v1 * sharp (A v0) = 1 := by
      rw [tangent_return e he f hf A ca ha, smul_mul_assoc, (ha v0).1, neg_one_zpow_eq_ite]
      split <;> simp
    rcases hh with hh|hh
    · rw [hh] at h hpass
      exact ((closes_scalar _ _ _ hj _).1.mp h).trans ((closes_scalar _ _ _ hj _).1.mp hpass).symm
    · rw [hh] at h hpass
      exact ((closes_scalar _ _ _ hj _).2.mp h).trans ((closes_scalar _ _ _ hj _).2.mp hpass).symm
  · rintro rfl
    exact hpass

end
end SKEFTHawking.SurfaceAdapted
