import SKEFTHawking.TorusTangentWinding
import Mathlib.Analysis.Convex.Contractible

/-!
# Winding in families of chords

A periodic direction on the real line gives a singular edge. Lifting the
family to the real line makes its period difference continuous with discrete
image. Antipodal half-period symmetry forces odd winding.
-/
namespace SKEFTHawking.SurfaceAdapted
open CircleWindingCocycle
noncomputable section

def sampleCircle (f : ℝ → Circle) (hc : Continuous f) : C(Parameter, Circle) :=
  ⟨fun d ↦ f (d.val 1), hc.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)⟩

theorem period_wind (f : ℝ → Circle) (hc : Continuous f)
    (hp : ∀ t, f (t + 1) = f t) (a : ℝ → ℝ) (ha : Continuous a)
    (he : ∀ t, Circle.exp (a t) = f t) :
    (windMap (sampleCircle f hc) : ℝ) * (2 * Real.pi) = a 1 - a 0 := by
  let g : C(Parameter, ℝ) := ⟨fun d ↦ a (d.val 1),
    ha.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)⟩
  have hh := windMap_char (sampleCircle f hc) g (funext fun d ↦ he _)
  have h : f 1 = f 0 := by simpa using hp 0
  simpa [sampleCircle, g, h, show v1.val 1 = 1 from coe_v1_one,
    show v0.val 1 = 0 from coe_v0_one] using hh

/-- Continuous nonvanishing families of directions have constant integral winding.
Use the real line for the family parameter, extending the interval constantly. -/
theorem family_wind (f : ℝ → ℝ → Circle) (hc : Continuous (Function.uncurry f))
    (hp : ∀ s t, f s (t + 1) = f s t) (s u : ℝ)
    (hs : Continuous (f s)) (hu : Continuous (f u)) :
    windMap (sampleCircle (f s) hs) = windMap (sampleCircle (f u) hu) := by
  let F : C(ℝ × ℝ, Circle) := ⟨Function.uncurry f, hc⟩
  obtain ⟨a, ⟨_, ha⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F (0,0) _ (Circle.exp_arg _)
  have he (r t : ℝ) : Circle.exp (a (r,t)) = f r t := congrFun ha (r,t)
  let d : ℝ → ℝ := fun r ↦ a (r,1) - a (r,0)
  have hd : Continuous d := by unfold d; fun_prop
  have hd1 (r : ℝ) : Circle.exp (d r) = 1 := by
    have hh : f r 1 = f r 0 := by simpa using hp r 0
    unfold d
    rw [Circle.exp_sub, he, he, hh, div_self']
  have h := Circle.isCoveringMap_exp.const_of_comp hd
    (fun r t ↦ (hd1 r).trans (hd1 t).symm) s u
  have hw (r : ℝ) (hr : Continuous (f r)) :
      (windMap (sampleCircle (f r) hr) : ℝ) * (2 * Real.pi) = d r :=
    period_wind _ hr (hp r) (fun t ↦ a (r,t)) (by fun_prop) (he r)
  have hne : 2 * Real.pi ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ hne ((hw s hs).trans (h.trans (hw u hu).symm))

theorem odd_half_period (f : ℝ → Circle) (hc : Continuous f)
    (hh : ∀ t, f (t + 1/2) = -f t) : Odd (windMap (sampleCircle f hc)) := by
  have hp (t : ℝ) : f (t + 1) = f t := by
    rw [show t + 1 = t + 1 / 2 + 1 / 2 by ring, hh, hh, neg_neg]
  obtain ⟨a, ⟨_, ha⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨f,hc⟩ 0 _ (Circle.exp_arg _)
  have he (t : ℝ) : Circle.exp (a t) = f t := congrFun ha t
  let d : ℝ → ℝ := fun t ↦ a (t + 1/2) - a t
  have hd : Continuous d := by unfold d; fun_prop
  have heπ : Circle.exp Real.pi = -1 := by
    apply Subtype.ext
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    simp
  have hm (t) : Circle.exp (d t) = Circle.exp Real.pi := by
    unfold d
    rw [Circle.exp_sub, he, he, hh, heπ, neg_div, div_self']
  have h := Circle.isCoveringMap_exp.const_of_comp hd
    (fun r t ↦ (hm r).trans (hm t).symm) 0 (1/2)
  obtain ⟨m,h0⟩ := Circle.exp_eq_exp.mp (hm 0)
  have hw := period_wind f hc hp a a.continuous he
  unfold d at h h0
  norm_num at h h0
  refine ⟨m, ?_⟩
  have hne : 2 * Real.pi ≠ 0 := by positivity
  have heq : (windMap (sampleCircle f hc) : ℝ) = 2 * m + 1 := by
    apply mul_right_cancel₀ hne
    linear_combination hw + 2 * h0 - h
  exact_mod_cast heq

def direction (z : ℂ) (h : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    change _ ∈ Metric.sphere _ _
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, div_self (norm_ne_zero_iff.mpr h)]⟩

theorem direction_cont {X : Type*} [TopologicalSpace X] {g : X → ℂ}
    (hc : Continuous g) (hn : ∀ x, g x ≠ 0) :
    Continuous (fun x ↦ direction (g x) (hn x)) :=
  Continuous.subtype_mk (hc.div (Complex.continuous_ofReal.comp hc.norm)
    (fun x ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn x)))) _

theorem direction_neg (z : ℂ) (h : z ≠ 0) :
    direction (-z) (neg_ne_zero.mpr h) = -direction z h := by
  apply Subtype.ext
  change -z / (‖-z‖ : ℂ) = -(z / (‖z‖ : ℂ))
  rw [norm_neg, neg_div]

theorem wind_const (f : ℝ → Circle) (hc : Continuous f) (h : ∀ x, f x = f 0) :
    windMap (sampleCircle f hc) = 0 := by
  have hp (t : ℝ) : f (t + 1) = f t := (h _).trans (h _).symm
  have he (t : ℝ) : Circle.exp (f 0 : ℂ).arg = f t := (Circle.exp_arg _).trans (h t).symm
  have hw := period_wind f hc hp (fun _ ↦ (f 0 : ℂ).arg) continuous_const he
  rw [sub_self] at hw
  exact_mod_cast (mul_eq_zero.mp hw).resolve_right (by positivity)

private theorem family_wind_endpoints (F : ℝ → ℝ → Circle)
    (hF : Continuous (Function.uncurry F)) (hp : ∀ s t, F s (t + 1) = F s t)
    (f g : ℝ → Circle) (cf : Continuous f) (cg : Continuous g)
    (ef : F 0 = f) (eg : F 1 = g) :
    windMap (sampleCircle f cf) = windMap (sampleCircle g cg) := by
  subst f g
  exact family_wind F hF hp 0 1 cf cg

/-- Clamped homotopy of nonzero complex chords, without a choice of logarithm. -/
theorem chord_wind (H : ℝ → ℝ → ℂ) (hc : Continuous (Function.uncurry H))
    (hp : ∀ s t, H s (t+1) = H s t)
    (hn : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t, H s t ≠ 0)
    (f g : ℝ → Circle) (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ t, direction (H 0 t) (hn 0 (by simp) t) = f t)
    (hg : ∀ t, direction (H 1 t) (hn 1 (by simp) t) = g t) :
    windMap (sampleCircle f cf) = windMap (sampleCircle g cg) := by
  let m := fun s : ℝ ↦ min 1 (max 0 s)
  have hm (s : ℝ) : m s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩
  let F := fun s t ↦ direction (H (m s) t) (hn _ (hm s) t)
  have hF : Continuous (Function.uncurry F) :=
    direction_cont (hc.comp (show Continuous (fun p : ℝ × ℝ ↦ (m p.1,p.2)) by
      unfold m; fun_prop)) (fun p ↦ hn _ (hm p.1) p.2)
  have hp' (s t : ℝ) : F s (t+1) = F s t := by
    unfold F
    simp only [hp]
  have ef : F 0 = f := by funext t; simpa [F,m] using hf t
  have eg : F 1 = g := by funext t; simpa [F,m] using hg t
  exact family_wind_endpoints F hF hp' f g cf cg ef eg

end
end SKEFTHawking.SurfaceAdapted
