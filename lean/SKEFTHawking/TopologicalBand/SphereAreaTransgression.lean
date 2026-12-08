import SKEFTHawking.BlochBundle
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sphere area under a rectangular homotopy

For a sphere-valued field `n`, the oriented area density is `n · (∂ₓn × ∂ᵧn)`.
With shared mixed partials, its time derivative is the difference of two
spatial derivatives. The signed boundary flux integrated over time measures the
change in area. Matching fluxes on opposing edges make that change zero.
-/

namespace SKEFTHawking.TopologicalBand

open Function Matrix MeasureTheory Set SKEFTHawking.Topological

private abbrev Vec3 := Fin 3 → ℝ

/-- Outward oriented area density on the unit sphere, using the ordered tangent vectors. -/
def sphereAreaDensity (n dx dy : Fin 3 → ℝ) : ℝ := n ⬝ᵥ (dx ⨯₃ dy)

private theorem sphereAreaDensity_eq_zero_of_tangent {n a b c : Vec3}
    (hn : dNormSq n = 1) (ha : n ⬝ᵥ a = 0) (hb : n ⬝ᵥ b = 0) (hc : n ⬝ᵥ c = 0) :
    sphereAreaDensity a b c = 0 := by
  have h : dNormSq n * sphereAreaDensity a b c =
      (n ⬝ᵥ a) * sphereAreaDensity n b c + (n ⬝ᵥ b) * sphereAreaDensity a n c +
        (n ⬝ᵥ c) * sphereAreaDensity a b n := by
    simp [dNormSq, sphereAreaDensity, dotProduct, Fin.sum_univ_three, cross_apply]
    ring
  simpa [hn, ha, hb, hc] using h

/-- Product rule for the scalar triple product of three differentiable vector fields. -/
theorem hasDerivAt_sphereAreaDensity {u v w : ℝ → Fin 3 → ℝ} {du dv dw : Fin 3 → ℝ} {p : ℝ}
    (hu : ∀ i, HasDerivAt (fun t => u t i) (du i) p)
    (hv : ∀ i, HasDerivAt (fun t => v t i) (dv i) p)
    (hw : ∀ i, HasDerivAt (fun t => w t i) (dw i) p) :
    HasDerivAt (fun t => sphereAreaDensity (u t) (v t) (w t))
      (sphereAreaDensity du (v p) (w p) + sphereAreaDensity (u p) dv (w p) +
        sphereAreaDensity (u p) (v p) dw) p := by
  have h0 := (hu 0).mul (((hv 1).mul (hw 2)).sub ((hv 2).mul (hw 1)))
  have h1 := (hu 1).mul (((hv 2).mul (hw 0)).sub ((hv 0).mul (hw 2)))
  have h2 := (hu 2).mul (((hv 0).mul (hw 1)).sub ((hv 1).mul (hw 0)))
  have heq (t : ℝ) : sphereAreaDensity (u t) (v t) (w t) =
      u t 0 * (v t 1 * w t 2 - v t 2 * w t 1) +
      u t 1 * (v t 2 * w t 0 - v t 0 * w t 2) +
      u t 2 * (v t 0 * w t 1 - v t 1 * w t 0) := by
    simp [sphereAreaDensity, dotProduct, Fin.sum_univ_three, cross_apply]
  simp only [heq]
  refine (((h0.add h1).add h2).congr_deriv ?_)
  simp [sphereAreaDensity, dotProduct, Fin.sum_univ_three, cross_apply]
  ring

private theorem sphereArea_derivative_algebra {n nT nX nY nTX nTY nXY : Vec3}
    (hn : dNormSq n = 1)
    (hT : n ⬝ᵥ nT = 0) (hX : n ⬝ᵥ nX = 0) (hY : n ⬝ᵥ nY = 0) :
    sphereAreaDensity nT nX nY + sphereAreaDensity n nTX nY + sphereAreaDensity n nX nTY =
      (sphereAreaDensity nX nT nY + sphereAreaDensity n nTX nY + sphereAreaDensity n nT nXY) -
      (sphereAreaDensity nY nT nX + sphereAreaDensity n nTY nX + sphereAreaDensity n nT nXY) := by
  have heq := sphereAreaDensity_eq_zero_of_tangent hn hT hX hY
  simp [sphereAreaDensity, dotProduct, Fin.sum_univ_three, cross_apply] at heq ⊢
  linear_combination 3 * heq

/-- Pointwise transgression for the pullback of the unit sphere's oriented area
form. The derivative hypotheses name the shared mixed partials. -/
theorem sphereArea_deriv_transgression
    (n dT dX dY : ℝ → ℝ → ℝ → Fin 3 → ℝ) (t x y : ℝ)
    (tx ty xy : Fin 3 → ℝ)
    (hunit : dNormSq (n t x y) = 1)
    (htanT : n t x y ⬝ᵥ dT t x y = 0)
    (htanX : n t x y ⬝ᵥ dX t x y = 0)
    (htanY : n t x y ⬝ᵥ dY t x y = 0)
    (ht : ∀ i, HasDerivAt (fun s => n s x y i) (dT t x y i) t)
    (hx : ∀ i, HasDerivAt (fun s => n t s y i) (dX t x y i) x)
    (hy : ∀ i, HasDerivAt (fun s => n t x s i) (dY t x y i) y)
    (htx : ∀ i, HasDerivAt (fun s => dX s x y i) (tx i) t)
    (hxt : ∀ i, HasDerivAt (fun s => dT t s y i) (tx i) x)
    (hty : ∀ i, HasDerivAt (fun s => dY s x y i) (ty i) t)
    (hyt : ∀ i, HasDerivAt (fun s => dT t x s i) (ty i) y)
    (hxy : ∀ i, HasDerivAt (fun s => dY t s y i) (xy i) x)
    (hyx : ∀ i, HasDerivAt (fun s => dX t x s i) (xy i) y) :
    deriv (fun s => sphereAreaDensity (n s x y) (dX s x y) (dY s x y)) t =
      deriv (fun s => sphereAreaDensity (n t s y) (dT t s y) (dY t s y)) x -
      deriv (fun s => sphereAreaDensity (n t x s) (dT t x s) (dX t x s)) y := by
  rw [(hasDerivAt_sphereAreaDensity ht htx hty).deriv,
    (hasDerivAt_sphereAreaDensity hx hxt hxy).deriv,
    (hasDerivAt_sphereAreaDensity hy hyt hyx).deriv]
  exact sphereArea_derivative_algebra hunit htanT htanX htanY

/-- Integrating the two spatial derivatives gives their oriented boundary fluxes.
The statement allows different flux functions on adjoining rectangles. -/
theorem integral_rectangle_divergence_eq_boundary {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (F G FX GY : ℝ → ℝ → ℝ)
    (hFX : Continuous FX.uncurry) (hGY : Continuous GY.uncurry)
    (hx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun s => F s y) (FX x y) x)
    (hy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (G x) (GY x y) y) :
    (∫ y in c..d, ∫ x in a..b, FX x y - GY x y) =
      (∫ y in c..d, F b y - F a y) - ∫ x in a..b, G x d - G x c := by
  have hFxInt (y : ℝ) : IntervalIntegrable (fun x => FX x y) volume a b :=
    (hFX.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have hGyInt (y : ℝ) : IntervalIntegrable (fun x => GY x y) volume a b :=
    (hGY.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have hFxInt' : IntervalIntegrable (fun y => ∫ x in a..b, FX x y) volume c d :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => FX x y) (μ := volume) (hFX.comp continuous_swap) a b).intervalIntegrable c d
  have hGyInt' : IntervalIntegrable (fun y => ∫ x in a..b, GY x y) volume c d :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => GY x y) (μ := volume) (hGY.comp continuous_swap) a b).intervalIntegrable c d
  have hSwap : IntegrableOn GY.uncurry (uIoc a b ×ˢ uIoc c d) := by
    have hc : IntegrableOn GY.uncurry (Icc a b ×ˢ Icc c d) :=
      hGY.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [uIoc_of_le hab, uIoc_of_le hcd]
    exact hc.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hFTC₁ : (∫ y in c..d, ∫ x in a..b, FX x y) = ∫ y in c..d, F b y - F a y := by
    apply intervalIntegral.integral_congr
    intro y hy'
    rw [uIcc_of_le hcd] at hy'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx' =>
      hx x (by rwa [uIcc_of_le hab] at hx') y hy') (hFxInt y)
  have hFTC₂ : (∫ x in a..b, ∫ y in c..d, GY x y) = ∫ x in a..b, G x d - G x c := by
    apply intervalIntegral.integral_congr
    intro x hx'
    rw [uIcc_of_le hab] at hx'
    have hi : IntervalIntegrable (GY x) volume c d :=
      (hGY.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy' =>
      hy x hx' y (by rwa [uIcc_of_le hcd] at hy')) hi
  simp_rw [intervalIntegral.integral_sub (hFxInt _) (hGyInt _)]
  rw [intervalIntegral.integral_sub hFxInt' hGyInt', hFTC₁,
    ← intervalIntegral_intervalIntegral_swap hSwap, hFTC₂]

private theorem swap_intervalIntegrals_of_continuous {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  apply intervalIntegral_intervalIntegral_swap
  rw [uIoc_of_le hab, uIoc_of_le hcd]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem move_time_integral_outside {s t a b c d : ℝ}
    (hst : s ≤ t) (hab : a ≤ b) (hcd : c ≤ d)
    {H : ℝ → ℝ → ℝ → ℝ}
    (hH : Continuous (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2)) :
    (∫ y in c..d, ∫ x in a..b, ∫ τ in s..t, H τ x y) =
      ∫ τ in s..t, ∫ y in c..d, ∫ x in a..b, H τ x y := by
  have hxy (y : ℝ) : (∫ x in a..b, ∫ τ in s..t, H τ x y) =
      ∫ τ in s..t, ∫ x in a..b, H τ x y :=
    swap_intervalIntegrals_of_continuous hab hst
      (f := fun x τ => H τ x y)
      (hH.comp (show Continuous (fun p : ℝ × ℝ => (p.2, p.1, y)) by fun_prop))
  simp_rw [hxy]
  have hΘ : Continuous (fun p : ℝ × ℝ => ∫ x in a..b, H p.2 x p.1) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) x => H p.2 x p.1) (μ := volume)
      (hH.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2, p.1.1))
        by fun_prop)) a b
  exact swap_intervalIntegrals_of_continuous hcd hst
    (f := fun y τ => ∫ x in a..b, H τ x y) hΘ

/-- A density whose time derivative is a spatial divergence changes by the
integral of its signed boundary flux over the time interval. -/
theorem integral_rectangle_change_eq_boundary_flux {s t a b c d : ℝ}
    (hst : s ≤ t) (hab : a ≤ b) (hcd : c ≤ d)
    (area F G FX GY : ℝ → ℝ → ℝ → ℝ)
    (hFX : Continuous (fun p : ℝ × ℝ × ℝ => FX p.1 p.2.1 p.2.2))
    (hGY : Continuous (fun p : ℝ × ℝ × ℝ => GY p.1 p.2.1 p.2.2))
    (hdt : ∀ τ ∈ Icc s t, ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivAt (fun u => area u x y) (FX τ x y - GY τ x y) τ)
    (hx : ∀ τ ∈ Icc s t, ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivAt (fun u => F τ u y) (FX τ x y) x)
    (hy : ∀ τ ∈ Icc s t, ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivAt (G τ x) (GY τ x y) y) :
    (∫ y in c..d, ∫ x in a..b, area t x y - area s x y) =
      ∫ τ in s..t,
        ((∫ y in c..d, F τ b y - F τ a y) - ∫ x in a..b, G τ x d - G τ x c) := by
  have hH : Continuous (fun p : ℝ × ℝ × ℝ => FX p.1 p.2.1 p.2.2 - GY p.1 p.2.1 p.2.2) :=
    hFX.sub hGY
  calc
    _ = ∫ y in c..d, ∫ x in a..b, ∫ τ in s..t, FX τ x y - GY τ x y := by
      apply intervalIntegral.integral_congr
      intro y hy'
      rw [uIcc_of_le hcd] at hy'
      apply intervalIntegral.integral_congr
      intro x hx'
      rw [uIcc_of_le hab] at hx'
      have hcont : Continuous (fun τ => FX τ x y - GY τ x y) :=
        hH.comp (show Continuous (fun τ : ℝ => (τ, x, y)) by fun_prop)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ =>
        hdt τ (by rwa [uIcc_of_le hst] at hτ) x hx' y hy')
        (hcont.intervalIntegrable s t)).symm
    _ = ∫ τ in s..t, ∫ y in c..d, ∫ x in a..b, FX τ x y - GY τ x y :=
      move_time_integral_outside hst hab hcd hH
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [uIcc_of_le hst] at hτ
      have hslice : Continuous (fun p : ℝ × ℝ => (τ, p)) := continuous_const.prodMk continuous_id
      exact integral_rectangle_divergence_eq_boundary hab hcd (F τ) (G τ) (FX τ) (GY τ)
        (hFX.comp hslice) (hGY.comp hslice) (hx τ hτ) (hy τ hτ)

/-- Matching the two opposing edge fluxes preserves the total area density
over the entire rectangle. -/
theorem integral_rectangle_area_eq_of_periodic_flux {s t a b c d : ℝ}
    (hst : s ≤ t) (hab : a ≤ b) (hcd : c ≤ d)
    (area F G FX GY : ℝ → ℝ → ℝ → ℝ)
    (harea : Continuous (fun p : ℝ × ℝ × ℝ => area p.1 p.2.1 p.2.2))
    (hFX : Continuous (fun p : ℝ × ℝ × ℝ => FX p.1 p.2.1 p.2.2))
    (hGY : Continuous (fun p : ℝ × ℝ × ℝ => GY p.1 p.2.1 p.2.2))
    (hdt : ∀ τ ∈ Icc s t, ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivAt (fun u => area u x y) (FX τ x y - GY τ x y) τ)
    (hx : ∀ τ ∈ Icc s t, ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivAt (fun u => F τ u y) (FX τ x y) x)
    (hy : ∀ τ ∈ Icc s t, ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivAt (G τ x) (GY τ x y) y)
    (hF : ∀ τ ∈ Icc s t, ∀ y ∈ Icc c d, F τ b y = F τ a y)
    (hG : ∀ τ ∈ Icc s t, ∀ x ∈ Icc a b, G τ x d = G τ x c) :
    (∫ y in c..d, ∫ x in a..b, area t x y) = ∫ y in c..d, ∫ x in a..b, area s x y := by
  have hflux : (∫ τ in s..t,
      ((∫ y in c..d, F τ b y - F τ a y) - ∫ x in a..b, G τ x d - G τ x c)) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le hst] at hτ
    have h₁ : (∫ y in c..d, F τ b y - F τ a y) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro y hy'
      rw [uIcc_of_le hcd] at hy'
      exact sub_eq_zero.mpr (hF τ hτ y hy')
    have h₂ : (∫ x in a..b, G τ x d - G τ x c) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro x hx'
      rw [uIcc_of_le hab] at hx'
      exact sub_eq_zero.mpr (hG τ hτ x hx')
    simp [h₁, h₂]
  have hdiff := integral_rectangle_change_eq_boundary_flux hst hab hcd area F G FX GY
    hFX hGY hdt hx hy
  have hinner (τ y : ℝ) : IntervalIntegrable (fun x => area τ x y) volume a b := by
    have hc : Continuous (fun x => area τ x y) :=
      harea.comp (show Continuous (fun x : ℝ => (τ, x, y)) by fun_prop)
    exact hc.intervalIntegrable a b
  have houter (τ : ℝ) : IntervalIntegrable (fun y => ∫ x in a..b, area τ x y) volume c d := by
    have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => area τ x y) (μ := volume)
      (harea.comp (show Continuous (fun p : ℝ × ℝ => (τ, p.2, p.1)) by fun_prop)) a b
    exact hc.intervalIntegrable c d
  simp_rw [intervalIntegral.integral_sub (hinner t _) (hinner s _)] at hdiff
  rw [intervalIntegral.integral_sub (houter t) (houter s), hflux] at hdiff
  exact sub_eq_zero.mp hdiff

/-- The vertical flux has the opposite sign from the horizontal flux. -/
example : (∫ _y in (0 : ℝ)..1, ∫ _x in (0 : ℝ)..1, (-1 : ℝ)) =
    ∫ _τ in (0 : ℝ)..1, ((∫ _y in (0 : ℝ)..1, (1 : ℝ)) - ∫ _x in (0 : ℝ)..1, (2 : ℝ)) := by
  have h := integral_rectangle_change_eq_boundary_flux (s := 0) (t := 1) (a := 0) (b := 1)
    (c := 0) (d := 1) zero_le_one zero_le_one zero_le_one
    (fun τ _ _ => -τ) (fun _ x _ => x) (fun _ _ y => 2 * y)
    (fun _ _ _ => 1) (fun _ _ _ => 2) continuous_const continuous_const
    (fun τ _ _ _ _ _ => by
      rw [show (1 : ℝ) - 2 = -1 by norm_num]
      exact hasDerivAt_neg' τ)
    (fun _ _ x _ _ _ => hasDerivAt_id x)
    (fun _ _ _ _ y _ => by simpa using (hasDerivAt_id y).const_mul 2)
  simpa using h

end SKEFTHawking.TopologicalBand
