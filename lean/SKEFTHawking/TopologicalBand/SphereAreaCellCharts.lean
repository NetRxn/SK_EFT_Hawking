import SKEFTHawking.TopologicalBand.SphereAreaTransgression
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Oriented cell charts for sphere area

The lower and upper Duffy charts partition a rectangular cell along its
diagonal. Both pull back the oriented sphere-area density with Jacobian
`h * k * s`, positive for positive cell side lengths and `s > 0`.
Summing the cell integrals recovers the area integral over the full grid.
-/

namespace SKEFTHawking.TopologicalBand

open Function Matrix MeasureTheory Set SKEFTHawking.Topological
open scoped BigOperators

private theorem upper_triangle_swap (f : ℝ → ℝ → ℝ) (hf : Continuous f.uncurry) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, f x y) =
      ∫ x in (0 : ℝ)..1, ∫ y in x..1, f x y := by
  classical
  let upper : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let masked (x y : ℝ) := upper.indicator f.uncurry (x, y)
  have hupper : MeasurableSet upper := isClosed_le continuous_fst continuous_snd |>.measurableSet
  have hswap :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, masked x y) =
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, masked x y := by
    apply intervalIntegral_intervalIntegral_swap
    simp only [uIoc_of_le zero_le_one]
    exact ((hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator hupper
  rw [← show (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, masked x y) =
      (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, f x y) from by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro y hy
    exact intervalIntegral.integral_indicator hy, ← hswap]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  calc
    (∫ y in (0 : ℝ)..1, masked x y) =
        ∫ u in (0 : ℝ)..1, masked x (1 - u) := by
      symm
      simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left (f := masked x)
        (a := (0 : ℝ)) (b := 1) 1
    _ = ∫ u in (0 : ℝ)..(1 - x), f x (1 - u) := by
      have h (u : ℝ) : masked x (1 - u) =
          ({v | v ≤ 1 - x} : Set ℝ).indicator (fun v => f x (1 - v)) u := by
        have hmem : (x, 1 - u) ∈ upper ↔ u ≤ 1 - x := by
          change x ≤ 1 - u ↔ u ≤ 1 - x
          constructor <;> intro h <;> linarith
        by_cases hu : u ≤ 1 - x <;> simp [masked, hmem, hu]
      simp_rw [h]
      exact intervalIntegral.integral_indicator ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
    _ = ∫ y in x..1, f x y := by
      simpa only [sub_sub_cancel, sub_zero] using intervalIntegral.integral_comp_sub_left (f := f x)
        (a := (0 : ℝ)) (b := 1 - x) 1

/-- The positively oriented Duffy charts of the two diagonal halves partition
the scalar area integral on the unit cell. Their Jacobians are both `s`. -/
theorem orientedDuffy_integrals_add (f : ℝ → ℝ → ℝ) (hf : Continuous f.uncurry) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f s (s * t) * s) +
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f (s * (1 - t)) s * s) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y := by
  have hleft (s : ℝ) : (∫ t in (0 : ℝ)..1, f s (s * t) * s) =
      ∫ y in (0 : ℝ)..s, f s y := by
    have hd (t : ℝ) : HasDerivAt (fun z : ℝ => s * z) s t := by
      simpa using (hasDerivAt_id t).const_mul s
    simpa [Function.comp_def] using intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := 1) (fun t _ => hd t) continuous_const.continuousOn
      (hf.comp (show Continuous (fun y : ℝ => (s, y)) by fun_prop))
  have hright (s : ℝ) : (∫ t in (0 : ℝ)..1, f (s * (1 - t)) s * s) =
      ∫ x in (0 : ℝ)..s, f x s := by
    calc
      (∫ t in (0 : ℝ)..1, f (s * (1 - t)) s * s) =
          ∫ v in (0 : ℝ)..1, f (s * v) s * s := by
        simpa using intervalIntegral.integral_comp_sub_left
          (f := fun v : ℝ => f (s * v) s * s) (a := (0 : ℝ)) (b := 1) 1
      _ = ∫ x in (0 : ℝ)..s, f x s := by
        have hd (t : ℝ) : HasDerivAt (fun z : ℝ => s * z) s t := by
          simpa using (hasDerivAt_id t).const_mul s
        simpa [Function.comp_def] using intervalIntegral.integral_comp_mul_deriv
          (a := (0 : ℝ)) (b := 1) (fun t _ => hd t) continuous_const.continuousOn
          (hf.comp (show Continuous (fun x : ℝ => (x, s)) by fun_prop))
  simp_rw [hleft, hright]
  rw [upper_triangle_swap f hf]
  have hlo : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..x, f x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x y => f x y) hf continuous_id
  have hhi : Continuous (fun x : ℝ => ∫ y in x..(1 : ℝ), f x y) := by
    have h := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x y => f x y) (μ := volume) (a₀ := 1) hf continuous_id).neg
    convert h using 1
    funext x
    exact intervalIntegral.integral_symm 1 x
  rw [← intervalIntegral.integral_add
    (hlo.intervalIntegrable 0 1) (hhi.intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro x _
  have hx := hf.comp (show Continuous (fun y : ℝ => (x, y)) by fun_prop)
  exact intervalIntegral.integral_add_adjacent_intervals (hx.intervalIntegrable 0 x)
    (hx.intervalIntegrable x 1)


private theorem integral_affine_coordinate (g : ℝ → ℝ) (hg : Continuous g) (a h : ℝ) :
    (∫ t in (0 : ℝ)..1, g (a + h*t) * h) = ∫ x in a..a+h, g x := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => a + h*t) h t := by
    simpa using ((hasDerivAt_id t).const_mul h).const_add a
  simpa [Function.comp_def] using intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := 1) (fun t _ => hd t) continuous_const.continuousOn hg

/-- The two Duffy charts partition the area integral of a Cartesian cell with
arbitrary origin and oriented side lengths. -/
theorem orientedDuffy_cell_integrals_add (f : ℝ → ℝ → ℝ) (hf : Continuous f.uncurry)
    (a b h k : ℝ) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f (a+h*s) (b+k*s*t) * (h*k*s)) +
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f (a+h*s*(1-t)) (b+k*s) * (h*k*s)) =
      ∫ x in a..a+h, ∫ y in b..b+k, f x y := by
  let g (x y : ℝ) := f (a+h*x) (b+k*y) * k * h
  have hg : Continuous g.uncurry :=
    ((hf.comp (show Continuous (fun p : ℝ × ℝ => (a+h*p.1,b+k*p.2)) by fun_prop)).mul
      continuous_const).mul continuous_const
  have hlo (s t : ℝ) : f (a+h*s) (b+k*s*t) * (h*k*s) = g s (s*t) * s := by
    unfold g
    rw [mul_assoc k s t]
    ring
  have hhi (s t : ℝ) :
      f (a+h*s*(1-t)) (b+k*s) * (h*k*s) = g (s*(1-t)) s * s := by
    unfold g
    rw [mul_assoc h s (1-t)]
    ring
  simp_rw [hlo, hhi]
  rw [orientedDuffy_integrals_add g hg]
  have hfast (x : ℝ) :
      (∫ y in (0 : ℝ)..1, g x y) = (∫ y in b..b+k, f (a+h*x) y) * h := by
    have hfx : Continuous (fun y : ℝ => f (a+h*x) y) :=
      hf.comp (show Continuous (fun y : ℝ => (a+h*x,y)) by fun_prop)
    simp only [g, intervalIntegral.integral_mul_const]
    have hy := integral_affine_coordinate _ hfx b k
    rw [intervalIntegral.integral_mul_const] at hy
    rw [hy]
  simp_rw [hfast]
  exact integral_affine_coordinate _
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := f) (μ := volume) hf b (b+k)) a h


/-- Summing oriented rectangular integrals over a rectangular grid recovers
the integral between the outer chart endpoints. -/
theorem sum_rectangular_grid_integral (f : ℝ → ℝ → ℝ) (hf : Continuous f.uncurry)
    (x y : ℕ → ℝ) (nx ny : ℕ) :
    (∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range ny,
      ∫ u in x i..x (i+1), ∫ v in y j..y (j+1), f u v) =
    ∫ u in x 0..x nx, ∫ v in y 0..y ny, f u v := by
  have hc (c d : ℝ) : Continuous (fun u => ∫ v in c..d, f u v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := f) (μ := volume) hf c d
  have hr (i : ℕ) :
      (∑ j ∈ Finset.range ny, ∫ u in x i..x (i+1), ∫ v in y j..y (j+1), f u v) =
      ∫ u in x i..x (i+1), ∫ v in y 0..y ny, f u v := by
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr
      intro u _
      have hfu : Continuous (f u) :=
        hf.comp (show Continuous (fun v : ℝ => (u,v)) by fun_prop)
      apply intervalIntegral.sum_integral_adjacent_intervals
      intro j _
      exact hfu.intervalIntegrable _ _
    · intro j _
      exact (hc (y j) (y (j+1))).intervalIntegrable _ _
  simp_rw [hr]
  apply intervalIntegral.sum_integral_adjacent_intervals
  intro i _
  exact (hc (y 0) (y ny)).intervalIntegrable _ _

private abbrev Plane := ℝ × ℝ
private def dx : Plane := (1, 0)
private def dy : Plane := (0, 1)

private theorem basis_decomposition (p : Plane) : p = p.1 • dx + p.2 • dy := by
  rcases p with ⟨x,y⟩
  ext <;> simp [dx, dy]

/-- The oriented sphere area density pulls back by the determinant of the
two parameter directions in a Cartesian chart. -/
theorem sphereAreaDensity_linear_pullback (u : Fin 3 → ℝ)
    (D : (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ)) (v w : ℝ × ℝ) :
    sphereAreaDensity u (D v) (D w) =
      (v.1 * w.2 - v.2 * w.1) * sphereAreaDensity u (D (1, 0)) (D (0, 1)) := by
  change _ = (v.1 * w.2 - v.2 * w.1) * sphereAreaDensity u (D dx) (D dy)
  have hdv : D v = v.1 • D dx + v.2 • D dy := by
    conv_lhs => rw [basis_decomposition v]
    rw [map_add, map_smul, map_smul]
  have hdw : D w = w.1 • D dx + w.2 • D dy := by
    conv_lhs => rw [basis_decomposition w]
    rw [map_add, map_smul, map_smul]
  rw [hdv, hdw]
  simp [sphereAreaDensity, dotProduct, Fin.sum_univ_three, cross_apply]
  ring

/-- Density of the occupied field in the original Cartesian coordinates. -/
noncomputable def cartesianSphereDensity (n : (ℝ × ℝ) → Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  sphereAreaDensity (n p) (fderiv ℝ n p (1, 0)) (fderiv ℝ n p (0, 1))

/-- Duffy chart for the cell triangle ordered lower-left, lower-right, upper-right. -/
def lowerChart (a b h k s t : ℝ) : ℝ × ℝ := (a + h*s, b + k*s*t)

/-- Duffy chart for the cell triangle ordered lower-left, upper-right, upper-left. -/
def upperChart (a b h k s t : ℝ) : ℝ × ℝ := (a + h*s*(1-t), b + k*s)

/-- The lower Duffy chart pulls back the density with Jacobian `h * k * s`. -/
theorem sphereAreaDensity_lowerDuffy (n : (ℝ × ℝ) → Fin 3 → ℝ) (a b h k s t : ℝ)
    (hn : DifferentiableAt ℝ n (lowerChart a b h k s t)) :
    sphereAreaDensity (n (lowerChart a b h k s t))
      (deriv (fun x => n (lowerChart a b h k x t)) s)
      (deriv (fun y => n (lowerChart a b h k s y)) t) =
    h * k * s * cartesianSphereDensity n (lowerChart a b h k s t) := by
  have hx : HasDerivAt (fun x => lowerChart a b h k x t) (h, k*t) s := by
    unfold lowerChart
    convert ((hasDerivAt_id s).const_mul h).const_add a |>.prodMk
      ((((hasDerivAt_id s).const_mul k).mul_const t).const_add b) using 1 <;> simp
  have hy : HasDerivAt (lowerChart a b h k s) (0, k*s) t := by
    unfold lowerChart
    convert (hasDerivAt_const t (a + h*s)).prodMk
      (((hasDerivAt_id t).const_mul (k*s)).const_add b) using 1 <;> simp
  have hx' := (hn.hasFDerivAt.comp_hasDerivAt s hx).deriv
  have hy' := (hn.hasFDerivAt.comp_hasDerivAt t hy).deriv
  simp only [Function.comp_def] at hx' hy'
  rw [hx', hy', sphereAreaDensity_linear_pullback, cartesianSphereDensity]
  ring

/-- The upper Duffy chart has the same Jacobian `h * k * s`. -/
theorem sphereAreaDensity_upperDuffy (n : (ℝ × ℝ) → Fin 3 → ℝ) (a b h k s t : ℝ)
    (hn : DifferentiableAt ℝ n (upperChart a b h k s t)) :
    sphereAreaDensity (n (upperChart a b h k s t))
      (deriv (fun x => n (upperChart a b h k x t)) s)
      (deriv (fun y => n (upperChart a b h k s y)) t) =
    h * k * s * cartesianSphereDensity n (upperChart a b h k s t) := by
  have hx : HasDerivAt (fun x => upperChart a b h k x t) (h*(1-t), k) s := by
    unfold upperChart
    convert ((((hasDerivAt_id s).const_mul h).mul_const (1-t)).const_add a).prodMk
      (((hasDerivAt_id s).const_mul k).const_add b) using 1 <;> simp
  have hy : HasDerivAt (upperChart a b h k s) (-(h*s), 0) t := by
    unfold upperChart
    convert ((((hasDerivAt_id t).const_sub 1).const_mul (h*s)).const_add a).prodMk
      (hasDerivAt_const t (b + k*s)) using 1 <;> simp
  have hx' := (hn.hasFDerivAt.comp_hasDerivAt s hx).deriv
  have hy' := (hn.hasFDerivAt.comp_hasDerivAt t hy).deriv
  simp only [Function.comp_def] at hx' hy'
  rw [hx', hy', sphereAreaDensity_linear_pullback, cartesianSphereDensity]
  ring

end SKEFTHawking.TopologicalBand
