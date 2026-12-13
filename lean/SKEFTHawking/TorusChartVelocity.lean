import SKEFTHawking.TorusNormalReference

/-!
# Angular velocity in the product chart

Differentiate the actual recovered plane points to identify their Clifford
velocity with the two azimuthal axes of the moving product frame.
-/

namespace SKEFTHawking.SurfaceAdapted

open CircleWindingCocycle ADW.FiniteGrassmannCoframe

private theorem angularPlane_coordinates (s : ℝ) :
    ((c2s (Circle.exp s)).val : PlanePoint) 0 = Real.cos s ∧
    ((c2s (Circle.exp s)).val : PlanePoint) 1 = Real.sin s :=
  plane_coordinates _ s (s2c_c2s _).symm

private theorem hasDerivAt_angularPlane {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) :
    HasDerivAt (fun s => (c2s (Circle.exp (x s))).val)
      (WithLp.toLp 2 ![-Real.sin (x t) * deriv x t, Real.cos (x t) * deriv x t]) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have h : HasDerivAt (fun s => ![Real.cos (x s), Real.sin (x s)])
      ![-Real.sin (x t) * deriv x t, Real.cos (x t) * deriv x t] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_cos (x t)).comp t hx.hasDerivAt
    · exact (Real.hasDerivAt_sin (x t)).comp t hx.hasDerivAt
  have hp : (fun s => e (![Real.cos (x s), Real.sin (x s)])) =
      (fun s => (c2s (Circle.exp (x s))).val) := by
    funext s
    apply PiLp.ext
    intro i
    obtain ⟨h₀, h₁⟩ := angularPlane_coordinates (x s)
    fin_cases i
    · exact h₀.symm
    · exact h₁.symm
  rw [← hp]
  exact (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h)

private theorem radial_angularVelocity (i j : Fin 4) (s a : ℝ) :
    radial i j (WithLp.toLp 2 ![-Real.sin s * a, Real.cos s * a]) =
      (a : ℂ) • azimuth i j (c2s (Circle.exp s)).val := by
  obtain ⟨h₀, h₁⟩ := angularPlane_coordinates s
  unfold radial azimuth
  rw [h₀, h₁]
  change ((-Real.sin s * a : ℝ) : ℂ) • gamma i +
    ((Real.cos s * a : ℝ) : ℂ) • gamma j =
    (a : ℂ) • (-(Real.sin s : ℂ) • gamma i + (Real.cos s : ℂ) • gamma j)
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, smul_add, smul_smul]
  rw [mul_comm (-(Real.sin s : ℂ)) (a : ℂ), mul_comm (Real.cos s : ℂ) (a : ℂ)]

/-- The derivative of the recovered product-plane path has its two angular speeds
as coefficients of the corresponding azimuthal Clifford axes. -/
theorem productVector_deriv_angularPath {x y : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t) :
    let p := fun s => ((c2s (Circle.exp (x s))).val, (c2s (Circle.exp (y s))).val)
    productVector (deriv p t) =
      (Complex.ofReal (deriv x t)) • productAxes (p t) 1 +
        (Complex.ofReal (deriv y t)) • productAxes (p t) 3 := by
  dsimp only
  rw [((hasDerivAt_angularPlane hx).prodMk (hasDerivAt_angularPlane hy)).deriv]
  exact congrArg₂ (· + ·) (radial_angularVelocity 0 1 _ _) (radial_angularVelocity 2 3 _ _)

end SKEFTHawking.SurfaceAdapted
