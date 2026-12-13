import SKEFTHawking.TorusWindingCoordinates

/-!
# Angular lifts and periods of the product torus

The two circle coverings give angular lifts on the real line. When the
projected path is one-periodic, the lift translates by a fixed integral
multiple of a full turn in each plane.
-/

namespace SKEFTHawking.SurfaceAdapted

open CircleWindingCocycle KummerHomologyT2 KummerHomologyT4

noncomputable section

/-- The two ordered angular coordinates project to the existing sphere factors. -/
def torusAngularProjection (z : ℂ) : ↑TwoTorus :=
  (c2s (Circle.exp z.re), c2s (Circle.exp z.im))

private theorem exists_realAngularLift (f : C(ℝ, Circle)) :
    ∃ g : C(ℝ, ℝ), ∀ t, Circle.exp (g t) = f t := by
  obtain ⟨g, ⟨_, hg⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 _ (Circle.exp_arg (f 0))
  exact ⟨g, congrFun hg⟩

/-- Every continuous torus path on the real line admits a continuous angular lift. -/
theorem exists_torusAngularLift (f : ℝ → ↑TwoTorus) (hf : Continuous f) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ ∀ t, torusAngularProjection (γ t) = f t := by
  let f₁ : C(ℝ, Circle) :=
    ⟨fun t ↦ s2c (f t).1, s2c.continuous.comp (continuous_fst.comp hf)⟩
  let f₂ : C(ℝ, Circle) :=
    ⟨fun t ↦ s2c (f t).2, s2c.continuous.comp (continuous_snd.comp hf)⟩
  obtain ⟨x, hx⟩ := exists_realAngularLift f₁
  obtain ⟨y, hy⟩ := exists_realAngularLift f₂
  refine ⟨fun t ↦ Complex.mk (x t) (y t), ?_, fun t ↦ Prod.ext ?_ ?_⟩
  · change Continuous (Complex.equivRealProdCLM.symm ∘ fun t ↦ (x t, y t))
    exact Complex.equivRealProdCLM.symm.continuous.comp (x.continuous.prodMk y.continuous)
  · change c2s (Circle.exp (x t)) = (f t).1
    rw [hx]
    exact circleHomeoSph1.apply_symm_apply _
  · change c2s (Circle.exp (y t)) = (f t).2
    rw [hy]
    exact circleHomeoSph1.apply_symm_apply _

private theorem circleAngularPeriod (x : ℝ → ℝ) (hx : Continuous x)
    (hp : Function.Periodic (Circle.exp ∘ x) 1) :
    ∃ m : ℤ, ∀ t, x (t + 1) = x t + m * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hp 0)
  have hExp :
      Circle.exp ∘ (fun t : ℝ ↦ x (t + 1)) =
        Circle.exp ∘ (fun t ↦ x t + m * (2 * Real.pi)) := by
    funext t
    change Circle.exp (x (t + 1)) = Circle.exp (x t + m * (2 * Real.pi))
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact hp t
  have hShift := Circle.isCoveringMap_exp.eq_of_comp_eq
    (hx.comp (continuous_id.add continuous_const)) (hx.add continuous_const) hExp 0 hm
  exact ⟨m, congrFun hShift⟩

/-- A one-periodic torus projection forces one fixed lattice translation of any continuous lift. -/
theorem torusAngularPeriod (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hp : Function.Periodic (torusAngularProjection ∘ γ) 1) :
    ∃ (w : ℂ) (m n : ℤ), (∀ t, γ (t + 1) = γ t + w) ∧
      w.re = m * (2 * Real.pi) ∧ w.im = n * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := circleAngularPeriod (fun t ↦ (γ t).re)
    (Complex.continuous_re.comp hγ)
    (fun t ↦ circleHomeoSph1.injective (congrArg Prod.fst (hp t)))
  obtain ⟨n, hn⟩ := circleAngularPeriod (fun t ↦ (γ t).im)
    (Complex.continuous_im.comp hγ)
    (fun t ↦ circleHomeoSph1.injective (congrArg Prod.snd (hp t)))
  refine ⟨Complex.mk (m * (2 * Real.pi)) (n * (2 * Real.pi)), m, n, ?_, rfl, rfl⟩
  exact fun t ↦ Complex.ext (hm t) (hn t)

end

end SKEFTHawking.SurfaceAdapted
