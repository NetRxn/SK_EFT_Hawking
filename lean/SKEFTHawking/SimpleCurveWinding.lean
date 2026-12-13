import SKEFTHawking.ChordWinding

/-!
# Tangent winding of a simple lifted curve

The mean derivative interpolates between the velocity and a rescaled
chord. Simplicity keeps the chord nonzero. A full period gives a constant
chord for a nonzero displacement, and a half period gives an antipodal
family for zero displacement. A second homotopy, with half the displacement
subtracted, excludes a nonzero even period vector on the torus.
-/
namespace SKEFTHawking.SurfaceAdapted
open CircleWindingCocycle
noncomputable section

def meanVelocity (γ : ℝ → ℂ) (s t : ℝ) : ℂ :=
  ∫ u in (0:ℝ)..1, deriv γ (t + s*u)

theorem meanVelocity_cont {γ : ℝ → ℂ} (hc : ContDiff ℝ 1 γ) :
    Continuous (Function.uncurry (meanVelocity γ)) := by
  have h := hc.continuous_deriv le_rfl
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) u ↦ deriv γ (p.2 + p.1*u))
  unfold Function.uncurry
  exact h.comp (by fun_prop)

theorem meanVelocity_zero (γ : ℝ → ℂ) (t : ℝ) : meanVelocity γ 0 t = deriv γ t := by
  simp [meanVelocity]

theorem meanVelocity_chord {γ : ℝ → ℂ} (hc : ContDiff ℝ 1 γ) (s t : ℝ) :
    s • meanVelocity γ s t = γ (t+s) - γ t := by
  unfold meanVelocity
  rw [← intervalIntegral.integral_smul]
  have hd (u : ℝ) : HasDerivAt (fun v ↦ γ (t + s*v)) (s • deriv γ (t+s*u)) u := by
    have hu : HasDerivAt (fun v : ℝ ↦ t + s*v) s u := by
      simpa using ((hasDerivAt_id' u).const_mul s).const_add t
    exact ((hc.differentiable (by simp) (t+s*u)).hasDerivAt).scomp u hu
  have h := hc.continuous_deriv le_rfl
  have hi : Continuous (fun u : ℝ ↦ s • deriv γ (t + s*u)) := by fun_prop
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    (hi.intervalIntegrable 0 1)

variable {γ : ℝ → ℂ} {w : ℂ}

theorem velocity_period (hc : ContDiff ℝ 1 γ) (hp : ∀ t, γ (t+1) = γ t + w) (t : ℝ) :
    deriv γ (t+1) = deriv γ t := by
  have hd := hc.differentiable (by simp)
  have h : HasDerivAt (fun u ↦ γ (u+1)) (deriv γ (t+1)) t := by
    simpa [Function.comp_def] using (hd (t+1)).hasDerivAt.scomp t ((hasDerivAt_id' t).add_const 1)
  simp only [hp] at h
  exact h.unique ((hd t).hasDerivAt.add_const w)

theorem mean_period (hc : ContDiff ℝ 1 γ) (hp : ∀ t, γ (t+1) = γ t + w) (s t : ℝ) :
    meanVelocity γ s (t+1) = meanVelocity γ s t := by
  unfold meanVelocity
  simp only [add_right_comm t 1, velocity_period hc hp]

private theorem scaled_cont {F : ℝ → ℝ → ℂ} (h : Continuous (Function.uncurry F)) (r : ℝ) :
    Continuous (Function.uncurry (fun s t ↦ F (s * r) t)) :=
  h.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd)

private theorem slice_cont {F : ℝ → ℝ → ℂ} (h : Continuous (Function.uncurry F)) (r : ℝ) :
    Continuous (F r) :=
  h.comp (continuous_const.prodMk continuous_id)

theorem tangent_to_chord (hc : ContDiff ℝ 1 γ) (hp : ∀ t, γ (t+1) = γ t + w)
    (hr : ∀ t, deriv γ t ≠ 0)
    {r : ℝ} (hr' : 0 < r) (hs : ∀ t s : ℝ, 0 < s → s ≤ r → γ (t+s) ≠ γ t) :
    ∃ (g : ℝ → Circle) (cg : Continuous g),
      (∀ t, ∃ h : meanVelocity γ r t ≠ 0, g t = direction _ h) ∧
      windMap (sampleCircle (fun t ↦ direction _ (hr t))
        (direction_cont (hc.continuous_deriv le_rfl) hr)) = windMap (sampleCircle g cg) := by
  let H : ℝ → ℝ → ℂ := fun s t ↦ meanVelocity γ (s*r) t
  have cn : Continuous (Function.uncurry H) :=
    scaled_cont (meanVelocity_cont hc) r
  have hn (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) (t : ℝ) : H s t ≠ 0 := by
    rcases h.1.eq_or_lt with h0|h0
    · simpa [H,← h0,meanVelocity_zero] using hr t
    intro hz
    have e := meanVelocity_chord hc (s*r) t
    unfold H at hz
    rw [hz,smul_zero] at e
    exact hs t _ (mul_pos h0 hr') (mul_le_of_le_one_left hr'.le h.2) (sub_eq_zero.mp e.symm)
  have hn' (t : ℝ) : meanVelocity γ r t ≠ 0 := by simpa [H] using hn 1 (by simp) t
  refine ⟨_, direction_cont (show Continuous (meanVelocity γ r) from
    slice_cont (meanVelocity_cont hc) r) hn', fun t ↦ ⟨_,rfl⟩, ?_⟩
  apply chord_wind H cn (fun _ _ ↦ mean_period hc hp _ _) hn
  · intro t; simp [H,meanVelocity_zero]
  · intro t; simp [H]

theorem simple_velocity_parity (hc : ContDiff ℝ 1 γ) (hp : ∀ t, γ (t+1) = γ t + w)
    (hr : ∀ t, deriv γ t ≠ 0)
    (hs : ∀ t s : ℝ, 0 < s → s < 1 → γ (t+s) ≠ γ t) :
    Odd (windMap (sampleCircle (fun t ↦ direction _ (hr t))
        (direction_cont (hc.continuous_deriv le_rfl) hr))) ↔ w = 0 := by
  by_cases hw : w = 0
  · obtain ⟨g,cg,hg,he⟩ := tangent_to_chord hc hp hr (r := 1/2) (by norm_num)
      (fun t s h0 h1 ↦ hs t s h0 (by linarith))
    rw [he]
    refine iff_of_true (odd_half_period g cg ?_) hw
    intro t
    obtain ⟨h1,e1⟩ := hg (t+1/2)
    obtain ⟨h0,e0⟩ := hg t
    have heq : meanVelocity γ (1/2) (t+1/2) = -meanVelocity γ (1/2) t := by
      apply smul_right_injective ℂ (by norm_num : (1/2:ℝ) ≠ 0)
      dsimp only
      rw [smul_neg,meanVelocity_chord hc,meanVelocity_chord hc,
        show t+1/2+1/2 = t+1 by ring, hp, hw, add_zero,neg_sub]
    rw [e1,e0]
    simp only [heq]
    exact direction_neg _ h0
  · have hs' (t s : ℝ) (h0 : 0 < s) (h1 : s ≤ 1) : γ (t+s) ≠ γ t := by
      rcases h1.eq_or_lt with rfl|hl
      · rw [hp]; simpa
      exact hs _ _ h0 hl
    obtain ⟨g,cg,hg,he⟩ := tangent_to_chord hc hp hr zero_lt_one hs'
    have h (t : ℝ) : meanVelocity γ 1 t = w := by
      simpa [hp] using meanVelocity_chord hc 1 t
    have hg' (t : ℝ) : g t = direction w hw := by
      obtain ⟨h0,e⟩ := hg t
      simpa only [h] using e
    rw [he,wind_const g cg (fun t ↦ (hg' t).trans (hg' 0).symm)]
    simp [hw]

theorem half_displacement (hc : Continuous γ) (hp : ∀ t, γ (t+1) = γ t + w)
    (hs : ∀ t s : ℝ, 0 < s → s < 1 → γ (t+s) - γ t ≠ w/2) : w = 0 := by
  by_contra hw
  let H : ℝ → ℝ → ℂ := fun s t ↦ γ (t+s/2) - γ t - w/2
  have cn : Continuous (Function.uncurry H) := by unfold Function.uncurry H; fun_prop
  have hn (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) (t : ℝ) : H s t ≠ 0 := by
    rcases h.1.eq_or_lt with h0|h0
    · simp [H,← h0,hw]
    exact sub_ne_zero.mpr (hs _ _ (by positivity) (by linarith [h.2]))
  have per (s t : ℝ) : H s (t+1) = H s t := by
    unfold H
    rw [add_right_comm t 1, hp, hp]
    abel
  let F := fun s (h : s ∈ Set.Icc (0:ℝ) 1) t ↦ direction _ (hn s h t)
  have c (s) (h) : Continuous (F s h) :=
    direction_cont (cn.comp (continuous_const.prodMk continuous_id)) (hn s h)
  have he := chord_wind H cn per hn _ _ (c 0 (by simp)) (c 1 (by simp))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h0 := wind_const _ (c 0 (by simp)) (by intro t; simp [F,H])
  have h1 := odd_half_period _ (c 1 (by simp)) (by
    intro t
    have hh : H 1 (t+1/2) = -H 1 t := by
      unfold H
      rw [show t+1/2+1/2 = t+1 by ring, hp]
      ring
    simp only [F,hh]
    exact direction_neg _ (hn 1 (by simp) t))
  rw [← he,h0] at h1
  simp at h1

end
end SKEFTHawking.SurfaceAdapted
