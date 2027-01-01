/-
Copyright (c) 2026 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
-/
import SKEFTHawking.AreaTheoremCurveTheoretic
import SKEFTHawking.RaychaudhuriEquation
import SKEFTHawking.OpticalFocusing
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The expansion of a future-complete null generator is never negative

`AreaTheoremCurveTheoretic.horizon_area_curve_monotone` takes `θ ≥ 0` as a field of
`IsHorizonAreaCurve`. This module derives that field from the focusing inequality
`θ' ≤ -c θ²` and from the assumption that the generator runs over the whole half line `[0, ∞)`.
It also bounds the shrinking of the area when the generator is only known to last until a finite
parameter `L`, and when the null energy condition fails by a bounded amount `ε`.

The input is `OpticalFocusing.affine_interval_bound`: an expansion that is negative at `a` and
obeys the focusing inequality on `[a, b]` satisfies `c (b - a) < -1 / θ(a)`.

## Main statements

* `expansion_nonneg_of_complete`: `θ ≥ 0` on a complete generator.
* `area_monotoneOn_of_complete`: the area is monotone on `[0, ∞)`, without the field
  `theta_nonneg`; `area_monotoneOn_of_raychaudhuri` takes the focusing inequality, with
  `c = 1 / (n - 1)`, from the Raychaudhuri identity along the generator.
* `expansion_ge_until`, `area_ge_until`: the bounds on `[0, L)`, attained for every `c > 0` by
  `A = (L - λ)^(1/c)` (`closingPower_isGeneratorOn`, `closingPower_attains`). For `c = 1/2` this is
  a light cone that closes on its tip (`lightCone_isGeneratorOn`, `lightCone_attains`).
* `expansion_ge_of_complete`, `area_ge_of_complete`: the bounds for `θ' ≤ -c θ² + ε`, attained by
  the constant expansion (`constExpansion_isGeneratorOn`, `constExpansion_attains`).

## Scope

The parameter `λ` is the affine parameter of the generator. It is not the time of an observer at
infinity, so the exponential bound is not a rate in that time.

There is no metric. In the statements on a manifold `k` is any vector field, the expansion `θ`, the
shear and twist terms and `R_kk` are scalar functions, and the Raychaudhuri identity and `A' = θ A`
are hypotheses. That `k` is null and geodesic and that the scalars are those of a congruence is not
expressed.

The statements concern one generator with a differentiable expansion. The total area of a horizon
with many generators is not treated. What is not proved here is the manifold part of the area
theorem: Penrose's theorem gives generators without future end points; completeness is a further
assumption.

## References

* S. W. Hawking, *Phys. Rev. Lett.* **26**, 1344 (1971).
* R. Penrose, in *Battelle Rencontres*, ed. DeWitt and Wheeler (Benjamin, 1968).
* S. W. Hawking, G. F. R. Ellis, *The Large Scale Structure of Space-Time* (1973), section 9.2.
-/

namespace SKEFTHawking.HorizonFocusing

open Set Filter Topology
open SKEFTHawking.AreaTheoremCurveTheoretic SKEFTHawking.RaychaudhuriEquation

/-! ## The expansion -/

/-- **Lower bound for the expansion before the parameter `L`.** If `θ' ≤ -c θ² + ε` on `(a, L)`
with `c > 0`, then `θ(x) ≥ -√(ε/c) - 1/(c (L - x))`. For `ε = 0` the bound is attained
(`closingPower_isGeneratorOn`); for `ε > 0` it is not sharp, the extremal solution being
`-√(ε/c) coth(√(c ε) (L - x))`. No sign of `ε` is needed, since `√` vanishes on negative numbers.

The proof shifts the expansion: `φ = θ + √(ε/c)` obeys `φ' ≤ -c φ²` as long as `φ ≤ 0`, a negative
`φ` stays negative, and `OpticalFocusing.affine_interval_bound` applies to `φ`. -/
theorem expansion_ge_before {c ε a L x : ℝ} {θ : ℝ → ℝ} (hc : 0 < c)
    (hd : ∀ t ∈ Ioo a L, DifferentiableAt ℝ θ t)
    (hf : ∀ t ∈ Ioo a L, deriv θ t ≤ -c * θ t ^ 2 + ε) (hx : x ∈ Ioo a L) :
    -√(ε / c) - 1 / (c * (L - x)) ≤ θ x := by
  by_contra! h
  set s := √(ε / c) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hcs : ε ≤ c * s ^ 2 := by
    have h1 : ε / c ≤ s ^ 2 := by
      rcases le_total 0 (ε / c) with h0 | h0
      · exact (Real.sq_sqrt h0).ge
      · exact h0.trans (sq_nonneg s)
    rwa [div_le_iff₀' hc] at h1
  have hLx : 0 < L - x := sub_pos.mpr hx.2
  have hp : 0 < 1 / (c * (L - x)) := by positivity
  have hneg : θ x + s < 0 := by linarith
  have hinv : (θ x + s)⁻¹ < 0 := inv_lt_zero.mpr hneg
  have hlt : -(θ x + s)⁻¹ < c * (L - x) := by
    have h1 : 1 / (c * (L - x)) < -(θ x + s) := by linarith
    have h2 := one_div_lt_one_div_of_lt hp h1
    rw [one_div_one_div, one_div, inv_neg] at h2
    exact h2
  obtain ⟨y, hy⟩ : ∃ y, y = x + -(θ x + s)⁻¹ / c := ⟨_, rfl⟩
  have hcy : c * (y - x) = -(θ x + s)⁻¹ := by rw [hy]; field_simp; ring
  have hxy : x ≤ y := by
    by_contra! h1
    nlinarith
  have hyL : y < L := by
    by_contra! h1
    nlinarith
  have hsub : ∀ t ∈ Icc x y, t ∈ Ioo a L := fun t ht =>
    ⟨hx.1.trans_le ht.1, ht.2.trans_lt hyL⟩
  have hder : ∀ t ∈ Icc x y, HasDerivAt (fun u => θ u + s) (deriv θ t) t := fun t ht =>
    (hd t (hsub t ht)).hasDerivAt.add_const s
  have hG : ∀ t ∈ Icc x y, HasDerivAt (fun u => (θ u + s) * Real.exp (-(2 * c * s) * u))
      ((deriv θ t - 2 * c * s * (θ t + s)) * Real.exp (-(2 * c * s) * t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => -(2 * c * s) * u) (-(2 * c * s)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(2 * c * s))
    exact ((hder t ht).mul h1.exp).congr_deriv (by ring)
  have hanti : AntitoneOn (fun u => (θ u + s) * Real.exp (-(2 * c * s) * u)) (Icc x y) :=
    antitoneOn_of_deriv_nonpos (convex_Icc x y)
      (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hG t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hG t ht').deriv]
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
        nlinarith [hf t (hsub t ht'), mul_nonneg hc.le (sq_nonneg (θ t + s))])
  have hstay : ∀ t ∈ Icc x y, θ t + s < 0 := by
    intro t ht
    have h1 := hanti ⟨le_rfl, hxy⟩ ht ht.1
    have h2 : (θ x + s) * Real.exp (-(2 * c * s) * x) < 0 :=
      mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
    exact neg_of_mul_neg_left (h1.trans_lt h2) (Real.exp_pos _).le
  have hcontra := OpticalFocusing.affine_interval_bound (θ := fun u => θ u + s) hxy hc hneg hder
    (fun t ht => by
      have h1 := hf t (hsub t ht)
      have h2 : c * s * (θ t + s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc.le hs0) (hstay t ht).le
      nlinarith)
  exact absurd hcy hcontra.ne

/-- **Expansion of a complete generator with bounded negative energy.** If `θ' ≤ -c θ² + ε` on
`(a, ∞)` with `c > 0`, then `θ ≥ -√(ε/c)` on `(a, ∞)`. The constant `θ = -√(ε/c)` attains it
(`constExpansion_isGeneratorOn`). -/
theorem expansion_ge_of_complete {c ε a x : ℝ} {θ : ℝ → ℝ} (hc : 0 < c)
    (hd : ∀ t ∈ Ioi a, DifferentiableAt ℝ θ t)
    (hf : ∀ t ∈ Ioi a, deriv θ t ≤ -c * θ t ^ 2 + ε) (hx : x ∈ Ioi a) :
    -√(ε / c) ≤ θ x := by
  by_contra! h
  have hδ : 0 < -√(ε / c) - θ x := by linarith
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = -√(ε / c) - θ x := ⟨_, rfl⟩
  rw [← hδe] at hδ
  have hL : 0 < 2 / (c * δ) := by positivity
  have hb := expansion_ge_before (a := a) (L := x + 2 / (c * δ)) hc (fun t ht => hd t ht.1)
    (fun t ht => hf t ht.1) ⟨hx, by linarith⟩
  have he : 1 / (c * (x + 2 / (c * δ) - x)) = δ / 2 := by
    rw [add_sub_cancel_left]; field_simp
  rw [he] at hb
  linarith

/-- **A complete generator never converges.** If `θ` is continuous on `[a, ∞)`, differentiable on
`(a, ∞)`, and `θ' ≤ -c θ²` there with `c > 0`, then `θ ≥ 0` on `[a, ∞)`. The expansion
`2 / (1 + λ)` of an opening light cone is an instance with `c = 1/2`
(`openingCone_isGeneratorOn`). Completeness cannot be dropped: see `lightCone_isGeneratorOn`. -/
theorem expansion_nonneg_of_complete {c a x : ℝ} {θ : ℝ → ℝ} (hc : 0 < c)
    (hcont : ContinuousOn θ (Ici a)) (hd : ∀ t ∈ Ioi a, DifferentiableAt ℝ θ t)
    (hf : ∀ t ∈ Ioi a, deriv θ t ≤ -c * θ t ^ 2) (hx : x ∈ Ici a) : 0 ≤ θ x := by
  have hopen : ∀ t ∈ Ioi a, 0 ≤ θ t := fun t ht => by
    simpa using expansion_ge_of_complete (ε := 0) hc hd (by simpa using hf) ht
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hlt
  · exact ge_of_tendsto ((hcont a hx).mono Ioi_subset_Ici_self).tendsto
      (eventually_mem_nhdsWithin.mono hopen)
  · exact hopen x hlt

/-! ## The area along a generator -/

/-- Comparison for `A' = θ A` with `A ≥ 0`: if `W > 0` solves `W' = w W` and `w ≤ θ`, then
`A / W` does not decrease. -/
theorem area_ge_of_comparison {A θ W w : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hA : ContinuousOn A (Icc x y)) (hW : ContinuousOn W (Icc x y))
    (hA0 : ∀ t ∈ Ioo x y, 0 ≤ A t) (hWpos : ∀ t ∈ Icc x y, 0 < W t)
    (hA' : ∀ t ∈ Ioo x y, HasDerivAt A (θ t * A t) t)
    (hW' : ∀ t ∈ Ioo x y, HasDerivAt W (w t * W t) t) (hw : ∀ t ∈ Ioo x y, w t ≤ θ t) :
    A x * (W y / W x) ≤ A y := by
  have hder : ∀ t ∈ Ioo x y, HasDerivAt (fun u => A u / W u) ((θ t - w t) * A t / W t) t := by
    intro t ht
    have hne : W t ≠ 0 := (hWpos t (Ioo_subset_Icc_self ht)).ne'
    exact ((hA' t ht).div (hW' t ht) hne).congr_deriv (by field_simp)
  have hmono : MonotoneOn (fun u => A u / W u) (Icc x y) :=
    monotoneOn_of_deriv_nonneg (convex_Icc x y)
      (hA.div hW fun t ht => (hWpos t ht).ne')
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hder t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hder t ht).deriv]
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hw t ht)) (hA0 t ht))
          (hWpos t (Ioo_subset_Icc_self ht)).le)
  have h := hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  have hy := hWpos y ⟨hxy, le_rfl⟩
  have h' : A x / W x * W y ≤ A y := (le_div_iff₀ hy).mp h
  calc A x * (W y / W x) = A x / W x * W y := by ring
    _ ≤ A y := h'

/-- **A null generator over the parameter set `S`.** The area density `A ≥ 0` is continuous on `S`
and obeys `A' = θ A` in the interior, where the expansion `θ` is differentiable and obeys
`θ' ≤ -c θ² + ε`. The number `ε` bounds the violation of the null energy condition; `ε = 0` is the
classical case. The set `S = Ici 0` says that the generator is complete to the future and meets no
caustic, `S = Ico 0 L` that it is only known to last until `L`. In contrast to
`IsHorizonAreaCurve`, the sign of `θ` is not assumed. -/
structure IsGeneratorOn (c ε : ℝ) (A θ : ℝ → ℝ) (S : Set ℝ) : Prop where
  /-- The area density is not negative. -/
  area_nonneg : ∀ t ∈ S, 0 ≤ A t
  /-- The area density is continuous up to the boundary of the parameter set. -/
  area_continuousOn : ContinuousOn A S
  /-- The expansion is the logarithmic derivative of the area density. -/
  area_evolution : ∀ t ∈ interior S, HasDerivAt A (θ t * A t) t
  /-- The expansion is differentiable: no caustic inside the parameter set. -/
  expansion_differentiableAt : ∀ t ∈ interior S, DifferentiableAt ℝ θ t
  /-- The focusing inequality, with violation at most `ε`. -/
  focusing : ∀ t ∈ interior S, deriv θ t ≤ -c * θ t ^ 2 + ε

/-- A complete generator with focusing inequality `θ' ≤ -c θ²`, `c > 0`, satisfies
`IsHorizonAreaCurve` on every `[0, L]`; the field `theta_nonneg` is derived. -/
theorem IsGeneratorOn.isHorizonAreaCurve {c L : ℝ} {A θ : ℝ → ℝ} (hc : 0 < c)
    (h : IsGeneratorOn c 0 A θ (Ici 0)) (hL : 0 ≤ L) : IsHorizonAreaCurve A θ L where
  domain_nonneg := hL
  A_nonneg t ht := h.area_nonneg t ht.1
  A_continuous := h.area_continuousOn.mono fun _ ht => ht.1
  A_evolution t ht := h.area_evolution t (by rw [interior_Ici]; exact ht.1)
  theta_nonneg t ht := by
    have h1 := h.expansion_differentiableAt
    have h2 := h.focusing
    rw [interior_Ici] at h1 h2
    simpa using expansion_ge_of_complete hc h1 h2 (mem_Ioi.mpr ht.1)

/-- **Area theorem for one complete generator.** If the generator runs over `[0, ∞)` and
`θ' ≤ -c θ²` with `c > 0`, its area density is monotone on `[0, ∞)`. The expansion may have any
sign in the hypotheses. Instance: `openingCone_isGeneratorOn`. -/
theorem area_monotoneOn_of_complete {c : ℝ} {A θ : ℝ → ℝ} (hc : 0 < c)
    (h : IsGeneratorOn c 0 A θ (Ici 0)) : MonotoneOn A (Ici 0) := fun _ hx y hy hxy =>
  horizon_area_curve_monotone (h.isHorizonAreaCurve hc (L := y) hy) ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy

/-- **Expansion of a generator that lasts until `L`.** With `θ' ≤ -c θ²` on `(0, L)` and `c > 0`,
`θ(x) ≥ -1 / (c (L - x))`. The generator of `closingPower_isGeneratorOn` attains it for every
`c > 0`. -/
theorem expansion_ge_until {c L x : ℝ} {A θ : ℝ → ℝ} (hc : 0 < c)
    (h : IsGeneratorOn c 0 A θ (Ico 0 L)) (hx : x ∈ Ioo 0 L) :
    -(1 / (c * (L - x))) ≤ θ x := by
  have h1 := h.expansion_differentiableAt
  have h2 := h.focusing
  rw [interior_Ico] at h1 h2
  simpa using expansion_ge_before hc h1 h2 hx

/-- **Area of a generator that lasts until `L`.** With `θ' ≤ -c θ²` on `(0, L)` and `c > 0`, for
`0 ≤ x ≤ y < L`, `A(y) ≥ A(x) ((L - y) / (L - x))^(1/c)`, attained for every `c > 0`
(`closingPower_attains`). For the coefficient `c = 1/2` of a null congruence in four dimensions the
exponent is `2`, and the extremal case is a closing light cone (`lightCone_attains`). The factor
tends to `1` as `L → ∞` (`tendsto_finite_factor`). -/
theorem area_ge_until {c L x y : ℝ} {A θ : ℝ → ℝ} (hc : 0 < c)
    (h : IsGeneratorOn c 0 A θ (Ico 0 L)) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < L) :
    A x * ((L - y) / (L - x)) ^ (1 / c) ≤ A y := by
  have hsub : Icc x y ⊆ Ico 0 L := fun t ht => ⟨hx.trans ht.1, ht.2.trans_lt hy⟩
  have hint : ∀ t ∈ Ioo x y, t ∈ Ioo 0 L := fun t ht => ⟨hx.trans_lt ht.1, ht.2.trans hy⟩
  have hpos : ∀ t ∈ Icc x y, 0 < L - t := fun t ht => sub_pos.mpr (hsub ht).2
  have hev := h.area_evolution
  rw [interior_Ico] at hev
  have key := area_ge_of_comparison (W := fun t => (L - t) ^ (1 / c))
    (w := fun t => -(1 / (c * (L - t)))) hxy (h.area_continuousOn.mono hsub)
    (ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (hpos t ht).ne')
    (fun t ht => h.area_nonneg t (hsub (Ioo_subset_Icc_self ht)))
    (fun t ht => Real.rpow_pos_of_pos (hpos t ht) _) (fun t ht => hev t (hint t ht))
    (fun t ht => by
      have hp := hpos t (Ioo_subset_Icc_self ht)
      have h1 : HasDerivAt (fun u : ℝ => L - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub L
      refine (h1.rpow_const (p := 1 / c) (Or.inl hp.ne')).congr_deriv ?_
      rw [Real.rpow_sub_one hp.ne']
      field_simp)
    (fun t ht => expansion_ge_until hc h (hint t ht))
  rwa [Real.div_rpow (hpos y ⟨hxy, le_rfl⟩).le (hpos x ⟨le_rfl, hxy⟩).le]

/-- The factor of `area_ge_until` tends to `1` as `L → ∞`, so the finite bounds return
`A(x) ≤ A(y)` for a complete generator. -/
theorem tendsto_finite_factor (c x y : ℝ) :
    Tendsto (fun L : ℝ => ((L - y) / (L - x)) ^ (1 / c)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun L : ℝ => 1 - (y - x) / (L - x)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-x) tendsto_id))
  rw [sub_zero] at h1
  have h2 : Tendsto (fun L : ℝ => (L - y) / (L - x)) atTop (𝓝 1) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop x] with L hL
    have : L - x ≠ 0 := (sub_pos.mpr hL).ne'
    field_simp
    ring
  simpa using h2.rpow_const (p := 1 / c) (Or.inl one_ne_zero)

/-- **Area of a complete generator with bounded negative energy.** With `θ' ≤ -c θ² + ε` on
`(0, ∞)` and `c > 0`, for `0 ≤ x ≤ y`, `A(y) ≥ A(x) exp(-√(ε/c) (y - x))`. Here `x` and `y` are
affine parameters. The constant expansion `-√(ε/c)` attains the bound
(`constExpansion_attains`). -/
theorem area_ge_of_complete {c ε x y : ℝ} {A θ : ℝ → ℝ} (hc : 0 < c)
    (h : IsGeneratorOn c ε A θ (Ici 0)) (hx : 0 ≤ x) (hxy : x ≤ y) :
    A x * Real.exp (-√(ε / c) * (y - x)) ≤ A y := by
  have hsub : Icc x y ⊆ Ici 0 := fun t ht => hx.trans ht.1
  have hev := h.area_evolution
  have h1 := h.expansion_differentiableAt
  have h2 := h.focusing
  rw [interior_Ici] at hev h1 h2
  have key := area_ge_of_comparison (W := fun t => Real.exp (-√(ε / c) * t))
    (w := fun _ => -√(ε / c)) hxy (h.area_continuousOn.mono hsub) (by fun_prop)
    (fun t ht => h.area_nonneg t (hsub (Ioo_subset_Icc_self ht)))
    (fun t _ => Real.exp_pos _) (fun t ht => hev t (hx.trans_lt ht.1))
    (fun t _ => by
      have h3 : HasDerivAt (fun u : ℝ => -√(ε / c) * u) (-√(ε / c)) t := by
        simpa using (hasDerivAt_id t).const_mul (-√(ε / c))
      exact h3.exp.congr_deriv (by ring))
    (fun t ht => expansion_ge_of_complete hc h1 h2 (hx.trans_lt ht.1))
  rwa [← Real.exp_sub, ← mul_sub] at key

/-! ## Examples that attain the bounds -/

/-- An opening light cone, `A = (1 + λ)²` and `θ = 2 / (1 + λ)`, is a complete generator with
`c = 1/2` and no violation of the energy condition. -/
theorem openingCone_isGeneratorOn :
    IsGeneratorOn (1 / 2) 0 (fun t => (1 + t) ^ 2) (fun t => 2 / (1 + t)) (Ici 0) := by
  have hder : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun u : ℝ => 2 / (1 + u)) (-2 / (1 + t) ^ 2) t := by
    intro t ht
    have h0 : (1 + t) ≠ 0 := by have := mem_Ioi.mp ht; positivity
    exact ((hasDerivAt_const t (2 : ℝ)).div ((hasDerivAt_id t).const_add 1) h0).congr_deriv
      (by simp)
  refine ⟨fun t _ => sq_nonneg _, by fun_prop, ?_, ?_, ?_⟩ <;> rw [interior_Ici] <;> intro t ht
  · have h0 : (1 + t) ≠ 0 := by have := mem_Ioi.mp ht; positivity
    exact (((hasDerivAt_id t).const_add 1).pow 2).congr_deriv (by simp; field_simp)
  · exact (hder t ht).differentiableAt
  · have h0 : (1 + t) ≠ 0 := by have := mem_Ioi.mp ht; positivity
    rw [(hder t ht).deriv]
    apply le_of_eq
    field_simp
    ring

/-- A light cone closing on its tip at `λ = L`, `A = (L - λ)²` and `θ = -2 / (L - λ)`, is a
generator on `[0, L)` with `c = 1/2`. Its area decreases, so the completeness in
`area_monotoneOn_of_complete` cannot be dropped. -/
theorem lightCone_isGeneratorOn (L : ℝ) :
    IsGeneratorOn (1 / 2) 0 (fun t => (L - t) ^ 2) (fun t => -2 / (L - t)) (Ico 0 L) := by
  have hder : ∀ t ∈ Ioo 0 L, HasDerivAt (fun u : ℝ => -2 / (L - u)) (-2 / (L - t) ^ 2) t := by
    intro t ht
    have h0 : L - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    exact ((hasDerivAt_const t (-2 : ℝ)).div ((hasDerivAt_id t).const_sub L) h0).congr_deriv
      (by simp)
  refine ⟨fun t _ => sq_nonneg _, by fun_prop, ?_, ?_, ?_⟩ <;> rw [interior_Ico] <;> intro t ht
  · have h0 : L - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    exact (((hasDerivAt_id t).const_sub L).pow 2).congr_deriv (by simp; field_simp)
  · exact (hder t ht).differentiableAt
  · have h0 : L - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    rw [(hder t ht).deriv]
    apply le_of_eq
    field_simp
    ring

/-- The closing light cone attains `expansion_ge_until` and `area_ge_until` with `c = 1/2`, at all
parameters before the tip. -/
theorem lightCone_attains {L x y : ℝ} (hx : x < L) (hy : y < L) :
    -2 / (L - x) = -(1 / (1 / 2 * (L - x))) ∧
      (L - x) ^ 2 * ((L - y) / (L - x)) ^ (1 / (1 / 2 : ℝ)) = (L - y) ^ 2 := by
  have h0 : L - x ≠ 0 := (sub_pos.mpr hx).ne'
  refine ⟨by field_simp, ?_⟩
  rw [show (1 / (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- For every `c > 0`, `A = (L - λ)^(1/c)` and `θ = -1 / (c (L - λ))` is a generator on `[0, L)`
with focusing coefficient `c`. Its expansion is the bound of `expansion_ge_until`. -/
theorem closingPower_isGeneratorOn {c : ℝ} (hc : 0 < c) (L : ℝ) :
    IsGeneratorOn c 0 (fun t => (L - t) ^ (1 / c)) (fun t => -(1 / (c * (L - t)))) (Ico 0 L) := by
  have hsub : ∀ t : ℝ, HasDerivAt (fun u : ℝ => L - u) (-1) t := fun t => by
    simpa using (hasDerivAt_id t).const_sub L
  have hder : ∀ t ∈ Ioo 0 L,
      HasDerivAt (fun u : ℝ => -(1 / (c * (L - u)))) (-(1 / (c * (L - t) ^ 2))) t := by
    intro t ht
    have h0 : L - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    refine ((hasDerivAt_const t (1 : ℝ)).div ((hsub t).const_mul c)
      (mul_ne_zero hc.ne' h0)).neg.congr_deriv ?_
    field_simp
    ring
  refine ⟨fun t ht => Real.rpow_nonneg (sub_pos.mpr ht.2).le _,
    ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (sub_pos.mpr ht.2).ne', ?_, ?_, ?_⟩ <;>
    rw [interior_Ico] <;> intro t ht
  · have h0 : L - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    refine ((hsub t).rpow_const (p := 1 / c) (Or.inl h0)).congr_deriv ?_
    rw [Real.rpow_sub_one h0]
    field_simp
  · exact (hder t ht).differentiableAt
  · have h0 : L - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    rw [(hder t ht).deriv]
    apply le_of_eq
    field_simp
    ring

/-- The area density `(L - λ)^(1/c)` attains `area_ge_until` at all parameters before `L`. -/
theorem closingPower_attains {L x y : ℝ} (c : ℝ) (hx : x < L) (hy : y < L) :
    (L - x) ^ (1 / c) * ((L - y) / (L - x)) ^ (1 / c) = (L - y) ^ (1 / c) := by
  have hx0 : 0 < L - x := sub_pos.mpr hx
  have hy0 : 0 < L - y := sub_pos.mpr hy
  rw [← Real.mul_rpow hx0.le (by positivity), mul_div_cancel₀ _ hx0.ne']

/-- The constant expansion `θ = -√(ε/c)` with `A = exp(-√(ε/c) λ)` is a complete generator with
violation `ε`, for all `c > 0` and `ε ≥ 0`. -/
theorem constExpansion_isGeneratorOn {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) :
    IsGeneratorOn c ε (fun t => Real.exp (-√(ε / c) * t)) (fun _ => -√(ε / c)) (Ici 0) where
  area_nonneg t _ := (Real.exp_pos _).le
  area_continuousOn := by fun_prop
  area_evolution t _ := by
    have h3 : HasDerivAt (fun u : ℝ => -√(ε / c) * u) (-√(ε / c)) t := by
      simpa using (hasDerivAt_id t).const_mul (-√(ε / c))
    exact h3.exp.congr_deriv (by ring)
  expansion_differentiableAt t _ := differentiableAt_const _
  focusing t _ := by
    have h : c * (ε / c) = ε := by field_simp
    rw [deriv_const, neg_sq, Real.sq_sqrt (by positivity)]
    linarith

/-- The constant expansion attains `area_ge_of_complete` at all parameters. -/
theorem constExpansion_attains (c ε x y : ℝ) :
    Real.exp (-√(ε / c) * x) * Real.exp (-√(ε / c) * (y - x)) = Real.exp (-√(ε / c) * y) := by
  rw [← Real.exp_add]
  ring_nf

/-! ## The focusing inequality from the Raychaudhuri identity -/

section Raychaudhuri

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Along an integral curve of `k`, the derivative of a function is its directional derivative
along `k`. -/
theorem hasDerivAt_comp_integralCurve {k : Π x : M, TangentSpace I x} {θ : M → ℝ} {γ : ℝ → M}
    {t : ℝ} (hγ : IsMIntegralCurveAt γ k t) (hθ : MDifferentiableAt I 𝓘(ℝ, ℝ) θ (γ t)) :
    HasDerivAt (θ ∘ γ) (mvfderiv I θ (γ t) (k (γ t))) t := by
  have h0 := (hθ.hasMFDerivAt.comp t hγ.hasMFDerivAt).hasFDerivAt
  have h1 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℝ) (f := θ ∘ γ) h0
  refine h1.congr_deriv ?_
  change mfderiv I 𝓘(ℝ, ℝ) θ (γ t) ((1 : ℝ) • k (γ t)) = mfderiv I 𝓘(ℝ, ℝ) θ (γ t) (k (γ t))
  rw [one_smul]

/-- **Generators from the Raychaudhuri identity, with `R_kk ≥ -ε`.** Along an integral curve of `k`
let the Raychaudhuri identity hold with vanishing twist, shear term `≥ 0` and Ricci contraction
`R_kk ≥ -ε`. Then the focusing inequality holds with `c = 1 / (n - 1)` and violation `ε`. All
hypotheses are required only on the curve; the identity holds there in particular if it holds
everywhere (`IsRaychaudhuriPair`). -/
theorem isGeneratorOn_of_raychaudhuri_ge {k : Π x : M, TangentSpace I x}
    {θ shear_sq twist_sq R_kk : M → ℝ} {n : ℕ} {ε : ℝ} {γ : ℝ → M} {A : ℝ → ℝ} {S : Set ℝ}
    (h_R : ∀ t ∈ interior S, mvfderiv I θ (γ t) (k (γ t)) =
      -(θ (γ t)) ^ 2 / ((n : ℝ) - 1) - shear_sq (γ t) + twist_sq (γ t) - R_kk (γ t))
    (h_HSO : ∀ t ∈ interior S, twist_sq (γ t) = 0)
    (h_shear_nonneg : ∀ t ∈ interior S, 0 ≤ shear_sq (γ t))
    (h_R_kk_ge : ∀ t ∈ interior S, -ε ≤ R_kk (γ t))
    (hγ : ∀ t ∈ interior S, IsMIntegralCurveAt γ k t)
    (hθ : ∀ t ∈ interior S, MDifferentiableAt I 𝓘(ℝ, ℝ) θ (γ t))
    (hA0 : ∀ t ∈ S, 0 ≤ A t) (hA : ContinuousOn A S)
    (hA' : ∀ t ∈ interior S, HasDerivAt A (θ (γ t) * A t) t) :
    IsGeneratorOn (1 / ((n : ℝ) - 1)) ε A (θ ∘ γ) S where
  area_nonneg := hA0
  area_continuousOn := hA
  area_evolution := hA'
  expansion_differentiableAt t ht :=
    (hasDerivAt_comp_integralCurve (hγ t ht) (hθ t ht)).differentiableAt
  focusing t ht := by
    rw [(hasDerivAt_comp_integralCurve (hγ t ht) (hθ t ht)).deriv,
      h_R t ht, h_HSO t ht]
    have h1 : -(θ (γ t)) ^ 2 / ((n : ℝ) - 1) = -(1 / ((n : ℝ) - 1)) * (θ ∘ γ) t ^ 2 := by
      simp only [Function.comp_apply]
      ring
    rw [h1]
    linarith [h_shear_nonneg t ht, h_R_kk_ge t ht]

/-- **Generators from the Raychaudhuri identity.** The case `R_kk ≥ 0` of
`isGeneratorOn_of_raychaudhuri_ge`: the focusing inequality holds with `ε = 0`, and again all
hypotheses are required only on the curve. -/
theorem isGeneratorOn_of_raychaudhuri {k : Π x : M, TangentSpace I x}
    {θ shear_sq twist_sq R_kk : M → ℝ} {n : ℕ} {γ : ℝ → M} {A : ℝ → ℝ} {S : Set ℝ}
    (h_R : ∀ t ∈ interior S, mvfderiv I θ (γ t) (k (γ t)) =
      -(θ (γ t)) ^ 2 / ((n : ℝ) - 1) - shear_sq (γ t) + twist_sq (γ t) - R_kk (γ t))
    (h_HSO : ∀ t ∈ interior S, twist_sq (γ t) = 0)
    (h_shear_nonneg : ∀ t ∈ interior S, 0 ≤ shear_sq (γ t))
    (h_R_kk_nonneg : ∀ t ∈ interior S, 0 ≤ R_kk (γ t))
    (hγ : ∀ t ∈ interior S, IsMIntegralCurveAt γ k t)
    (hθ : ∀ t ∈ interior S, MDifferentiableAt I 𝓘(ℝ, ℝ) θ (γ t))
    (hA0 : ∀ t ∈ S, 0 ≤ A t) (hA : ContinuousOn A S)
    (hA' : ∀ t ∈ interior S, HasDerivAt A (θ (γ t) * A t) t) :
    IsGeneratorOn (1 / ((n : ℝ) - 1)) 0 A (θ ∘ γ) S :=
  isGeneratorOn_of_raychaudhuri_ge h_R h_HSO h_shear_nonneg
    (fun t ht => neg_zero.trans_le (h_R_kk_nonneg t ht)) hγ hθ hA0 hA hA'

/-- **Area theorem along a complete null generator, from the Raychaudhuri identity.** With
vanishing twist, shear term `≥ 0`, `R_kk ≥ 0` and `n ≥ 2`, the area density along an integral
curve of `k` that runs over `[0, ∞)` is monotone. No sign of `θ` is assumed, and the hypotheses
are required only on the curve. Instance: `openingCone_isRaychaudhuriPair`. -/
theorem area_monotoneOn_of_raychaudhuri {k : Π x : M, TangentSpace I x}
    {θ shear_sq twist_sq R_kk : M → ℝ} {n : ℕ} {γ : ℝ → M} {A : ℝ → ℝ} (hn : 1 < n)
    (h_R : ∀ t ∈ Ioi (0 : ℝ), mvfderiv I θ (γ t) (k (γ t)) =
      -(θ (γ t)) ^ 2 / ((n : ℝ) - 1) - shear_sq (γ t) + twist_sq (γ t) - R_kk (γ t))
    (h_HSO : ∀ t ∈ Ioi (0 : ℝ), twist_sq (γ t) = 0)
    (h_shear_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ shear_sq (γ t))
    (h_R_kk_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ R_kk (γ t))
    (hγ : ∀ t ∈ Ioi (0 : ℝ), IsMIntegralCurveAt γ k t)
    (hθ : ∀ t ∈ Ioi (0 : ℝ), MDifferentiableAt I 𝓘(ℝ, ℝ) θ (γ t))
    (hA0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ A t) (hA : ContinuousOn A (Ici 0))
    (hA' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt A (θ (γ t) * A t) t) : MonotoneOn A (Ici 0) := by
  have hc : (0 : ℝ) < 1 / ((n : ℝ) - 1) := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    exact one_div_pos.mpr (by linarith)
  rw [← interior_Ici] at h_R h_HSO h_shear_nonneg h_R_kk_nonneg hγ hθ hA'
  exact area_monotoneOn_of_complete hc
    (isGeneratorOn_of_raychaudhuri h_R h_HSO h_shear_nonneg h_R_kk_nonneg hγ hθ hA0 hA hA')

/-- **Area theorem from a Raychaudhuri pair.** The version of `area_monotoneOn_of_raychaudhuri` with
the identity and the sign conditions on all of `M`, in the form of `IsRaychaudhuriPair`. The
focusing inequality along the curve is `RaychaudhuriEquation.raychaudhuri_focusing_ineq`. Instance:
`openingCone_isRaychaudhuriPair`. -/
theorem area_monotoneOn_of_raychaudhuriPair {k : Π x : M, TangentSpace I x}
    {θ shear_sq twist_sq R_kk : M → ℝ} {n : ℕ} {γ : ℝ → M} {A : ℝ → ℝ} (hn : 1 < n)
    (h_R : IsRaychaudhuriPair k θ shear_sq twist_sq R_kk n) (h_HSO : ∀ x, twist_sq x = 0)
    (h_shear_nonneg : ∀ x, 0 ≤ shear_sq x) (h_R_kk_nonneg : ∀ x, 0 ≤ R_kk x)
    (hγ : ∀ t ∈ Ioi (0 : ℝ), IsMIntegralCurveAt γ k t)
    (hθ : ∀ t ∈ Ioi (0 : ℝ), MDifferentiableAt I 𝓘(ℝ, ℝ) θ (γ t))
    (hA0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ A t) (hA : ContinuousOn A (Ici 0))
    (hA' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt A (θ (γ t) * A t) t) : MonotoneOn A (Ici 0) := by
  have hc : (0 : ℝ) < 1 / ((n : ℝ) - 1) := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    exact one_div_pos.mpr (by linarith)
  rw [← interior_Ici] at hγ hθ hA'
  refine area_monotoneOn_of_complete (θ := θ ∘ γ) hc ⟨hA0, hA, hA', fun t ht =>
    (hasDerivAt_comp_integralCurve (hγ t ht) (hθ t ht)).differentiableAt, fun t ht => ?_⟩
  rw [(hasDerivAt_comp_integralCurve (hγ t ht) (hθ t ht)).deriv]
  have h := raychaudhuri_focusing_ineq h_R h_HSO h_shear_nonneg h_R_kk_nonneg (γ t)
  refine h.trans (le_of_eq ?_)
  simp only [Function.comp_apply]
  ring

/-- **Shrinking along a complete null generator with `R_kk ≥ -ε`.** For affine parameters
`0 ≤ x ≤ y`, `A(y) ≥ A(x) exp(-√(ε (n - 1)) (y - x))`. The coefficient `1 / (n - 1)` of
`IsRaychaudhuriPair` is not sharp for a null congruence in `n` dimensions, which has `n - 2`
transverse directions and the coefficient `1 / (n - 2)`; `area_ge_of_complete` with that `c` gives
the exponent `√(ε (n - 2))`. -/
theorem area_ge_of_raychaudhuri {k : Π x : M, TangentSpace I x}
    {θ shear_sq twist_sq R_kk : M → ℝ} {n : ℕ} {ε x y : ℝ} {γ : ℝ → M} {A : ℝ → ℝ} (hn : 1 < n)
    (h_R : ∀ t ∈ Ioi (0 : ℝ), mvfderiv I θ (γ t) (k (γ t)) =
      -(θ (γ t)) ^ 2 / ((n : ℝ) - 1) - shear_sq (γ t) + twist_sq (γ t) - R_kk (γ t))
    (h_HSO : ∀ t ∈ Ioi (0 : ℝ), twist_sq (γ t) = 0)
    (h_shear_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ shear_sq (γ t))
    (h_R_kk_ge : ∀ t ∈ Ioi (0 : ℝ), -ε ≤ R_kk (γ t))
    (hγ : ∀ t ∈ Ioi (0 : ℝ), IsMIntegralCurveAt γ k t)
    (hθ : ∀ t ∈ Ioi (0 : ℝ), MDifferentiableAt I 𝓘(ℝ, ℝ) θ (γ t))
    (hA0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ A t) (hA : ContinuousOn A (Ici 0))
    (hA' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt A (θ (γ t) * A t) t) (hx : 0 ≤ x) (hxy : x ≤ y) :
    A x * Real.exp (-√(ε * ((n : ℝ) - 1)) * (y - x)) ≤ A y := by
  have hc : (0 : ℝ) < 1 / ((n : ℝ) - 1) := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    exact one_div_pos.mpr (by linarith)
  rw [← interior_Ici] at h_R h_HSO h_shear_nonneg h_R_kk_ge hγ hθ hA'
  simpa using area_ge_of_complete hc
    (isGeneratorOn_of_raychaudhuri_ge h_R h_HSO h_shear_nonneg h_R_kk_ge hγ hθ hA0 hA hA') hx hxy

/-- On the real line with `k(x) = -x²`, the expansion `θ(x) = 2 x` satisfies the Raychaudhuri
identity for `n = 4` with shear term `(2/3) x²` and vanishing twist and Ricci terms. Along the
integral curve `γ(λ) = 1 / (1 + λ)` the expansion is that of an opening light cone,
`2 / (1 + λ)`, and `A = (1 + λ)²`. The shear term makes up for the difference between the
coefficient `1/3` and the null coefficient `1/2`. -/
theorem openingCone_isRaychaudhuriPair :
    IsRaychaudhuriPair (I := 𝓘(ℝ, ℝ)) (M := ℝ) (fun x => -x ^ 2) (fun x => 2 * x)
      (fun x => 2 / 3 * x ^ 2) (fun _ => 0) (fun _ => 0) 4 := by
  refine ⟨fun x => ?_⟩
  have h1 : mvfderiv 𝓘(ℝ, ℝ) (fun x : ℝ => 2 * x) x (-x ^ 2 : ℝ) = 2 * -x ^ 2 := by
    have hd : HasFDerivAt (fun x : ℝ => 2 * x) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x :=
      (hasFDerivAt_id x).const_mul 2
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => 2 * x) x (-x ^ 2 : ℝ) = 2 * -x ^ 2
    rw [hd.hasMFDerivAt.mfderiv]
    rfl
  refine h1.trans ?_
  rw [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num]
  ring

/-- The opening cone on the real line satisfies all hypotheses of
`area_monotoneOn_of_raychaudhuri`. -/
example : MonotoneOn (fun t : ℝ => (1 + t) ^ 2) (Ici 0) := by
  have h0 : ∀ t ∈ Ioi (0 : ℝ), 1 + t ≠ 0 := fun t ht => by
    have := mem_Ioi.mp ht; positivity
  refine area_monotoneOn_of_raychaudhuri (I := 𝓘(ℝ, ℝ)) (M := ℝ) (k := fun x : ℝ => -x ^ 2)
    (θ := fun x : ℝ => 2 * x) (γ := fun t : ℝ => 1 / (1 + t)) (n := 4)
    (shear_sq := fun x : ℝ => 2 / 3 * x ^ 2) (twist_sq := fun _ => 0) (R_kk := fun _ => 0)
    (by norm_num)
    (fun t _ => openingCone_isRaychaudhuriPair.raychaudhuri_identity (1 / (1 + t)))
    (fun _ _ => rfl) (fun _ _ => by positivity) (fun _ _ => le_rfl)
    (fun t ht => ?_) (fun t _ => ?_)
    (fun t _ => by positivity) (by fun_prop) (fun t ht => ?_)
  · filter_upwards [Ioi_mem_nhds (mem_Ioi.mp ht)] with u hu
    have hu0 := h0 u hu
    have hd : HasDerivAt (fun s : ℝ => 1 / (1 + s)) (-(1 / (1 + u)) ^ 2) u :=
      ((hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_id u).const_add 1) hu0).congr_deriv
        (by simp; field_simp)
    refine HasFDerivAt.hasMFDerivAt ?_
    exact hd.hasFDerivAt.congr_fderiv (by ext; rfl)
  · exact DifferentiableAt.mdifferentiableAt (by fun_prop)
  · have h1 := h0 t ht
    exact (((hasDerivAt_id t).const_add 1).pow 2).congr_deriv (by simp; field_simp)

end Raychaudhuri

end SKEFTHawking.HorizonFocusing
