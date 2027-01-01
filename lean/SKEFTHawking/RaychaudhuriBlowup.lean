/-
Copyright (c) 2026 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
-/
import SKEFTHawking.HorizonFocusing
import SKEFTHawking.RiccatiComparison

/-!
# A converging expansion cannot be continued to its focal parameter

Let `c > 0` and let the expansion `θ` of a congruence obey `θ' ≤ -c θ²` on `[0, b]`, with
`θ(0) < 0`. Then `b < -1 / (c θ(0))`: no such function reaches the focal parameter. The time is
optimal, since the closed form `θ₀ / (1 + c θ₀ λ)` obeys the inequality on `[0, b]` for every
`b < -1 / (c θ₀)` and tends to `-∞` at the focal parameter.

The argument: `θ` decreases, so it stays negative, and `1/θ` grows at least at the rate `c`. At the
focal parameter `1/θ` would be at least `0`, but it is negative.

`OpticalFocusing.affine_interval_bound` states the same bound for a function with a two-sided
derivative at the end points. Here `θ` is continuous on `[0, b]` and differentiable inside, which
includes one-sided derivatives at the end points.

## Main statements

* `IsFocusingOn.lt_focal`, `exists_isFocusingOn_iff`: the bound, and that it is optimal.
* `not_focusing_up_to_focal`: the same statement for a function that is differentiable on the closed
  interval up to the focal parameter.
* `IsFocusingOn.le_focusingSolution`: the comparison with the closed form, for every `c > 0` and
  without an assumption on the sign of `θ` after the start.
* `trapped_surface_focal_bounds`: both null expansions of a trapped surface, with the null
  coefficient `c = 1/2` of four dimensions, last for less than `-2/θ`.
* `isRaychaudhuriCurve_of_isFocusing`, `raychaudhuriCurve_length_le`: for the curves of
  `RiccatiComparison` (`c = 1/3`) the field `expansion_neg` follows from the other fields, and the
  window is at most `-3/θ₀`.
* `integralCurve_lt_focal`, `integralCurve_lt_focal_of_raychaudhuriPair`: the bound along an
  integral curve of a vector field on a manifold, the second from the Raychaudhuri identity.

## Scope

These are statements about a real function, or about scalar functions along an integral curve. The
expansion is not built from a metric, and that `k` is null and geodesic is not expressed. What is
not proved is the step to the geometry: that `θ → -∞` gives a conjugate point, that a geodesic
beyond it leaves the boundary of the future, and that a null geodesic is incomplete. A diverging
expansion is not a singularity: the closing light cone of flat space has one.

## References

* A. Raychaudhuri, *Phys. Rev.* **98**, 1123 (1955).
* R. Penrose, *Phys. Rev. Lett.* **14**, 57 (1965).

Both are cited from memory, for the origin of the equation and of the trapped surface argument.
-/

namespace SKEFTHawking.RaychaudhuriBlowup

open Set Filter Topology
open SKEFTHawking.PenroseSingularity SKEFTHawking.RiccatiComparison

/-- **The focusing inequality on `[0, b]`.** The function `θ` is continuous on `[0, b]`, has the
derivative `θ'` in the interior, and obeys `θ' ≤ -c θ²` there. No sign of `θ` is assumed. -/
structure IsFocusingOn (c b : ℝ) (θ θ' : ℝ → ℝ) : Prop where
  /-- Continuity up to the end points. -/
  continuousOn : ContinuousOn θ (Icc 0 b)
  /-- The derivative in the interior. -/
  hasDerivAt : ∀ t ∈ Ioo 0 b, HasDerivAt θ (θ' t) t
  /-- The focusing inequality in the interior. -/
  focusing : ∀ t ∈ Ioo 0 b, θ' t ≤ -c * θ t ^ 2

namespace IsFocusingOn

variable {c b : ℝ} {θ θ' : ℝ → ℝ}

/-- The focusing inequality restricts to a shorter interval. -/
theorem mono (h : IsFocusingOn c b θ θ') {t : ℝ} (ht : t ≤ b) : IsFocusingOn c t θ θ' where
  continuousOn := h.continuousOn.mono (Icc_subset_Icc_right ht)
  hasDerivAt s hs := h.hasDerivAt s ⟨hs.1, hs.2.trans_le ht⟩
  focusing s hs := h.focusing s ⟨hs.1, hs.2.trans_le ht⟩

/-- An expansion that obeys the focusing inequality with `c ≥ 0` does not increase. -/
theorem antitoneOn (h : IsFocusingOn c b θ θ') (hc : 0 ≤ c) : AntitoneOn θ (Icc 0 b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b) h.continuousOn ?_ ?_ <;>
    rw [interior_Icc] <;> intro t ht
  · exact (h.hasDerivAt t ht).differentiableAt.differentiableWithinAt
  · rw [(h.hasDerivAt t ht).deriv]
    nlinarith [h.focusing t ht, mul_nonneg hc (sq_nonneg (θ t))]

/-- An expansion that starts negative stays negative. -/
theorem neg (h : IsFocusingOn c b θ θ') (hc : 0 ≤ c) (h0 : θ 0 < 0) {t : ℝ} (ht : t ∈ Icc 0 b) :
    θ t < 0 :=
  (h.antitoneOn hc ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1).trans_lt h0

/-- The reciprocal of a converging expansion grows at least at the rate `c`. -/
theorem inv_add_le_inv (h : IsFocusingOn c b θ θ') (hc : 0 ≤ c) (h0 : θ 0 < 0) {t : ℝ}
    (ht : t ∈ Icc 0 b) : (θ 0)⁻¹ + c * t ≤ (θ t)⁻¹ := by
  have hder : ∀ s ∈ Ioo 0 b, HasDerivAt (fun u => (θ u)⁻¹) (-θ' s / θ s ^ 2) s := fun s hs =>
    (h.hasDerivAt s hs).inv (h.neg hc h0 (Ioo_subset_Icc_self hs)).ne
  have hmvt := (convex_Icc 0 b).mul_sub_le_image_sub_of_le_deriv (C := c)
    (f := fun u => (θ u)⁻¹)
    (h.continuousOn.inv₀ fun s hs => (h.neg hc h0 hs).ne)
    (fun s hs => by
      rw [interior_Icc] at hs
      exact (hder s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs
      have hsq : 0 < θ s ^ 2 := sq_pos_of_neg (h.neg hc h0 (Ioo_subset_Icc_self hs))
      rw [(hder s hs).deriv, le_div_iff₀ hsq]
      linarith [h.focusing s hs])
    0 ⟨le_rfl, ht.1.trans ht.2⟩ t ht ht.1
  simp only [sub_zero] at hmvt
  linarith

/-- **The expansion cannot reach the focal parameter.** If `θ` obeys `θ' ≤ -c θ²` on `[0, b]` with
`c > 0` and `θ(0) < 0`, then `b < -1 / (c θ(0))`. Every shorter interval occurs
(`focusingSolution_isFocusingOn`), so the bound is optimal. -/
theorem lt_focal (h : IsFocusingOn c b θ θ') (hc : 0 < c) (h0 : θ 0 < 0) (hb : 0 ≤ b) :
    b < -1 / (c * θ 0) := by
  have h1 := h.inv_add_le_inv hc.le h0 ⟨hb, le_rfl⟩
  have h2 : (θ b)⁻¹ < 0 := inv_lt_zero.mpr (h.neg hc.le h0 ⟨hb, le_rfl⟩)
  have h3 : -1 / (c * θ 0) = -(θ 0)⁻¹ / c := by
    have := h0.ne
    field_simp
  rw [h3, lt_div_iff₀ hc]
  linarith

end IsFocusingOn

/-! ## The closed form, and optimality -/

/-- The solution `θ₀ / (1 + c θ₀ λ)` of `θ' = -c θ²` with `θ(0) = θ₀`. -/
noncomputable def focusingSolution (c θ₀ t : ℝ) : ℝ := θ₀ / (1 + c * θ₀ * t)

/-- The closed form starts at `θ₀`. -/
theorem focusingSolution_zero (c θ₀ : ℝ) : focusingSolution c θ₀ 0 = θ₀ := by
  simp [focusingSolution]

/-- For `c = 1/3` the closed form is `PenroseSingularity.riccatiSolution`. -/
theorem focusingSolution_one_third (θ₀ : ℝ) :
    focusingSolution (1 / 3) θ₀ = riccatiSolution θ₀ := by
  funext t
  rw [focusingSolution, riccatiSolution, show 1 / 3 * θ₀ * t = θ₀ * t / 3 by ring]

/-- The denominator of the closed form is positive exactly before the focal parameter. -/
theorem focusingSolution_denom_pos_iff {c θ₀ : ℝ} (hc : 0 < c) (h0 : θ₀ < 0) (t : ℝ) :
    0 < 1 + c * θ₀ * t ↔ t < -1 / (c * θ₀) := by
  rw [lt_div_iff_of_neg (mul_neg_of_pos_of_neg hc h0)]
  constructor <;> intro h <;> linarith

/-- The closed form solves `θ' = -c θ²` wherever its denominator does not vanish. -/
theorem focusingSolution_hasDerivAt {c θ₀ t : ℝ} (h : 1 + c * θ₀ * t ≠ 0) :
    HasDerivAt (focusingSolution c θ₀) (-c * focusingSolution c θ₀ t ^ 2) t := by
  have hd : HasDerivAt (fun u : ℝ => 1 + c * θ₀ * u) (c * θ₀) t := by
    simpa using ((hasDerivAt_id t).const_mul (c * θ₀)).const_add 1
  refine ((hasDerivAt_const t θ₀).div hd h).congr_deriv ?_
  rw [focusingSolution, div_pow]
  ring

/-- **The closed form attains every length below the focal parameter.** -/
theorem focusingSolution_isFocusingOn {c θ₀ b : ℝ} (hc : 0 < c) (h0 : θ₀ < 0)
    (hb : b < -1 / (c * θ₀)) :
    IsFocusingOn c b (focusingSolution c θ₀) (fun t => -c * focusingSolution c θ₀ t ^ 2) := by
  have hne : ∀ t ≤ b, 1 + c * θ₀ * t ≠ 0 := fun t ht =>
    ((focusingSolution_denom_pos_iff hc h0 t).mpr (ht.trans_lt hb)).ne'
  exact ⟨fun t ht => (focusingSolution_hasDerivAt (hne t ht.2)).continuousAt.continuousWithinAt,
    fun t ht => focusingSolution_hasDerivAt (hne t ht.2.le), fun _ _ => le_rfl⟩

/-- **The closed form diverges to `-∞` at the focal parameter.** -/
theorem focusingSolution_tendsto_atBot {c θ₀ : ℝ} (hc : 0 < c) (h0 : θ₀ < 0) :
    Tendsto (focusingSolution c θ₀) (𝓝[<] (-1 / (c * θ₀))) atBot := by
  have hne : c * θ₀ ≠ 0 := (mul_neg_of_pos_of_neg hc h0).ne
  have h1 : Tendsto (fun t : ℝ => 1 + c * θ₀ * t) (𝓝[<] (-1 / (c * θ₀))) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h2 : ContinuousAt (fun t : ℝ => 1 + c * θ₀ * t) (-1 / (c * θ₀)) := by fun_prop
      have h3 : 1 + c * θ₀ * (-1 / (c * θ₀)) = 0 := by
        rw [mul_div_cancel₀ _ hne]
        norm_num
      have h4 := h2.tendsto
      rw [h3] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (focusingSolution_denom_pos_iff hc h0 t).mpr ht
  exact (h1.inv_tendsto_nhdsGT_zero.const_mul_atTop_of_neg h0).congr fun t =>
    (div_eq_mul_inv _ _).symm

/-- **The focal parameter is the exact limit.** For `c > 0`, `θ₀ < 0` and `b ≥ 0`, an expansion
with initial value `θ₀` that obeys the focusing inequality on `[0, b]` exists if and only if
`b < -1 / (c θ₀)`. -/
theorem exists_isFocusingOn_iff {c θ₀ b : ℝ} (hc : 0 < c) (h0 : θ₀ < 0) (hb : 0 ≤ b) :
    (∃ θ θ' : ℝ → ℝ, θ 0 = θ₀ ∧ IsFocusingOn c b θ θ') ↔ b < -1 / (c * θ₀) := by
  constructor
  · rintro ⟨θ, θ', rfl, h⟩
    exact h.lt_focal hc h0 hb
  · exact fun h => ⟨_, _, focusingSolution_zero c θ₀, focusingSolution_isFocusingOn hc h0 h⟩

/-- **No differentiable expansion up to the focal parameter.** A function with `θ(0) < 0` that is
differentiable on the closed interval `[0, -1 / (c θ(0))]`, one-sided at the end points, violates
`θ' ≤ -c θ²` somewhere in it. The constant `θ = -1` is an instance of the hypotheses. -/
theorem not_focusing_up_to_focal {c : ℝ} {θ : ℝ → ℝ} (hc : 0 < c) (h0 : θ 0 < 0)
    (hd : DifferentiableOn ℝ θ (Icc 0 (-1 / (c * θ 0)))) :
    ∃ t ∈ Icc 0 (-1 / (c * θ 0)),
      -c * θ t ^ 2 < derivWithin θ (Icc 0 (-1 / (c * θ 0))) t := by
  by_contra! h
  have hf : IsFocusingOn c (-1 / (c * θ 0)) θ (derivWithin θ (Icc 0 (-1 / (c * θ 0)))) :=
    ⟨hd.continuousOn, fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2), fun t ht => h t (Ioo_subset_Icc_self ht)⟩
  exact lt_irrefl _ (hf.lt_focal hc h0
    (div_nonneg_of_nonpos (by norm_num) (mul_neg_of_pos_of_neg hc h0).le))

/-- **Comparison with the closed form.** An expansion with `θ(0) < 0` that obeys `θ' ≤ -c θ²` on
`[0, b]`, `c > 0`, lies below `θ(0) / (1 + c θ(0) λ)`. This is
`RiccatiComparison.riccati_comparison_on_focal_window` for every `c > 0`, without the assumptions
that `θ` stays negative and that the interval is the focal window. -/
theorem IsFocusingOn.le_focusingSolution {c b : ℝ} {θ θ' : ℝ → ℝ} (h : IsFocusingOn c b θ θ')
    (hc : 0 < c) (h0 : θ 0 < 0) {t : ℝ} (ht : t ∈ Icc 0 b) :
    θ t ≤ focusingSolution c (θ 0) t := by
  have hlt := (h.mono ht.2).lt_focal hc h0 ht.1
  have hpos := (focusingSolution_denom_pos_iff hc h0 t).mpr hlt
  have hsol : focusingSolution c (θ 0) t < 0 := div_neg_of_neg_of_pos h0 hpos
  rw [← inv_le_inv_of_neg hsol (h.neg hc.le h0 ht)]
  refine le_of_eq_of_le ?_ (h.inv_add_le_inv hc.le h0 ht)
  have := h0.ne
  rw [focusingSolution, inv_div]
  field_simp

/-! ## The curves of `RiccatiComparison` -/

/-- The field `expansion_neg` of `RiccatiComparison.IsRaychaudhuriCurve` follows from the other
fields and `θ₀ < 0`. -/
theorem isRaychaudhuriCurve_of_isFocusing {θ θ' : ℝ → ℝ} {θ₀ L : ℝ} (h0 : θ₀ < 0) (hi : θ 0 = θ₀)
    (hcont : ContinuousOn θ (Ico 0 L)) (hd : ∀ t ∈ Ioo 0 L, HasDerivAt θ (θ' t) t)
    (hf : ∀ t ∈ Ioo 0 L, θ' t ≤ -(θ t) ^ 2 / 3) : IsRaychaudhuriCurve θ θ' θ₀ L := by
  refine ⟨hi, hcont, hd, fun t ht => ?_, hf⟩
  have h : IsFocusingOn (1 / 3) t θ θ' :=
    ⟨hcont.mono fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩, fun s hs => hd s ⟨hs.1, hs.2.trans ht.2⟩,
      fun s hs => (hf s ⟨hs.1, hs.2.trans ht.2⟩).trans_eq (by ring)⟩
  exact h.neg (by norm_num) (hi ▸ h0) ⟨ht.1, le_rfl⟩

/-- **The window of a Raychaudhuri curve is at most `-3/θ₀`.** The curve
`RiccatiComparison.riccatiSolution_isRaychaudhuriCurve_witness` with `θ₀ = -1` and window `3`
attains the bound. -/
theorem raychaudhuriCurve_length_le {θ θ' : ℝ → ℝ} {θ₀ L : ℝ} (h : IsRaychaudhuriCurve θ θ' θ₀ L)
    (h0 : θ₀ < 0) : L ≤ -3 / θ₀ := by
  by_contra! hlt
  have hpos := focusingTime_pos θ₀ h0
  have hf : IsFocusingOn (1 / 3) (-3 / θ₀) θ θ' :=
    ⟨h.continuous_on_focal.mono fun s hs => ⟨hs.1, hs.2.trans_lt hlt⟩,
      fun s hs => h.hasDerivAt_interior s ⟨hs.1, hs.2.trans hlt⟩,
      fun s hs => (h.raychaudhuri_bound s ⟨hs.1, hs.2.trans hlt⟩).trans_eq (by ring)⟩
  have hb := hf.lt_focal (by norm_num) (h.initial_value ▸ h0) hpos.le
  rw [h.initial_value] at hb
  have he : -1 / (1 / 3 * θ₀) = -3 / θ₀ := by
    have := h0.ne
    field_simp
  exact absurd hb (he ▸ lt_irrefl _)

/-! ## Trapped surfaces -/

/-- **Both null expansions of a trapped surface end before `-2/θ`.** Let `p` be a point of a trapped
surface and let `α`, `β` be the expansions along the outgoing and the ingoing null generator from
`p`. If both obey the null focusing inequality of four dimensions, `θ' ≤ -θ²/2`, on `[0, a]` and
`[0, b]`, then `a < -2/θ₊(p)` and `b < -2/θ₋(p)`. With the coefficient `1/3` the same argument
gives the focal parameters `-3/θ` of `penrose_both_focal_times_pos`
(`raychaudhuriCurve_length_le`). This bounds the interval on which the two functions exist. It does
not say that a geodesic ends. -/
theorem trapped_surface_focal_bounds {X : Type} {S : Set X} {θp θm : X → ℝ}
    (hS : IsTrappedSurface S θp θm) {p : X} (hp : p ∈ S) {a b : ℝ} {α α' β β' : ℝ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : IsFocusingOn (1 / 2) a α α') (hβ : IsFocusingOn (1 / 2) b β β')
    (hα0 : α 0 = θp p) (hβ0 : β 0 = θm p) : a < -2 / θp p ∧ b < -2 / θm p := by
  have key : ∀ x : ℝ, -1 / (1 / 2 * x) = -2 / x := fun x => by
    rw [← div_div]
    norm_num
  have h1 := hα.lt_focal (by norm_num) (hα0 ▸ hS.2.1 p hp) ha
  have h2 := hβ.lt_focal (by norm_num) (hβ0 ▸ hS.2.2 p hp) hb
  rw [hα0, key] at h1
  rw [hβ0, key] at h2
  exact ⟨h1, h2⟩

/-- The hypotheses of `trapped_surface_focal_bounds` hold together: one point with both expansions
equal to `-1`, and the closed form on any `[0, b]` with `b < 2`. -/
example {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 2) : b < -2 / (-1 : ℝ) ∧ b < -2 / (-1 : ℝ) := by
  have h : IsFocusingOn (1 / 2) b (focusingSolution (1 / 2) (-1)) _ :=
    focusingSolution_isFocusingOn (by norm_num) (by norm_num) (by norm_num; exact hb)
  exact trapped_surface_focal_bounds (X := Unit) (S := univ) (θp := fun _ => -1) (θm := fun _ => -1)
    ⟨⟨(), trivial⟩, fun _ _ => by norm_num, fun _ _ => by norm_num⟩ (mem_univ ()) hb0 hb0 h h
    (focusingSolution_zero _ _) (focusingSolution_zero _ _)

/-! ## Along an integral curve -/

section Manifold

open scoped Manifold ContDiff
open SKEFTHawking.RaychaudhuriEquation SKEFTHawking.HorizonFocusing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The focal bound along an integral curve.** Let `γ` be an integral curve of `k` on `(0, b)`,
and let the scalar `θ` on the manifold satisfy `dθ(k) ≤ -c θ²` at the points of the curve, `c > 0`.
If `θ(γ(0)) < 0`, then `b < -1 / (c θ(γ(0)))`. For a null congruence in `n` dimensions the sharp
coefficient is `c = 1/(n-2)`. -/
theorem integralCurve_lt_focal {k : Π x : M, TangentSpace I x} {θ : M → ℝ} {γ : ℝ → M} {b c : ℝ}
    (hc : 0 < c) (hb : 0 ≤ b) (hγ : ∀ t ∈ Ioo 0 b, IsMIntegralCurveAt γ k t)
    (hθ : ∀ t ∈ Ioo 0 b, MDifferentiableAt I 𝓘(ℝ, ℝ) θ (γ t))
    (hcont : ContinuousOn (θ ∘ γ) (Icc 0 b))
    (hf : ∀ t ∈ Ioo 0 b, mvfderiv I θ (γ t) (k (γ t)) ≤ -c * θ (γ t) ^ 2)
    (h0 : θ (γ 0) < 0) : b < -1 / (c * θ (γ 0)) :=
  IsFocusingOn.lt_focal (θ := θ ∘ γ)
    ⟨hcont, fun t ht => hasDerivAt_comp_integralCurve (hγ t ht) (hθ t ht), hf⟩ hc h0 hb

/-- **The focal bound from the Raychaudhuri identity.** With vanishing twist, shear term `≥ 0`,
`R_kk ≥ 0` and `n ≥ 2`, an integral curve of `k` with `θ(γ(0)) < 0`, along which `θ` is
differentiable, has length `b < -(n-1)/θ(γ(0))`. The inequality on the manifold is
`RaychaudhuriEquation.raychaudhuri_focusing_ineq`. -/
theorem integralCurve_lt_focal_of_raychaudhuriPair {k : Π x : M, TangentSpace I x}
    {θ shear_sq twist_sq R_kk : M → ℝ} {n : ℕ} {γ : ℝ → M} {b : ℝ} (hn : 1 < n) (hb : 0 ≤ b)
    (h_R : IsRaychaudhuriPair k θ shear_sq twist_sq R_kk n) (h_HSO : ∀ x, twist_sq x = 0)
    (h_shear_nonneg : ∀ x, 0 ≤ shear_sq x) (h_R_kk_nonneg : ∀ x, 0 ≤ R_kk x)
    (hγ : ∀ t ∈ Ioo 0 b, IsMIntegralCurveAt γ k t)
    (hθ : ∀ t ∈ Ioo 0 b, MDifferentiableAt I 𝓘(ℝ, ℝ) θ (γ t))
    (hcont : ContinuousOn (θ ∘ γ) (Icc 0 b)) (h0 : θ (γ 0) < 0) :
    b < -((n : ℝ) - 1) / θ (γ 0) := by
  have hn' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have h := integralCurve_lt_focal (c := 1 / ((n : ℝ) - 1)) (one_div_pos.mpr hn') hb hγ hθ hcont
    (fun t _ => (raychaudhuri_focusing_ineq h_R h_HSO h_shear_nonneg h_R_kk_nonneg (γ t)).trans_eq
      (by ring)) h0
  refine h.trans_eq ?_
  have h1 := h0.ne
  have h2 := hn'.ne'
  field_simp

/-- A closing light cone satisfies all hypotheses of `integralCurve_lt_focal_of_raychaudhuriPair`:
with the data of `HorizonFocusing.openingCone_isRaychaudhuriPair` on the real line, the integral
curve `γ(λ) = -1/(1 - λ)` of `k(x) = -x²` has expansion `-2/(1 - λ)`, on `[0, b]` for every
`b < 1`. The bound is then `3/2`. It is not sharp, because the coefficient is `1/3` and not
`1/2`. -/
example {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1) :
    b < -(((4 : ℕ) : ℝ) - 1) / (2 * (-1 / (1 - 0))) := by
  have hne : ∀ t ≤ b, (1 : ℝ) - t ≠ 0 := fun t ht => by linarith
  have hd : ∀ u : ℝ, 1 - u ≠ 0 →
      HasDerivAt (fun s : ℝ => -1 / (1 - s)) (-(-1 / (1 - u)) ^ 2) u := fun u hu =>
    ((hasDerivAt_const u (-1 : ℝ)).div ((hasDerivAt_id u).const_sub 1) hu).congr_deriv
      (by simp; field_simp)
  refine integralCurve_lt_focal_of_raychaudhuriPair (I := 𝓘(ℝ, ℝ)) (M := ℝ)
    (k := fun x : ℝ => -x ^ 2) (θ := fun x : ℝ => 2 * x) (γ := fun t : ℝ => -1 / (1 - t))
    (by norm_num) hb0 openingCone_isRaychaudhuriPair (fun _ => rfl) (fun _ => by positivity)
    (fun _ => le_rfl) (fun t ht => ?_) (fun t _ => ?_) (fun t ht => ?_) (by norm_num)
  · filter_upwards [Iio_mem_nhds ht.2] with u hu
    refine HasFDerivAt.hasMFDerivAt ?_
    exact (hd u (hne u (le_of_lt hu))).hasFDerivAt.congr_fderiv (by ext; rfl)
  · exact DifferentiableAt.mdifferentiableAt (by fun_prop)
  · exact ((hd t (hne t ht.2)).const_mul 2).continuousAt.continuousWithinAt

end Manifold

end SKEFTHawking.RaychaudhuriBlowup
