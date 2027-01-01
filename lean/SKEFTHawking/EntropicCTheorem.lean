/-
Copyright (c) 2026 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
-/
import SKEFTHawking.RTCasiniHuertaBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The entropic c-theorem and the logarithmic entropy bound

Let the entropy `S` of an interval in a relativistic theory in `1+1` dimensions depend only on its
proper length `L`, and let it be strongly subadditive on causal diamonds. Then `S` is concave in
`log L`. Two facts about concave functions follow. The slope `c(L) = 3 dS/d(log L)` does not
increase with `L`, and `S` lies below its tangent, `S(L) ≤ S(L₀) + (c(L₀)/3) log(L/L₀)`. The second
fact gives `RTCasiniHuertaBounds.H_CasiniHuerta_Bound_Valid`, which that module assumes.

**The geometry.** In the null coordinates `u = t - x`, `v = t + x` the causal diamond of an interval
is a rectangle, and the square of the proper length of the interval is the area of the rectangle.
The rectangles `[0, r] × [0, R]` and `[0, R] × [0, r]` have area `r R`. Their intersection is
`[0, r]²`, of proper length `r`, and the smallest rectangle that contains both is `[0, R]²`, of
proper length `R`. Strong subadditivity for the two gives `S(r) + S(R) ≤ 2 S(√(r R))`.

## Main statements

* `Crossed.inter`, `Crossed.isLeast_span`, `crossed_corner`, `properLength_rect`: the geometry.
* `add_le_two_mul_of_ssa`: `S(r) + S(R) ≤ 2 S(√(r R))`.
* `concaveOn_log_of_ssa`: with continuity, `S` is concave in `log L`.
* `entropicC_antitoneOn`: the c-theorem.
* `entropy_le_log_bound`: the logarithmic bound, for all `L₀, L > 0`.
* `casiniHuerta_bound_of_ssa`: `H_CasiniHuerta_Bound_Valid` with `c = c(L₀) > 0` and the cutoff
  `L₀ exp(-3 S(L₀)/c)`.
* `concaveOn_log_of_ssaAbove`, `entropicC_antitoneOn_above`, `entropy_le_log_bound_above`: the same
  three statements for lengths above a cutoff `a > 0`.
* `ssa_of_concave_of_monotone`: a converse, which gives examples.
* `massiveEntropy_ssa`, `entropicC_massiveEntropy`: an entropy function with a mass `m`, for which
  `c(L) = c / (1 + m² L²)` falls from `c` to `0`.
* `volumeLaw_not_ssa`: `S(L) = L` violates the inequality.

`c(L)` is defined with the derivative from the right, which exists for every concave function. Where
`S` is differentiable it is `3 L S'(L)` (`entropicC_eq`).

## Scope

The two inputs are assumptions about a function `S` on the positive reals, and no quantum state
appears. In a continuum theory the entropy of an interval is infinite, and `S` stands for the
entropy after subtraction of a divergent constant. Unless it is constant, it is not a nonnegative
entropy: `IsDiamondSSA` assumes the inequality at all lengths in `(0, ∞)`, so for a continuous `S`
the function `S(exp ℓ)` is concave on the whole line, and an `S` that is not constant is unbounded
below (`eq_of_ssa_of_bddBelow`). The example `massiveEntropy` is negative at short lengths
(`massiveEntropy_neg_iff`). With a cutoff `a > 0` the inequality is assumed only above `a`
(`IsDiamondSSAAbove`), which a nonnegative entropy can satisfy (`massiveEntropy_above`). Concavity,
the c-theorem and the bound then hold above `a`. In both cases strong subadditivity of `S` and its
dependence on the proper length alone are idealisations. The two diamonds of the argument share a
corner: end points of the intervals lie on common light rays, at zero proper distance from each
other. This is an idealisation too, since a regularised entropy refers to distances above a cutoff.
Strong subadditivity for finite systems is `repo_strong_subadditivity` in
`QuantumNetwork/PhyslibConsequences.lean`; no limit from it to the continuum is taken here.

## References

* H. Casini, M. Huerta, *A finite entanglement entropy and the c-theorem*, Phys. Lett. B **600**,
  142 (2004), hep-th/0405111. The theorem and the argument are theirs; cited from memory.
-/

namespace SKEFTHawking.EntropicCTheorem

open Set Real

/-! ## Diamonds in null coordinates -/

/-- The causal diamond of an interval: a rectangle `[u₀, u₁] × [v₀, v₁]` in null coordinates. -/
structure Diamond where
  /-- Lower end of the range of `u`. -/
  u₀ : ℝ
  /-- Upper end of the range of `u`. -/
  u₁ : ℝ
  /-- Lower end of the range of `v`. -/
  v₀ : ℝ
  /-- Upper end of the range of `v`. -/
  v₁ : ℝ
  /-- The range of `u` is not degenerate. -/
  hu : u₀ < u₁
  /-- The range of `v` is not degenerate. -/
  hv : v₀ < v₁

namespace Diamond

/-- The points of a diamond, as pairs `(u, v)`. -/
def toSet (D : Diamond) : Set (ℝ × ℝ) := Icc D.u₀ D.u₁ ×ˢ Icc D.v₀ D.v₁

/-- The proper length of the interval, `√(Δu Δv)`. In the coordinates `t`, `x` its square is
`Δx² - Δt²` for the two end points of the interval. -/
noncomputable def properLength (D : Diamond) : ℝ := √((D.u₁ - D.u₀) * (D.v₁ - D.v₀))

/-- The proper length is positive. -/
theorem properLength_pos (D : Diamond) : 0 < D.properLength :=
  Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr D.hu) (sub_pos.mpr D.hv))

/-- The rectangle `[0, a] × [0, b]`. -/
def rect {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Diamond := ⟨0, a, 0, b, ha, hb⟩

/-- The rectangle `[0, a] × [0, b]` has proper length `√(a b)`. -/
theorem properLength_rect {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (rect ha hb).properLength = √(a * b) := by
  simp [properLength, rect]

/-- The proper length from the end points `(t₁, x₁)`, `(t₂, x₂)` of the interval, for a diamond with
corners at `u = t - x`, `v = t + x`, where the second point is to the right. -/
theorem properLength_eq_sqrt (D : Diamond) {t₁ x₁ t₂ x₂ : ℝ} (h1 : D.u₁ = t₁ - x₁)
    (h2 : D.v₀ = t₁ + x₁) (h3 : D.u₀ = t₂ - x₂) (h4 : D.v₁ = t₂ + x₂) :
    D.properLength = √((x₂ - x₁) ^ 2 - (t₂ - t₁) ^ 2) := by
  rw [properLength, h1, h2, h3, h4]
  congr 1
  ring

end Diamond

open Diamond

/-- **Two crossed diamonds**, with their overlap `I` and their span `U`. The four end points of the
two intervals lie on one achronal curve: from left to right the left end of `B`, the left end of
`A`, the right end of `B` and the right end of `A`, where neighbours may lie on a common light ray.
The interval of `I` is the intersection of the two, the interval of `U` is their union. -/
structure Crossed (A B I U : Diamond) : Prop where
  /-- The right end of `A` is to the right of the right end of `B`, in `u`. -/
  u₀_le : A.u₀ ≤ B.u₀
  /-- The left end of `B` is to the left of the left end of `A`, in `u`. -/
  u₁_le : A.u₁ ≤ B.u₁
  /-- The left end of `B` is to the left of the left end of `A`, in `v`. -/
  v₀_le : B.v₀ ≤ A.v₀
  /-- The right end of `A` is to the right of the right end of `B`, in `v`. -/
  v₁_le : B.v₁ ≤ A.v₁
  /-- The overlap in `u`. -/
  inter_u : I.u₀ = B.u₀ ∧ I.u₁ = A.u₁
  /-- The overlap in `v`. -/
  inter_v : I.v₀ = A.v₀ ∧ I.v₁ = B.v₁
  /-- The span in `u`. -/
  span_u : U.u₀ = A.u₀ ∧ U.u₁ = B.u₁
  /-- The span in `v`. -/
  span_v : U.v₀ = B.v₀ ∧ U.v₁ = A.v₁

/-- The overlap is the intersection of the two diamonds. -/
theorem Crossed.inter {A B I U : Diamond} (h : Crossed A B I U) :
    A.toSet ∩ B.toSet = I.toSet := by
  rw [toSet, toSet, toSet, prod_inter_prod, Icc_inter_Icc, Icc_inter_Icc, h.inter_u.1, h.inter_u.2,
    h.inter_v.1, h.inter_v.2, sup_eq_right.mpr h.u₀_le, inf_eq_left.mpr h.u₁_le,
    sup_eq_left.mpr h.v₀_le, inf_eq_right.mpr h.v₁_le]

/-- The span is the smallest diamond that contains both. -/
theorem Crossed.isLeast_span {A B I U : Diamond} (h : Crossed A B I U) :
    IsLeast {s | (∃ D : Diamond, s = D.toSet) ∧ A.toSet ∪ B.toSet ⊆ s} U.toSet := by
  obtain ⟨hu1, hu2⟩ := h.span_u
  obtain ⟨hv1, hv2⟩ := h.span_v
  have a1 := h.u₀_le
  have a2 := h.u₁_le
  have a3 := h.v₀_le
  have a4 := h.v₁_le
  refine ⟨⟨⟨U, rfl⟩, union_subset ?_ ?_⟩, ?_⟩
  · exact prod_mono (Icc_subset_Icc hu1.le (a2.trans hu2.ge))
      (Icc_subset_Icc (hv1.le.trans a3) hv2.ge)
  · exact prod_mono (Icc_subset_Icc (hu1.le.trans a1) hu2.ge)
      (Icc_subset_Icc hv1.le (a4.trans hv2.ge))
  · rintro _ ⟨⟨D, rfl⟩, hD⟩
    have p1 : (A.u₀, A.v₁) ∈ D.toSet :=
      hD (Or.inl ⟨left_mem_Icc.mpr A.hu.le, right_mem_Icc.mpr A.hv.le⟩)
    have p2 : (B.u₁, B.v₀) ∈ D.toSet :=
      hD (Or.inr ⟨right_mem_Icc.mpr B.hu.le, left_mem_Icc.mpr B.hv.le⟩)
    exact prod_mono (Icc_subset_Icc (p1.1.1.trans hu1.ge) (hu2.le.trans p2.1.2))
      (Icc_subset_Icc (p2.2.1.trans hv1.ge) (hv2.le.trans p1.2.2))

/-- **The configuration of Casini and Huerta.** For `r ≤ R` the rectangles `[0, r] × [0, R]` and
`[0, R] × [0, r]` are crossed, with overlap `[0, r]²` and span `[0, R]²`. They share the corner
`(0, 0)`. -/
theorem crossed_corner {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    Crossed (rect hr (hr.trans_le hrR)) (rect (hr.trans_le hrR) hr) (rect hr hr)
      (rect (hr.trans_le hrR) (hr.trans_le hrR)) :=
  ⟨le_rfl, hrR, le_rfl, hrR, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-! ## Strong subadditivity and concavity -/

/-- **Strong subadditivity on diamonds for an entropy of the proper length.** The entropy of a
diamond is `S` of its proper length, and for crossed diamonds the entropies of overlap and span add
up to at most the entropies of the two. All proper lengths in `(0, ∞)` occur, so a continuous `S`
that is not constant takes negative values (`eq_of_ssa_of_bddBelow`): it is an entropy after
subtraction of a divergent constant. The version with a cutoff is `IsDiamondSSAAbove`. -/
def IsDiamondSSA (S : ℝ → ℝ) : Prop :=
  ∀ A B I U : Diamond, Crossed A B I U →
    S I.properLength + S U.properLength ≤ S A.properLength + S B.properLength

/-- **The inequality of Casini and Huerta**, `S(r) + S(R) ≤ 2 S(√(r R))`. Instance:
`massiveEntropy_ssa`. -/
theorem add_le_two_mul_of_ssa {S : ℝ → ℝ} (h : IsDiamondSSA S) {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) : S r + S R ≤ 2 * S √(r * R) := by
  wlog hrR : r ≤ R generalizing r R
  · have := this hR hr (le_of_not_ge hrR)
    rw [mul_comm R r] at this
    linarith
  have h1 := h _ _ _ _ (crossed_corner hr hrR)
  simp only [properLength_rect, Real.sqrt_mul_self hr.le, Real.sqrt_mul_self hR.le,
    mul_comm R r] at h1
  linarith

/-- A continuous function on a convex set with `g(x) + g(y) ≤ 2 g((x + y)/2)` is concave there. -/
theorem concaveOn_of_midpoint_on {g : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D) (hc : ContinuousOn g D)
    (hm : ∀ x ∈ D, ∀ y ∈ D, g x + g y ≤ 2 * g ((x + y) / 2)) : ConcaveOn ℝ D g := by
  refine ⟨hD, fun x hx y hy a b ha hb hab => ?_⟩
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, x + t * (y - x) ∈ D := fun t ht => by
    simpa only [smul_eq_mul] using hD.add_smul_sub_mem hx hy ht
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ t, φ t = g (x + t * (y - x)) - ((1 - t) * g x + t * g y) :=
    ⟨_, fun _ => rfl⟩
  have hφc : ContinuousOn φ (Icc 0 1) := by
    rw [show φ = fun t => g (x + t * (y - x)) - ((1 - t) * g x + t * g y) from funext hφ]
    exact (hc.comp (by fun_prop) hline).sub (by fun_prop)
  have h0 : φ 0 = 0 := by rw [hφ]; simp
  have h1 : φ 1 = 0 := by rw [hφ]; simp
  have hmid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, φ s + φ t ≤ 2 * φ ((s + t) / 2) := by
    intro s hs t ht
    have := hm _ (hline s hs) _ (hline t ht)
    rw [show (x + s * (y - x) + (x + t * (y - x))) / 2 = x + (s + t) / 2 * (y - x) by ring] at this
    rw [hφ, hφ, hφ]
    linarith
  have key : 0 ≤ φ b := by
    by_contra! hneg
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hφc
    have hlt : φ t₀ < 0 := (hmin ⟨hb, by linarith⟩).trans_lt hneg
    have hT : IsCompact (Icc (0 : ℝ) 1 ∩ φ ⁻¹' {φ t₀}) :=
      isCompact_Icc.of_isClosed_subset
        (hφc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨t₁, ⟨ht₁, hv⟩, hleast⟩ := hT.exists_isLeast ⟨t₀, ht₀, rfl⟩
    have hv' : φ t₁ = φ t₀ := hv
    have hp0 : 0 < t₁ := lt_of_le_of_ne ht₁.1 (by rintro rfl; linarith)
    have hp1 : t₁ < 1 := lt_of_le_of_ne ht₁.2 (by rintro rfl; linarith)
    obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ t₁ ∧ δ ≤ 1 - t₁ :=
      ⟨min t₁ (1 - t₁), lt_min hp0 (by linarith), min_le_left _ _, min_le_right _ _⟩
    have hm1 : t₁ - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hm2 : t₁ + δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hs : φ t₀ < φ (t₁ - δ) := lt_of_le_of_ne (hmin hm1) fun he => by
      have := hleast ⟨hm1, he.symm⟩
      linarith
    have hs2 : φ t₀ ≤ φ (t₁ + δ) := hmin hm2
    have := hmid (t₁ - δ) hm1 (t₁ + δ) hm2
    rw [show (t₁ - δ + (t₁ + δ)) / 2 = t₁ by ring] at this
    linarith
  rw [hφ] at key
  obtain rfl : a = 1 - b := by linarith
  simp only [smul_eq_mul]
  rw [show (1 - b) * x + b * y = x + b * (y - x) by ring]
  linarith

/-- A continuous function on the line with `g(x) + g(y) ≤ 2 g((x + y)/2)` is concave. -/
theorem concaveOn_of_midpoint {g : ℝ → ℝ} (hc : Continuous g)
    (hm : ∀ x y, g x + g y ≤ 2 * g ((x + y) / 2)) : ConcaveOn ℝ univ g :=
  concaveOn_of_midpoint_on convex_univ hc.continuousOn fun x _ y _ => hm x y

/-- **The entropy is concave in the logarithm of the length.** -/
theorem concaveOn_log_of_ssa {S : ℝ → ℝ} (h : IsDiamondSSA S) (hc : ContinuousOn S (Ioi 0)) :
    ConcaveOn ℝ univ (fun ℓ => S (exp ℓ)) := by
  refine concaveOn_of_midpoint (hc.comp_continuous Real.continuous_exp fun ℓ => exp_pos ℓ)
    fun x y => ?_
  have h1 := add_le_two_mul_of_ssa h (exp_pos x) (exp_pos y)
  rwa [← exp_add, ← Real.exp_half] at h1

/-- **A converse.** A function that is concave in the logarithm of the length and does not decrease
is strongly subadditive on diamonds. -/
theorem ssa_of_concave_of_monotone {S : ℝ → ℝ} (hconc : ConcaveOn ℝ univ (fun ℓ => S (exp ℓ)))
    (hmono : MonotoneOn S (Ioi 0)) : IsDiamondSSA S := by
  intro A B I U h
  obtain ⟨hu1, hu2⟩ := h.inter_u
  obtain ⟨hv1, hv2⟩ := h.inter_v
  obtain ⟨wu1, wu2⟩ := h.span_u
  obtain ⟨wv1, wv2⟩ := h.span_v
  have a1 := h.u₀_le
  have a2 := h.u₁_le
  have a3 := h.v₀_le
  have a4 := h.v₁_le
  have iu := I.hu
  have iv := I.hv
  rw [hu1, hu2] at iu
  rw [hv1, hv2] at iv
  have hI := I.properLength_pos
  have hA := A.properLength_pos
  have hB := B.properLength_pos
  have hU := U.properLength_pos
  have lIA : I.properLength ≤ A.properLength := by
    unfold properLength
    rw [hu1, hu2, hv1, hv2]
    exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  have lAU : A.properLength ≤ U.properLength := by
    unfold properLength
    rw [wu1, wu2, wv1, wv2]
    exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  have lprod : I.properLength * U.properLength ≤ A.properLength * B.properLength := by
    unfold properLength
    rw [hu1, hu2, hv1, hv2, wu1, wu2, wv1, wv2,
      ← Real.sqrt_mul (mul_nonneg (by linarith) (by linarith)),
      ← Real.sqrt_mul (mul_nonneg (by linarith) (by linarith))]
    refine Real.sqrt_le_sqrt ?_
    have e1 : (A.u₁ - B.u₀) * (B.u₁ - A.u₀) ≤ (A.u₁ - A.u₀) * (B.u₁ - B.u₀) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr a2)]
    have e2 : (B.v₁ - A.v₀) * (A.v₁ - B.v₀) ≤ (A.v₁ - A.v₀) * (B.v₁ - B.v₀) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr a3) (sub_nonneg.mpr a4)]
    have e3 := mul_le_mul e1 e2 (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
    linarith
  -- the same in logarithms, with the comparison length `I U / A ≤ B`
  have hkey : S I.properLength + S U.properLength
      ≤ S A.properLength + S (I.properLength * U.properLength / A.properLength) := by
    rcases eq_or_lt_of_le (lIA.trans lAU) with he | hlt
    · have e1 : A.properLength = U.properLength := le_antisymm lAU (he ▸ lIA)
      rw [e1, mul_div_cancel_right₀ _ hU.ne']
      linarith
    · have hd : 0 < log U.properLength - log I.properLength :=
        sub_pos.mpr (Real.log_lt_log hI hlt)
      obtain ⟨t, ht⟩ : ∃ t, t = (log A.properLength - log I.properLength) /
          (log U.properLength - log I.properLength) := ⟨_, rfl⟩
      have ht0 : 0 ≤ t := ht ▸ div_nonneg (sub_nonneg.mpr (Real.log_le_log hI lIA)) hd.le
      have ht1 : t ≤ 1 := by
        rw [ht, div_le_one hd]
        linarith [Real.log_le_log hA lAU]
      have hta : t * (log U.properLength - log I.properLength)
          = log A.properLength - log I.properLength := by rw [ht, div_mul_cancel₀ _ hd.ne']
      have c1 := hconc.2 (mem_univ (log I.properLength)) (mem_univ (log U.properLength))
        (sub_nonneg.mpr ht1) ht0 (by ring)
      have c2 := hconc.2 (mem_univ (log I.properLength)) (mem_univ (log U.properLength))
        ht0 (sub_nonneg.mpr ht1) (by ring)
      simp only [smul_eq_mul, Real.exp_log hI, Real.exp_log hU] at c1 c2
      rw [show (1 - t) * log I.properLength + t * log U.properLength = log A.properLength by
        linarith, Real.exp_log hA] at c1
      rw [show t * log I.properLength + (1 - t) * log U.properLength
          = log (I.properLength * U.properLength / A.properLength) by
        rw [Real.log_div (mul_pos hI hU).ne' hA.ne', Real.log_mul hI.ne' hU.ne']
        linarith, Real.exp_log (div_pos (mul_pos hI hU) hA)] at c2
      linarith
  have hle : S (I.properLength * U.properLength / A.properLength) ≤ S B.properLength :=
    hmono (div_pos (mul_pos hI hU) hA) hB
      ((div_le_iff₀ hA).mpr (lprod.trans_eq (mul_comm _ _)))
  linarith

/-! ## Two facts about concave functions -/

/-- A function that is concave on `D` lies there below the line through `(x, g x)` whose slope is
the derivative from the right, for every interior point `x`. -/
theorem concaveOn_le_rightTangent {g : ℝ → ℝ} {D : Set ℝ} (hg : ConcaveOn ℝ D g) {x y : ℝ}
    (hx : x ∈ interior D) (hy : y ∈ D) : g y ≤ g x + derivWithin g (Ioi x) x * (y - x) := by
  have hf : ConvexOn ℝ D (-g) := hg.neg
  have hR : derivWithin (-g) (Ioi x) x = -derivWithin g (Ioi x) x := derivWithin.neg
  rcases lt_trichotomy x y with h | rfl | h
  · have h1 := hf.rightDeriv_le_slope_of_mem_interior hx hy h
    rw [hR, slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at h1
    simp only [Pi.neg_apply] at h1
    linarith
  · simp
  · have h1 := (hf.slope_le_leftDeriv_of_mem_interior hy hx h).trans
      (hf.leftDeriv_le_rightDeriv_of_mem_interior hx)
    rw [hR, slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at h1
    simp only [Pi.neg_apply] at h1
    linarith

/-- A concave function on the line lies below the line through `(x, g x)` whose slope is the
derivative from the right. -/
theorem concave_le_rightTangent {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g) (x y : ℝ) :
    g y ≤ g x + derivWithin g (Ioi x) x * (y - x) :=
  concaveOn_le_rightTangent hg (by simp) (mem_univ y)

/-- The derivative from the right of a function that is concave on `D` does not increase in the
interior of `D`. This is Mathlib's `ConvexOn.monotoneOn_rightDeriv` for `-g`. -/
theorem concaveOn_rightDeriv_antitoneOn {g : ℝ → ℝ} {D : Set ℝ} (hg : ConcaveOn ℝ D g) :
    AntitoneOn (fun x => derivWithin g (Ioi x) x) (interior D) := fun x hx y hy hxy => by
  have h := hg.neg.monotoneOn_rightDeriv hx hy hxy
  simp only [derivWithin.neg] at h
  exact neg_le_neg_iff.mp h

/-- The derivative from the right of a concave function on the line does not increase. -/
theorem concave_rightDeriv_antitone {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g) :
    Antitone fun x => derivWithin g (Ioi x) x := fun _ _ hxy =>
  concaveOn_rightDeriv_antitoneOn hg (by simp) (by simp) hxy

/-! ## The c-function and the bound -/

/-- **The entropic c-function** `c(L) = 3 dS/d(log L)`, with the derivative from the right. -/
noncomputable def entropicC (S : ℝ → ℝ) (L : ℝ) : ℝ :=
  3 * derivWithin (fun ℓ => S (exp ℓ)) (Ioi (log L)) (log L)

/-- Where `S` is differentiable, `c(L) = 3 L S'(L)`. -/
theorem entropicC_eq {S : ℝ → ℝ} {s L : ℝ} (hL : 0 < L) (h : HasDerivAt S s L) :
    entropicC S L = 3 * L * s := by
  have h1 : HasDerivAt (fun ℓ => S (exp ℓ)) (s * exp (log L)) (log L) :=
    HasDerivAt.comp (log L) (by rwa [Real.exp_log hL]) (Real.hasDerivAt_exp (log L))
  rw [entropicC, h1.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _), Real.exp_log hL]
  ring

/-- **The entropic c-theorem.** If the entropy depends only on the proper length, is strongly
subadditive on diamonds and continuous, then `c(L)` does not increase with `L`. Instance:
`massiveEntropy`, where `c(L) = c/(1 + m² L²)`. -/
theorem entropicC_antitoneOn {S : ℝ → ℝ} (h : IsDiamondSSA S) (hc : ContinuousOn S (Ioi 0)) :
    AntitoneOn (entropicC S) (Ioi 0) := fun _ hx _ _ hxy =>
  mul_le_mul_of_nonneg_left
    (concave_rightDeriv_antitone (concaveOn_log_of_ssa h hc) (Real.log_le_log hx hxy)) (by norm_num)

/-- **The logarithmic entropy bound.** For all lengths `L₀, L > 0`,
`S(L) ≤ S(L₀) + (c(L₀)/3) log(L/L₀)`. The length `L` may be smaller than `L₀`. Equality holds for
the logarithm (`massiveEntropy` with `m = 0`). -/
theorem entropy_le_log_bound {S : ℝ → ℝ} (h : IsDiamondSSA S) (hc : ContinuousOn S (Ioi 0))
    {L₀ L : ℝ} (h0 : 0 < L₀) (hL : 0 < L) :
    S L ≤ S L₀ + entropicC S L₀ / 3 * log (L / L₀) := by
  have h1 := concave_le_rightTangent (concaveOn_log_of_ssa h hc) (log L₀) (log L)
  simp only [Real.exp_log h0, Real.exp_log hL] at h1
  rw [Real.log_div hL.ne' h0.ne', entropicC]
  linarith

/-- **The Casini-Huerta bound from strong subadditivity.** At every reference length `L₀` with
`c(L₀) > 0` the hypothesis `H_CasiniHuerta_Bound_Valid` holds, with central charge `c(L₀)` and
cutoff `ε = L₀ exp(-3 S(L₀)/c(L₀))`. The condition `c(L₀) > 0` is needed twice: it is a field of the
hypothesis, and `ε` contains `1/c(L₀)`. It fails for an entropy that does not grow. -/
theorem casiniHuerta_bound_of_ssa {S : ℝ → ℝ} (h : IsDiamondSSA S) (hc : ContinuousOn S (Ioi 0))
    {L₀ : ℝ} (h0 : 0 < L₀) (hpos : 0 < entropicC S L₀) :
    RTCasiniHuertaBounds.H_CasiniHuerta_Bound_Valid S (entropicC S L₀)
      (L₀ * exp (-3 * S L₀ / entropicC S L₀)) where
  c_pos := hpos
  uv_pos := by positivity
  ch_bound L hL := by
    have hL0 : 0 < L := lt_trans (by positivity) hL
    refine (entropy_le_log_bound h hc h0 hL0).trans_eq ?_
    rw [Real.log_div hL0.ne' h0.ne', Real.log_div hL0.ne' (by positivity),
      Real.log_mul h0.ne' (exp_pos _).ne', Real.log_exp]
    field_simp
    ring

/-- **The hypothesis at all lengths excludes a nonnegative entropy**, except for a constant one. If
`S` satisfies the inequality at all lengths in `(0, ∞)`, is continuous there and is bounded below,
then it is constant. So if `S` satisfies the inequality, is continuous and is not constant, it takes
arbitrarily negative values. -/
theorem eq_of_ssa_of_bddBelow {S : ℝ → ℝ} (h : IsDiamondSSA S) (hc : ContinuousOn S (Ioi 0))
    {B : ℝ} (hB : ∀ L, 0 < L → B ≤ S L) {L L' : ℝ} (hL : 0 < L) (hL' : 0 < L') : S L = S L' := by
  have hconc := concaveOn_log_of_ssa h hc
  have hz : ∀ x, derivWithin (fun ℓ => S (exp ℓ)) (Ioi x) x = 0 := by
    intro x
    by_contra hne
    obtain ⟨D, hD⟩ : ∃ D, D = derivWithin (fun ℓ => S (exp ℓ)) (Ioi x) x := ⟨_, rfl⟩
    rw [← hD] at hne
    have h1 := concave_le_rightTangent hconc x (x + (B - 1 - S (exp x)) / D)
    rw [← hD, add_sub_cancel_left, mul_div_cancel₀ _ hne] at h1
    have h2 := hB (exp (x + (B - 1 - S (exp x)) / D)) (exp_pos _)
    linarith
  have key : ∀ x y, S (exp y) ≤ S (exp x) := fun x y => by
    simpa only [hz, zero_mul, add_zero] using concave_le_rightTangent hconc x y
  have h1 := key (log L) (log L')
  have h2 := key (log L') (log L)
  rw [Real.exp_log hL, Real.exp_log hL'] at h1 h2
  exact le_antisymm h2 h1

/-! ## Lengths above a cutoff

A nonnegative entropy can satisfy the inequality if it is assumed only for lengths above a cutoff
`a > 0`. The overlap has the smallest proper length of the four diamonds, so it is enough to bound
this one from below. -/

/-- **Strong subadditivity on diamonds above a cutoff `a`**: the inequality for all crossed diamonds
whose overlap has proper length at least `a`. -/
def IsDiamondSSAAbove (a : ℝ) (S : ℝ → ℝ) : Prop :=
  ∀ A B I U : Diamond, Crossed A B I U → a ≤ I.properLength →
    S I.properLength + S U.properLength ≤ S A.properLength + S B.properLength

/-- The inequality at all lengths implies the one above every cutoff. -/
theorem IsDiamondSSA.above {S : ℝ → ℝ} (h : IsDiamondSSA S) (a : ℝ) : IsDiamondSSAAbove a S :=
  fun A B I U hX _ => h A B I U hX

/-- `S(r) + S(R) ≤ 2 S(√(r R))` for lengths above the cutoff. -/
theorem add_le_two_mul_of_ssaAbove {S : ℝ → ℝ} {a : ℝ} (h : IsDiamondSSAAbove a S) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (har : a ≤ r) (haR : a ≤ R) : S r + S R ≤ 2 * S √(r * R) := by
  wlog hrR : r ≤ R generalizing r R
  · have := this hR hr haR har (le_of_not_ge hrR)
    rw [mul_comm R r] at this
    linarith
  have h1 := h _ _ _ _ (crossed_corner hr hrR)
    (by rwa [properLength_rect, Real.sqrt_mul_self hr.le])
  simp only [properLength_rect, Real.sqrt_mul_self hr.le, Real.sqrt_mul_self hR.le,
    mul_comm R r] at h1
  linarith

/-- **Above the cutoff the entropy is concave in the logarithm of the length**, on
`[log a, ∞)`. -/
theorem concaveOn_log_of_ssaAbove {S : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (h : IsDiamondSSAAbove a S)
    (hc : ContinuousOn S (Ici a)) : ConcaveOn ℝ (Ici (log a)) (fun ℓ => S (exp ℓ)) := by
  have hm : ∀ ℓ ∈ Ici (log a), a ≤ exp ℓ := fun ℓ hℓ => (Real.log_le_iff_le_exp ha).mp hℓ
  refine concaveOn_of_midpoint_on (convex_Ici _)
    (hc.comp Real.continuous_exp.continuousOn hm) fun x hx y hy => ?_
  have h1 := add_le_two_mul_of_ssaAbove h (exp_pos x) (exp_pos y) (hm x hx) (hm y hy)
  rwa [← exp_add, ← Real.exp_half] at h1

private theorem log_mem_interior {a L : ℝ} (ha : 0 < a) (hL : a < L) :
    log L ∈ interior (Ici (log a)) := by
  rw [interior_Ici]
  exact Real.log_lt_log ha hL

/-- **The entropic c-theorem above a cutoff.** If the inequality holds above `a > 0`, then `c(L)`
does not increase for `L > a`. Instance with a nonnegative entropy: `massiveEntropy_above`. -/
theorem entropicC_antitoneOn_above {S : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (h : IsDiamondSSAAbove a S)
    (hc : ContinuousOn S (Ici a)) : AntitoneOn (entropicC S) (Ioi a) := fun x hx _ hy hxy =>
  mul_le_mul_of_nonneg_left
    (concaveOn_rightDeriv_antitoneOn (concaveOn_log_of_ssaAbove ha h hc) (log_mem_interior ha hx)
      (log_mem_interior ha hy) (Real.log_le_log (ha.trans hx) hxy)) (by norm_num)

/-- **The logarithmic entropy bound above a cutoff**: `S(L) ≤ S(L₀) + (c(L₀)/3) log(L/L₀)` for
`L₀ > a` and `L ≥ a`. -/
theorem entropy_le_log_bound_above {S : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (h : IsDiamondSSAAbove a S)
    (hc : ContinuousOn S (Ici a)) {L₀ L : ℝ} (h0 : a < L₀) (hL : a ≤ L) :
    S L ≤ S L₀ + entropicC S L₀ / 3 * log (L / L₀) := by
  have p0 : 0 < L₀ := ha.trans h0
  have pL : 0 < L := ha.trans_le hL
  have h1 := concaveOn_le_rightTangent (concaveOn_log_of_ssaAbove ha h hc)
    (log_mem_interior ha h0) (show log L ∈ Ici (log a) from Real.log_le_log ha hL)
  simp only [Real.exp_log p0, Real.exp_log pL] at h1
  rw [Real.log_div pL.ne' p0.ne', entropicC]
  linarith

/-! ## An entropy with a mass, and a control -/

/-- **An entropy function with a mass**: `S(L) = (c/6) log(L² / (ε² (1 + m² L²)))`. For `m L ≪ 1` it
is `(c/3) log(L/ε)`, and for `m L ≫ 1` it tends to `(c/3) log(1/(m ε))`. It is an interpolation
chosen for its simple form and not the entropy of a particular field theory. For `c > 0` it is
negative exactly for `L² < ε² (1 + m² L²)` (`massiveEntropy_neg_iff`): this is `L < ε` for `m = 0`,
and every length if `m ε ≥ 1`. -/
noncomputable def massiveEntropy (c m ε L : ℝ) : ℝ :=
  c / 6 * log (L ^ 2 / (ε ^ 2 * (1 + m ^ 2 * L ^ 2)))

/-- The derivative of `massiveEntropy`. -/
theorem massiveEntropy_hasDerivAt (c m : ℝ) {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    HasDerivAt (massiveEntropy c m ε) (c / 3 / (L * (1 + m ^ 2 * L ^ 2))) L := by
  have hq : 0 < 1 + m ^ 2 * L ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * L) L := by simpa using hasDerivAt_pow 2 L
  have h2 : HasDerivAt (fun x : ℝ => ε ^ 2 * (1 + m ^ 2 * x ^ 2)) (ε ^ 2 * (m ^ 2 * (2 * L))) L :=
    ((h1.const_mul (m ^ 2)).const_add 1).const_mul (ε ^ 2)
  have hne : L ^ 2 / (ε ^ 2 * (1 + m ^ 2 * L ^ 2)) ≠ 0 := by positivity
  have h3 := ((h1.div h2 (by positivity)).log hne).const_mul (c / 6)
  refine h3.congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

/-- **The c-function of the massive entropy** is `c / (1 + m² L²)`: it starts at `c` and falls to
`0` when `m ≠ 0`. -/
theorem entropicC_massiveEntropy (c m : ℝ) {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    entropicC (massiveEntropy c m ε) L = c / (1 + m ^ 2 * L ^ 2) := by
  have hq : 0 < 1 + m ^ 2 * L ^ 2 := by positivity
  rw [entropicC_eq hL (massiveEntropy_hasDerivAt c m hε hL)]
  field_simp

/-- The massive entropy is continuous on the positive lengths. -/
theorem massiveEntropy_continuousOn (c m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (massiveEntropy c m ε) (Ioi 0) := fun _ hL =>
  (massiveEntropy_hasDerivAt c m hε hL).continuousAt.continuousWithinAt

/-- **The massive entropy is strongly subadditive on diamonds**, for `c ≥ 0` and every mass. -/
theorem massiveEntropy_ssa {c : ℝ} (m : ℝ) {ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    IsDiamondSSA (massiveEntropy c m ε) := by
  have hd : ∀ ℓ, HasDerivAt (fun ℓ => massiveEntropy c m ε (exp ℓ))
      (c / 3 / (1 + m ^ 2 * exp ℓ ^ 2)) ℓ := fun ℓ => by
    refine ((massiveEntropy_hasDerivAt c m hε (exp_pos ℓ)).comp ℓ
      (Real.hasDerivAt_exp ℓ)).congr_deriv ?_
    have h1 := exp_pos ℓ
    have h2 : 0 < 1 + m ^ 2 * exp ℓ ^ 2 := by positivity
    field_simp
  refine ssa_of_concave_of_monotone ?_ ?_
  · refine Antitone.concaveOn_univ_of_deriv (fun ℓ => (hd ℓ).differentiableAt) fun a b hab => ?_
    rw [(hd a).deriv, (hd b).deriv]
    have h1 : exp a ^ 2 ≤ exp b ^ 2 :=
      pow_le_pow_left₀ (exp_pos a).le (Real.exp_le_exp.mpr hab) 2
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg m)])
  · refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (massiveEntropy_continuousOn c m hε) ?_ ?_ <;>
      rw [interior_Ioi] <;> intro L hL
    · exact (massiveEntropy_hasDerivAt c m hε hL).differentiableAt.differentiableWithinAt
    · have hL' : 0 < L := hL
      rw [(massiveEntropy_hasDerivAt c m hε hL').deriv]
      positivity

/-- **Where the massive entropy is negative**, for `c > 0`. -/
theorem massiveEntropy_neg_iff {c ε L : ℝ} (m : ℝ) (hc : 0 < c) (hε : 0 < ε) (hL : 0 < L) :
    massiveEntropy c m ε L < 0 ↔ L ^ 2 < ε ^ 2 * (1 + m ^ 2 * L ^ 2) := by
  have hq : 0 < ε ^ 2 * (1 + m ^ 2 * L ^ 2) := by positivity
  have hx : 0 < L ^ 2 / (ε ^ 2 * (1 + m ^ 2 * L ^ 2)) := by positivity
  have h6 : 0 < c / 6 := by positivity
  rw [massiveEntropy, ← div_lt_one hq, ← Real.log_neg_iff hx]
  refine ⟨fun h => ?_, mul_neg_of_pos_of_neg h6⟩
  by_contra! h'
  linarith [mul_nonneg h6.le h']

/-- **A nonnegative entropy that satisfies the inequality above a cutoff.** If
`ε² (1 + m² a²) ≤ a²`, for instance `m = 0` and `ε ≤ a`, then the massive entropy satisfies the
inequality above `a` and is not negative there. -/
theorem massiveEntropy_above {c m ε a : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (ha : 0 < a)
    (h : ε ^ 2 * (1 + m ^ 2 * a ^ 2) ≤ a ^ 2) :
    IsDiamondSSAAbove a (massiveEntropy c m ε) ∧ ∀ L, a ≤ L → 0 ≤ massiveEntropy c m ε L := by
  refine ⟨(massiveEntropy_ssa m hc hε).above a, fun L hL => ?_⟩
  have hL0 : 0 < L := ha.trans_le hL
  have hq : 0 < ε ^ 2 * (1 + m ^ 2 * L ^ 2) := by positivity
  refine mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hq).mpr ?_))
  have h1 : a ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ ha.le hL 2
  have h2 : 0 ≤ 1 - ε ^ 2 * m ^ 2 := by
    have h3 : 0 ≤ (1 - ε ^ 2 * m ^ 2) * a ^ 2 := by nlinarith [sq_nonneg ε]
    exact nonneg_of_mul_nonneg_left h3 (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

/-- The case `c = 3`, `m = 0`, `ε = a = 1`: the entropy `log L` is not negative above the cutoff
`1` and has the constant c-function `3`. -/
example : (∀ L, 1 ≤ L → 0 ≤ massiveEntropy 3 0 1 L) ∧
    ∀ L, 0 < L → entropicC (massiveEntropy 3 0 1) L = 3 :=
  ⟨(massiveEntropy_above (by norm_num) one_pos one_pos (by norm_num)).2, fun L hL => by
    rw [entropicC_massiveEntropy 3 0 one_pos hL]; norm_num⟩

/-- **The derived bound for the massive entropy.** All hypotheses of `casiniHuerta_bound_of_ssa`
hold at every length `L₀ > 0`, for every `c > 0` and every mass. -/
theorem massiveEntropy_casiniHuerta {c m ε L₀ : ℝ} (hc : 0 < c) (hε : 0 < ε) (h0 : 0 < L₀) :
    RTCasiniHuertaBounds.H_CasiniHuerta_Bound_Valid (massiveEntropy c m ε)
      (c / (1 + m ^ 2 * L₀ ^ 2))
      (L₀ * exp (-3 * massiveEntropy c m ε L₀ / (c / (1 + m ^ 2 * L₀ ^ 2)))) := by
  have h := casiniHuerta_bound_of_ssa (massiveEntropy_ssa m hc.le hε)
    (massiveEntropy_continuousOn c m hε) h0
    (by rw [entropicC_massiveEntropy c m hε h0]; positivity)
  rwa [entropicC_massiveEntropy c m hε h0] at h

/-- **Control.** The volume law `S(L) = L` is not strongly subadditive on diamonds: for lengths `1`
and `4` the inequality would read `5 ≤ 4`. -/
theorem volumeLaw_not_ssa : ¬ IsDiamondSSA fun L => L := by
  intro h
  have h1 := add_le_two_mul_of_ssa h one_pos (show (0 : ℝ) < 4 by norm_num)
  rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
  norm_num at h1

end SKEFTHawking.EntropicCTheorem
