import SKEFTHawking.SurfaceEquatorialLift
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Deck signs on the equatorial projective plane

A continuous, pointwise nonzero family commuting with all four ambient
Clifford generators cannot exchange the lift systems. Each local matrix
would be scalar. Pulling back along the stereographic parametrization
would give a nonvanishing complex function on the parameter plane, odd
on its unit circle. Its continuous logarithm would have a constant
half-turn increment there, impossible for a single-valued logarithm
around the full circle.

The constant tangent half-turn does exchange the lift matrices while
preserving the bilinear pairing. Its conjugation reverses both tangent
generators and fixes the two normals. This distinction concerns the
specified frame and does not classify intrinsic bundles.
-/

namespace SKEFTHawking.SurfaceNormalOrientation
open RP2PointSet RP2Manifold SurfaceDoubleLift SurfaceComparison SurfacePinReturn Matrix
noncomputable section

/-- Unit circle in the parameter plane. -/
def equatorParam (t : ℝ) := (Real.cos t, Real.sin t)

/-- A logarithm on the parameter plane rules out an odd restriction to its unit circle. -/
theorem no_nonzero_odd_equator (g : ℝ × ℝ → ℂ) (hc : Continuous g) (hn : ∀ x, g x ≠ 0)
    (ha : ∀ t, g (-equatorParam t) = -g (equatorParam t)) : False := by
  -- Lift through the exponential covering before restricting to the circle.
  let a : ℝ × ℝ := 0
  obtain ⟨f, ⟨_, hf⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨g, hc⟩ (Complex.exp_log (hn a)) (fun x ↦ hn x)
  have e (x : ℝ × ℝ) : Complex.exp (f x) = g x := congrFun hf x
  let d : ℝ → ℂ := fun t ↦ f (-equatorParam t) - f (equatorParam t)
  have hd : Continuous d := by unfold d equatorParam; fun_prop
  have he (t : ℝ) : Complex.exp (d t) = -1 := by
    unfold d
    rw [Complex.exp_sub, e, e, ha, neg_div, div_self (hn _)]
  -- The increment is constant, yet at antipodal points it negates itself.
  have h := Complex.isCoveringMap_exp.const_of_comp hd
    (fun t u ↦ Subtype.ext ((he t).trans (he u).symm)) 0 Real.pi
  have hr : equatorParam Real.pi = -equatorParam 0 := by simp [equatorParam]
  have hz : d 0 = 0 := by
    unfold d at h ⊢
    rw [hr, neg_neg] at h
    linear_combination h / 2
  have hh := he 0
  rw [hz, Complex.exp_zero] at hh
  norm_num at hh

private def northRep (u : ℝ × ℝ) : S2 :=
  let r := u.1 ^ 2 + u.2 ^ 2
  ⟨WithLp.toLp 2 ![(1 - r) / (1 + r), 2 * u.1 / (1 + r), 2 * u.2 / (1 + r)], by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs]
    have h : 1 + r ≠ 0 := by unfold r; positivity
    field_simp
    simp only [sq_abs]
    unfold r
    ring⟩

private theorem northRep_cont : Continuous northRep := by
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (f := fun u : ℝ × ℝ ↦ ![(1 - (u.1 ^ 2 + u.2 ^ 2)) / (1 + (u.1 ^ 2 + u.2 ^ 2)),
      2 * u.1 / (1 + (u.1 ^ 2 + u.2 ^ 2)), 2 * u.2 / (1 + (u.1 ^ 2 + u.2 ^ 2))]) ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop (disch := intros; positivity)

private theorem northRep_north (u : ℝ × ℝ) : 1 + (northRep u).val 0 ≠ 0 := by
  change 1 + (1 - (u.1 ^ 2 + u.2 ^ 2)) / (1 + (u.1 ^ 2 + u.2 ^ 2)) ≠ 0
  have h : 1 + (u.1 ^ 2 + u.2 ^ 2) ≠ 0 := by positivity
  intro he
  have e := (div_eq_iff h).mp (show (1 - (u.1 ^ 2 + u.2 ^ 2)) / (1 + (u.1 ^ 2 + u.2 ^ 2)) = -1 by linarith)
  linarith

private theorem northRep_antipode (t : ℝ) : northRep (-equatorParam t) = -northRep (equatorParam t) := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [northRep, equatorParam, Real.cos_sq_add_sin_sq, neg_div]

/-- A local scalar on each chart must agree on identical sheets and change sign
on opposite sheets. Gluing over the parameter plane requires continuity only
in the projective point, with no regularity in the chart index. -/
theorem no_continuous_scalar_lift_exchange (s : S2 → RP2 → ℂ)
    (hc : ∀ i, ContinuousOn (s i) (region i))
    (hn : ∀ i p, p ∈ region i → s i p ≠ 0)
    (he : ∀ i j p, p ∈ region i → p ∈ region j →
      s j p • lifts .positive i j p = s i p • lifts .negative i j p) : False := by
  let q : ℝ × ℝ → RP2 := fun u ↦ Quotient.mk'' (northRep u)
  have hq : Continuous q := continuous_quotient_mk'.comp northRep_cont
  have hp (u : ℝ × ℝ) {i : S2} (h : northRep u ∈ hemi i) : q u ∈ region i :=
    ⟨northRep u, ⟨h, northRep_north u⟩, rfl⟩
  have hm (u : ℝ × ℝ) := hp u (mem_hemi_self _)
  apply no_nonzero_odd_equator (fun u ↦ s (northRep u) (q u)) _ (fun u ↦ hn _ _ (hm u))
  · intro t
    have e : q (-equatorParam t) = q (equatorParam t) := by
      unfold q
      rw [northRep_antipode]
      exact mk_neg _
    have h := hm (-equatorParam t)
    rw [e] at h ⊢
    have hx : sheet (northRep (equatorParam t)) (q (equatorParam t)) = northRep (equatorParam t) :=
      sheet_mk _ (mem_hemi_self _)
    have hy : sheet (northRep (-equatorParam t)) (q (equatorParam t)) = -northRep (equatorParam t) := by
      rw [← e, ← northRep_antipode]
      exact sheet_mk _ (mem_hemi_self _)
    have hne : lifts .negative (northRep (equatorParam t)) (northRep (-equatorParam t)) (q (equatorParam t)) =
       -lifts .positive (northRep (equatorParam t)) (northRep (-equatorParam t)) (q (equatorParam t)) := by
      rw [lifts, lifts, hx, hy, changeLift, changeLift]
      simp [(ne_neg_of_mem_unit_sphere ℝ (northRep (equatorParam t))).symm, flip,
        PinPlusSpectralResponse.Lift.firstSign]
    have hw := he _ _ _ (hm (equatorParam t)) h
    rw [hne, smul_neg, ← neg_smul] at hw
    exact (((equatorial_family .positive).1 _ _).2 _ (hm (equatorParam t)) h).cancel hw
  · -- Near each point the moving chart gives the same scalar as a single fixed chart.
    apply continuous_iff_continuousAt.mpr
    intro u
    apply ((hc (northRep u)).continuousAt ((region_open _).mem_nhds (hm u)) |>.comp (x := u) hq.continuousAt).congr
    filter_upwards [northRep_cont.continuousAt.preimage_mem_nhds
      ((hemi_isOpen (northRep u)).mem_nhds (mem_hemi_self _))] with v hv
    have eq := he _ _ _ (hp v hv) (hm v)
    have hh : sheet (northRep u) (q v) = northRep v := sheet_mk _ hv
    have hh' : sheet (northRep v) (q v) = northRep v := sheet_mk _ (mem_hemi_self _)
    rw [lifts, lifts, hh, hh', changeLift, changeLift, if_pos rfl, if_pos rfl] at eq
    exact (Over.cancel (T := 1) (A := 1) (over_word []) eq).symm

open ADW.FiniteGrassmannCoframe
open ADW.SimplicialSelection

/-- Even without a normalization condition, fixing the ambient generators and
requiring a nonzero intertwiner at every point precludes exchanging the lifts. -/
theorem no_commuting_lift_exchange (G : S2 → RP2 → Mat)
    (hc : ∀ i, ContinuousOn (G i) (region i))
    (hn : ∀ i p, p ∈ region i → G i p ≠ 0)
    (ha : ∀ i p, p ∈ region i → ∀ a, Commute (G i p) (gamma a))
    (he : ∀ i j p, p ∈ region i → p ∈ region j →
      G j p * lifts .positive i j p = lifts .negative i j p * G i p) : False := by
  let s := fun i p ↦ G i p 0 0
  have hs (i p) (hp : p ∈ region i) : G i p = s i p • (1:Mat) := by
    obtain ⟨c, h⟩ := gamma_central _ (ha i p hp)
    simp [s, h]
  apply no_continuous_scalar_lift_exchange s
  · intro i
    exact (show Continuous (fun A : Mat ↦ A 0 0) by fun_prop).comp_continuousOn (hc i)
  · intro i p hp h
    apply hn i p hp
    rw [hs i p hp, h, zero_smul]
  · intro i j p hp hq
    have h := he i j p hp hq
    rw [hs j p hq, hs i p hp, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at h
    exact h

/-- Continuous gauges preserving the bilinear pairing and fixing each Clifford generator
cannot exchange the two equatorial lift systems. -/
theorem no_normalized_frameFixed_lift_exchange (G : S2 → RP2 → Mat)
    (hc : ∀ i, ContinuousOn (G i) (region i))
    (hn : ∀ i p, p ∈ region i → G i p * sharp (G i p) = 1)
    (ha : ∀ i p, p ∈ region i → ∀ a, sharp (G i p) * gamma a * G i p = gamma a)
    (he : ∀ i j p, p ∈ region i → p ∈ region j →
      G j p * lifts .positive i j p = lifts .negative i j p * G i p) : False := by
  apply no_commuting_lift_exchange G hc _ _ he
  · intro i p hp h
    have e := hn i p hp
    rw [h, zero_mul] at e
    exact zero_ne_one e
  · intro i p hp a
    have e := congrArg (fun M : Mat ↦ G i p * M) (ha i p hp a)
    rw [← mul_assoc, ← mul_assoc, hn i p hp, one_mul] at e
    exact e.symm

open SurfaceStableFrame SurfacePinReturn

/-- The product of the two tangent generators is skew under the pairing adjoint and
preserves the bilinear pairing. -/
theorem tangentHalfTurn_sharp_and_normalized : sharp side = -side ∧ side * sharp side = 1 := by
  have h : sharp side = -side := by
    have ha : gamma 0 * gamma 1 = -(gamma 1 * gamma 0) := axisZero_anticommutes 0
    rw [side, sharp_mul, sharp_gamma, sharp_gamma, ha, neg_neg]
  exact ⟨h, by rw [h, mul_neg, side_sq, neg_neg]⟩

/-- The tangent half-turn reverses both tangent generators and fixes both normal generators. -/
theorem tangentHalfTurn_axes (i : Fin 4) :
    sharp side * gamma i * side = if i = 0 ∨ i = 1 then -gamma i else gamma i := by
  rw [tangentHalfTurn_sharp_and_normalized.1]
  split
  · next h =>
      rcases h with rfl | rfl
      · rw [side, neg_mul, neg_mul, mul_assoc, ← mul_assoc (gamma 0) (gamma 0),
          axis_sq, one_mul, mul_assoc, axis_sq, mul_one]
      · rw [side, neg_mul, mul_assoc, axis_sq, mul_one, neg_mul,
          ← mul_assoc, axis_sq, one_mul]
  · next h =>
      have hi : i = 2 ∨ i = 3 := by fin_cases i <;> simp_all
      have hm : triple * gamma i = gamma i * triple := by
        rcases hi with rfl | rfl
        · exact (triple_commutes_succ 1).eq
        · exact (triple_commutes_succ 2).eq
      have he : side * gamma i = gamma i * side := by
        rw [← triple_det, mul_assoc, normal_commutes i hi, ← mul_assoc, hm, mul_assoc]
      rw [neg_mul, he, neg_mul, mul_assoc, side_sq, mul_neg, mul_one, neg_neg]

/-- The constant tangent half-turn intertwines the two equatorial lift matrices
on every overlap. -/
theorem tangentHalfTurn_exchanges_lifts (i j : S2) (p : RP2) :
    side * lifts .positive i j p = lifts .negative i j p * side := by
  unfold lifts changeLift
  split
  · simp
  · simp only [flip, lift, PinPlusSpectralResponse.Lift.firstSign, mul_smul_comm,
      smul_mul_assoc, mul_add, add_mul, side_det, side_triple, triple_side, det_side]
    push_cast
    module

end
end SKEFTHawking.SurfaceNormalOrientation
