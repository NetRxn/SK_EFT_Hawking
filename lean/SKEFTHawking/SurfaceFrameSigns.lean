import SKEFTHawking.SurfaceEquatorialLift

/-!
# Deck signs in the equatorial projective-plane frame

Continuous normalized changes of spinor coordinates fixing the four ambient Clifford generators
cannot exchange the two equatorial lift systems. Along an equatorial semicircle the charts
centred at opposite representatives force incompatible signs at the same projective point.

The constant tangent half-turn exchanges the lift matrices while preserving the bilinear
pairing. Its conjugation reverses the two tangent generators and fixes the two normal
generators. Both conclusions concern the overlap matrices of the specified charts.
-/

namespace SKEFTHawking.SurfaceNormalOrientation
open RP2PointSet RP2Manifold SurfaceDoubleLift PinPlusSymbol Matrix
noncomputable section

/-- The unit circle in the plane where the first coordinate vanishes. -/
def equatorialSignCircle (t : ℝ) : S2 :=
  ⟨WithLp.toLp 2 ![0, Real.cos t, Real.sin t], by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, Real.cos_sq_add_sin_sq]⟩

/-- The equatorial circle varies continuously with its angle. -/
theorem equatorialSignCircle_continuous : Continuous equatorialSignCircle := by
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (f := fun t ↦ ![0, Real.cos t, Real.sin t]) ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- The projective image of the equatorial circle. -/
def equatorialSignLine (t : ℝ) : RP2 := Quotient.mk'' (equatorialSignCircle t)

/-- A circle point in the hemisphere projects to the corresponding frame chart. -/
theorem equatorialSignLine_mem_region (t : ℝ) {i : S2}
    (h : equatorialSignCircle t ∈ hemi i) : equatorialSignLine t ∈ region i := by
  refine ⟨equatorialSignCircle t, ⟨h, ?_⟩, rfl⟩
  change 1 + (0 : ℝ) ≠ 0
  norm_num

/-- Nonzero locally constant scalar gauges cannot intertwine the two equatorial lifts.
The opposite endpoints of the semicircle impose incompatible signs on one fibre. -/
theorem no_locallyConstantScalar_lift_exchange (s : S2 → RP2 → ℂ)
    (hlocal : ∀ i p, p ∈ region i → ∀ᶠ q in nhds p, s i q = s i p)
    (hn : ∀ i p, p ∈ region i → s i p ≠ 0)
    (he : ∀ i j p, p ∈ region i → p ∈ region j →
      s j p • lifts .positive i j p = s i p • lifts .negative i j p) : False := by
  let f := fun t ↦ s (equatorialSignCircle t) (equatorialSignLine t)
  have hc : Continuous equatorialSignLine :=
    continuous_quotient_mk'.comp equatorialSignCircle_continuous
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).2
    intro t
    have ht := equatorialSignLine_mem_region t (mem_hemi_self _)
    filter_upwards [hc.continuousAt.eventually (hlocal _ _ ht),
      equatorialSignCircle_continuous.continuousAt.preimage_mem_nhds
        ((hemi_isOpen (equatorialSignCircle t)).mem_nhds (mem_hemi_self _))] with u hu hu'
    have hi : equatorialSignLine u ∈ region (equatorialSignCircle t) :=
      equatorialSignLine_mem_region u hu'
    have hj := equatorialSignLine_mem_region u (mem_hemi_self _)
    have eq := he _ _ _ hi hj
    have hh : sheet (equatorialSignCircle t) (equatorialSignLine u) = equatorialSignCircle u :=
      sheet_mk _ hu'
    have hh' : sheet (equatorialSignCircle u) (equatorialSignLine u) = equatorialSignCircle u :=
      sheet_mk _ (mem_hemi_self _)
    rw [lifts, lifts, hh, hh', changeLift, changeLift, if_pos rfl, if_pos rfl] at eq
    exact (Over.cancel (T := 1) (A := 1) (over_word []) eq).trans hu
  have ha : equatorialSignCircle Real.pi = -equatorialSignCircle 0 := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [equatorialSignCircle]
  have hp : equatorialSignLine Real.pi = equatorialSignLine 0 := by
    unfold equatorialSignLine
    rw [ha]
    exact mk_neg _
  have e := hf.apply_eq_of_preconnectedSpace 0 Real.pi
  unfold f at e
  rw [hp] at e
  have hi := equatorialSignLine_mem_region 0 (mem_hemi_self _)
  have hj : equatorialSignLine 0 ∈ region (equatorialSignCircle Real.pi) :=
    hp ▸ equatorialSignLine_mem_region Real.pi (mem_hemi_self _)
  have h := he _ _ _ hi hj
  have h₀ : sheet (equatorialSignCircle 0) (equatorialSignLine 0) = equatorialSignCircle 0 :=
    sheet_mk _ (mem_hemi_self _)
  have hπ :
      sheet (equatorialSignCircle Real.pi) (equatorialSignLine 0) = -equatorialSignCircle 0 := by
    rw [← hp, ← ha]
    exact sheet_mk _ (mem_hemi_self _)
  have en :
      lifts .negative (equatorialSignCircle 0) (equatorialSignCircle Real.pi)
          (equatorialSignLine 0) =
        -lifts .positive (equatorialSignCircle 0) (equatorialSignCircle Real.pi)
          (equatorialSignLine 0) := by
    rw [lifts, lifts, h₀, hπ, changeLift, changeLift]
    simp [ne_neg_of_mem_unit_sphere ℝ (equatorialSignCircle 0) |>.symm,
      flip, PinPlusSpectralResponse.Lift.firstSign]
  rw [← e, en, smul_neg, ← neg_smul] at h
  have hh := ((equatorial_family .positive).1 _ _).2 _ hi hj
  exact hn _ _ hi (by linear_combination (norm := ring) (hh.cancel h) / 2)

open SurfaceComparison ADW.SimplicialSelection

/-- Continuous gauges over the identity ambient frame cannot intertwine the two equatorial
lifts. The comparison theorem forces such gauges to be locally constant signs. -/
theorem no_frameFixed_lift_exchange (G : S2 → RP2 → Mat)
    (hc : ∀ i, ContinuousOn (G i) (region i))
    (ho : ∀ i p, p ∈ region i → Over 1 (G i p))
    (he : ∀ i j p, p ∈ region i → p ∈ region j →
      G j p * lifts .positive i j p = lifts .negative i j p * G i p) : False := by
  let s := fun i p ↦ defect (G i p) 1 1
  have hi : Over 1 1 := over_word []
  have hs (i p) (hp : p ∈ region i) :
      (s i p = 1 ∨ s i p = -1) ∧ G i p = s i p • (1 : Mat) := by
    simpa only [s, one_mul] using triangle (ho i p hp) hi (C := 1) (by rw [one_mul]; exact hi)
  apply no_locallyConstantScalar_lift_exchange s
  · intro i p hp
    have hf : IsLocallyConstant (fun q : ↥(region i) ↦ s i q) :=
      locally_constant (T := fun _ ↦ 1) (U := fun _ ↦ 1)
        (continuousOn_iff_continuous_restrict.mp (hc i))
        (continuous_const (y := (1 : Mat))) (continuous_const (y := (1 : Mat)))
        (fun q ↦ ho i q q.property) (fun _ ↦ hi) (fun _ ↦ by rw [one_mul]; exact hi)
    have heq := hf.eventually_eq ⟨p, hp⟩
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at heq
    filter_upwards [heq, (region_open i).mem_nhds hp] with q hq hq'
    exact hq ⟨q, hq'⟩ rfl
  · intro i p hp
    rcases (hs i p hp).1 with h | h <;> simp [h]
  · intro i j p hp hq
    have h := he i j p hp hq
    rw [(hs j p hq).2, (hs i p hp).2, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at h
    exact h

open ADW.FiniteGrassmannCoframe

/-- Continuous gauges preserving the bilinear pairing and fixing each Clifford generator
cannot exchange the two equatorial lift systems. -/
theorem no_normalized_frameFixed_lift_exchange (G : S2 → RP2 → Mat)
    (hc : ∀ i, ContinuousOn (G i) (region i))
    (hn : ∀ i p, p ∈ region i → G i p * sharp (G i p) = 1)
    (ha : ∀ i p, p ∈ region i → ∀ a, sharp (G i p) * gamma a * G i p = gamma a)
    (he : ∀ i j p, p ∈ region i → p ∈ region j →
      G j p * lifts .positive i j p = lifts .negative i j p * G i p) : False := by
  apply no_frameFixed_lift_exchange G hc _ he
  intro i p hp
  refine ⟨[], rfl, hn i p hp, fun a ↦ ?_⟩
  rw [ha i p hp a, twisted, det_one, Complex.ofReal_one, one_smul]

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
