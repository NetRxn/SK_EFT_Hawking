import SKEFTHawking.SurfaceMeridianVelocity

/-!
# Classification with a fixed choice of coordinates on each sphere sheet

Use the explicit north-frame cover. A normalized continuous matrix lift of
the opposite-sheet change differs from the reference by a locally constant
sign. The sphere with both poles deleted is connected, so one calibration
determines that sign throughout.

For a chart family we also require exact composition and identical coordinates
on identical sphere representatives. Chart labels need no topology for this
argument. Changing the sign in just one chart shows why literal equality of
cocycles requires a convention. Classification up to unrestricted changes of
local trivializations is a separate problem.
-/

namespace SKEFTHawking.SurfaceNormalOrientation
open SurfacePinReturn SurfaceComparison SurfaceDoubleLift ADW.FiniteGrassmannCoframe Matrix
open RP2PointSet PinPlusSymbol RP2Manifold
noncomputable section

/-- Both representatives avoid the excluded pole. -/
abbrev Nonpolar := {x : S2 // rho x ≠ 0}

private theorem nonpolar_bounds (x : Nonpolar) : -1 < x.val.val 0 ∧ x.val.val 0 < 1 :=
  polar_angle_bounds x.val x.property

private abbrev Cylinder := Set.Ioo (-1 : ℝ) 1 × ℝ

private def latitude (u : Cylinder) : Nonpolar :=
  let t : ℝ := u.1
  let r := Real.sqrt (1 - t ^ 2)
  have hp : 0 < 1 - t ^ 2 := by
    have h : -1 < t ∧ t < 1 := u.1.property
    nlinarith
  have he : (r * Real.cos u.2)^2 + (r * Real.sin u.2)^2 = 1 - t ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt hp.le]
  ⟨⟨WithLp.toLp 2 ![t, r * Real.cos u.2, r * Real.sin u.2], by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, mul_pow]
    simp only [mul_pow] at he
    linarith⟩, by
    change Real.sqrt ((r * Real.cos u.2)^2 + (r * Real.sin u.2)^2) ≠ 0
    rw [he]; exact (Real.sqrt_pos.2 hp).ne'⟩

private theorem latitude_continuous : Continuous latitude := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (f := fun u : Cylinder ↦ ![u.1.val, Real.sqrt (1 - u.1.val ^ 2) * Real.cos u.2,
      Real.sqrt (1 - u.1.val ^ 2) * Real.sin u.2]) ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem latitude_surjective : Function.Surjective latitude := by
  intro x
  let z : ℂ := ⟨x.val.val 1, x.val.val 2⟩
  have hr : Real.sqrt (1 - x.val.val 0 ^ 2) = ‖z‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    change _ = x.val.val 1 * x.val.val 1 + x.val.val 2 * x.val.val 2
    linarith [coords_sq x.val]
  refine ⟨(⟨_, nonpolar_bounds x⟩, z.arg), ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  ext i
  fin_cases i
  · rfl
  · change Real.sqrt (1 - x.val.val 0 ^ 2) * Real.cos z.arg = _
    rw [hr, Complex.norm_mul_cos_arg]
    rfl
  · change Real.sqrt (1 - x.val.val 0 ^ 2) * Real.sin z.arg = _
    rw [hr, Complex.norm_mul_sin_arg]
    rfl

/-- The nonpolar sphere is a continuous image of an open interval times the real line. -/
theorem nonpolar_preconnected : PreconnectedSpace Nonpolar := by
  rw [preconnectedSpace_iff_univ, ← Set.range_eq_univ.mpr latitude_surjective]
  letI : PreconnectedSpace (Set.Ioo (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  exact isPreconnected_range latitude_continuous

/-- An opposite-sheet transition on the punctured sphere in the given north frame. -/
def AcrossLift (A : Nonpolar → Mat) : Prop :=
  Continuous A ∧ ∀ x, Over (planeChange x.val (-x.val)) (A x)

/-- The reference itself is normalized over the actual plane change. -/
theorem acrossReference_lift : AcrossLift (fun x ↦ overlapReference x.val) := by
  have he (x : Nonpolar) : overlapReference x.val = flip .negative x.val := by
    simp [overlapReference, flip, PinPlusSpectralResponse.Lift.firstSign]
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    exact ((flip_cont .negative x.property).comp (continuous_subtype_val.continuousAt (x := x))).congr
      (Filter.Eventually.of_forall fun y ↦ (he y).symm)
  · intro x
    have hi : 1 + x.val.val 0 ≠ 0 := by linarith [(nonpolar_bounds x).1]
    have hj : 1 + (-x.val).val 0 ≠ 0 := by
      rw [coe_neg_S2, PiLp.neg_apply]
      linarith [(nonpolar_bounds x).2]
    have h := over_change .negative hi hj (mk_neg x.val).symm
    rw [changeLift, if_neg (Ne.symm (ne_neg_of_mem_unit_sphere ℝ _)), ← he] at h
    exact h

/-- The relative sign of any continuous normalized opposite-sheet lift is global. -/
theorem acrossLift_rigidity (A : Nonpolar → Mat) (ha : AcrossLift A) :
    (∀ x, A x = overlapReference x.val) ∨ (∀ x, A x = -overlapReference x.val) := by
  letI : PreconnectedSpace Nonpolar := nonpolar_preconnected
  let f := fun x : Nonpolar ↦ overlapReference x.val
  let s := fun x ↦ defect (A x) 1 (f x)
  have ho : Over 1 1 := over_word []
  have hs : IsLocallyConstant s :=
    locally_constant (T := fun x : Nonpolar ↦ planeChange x.val (-x.val)) (U := fun _ ↦ 1)
      ha.1 continuous_const acrossReference_lift.1 ha.2 (fun _ ↦ ho)
      (fun x ↦ by rw [mul_one]; exact acrossReference_lift.2 x)
  have he (x : Nonpolar) : (s x = 1 ∨ s x = -1) ∧ A x = s x • f x := by
    simpa only [one_mul, s, f] using triangle (ha.2 x) ho (C := f x)
      (by rw [mul_one]; exact acrossReference_lift.2 x)
  let p := latitude (⟨0, by constructor <;> norm_num⟩, 0)
  rcases (he p).1 with h | h
  · left; intro x
    rw [(he x).2, hs.apply_eq_of_preconnectedSpace x p, h, one_smul]
  · right; intro x
    rw [(he x).2, hs.apply_eq_of_preconnectedSpace x p, h, neg_smul, one_smul]

/-- Identical chosen sphere representatives use the same spinor coordinates.
This is an additional convention on the atlas. -/
def SameSheet (A : S2 → S2 → RP2 → Mat) : Prop :=
  ∀ i j p, p ∈ region i → p ∈ region j → sheet i p = sheet j p → A i j p = 1

private def onOpposites (A : S2 → S2 → RP2 → Mat) (x : Nonpolar) :=
  A x.val (-x.val) (Quotient.mk'' x.val)

private theorem opposite_data (x : Nonpolar) {i j : S2}
    (hi : x.val ∈ hemi i) (hj : -x.val ∈ hemi j) :
    let p : RP2 := Quotient.mk'' x.val
    p ∈ region i ∩ region j ∧ sheet i p = x.val ∧ sheet j p = -x.val := by
  have hx : 1 + x.val.val 0 ≠ 0 := by linarith [(nonpolar_bounds x).1]
  have hy : 1 + (-x.val).val 0 ≠ 0 := by
    rw [coe_neg_S2, PiLp.neg_apply]
    linarith [(nonpolar_bounds x).2]
  exact ⟨⟨⟨x.val, ⟨hi, hx⟩, rfl⟩, ⟨-x.val, ⟨hj, hy⟩, mk_neg _⟩⟩, sheet_mk i hi,
    (congrArg (sheet j) (mk_neg x.val).symm).trans (sheet_mk j hj)⟩

private theorem onOpposites_eq {A : S2 → S2 → RP2 → Mat} (hc : Composes region A)
    (hs : SameSheet A) (x : Nonpolar) {i j : S2} {p : RP2}
    (hp : p ∈ region i ∩ region j) (hi : sheet i p = x.val) (hj : sheet j p = -x.val) :
    onOpposites A x = A i j p := by
  have he : (Quotient.mk'' x.val : RP2) = p := by rw [← hi]; exact (sheet_info hp.1).2.1
  have h := opposite_data x (mem_hemi_self _) (mem_hemi_self _)
  dsimp only at h
  rw [he] at h
  obtain ⟨⟨hu, hv⟩, hu', hv'⟩ := h
  have h₁ := hc x.val i j p hu hp.1 hp.2
  have h₂ := hc x.val j (-x.val) p hu hp.2 hv
  rw [hs _ _ _ hu hp.1 (hu'.trans hi.symm), mul_one] at h₁
  rw [hs _ _ _ hp.2 hv (hj.trans hv'.symm), one_mul] at h₂
  rw [onOpposites, he, ← h₂, ← h₁]

set_option backward.isDefEq.respectTransparency false in
private theorem onOpposites_lift {A : S2 → S2 → RP2 → Mat} (ha : Family region charts A)
    (hc : Composes region A) (hs : SameSheet A) : AcrossLift (onOpposites A) := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    let q := fun y : Nonpolar ↦ (Quotient.mk'' y.val : RP2)
    have hq : Continuous q := continuous_quotient_mk'.comp continuous_subtype_val
    have hneg : Continuous (fun y : Nonpolar ↦ -y.val) := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp continuous_subtype_val).neg
    have h₀ : q x ∈ region x.val ∩ region (-x.val) :=
      (opposite_data x (mem_hemi_self _) (mem_hemi_self _)).1
    have ha' : ContinuousOn (A x.val (-x.val)) (region x.val ∩ region (-x.val)) :=
      continuousOn_iff_continuous_restrict.mpr (ha _ _).1
    apply ((ha'.continuousAt (((region_open _).inter (region_open _)).mem_nhds h₀)).comp
      (x := x) hq.continuousAt).congr
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((hemi_isOpen x.val).mem_nhds (mem_hemi_self _)),
      hneg.continuousAt.preimage_mem_nhds ((hemi_isOpen (-x.val)).mem_nhds (mem_hemi_self _))]
      with y hy hz
    obtain ⟨hp, hi, hj⟩ := opposite_data y hy hz
    exact (onOpposites_eq hc hs y hp hi hj).symm
  · intro x
    obtain ⟨hp, hi, hj⟩ := opposite_data x (mem_hemi_self _) (mem_hemi_self _)
    have h := (ha _ _).2 _ hp.1 hp.2
    rw [charts, hi, hj] at h
    exact h

/-- Coincidence on every actual chart intersection. -/
def MatchesLift (A : S2 → S2 → RP2 → Mat) (l : Deck.Sign) : Prop :=
  ∀ i j p, p ∈ region i → p ∈ region j → A i j p = lifts l i j p

private theorem matches_of_opposites {A : S2 → S2 → RP2 → Mat} (hc : Composes region A)
    (hs : SameSheet A) (l : Deck.Sign) (h : ∀ x, onOpposites A x = flip l x.val) :
    MatchesLift A l := by
  intro i j p hi hj
  rw [lifts, changeLift]
  split
  · next e => exact hs i j p hi hj e.symm
  · next e =>
      have he := (orbit_pair ((sheet_info hi).2.1.trans (sheet_info hj).2.1.symm)).resolve_left e
      have hr := rho_ne (sheet i p) (sheet_info hi).2.2 (he ▸ (sheet_info hj).2.2)
      let x : Nonpolar := ⟨sheet i p, hr⟩
      exact (onOpposites_eq hc hs x ⟨hi, hj⟩ rfl he).symm.trans (h x)

set_option backward.isDefEq.respectTransparency false in
private theorem matching_sign_unique {A : S2 → S2 → RP2 → Mat}
    {l k : Deck.Sign} (hl : MatchesLift A l) (hk : MatchesLift A k) : l = k := by
  let x := latitude (⟨0, by constructor <;> norm_num⟩, 0)
  obtain ⟨hp, hi, hj⟩ := opposite_data x (mem_hemi_self _) (mem_hemi_self _)
  have h := (hl _ _ _ hp.1 hp.2).symm.trans (hk _ _ _ hp.1 hp.2)
  rw [lifts, lifts, hi, hj, changeLift, changeLift,
      if_neg (Ne.symm (ne_neg_of_mem_unit_sphere ℝ x.val)),
      if_neg (Ne.symm (ne_neg_of_mem_unit_sphere ℝ x.val))] at h
  have hn := overlapReference_ne_neg x.val x.property
  cases l <;> cases k <;> first | rfl | exfalso
  · apply hn
    simpa [overlapReference, flip, PinPlusSpectralResponse.Lift.firstSign] using h.symm
  · apply hn
    simpa [overlapReference, flip, PinPlusSpectralResponse.Lift.firstSign] using h

/-- Once identical representatives have identical coordinates, every continuous
normalized system satisfying the cocycle law agrees with exactly one of the two
explicit systems on all overlaps, with no continuity assumption on chart labels. -/
theorem classify_same_sheet_lifts {A : S2 → S2 → RP2 → Mat} (ha : Family region charts A)
    (hc : Composes region A) (hs : SameSheet A) : ∃! l, MatchesLift A l := by
  suffices h : ∃ l, MatchesLift A l by
    obtain ⟨l, hl⟩ := h
    exact ⟨l, hl, fun _ hk ↦ matching_sign_unique hk hl⟩
  rcases acrossLift_rigidity _ (onOpposites_lift ha hc hs) with h | h
  · refine ⟨.negative, matches_of_opposites hc hs _ (fun x ↦ ?_)⟩
    simp [h, flip, overlapReference, PinPlusSpectralResponse.Lift.firstSign]
  · refine ⟨.positive, matches_of_opposites hc hs _ (fun x ↦ ?_)⟩
    simp [h, flip, overlapReference, PinPlusSpectralResponse.Lift.firstSign]

/-- Agreement with the velocity and chirality reference at one point propagates
to every nonpolar representative. -/
theorem acrossLift_calibrated (A : Nonpolar → Mat) (ha : AcrossLift A) (p : Nonpolar)
    (h : A p = tangent (meridianDirection p.val) * gamma5) :
    ∀ x, A x = overlapReference x.val := by
  rw [← overlapReference_eq_tangent_mul_gamma5] at h
  rcases acrossLift_rigidity A ha with e | e
  · exact e
  · exact (overlapReference_ne_neg p.val p.property (h.symm.trans (e p))).elim

/-- The explicit systems satisfy the same-sheet convention. -/
theorem lifts_sameSheet (l : Deck.Sign) : SameSheet (lifts l) := by
  intro i j p _ _ h
  rw [lifts, changeLift, if_pos h.symm]

/-- Changing the sign in just one chart gives another normalized cocycle
which is not literally either of the two displayed systems. This is a
change of coordinates, so it provides no third equivalence class.
The two failure statements are equivalent under the hypotheses above.
We expose both the failed input convention and its consequence on the
overlap matrices so either can be used directly. -/
theorem sameSheet_needed :
    ∃ A, Family region charts A ∧ Composes region A ∧ ¬ SameSheet A ∧
      ∀ l, ¬ MatchesLift A l := by
  classical
  let i := SurfaceMeridian.curve 0
  let j := SurfaceMeridian.curve (Real.pi / 4)
  let p := (Quotient.mk'' i : RP2)
  have hij : i ≠ j := by
    intro e
    have h := congrArg (fun x : S2 ↦ x.val 1) e
    simp [i, j, SurfaceMeridian.curve] at h
    exact (show (0 : ℝ) < Real.sqrt 2 / 2 by positivity).ne h
  have hji : i ∈ hemi j := by
    simp [hemi, i, j, SurfaceMeridian.curve, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three]
  have hn : 1 + i.val 0 ≠ 0 := by simp [i, SurfaceMeridian.curve]
  have hi : p ∈ region i := ⟨i, ⟨mem_hemi_self _, hn⟩, rfl⟩
  have hj : p ∈ region j := ⟨i, ⟨hji, hn⟩, rfl⟩
  have he : sheet i p = sheet j p := (sheet_mk _ (mem_hemi_self _)).trans (sheet_mk _ hji).symm
  let s := fun a : S2 ↦ if a = i then (-1 : ℂ) else 1
  let A := fun a b q ↦ (s a * s b) • lifts .positive a b q
  have hd : A i j p ≠ (1 : Mat) := by
    have e : (-1 : Mat) ≠ 1 := by
      intro h
      have h' := congrArg (fun M : Mat ↦ M 0 0) h
      norm_num at h'
    simpa [A, s, hij.symm, lifts_sameSheet .positive i j p hi hj he] using e
  refine ⟨A, ?_, ?_, fun h ↦ hd (h i j p hi hj he), fun l h ↦
    hd ((h i j p hi hj).trans (lifts_sameSheet l i j p hi hj he))⟩
  · intro a b
    refine ⟨(lift_cont .positive a b).const_smul (s a * s b), fun q h k ↦ ?_⟩
    apply (((equatorial_family .positive).1 a b).2 q h k).signed
    unfold s
    split_ifs <;> simp
  · intro a b c q h k m
    have hs : s b * s b = 1 := by unfold s; split <;> simp
    have hh : s b * s c * (s a * s b) = s a * s c := by
      calc
        _ = s a * s c * (s b * s b) := by ring
        _ = _ := by rw [hs, mul_one]
    unfold A
    rw [smul_mul_assoc, mul_smul_comm, (equatorial_family .positive).2 a b c q h k m,
      smul_smul, hh]

end
end SKEFTHawking.SurfaceNormalOrientation
