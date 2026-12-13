import SKEFTHawking.EquatorialPinFamily
import SKEFTHawking.SurfaceMeridianVelocity

/-!
# Antipodal frame transport on the four-sphere away from the poles

Write a point as (a, b u) with b positive and u a unit four-vector. Rotating
the north frame in the radial plane gives an orthonormal tangent frame.
The antipodal derivative is minus the identity in ambient coordinates.
Its frame matrix fixes u and negates the perpendicular space.

The lift is the product of u with the ordered Clifford volume, up to the
deck sign. Reversing the crossing gives its inverse. On the embedded
projective plane this word agrees with the actual frame transition,
including the order of the charts. Both signs have identical projections.

This calculation covers the nonpolar overlap. It does not choose a
physical sign or establish a general smooth bordism construction.
-/

namespace SKEFTHawking.AmbientPin.Polar
open CliffordAlgebra PinPlusSymbol PinPlusSpinorTower RP2PointSet SurfaceNormalOrientation
open ADW.FiniteGrassmannCoframe SurfaceDoubleLift
open scoped RealInnerProductSpace
noncomputable section

def axisWord (i : Fin 4) : Pos := ⟨ι Q (e i), vector_mem (q_e i)⟩

theorem axis_projection (i j : Fin 4) :
    projection (axisWord i) (e j) = if i = j then -e j else e j := by
  apply vector_injective
  rw [projection_action]
  change involute (ι Q (e i)) * ι Q (e j) * reverse (ι Q (e i)) = _
  rw [involute_ι, reverse_ι, neg_mul, neg_mul, reflection (q_e i), polar_inner]
  split
  · subst j
    rw [real_inner_self_eq_norm_sq, ← norm_form, q_e, mul_one, two_smul, sub_add_cancel_left]
  · rename_i h
    have hz : inner ℝ (e i) (e j) = 0 := by
      simp [e, EuclideanSpace.inner_single_left, h]
    rw [hz, mul_zero, zero_smul, sub_zero]

/-- The ordered volume element in the positive-square convention. -/
def vol : Pos := axisWord 0 * axisWord 1 * axisWord 2 * axisWord 3

theorem volume_projection (v : E) : projection vol v = -v := by
  have he (i : Fin 4) : projection vol (e i) = -e i := by
    rw [vol, map_mul, map_mul, map_mul]
    change projection (axisWord 0) (projection (axisWord 1) (projection (axisWord 2)
      (projection (axisWord 3) (e i)))) = _
    fin_cases i <;> simp [axis_projection]
  have hv : v = ∑ i, v i • e i := by
    ext j
    simp [e, Pi.single_apply, mul_ite]
  conv_lhs => rw [hv, map_sum]
  conv_rhs => rw [hv]
  simp only [map_smul, he, smul_neg, Finset.sum_neg_distrib]

def polarWord (u : E) (hu : Q u = 1) : Pos := (⟨ι Q u, vector_mem hu⟩ : Pos) * vol

theorem project_polar (u : E) (hu : Q u = 1) (v : E) :
    projection (polarWord u hu) v = (2 * ⟪u, v⟫) • u - v := by
  rw [polarWord, map_mul]
  change projection (⟨ι Q u, vector_mem hu⟩ : Pos) (projection vol v) = _
  rw [volume_projection, map_neg]
  apply vector_injective
  rw [map_neg, projection_action]
  change -(involute (ι Q u) * ι Q v * reverse (ι Q u)) = _
  rw [involute_ι, reverse_ι, neg_mul, neg_mul, reflection hu, polar_inner,← map_neg, neg_sub]

theorem polar_repr (u : E) (hu : Q u = 1) :
    reprCl (polarWord u hu).val = symbol u * gamma5 := by
  change reprCl (ι Q u * (ι Q (e 0) * ι Q (e 1) * ι Q (e 2) * ι Q (e 3))) = _
  simp only [map_mul, repr_e, gamma_order_chirality]
  rw [reprCl_vec]

def radial (a b : ℝ) (u : E) : ℝ × E := (a, b • u)

/-- The image of a tangent vector at the north pole under the radial rotation. -/
def polarFrame (a b : ℝ) (u v : E) : ℝ × E :=
  (-b * ⟪u, v⟫, v + ((a-1) * ⟪u, v⟫) • u)

theorem polar_transport (a b : ℝ) (u : E) (hu : Q u = 1) (v : E) :
    polarFrame (-a) b (-u) (projection (polarWord u hu) v) = -polarFrame a b u v := by
  have hi : ⟪-u, (2 * ⟪u, v⟫) • u - v⟫ = -⟪u, v⟫ := by
    rw [inner_neg_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← norm_form, hu]
    ring
  rw [project_polar]
  apply Prod.ext
  · simp [polarFrame, hi]
  · simp only [polarFrame, hi, Prod.snd_neg, smul_neg]
    module

theorem polar_orthogonal (a b : ℝ) (u : E) (hu : Q u = 1)
    (v : E) :
    (radial a b u).1 * (polarFrame a b u v).1 +
      ⟪(radial a b u).2,(polarFrame a b u v).2⟫ = 0 := by
  simp only [radial, polarFrame, real_inner_smul_left, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq,← norm_form, hu]
  ring

theorem polar_isometry (a b : ℝ) (hab : a^2 + b^2 = 1) (u : E) (hu : Q u = 1)
    (v w : E) :
    (polarFrame a b u v).1 * (polarFrame a b u w).1 +
      ⟪(polarFrame a b u v).2,(polarFrame a b u w).2⟫ = ⟪v, w⟫ := by
  simp only [polarFrame, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq,← norm_form, hu, real_inner_comm u v]
  linear_combination ⟪u, v⟫ * ⟪u, w⟫ * hab

/-- The scalar on the two words is the one in the signed deck action. -/
def signed (l : Deck.Sign) (u : E) (hu : Q u = 1) : Pos :=
  match l with
  | .positive => ⟨-(polarWord u hu).val, neg_mem (polarWord u hu).property⟩
  | .negative => polarWord u hu

theorem project_signed (l : Deck.Sign) (u : E) (hu : Q u = 1) :
    projection (signed l u hu) = projection (polarWord u hu) := by
  apply (projection_sign _ _).mpr
  cases l
  · exact .inr rfl
  · exact .inl rfl

theorem signed_repr (l : Deck.Sign) (u : E) (hu : Q u = 1) :
    reprCl (signed l u hu).val = (-(l.firstSign : ℂ)) • (symbol u * gamma5) := by
  cases l <;> simp [signed, polar_repr, PinPlusSpectralResponse.Lift.firstSign]

open SurfacePinReturn

theorem volume_sq : vol.val * vol.val = 1 := by
  apply reprCl_injective
  have he : reprCl vol.val = gamma 0 * triple := by
    change reprCl (ι Q (e 0) * ι Q (e 1) * ι Q (e 2) * ι Q (e 3)) = _
    simp only [map_mul, repr_e, mul_assoc, triple]
  rw [map_mul, he, map_one, mul_assoc, ← mul_assoc triple, triple_anticommutes_zero, neg_mul,
    mul_assoc (gamma 0) triple, triple_sq, mul_neg_one, neg_neg, axis_sq]

theorem reverse_polar (u : E) (hu : Q u = 1) :
    reverse (polarWord u hu).val = -(polarWord u hu).val := by
  have hin : involute vol.val = vol.val := by
    change involute (ι Q (e 0) * ι Q (e 1) * ι Q (e 2) * ι Q (e 3)) = _
    simp only [map_mul, involute_ι, neg_mul, mul_neg, neg_neg]
    rfl
  have hr : reverse vol.val = vol.val := by
    calc
      _ = (vol.val * vol.val) * reverse vol.val := by rw [volume_sq, one_mul]
      _ = _ := by rw [mul_assoc,(reverse_inverse vol.property).1, mul_one]
  have he := projection_action vol u
  rw [volume_projection, map_neg, hin] at he
  change reverse (ι Q u * vol.val) = -(ι Q u * vol.val)
  rw [reverse.map_mul, reverse_ι, hr,← neg_mul, he, mul_assoc,
    (reverse_inverse vol.property).2, mul_one]

theorem antipodal_inverse (l : Deck.Sign) (u : E) (hu : Q u = 1) (hn : Q (-u) = 1) :
    (signed l (-u) hn).val = reverse (signed l u hu).val := by
  have h : (polarWord (-u) hn).val = -(polarWord u hu).val := by
    change ι Q (-u) * vol.val = -(ι Q u * vol.val)
    rw [map_neg, neg_mul]
  cases l <;> simp only [signed, h, map_neg, reverse_polar]

theorem backtrack (l : Deck.Sign) (u : E) (hu : Q u = 1) (hn : Q (-u) = 1) :
    signed l (-u) hn * signed l u hu = 1 := by
  apply Subtype.ext
  change (signed l (-u) hn).val * (signed l u hu).val = 1
  rw [antipodal_inverse l u hu hn, (reverse_inverse (signed l u hu).property).2]

open RP4PointSet RP2EquatorialInclusion

/-- The last four coordinates in the splitting used by the spectral tower. -/
def spatial (x : S4) : E := WithLp.toLp 2 (fun i : Fin 4 ↦ x.val i.succ)

def dir (x : S4) : E := ‖spatial x‖⁻¹ • spatial x

theorem dir_unit (x : S4) (h : spatial x ≠ 0) : Q (dir x) = 1 := by
  rw [norm_form, dir, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_pow]

theorem spatial_neg (x : S4) : spatial (-x) = -spatial x := by rfl

theorem dir_neg (x : S4) : dir (-x) = -dir x := by
  simp only [dir, spatial_neg, norm_neg, smul_neg]

theorem radial_spec (x : S4) :
    radial (x.val 0) ‖spatial x‖ (dir x) = (x.val 0, spatial x) := by
  by_cases hx : spatial x = 0
  · simp [radial, hx]
  rw [radial, dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem sphere_spec (x : S4) : (x.val 0)^2 + ‖spatial x‖^2 = 1 := by
  have he := EuclideanSpace.real_norm_sq_eq x.val
  rw [Fin.sum_univ_succ] at he
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa [spatial] using he.symm

theorem equator_norm (x : S2) : ‖spatial (embS2 x)‖ = rho x := by
  rw [← Real.sqrt_sq (norm_nonneg (spatial _)), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]
  simp [spatial, rho]

theorem equator_dir (x : S2) : dir (embS2 x) = tangentVector (meridianDirection x) := by
  rw [dir, equator_norm]
  ext i
  fin_cases i <;> simp [tangentVector, meridianDirection, spatial, e, div_eq_mul_inv,
    mul_comm]

theorem crossing (l : Deck.Sign) (x : S4) (hx : spatial x ≠ 0) (v : E) :
    polarFrame ((-x).val 0) ‖spatial (-x)‖ (dir (-x))
      (projection (signed l _ (dir_unit x hx)) v) =
    -polarFrame (x.val 0) ‖spatial x‖ (dir x) v := by
  rw [project_signed, dir_neg, spatial_neg, norm_neg]
  exact polar_transport _ _ _ _ v

/-- The common domain of the polar frames at x and at its antipode. -/
abbrev Belt := {x : S4 // spatial x ≠ 0}

def exchange (l : Deck.Sign) (x : Belt) : Pos := signed l _ (dir_unit x.val x.property)

theorem exchange_continuous (l : Deck.Sign) : Continuous (exchange l) := by
  have hc : Continuous (fun x : Belt ↦ spatial x.val) := by
    unfold spatial
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp
      (continuous_pi fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) i.succ).comp
        (continuous_subtype_val.comp continuous_subtype_val))
  have hd : Continuous (fun x : Belt ↦ dir x.val) :=
    (hc.norm.inv₀ (fun x ↦ norm_ne_zero_iff.mpr x.property)).smul hc
  have hi := (ι Q).continuous_of_finiteDimensional.comp hd
  apply continuous_induced_rng.mpr
  cases l
  · exact (hi.mul continuous_const).neg
  · exact hi.mul continuous_const

def opposite (x : Belt) : Belt := ⟨-x.val, by rw [spatial_neg];exact neg_ne_zero.mpr x.property⟩

theorem exchange_inverse (l : Deck.Sign) (x : Belt) :
    exchange l (opposite x) * exchange l x = 1 := by
  have h (u : E) (hu : Q u = 1) (he : u = -dir x.val) :
      signed l u hu * exchange l x = 1 := by
    subst u
    exact backtrack l _ (dir_unit x.val x.property) hu
  exact h _ _ (dir_neg x.val)

theorem exchange_transport (l : Deck.Sign) (x : Belt) (v : E) :
    polarFrame ((opposite x).val.val 0) ‖spatial (opposite x).val‖ (dir (opposite x).val)
      (projection (exchange l x) v) =
    -polarFrame (x.val.val 0) ‖spatial x.val‖ (dir x.val) v :=
  crossing l x.val x.property v

theorem exchange_sign (x : Belt) :
    exchange .positive x ≠ exchange .negative x ∧
    projection (exchange .positive x) = projection (exchange .negative x) := by
  refine ⟨?_, by rw [exchange, exchange, project_signed, project_signed]⟩
  intro he
  let w := polarWord _ (dir_unit x.val x.property)
  have hw : -w.val = w.val := congrArg Subtype.val he
  have h1 := congrArg (fun z ↦ z * reverse w.val) hw
  simp only [neg_mul, (reverse_inverse w.property).1] at h1
  have h2 := congrArg (fun z ↦ reprCl z 0 0) h1
  norm_num at h2

/-- For every actual nonpolar point the frame is an isometric tangent inclusion. -/
theorem sphere_frame (x : Belt) (v w : E) :
    let p := (x.val.val 0, spatial x.val)
    let F := polarFrame p.1 ‖p.2‖ (dir x.val)
    p.1 * (F v).1 + ⟪p.2,(F v).2⟫ = 0 ∧
      (F v).1 * (F w).1 + ⟪(F v).2,(F w).2⟫ = ⟪v, w⟫ := by
  have hu := dir_unit x.val x.property
  have ht := polar_orthogonal (x.val.val 0) ‖spatial x.val‖ _ hu v
  rw [radial_spec] at ht
  exact ⟨ht, polar_isometry _ _ (sphere_spec x.val) _ hu v w⟩

/-- The ambient word from i to j is the real transition indexed by j, i.
The comparison holds on every opposite-sheet overlap of the embedded atlas. -/
theorem restrict_family (l : Deck.Sign) :
    ∃ U, FrameFamily U ∧ LowestMatch (readFrames U) l ∧
      ∀ i j p, p ∈ region i → p ∈ region j → sheet j p = -sheet i p →
        ∃ h : spatial (embS2 (sheet i p)) ≠ 0,
          U j i p = exchange l ⟨embS2 (sheet i p), h⟩ := by
  obtain ⟨U, hu, h⟩ := lift_to_frames (equatorial_family l).1 (equatorial_family l).2
  refine ⟨U, hu, lowestMatch_iff.mpr ⟨fun _ _ ↦ 1,⟨fun _ ↦ continuousOn_const,
    fun _ _ _ ↦ .inl rfl⟩,?_⟩,?_⟩
  · intro i j p hi hj
    simpa only [inSigns, mul_one, one_smul] using h i j p hi hj
  intro i j p hi hj he
  have hr := rho_ne (sheet i p) (sheet_info hi).2.2 (he ▸ (sheet_info hj).2.2)
  have hx : spatial (embS2 (sheet i p)) ≠ 0 :=
    norm_ne_zero_iff.mp ((equator_norm _).symm ▸ hr)
  refine ⟨hx, ?_⟩
  have hw : (U j i p).val = reverse (U i j p).val := by
    have h1 : U i i p = 1 := mul_right_cancel (show U i i p * U i i p = 1 * U i i p by
      rw [hu.mul i i i p hi hi hi, one_mul])
    have h2 := hu.mul i j i p hi hj hi
    rw [h1] at h2
    exact congrArg Subtype.val (eq_inv_of_mul_eq_one_right h2)
  apply Subtype.ext
  apply reprCl_injective
  rw [hw]
  change readFrames U i j p = reprCl (signed l _ (dir_unit (embS2 (sheet i p)) hx)).val
  rw [h i j p hi hj, lifts, he, changeLift,
      if_neg (Ne.symm (ne_neg_of_mem_unit_sphere ℝ (sheet i p))), signed_repr, equator_dir,
      ← reprCl_vec, repr_tangent,← overlapReference_eq_tangent_mul_gamma5]
  rfl

end
end SKEFTHawking.AmbientPin.Polar
