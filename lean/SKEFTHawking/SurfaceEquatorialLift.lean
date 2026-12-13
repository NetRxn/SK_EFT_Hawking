import SKEFTHawking.SurfaceLiftOverlap
import SKEFTHawking.SurfaceNormalOrientation

/-!
# Analytic lifts on the equatorial projective plane

Use the hemisphere charts of the projective plane, restricting their
sphere representatives away from the south pole. In each such frame the
radial column is the representative. The two remaining columns give an
oriented orthonormal tangent frame. On opposite sheets the coordinate
change is reflection across the projected radial line. Its lift is odd
under the antipodal map and squares to minus the identity. These two
signs cancel when the sheets change twice.

For each deck sign the lifts satisfy exact composition on all triple
intersections. On the two charts at the midpoint of the meridian, the
lift acts as the previously computed spinor return. This proves a
statement about this explicit frame system. Identifying an induced
quadratic enhancement and proving a bordism law are separate questions.
-/

namespace SKEFTHawking.SurfaceNormalOrientation
open RP2PointSet Matrix
noncomputable section

/-- Frame on the sphere away from the south pole, with radial column first. -/
def northMatrix (t a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t, -a, -b;
    a, 1-a*a/(1+t), -a*b/(1+t);
    b, -a*b/(1+t), 1-b*b/(1+t)]

theorem north_orthogonal (t a b : ℝ) (h : t^2+a^2+b^2=1) (ht : 1+t ≠ 0) :
    (northMatrix t a b)ᵀ * northMatrix t a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [northMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> grind [sq]

theorem north_det (t a b : ℝ) (h : t^2+a^2+b^2=1) (ht : 1+t ≠ 0) :
    (northMatrix t a b).det = 1 := by
  simp [northMatrix, det_fin_three]
  field_simp
  grind [sq]

theorem coords_sq (x : S2) : (x.val 0)^2 + (x.val 1)^2 + (x.val 2)^2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x.val
  rw [mem_sphere_zero_iff_norm.mp x.property] at h
  simpa [Fin.sum_univ_three, Real.norm_eq_abs] using h.symm

def northFrame (x : S2) (h : 1 + x.val 0 ≠ 0) : Frame x where
  basis := northMatrix (x.val 0) (x.val 1) (x.val 2)
  radial i := by fin_cases i <;> rfl
  orthogonal := north_orthogonal _ _ _ (coords_sq x) h
  oriented := north_det _ _ _ (coords_sq x) h
def rho (x : S2) := Real.sqrt ((x.val 1)^2 + (x.val 2)^2)

theorem rho_sq (x : S2) : rho x ^ 2 = (x.val 1)^2 + (x.val 2)^2 :=
  Real.sq_sqrt (by positivity)

theorem rho_ne (x : S2) (h : 1 + x.val 0 ≠ 0) (k : 1 + (-x).val 0 ≠ 0) :
    rho x ≠ 0 := by
  have he : rho x ^ 2 = (1 + x.val 0) * (1 + (-x).val 0) := by
    rw [rho_sq, RP2Manifold.coe_neg_S2, PiLp.neg_apply]
    linarith [coords_sq x]
  intro e
  exact mul_ne_zero h k (by rw [← he, e]; norm_num)

open SurfaceDoubleLift

/-- Unit vector perpendicular to the radial projection in the tangent coordinates. -/
def across (x : S2) (p : rho x ≠ 0) : Mirror where
  a := -x.val 2 / rho x
  b := x.val 1 / rho x
  unit := by
    rw [div_pow, div_pow, neg_sq, ← add_div, add_comm, ← rho_sq, div_self (pow_ne_zero _ p)]

theorem opposite (x : S2) (h : 1 + x.val 0 ≠ 0) (k : 1 + (-x).val 0 ≠ 0) :
    SurfaceNormalOrientation.transition (northFrame (-x) k) (northFrame x h) (-1) =
      mirror (across x (rho_ne x h k)) := by
  have hp := rho_ne x h k
  have he := rho_sq x
  have hw : (x.val 0)^2 = 1 - (x.val 1)^2 - (x.val 2)^2 := by linarith [coords_sq x]
  change 1 + -x.val 0 ≠ 0 at k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SurfaceNormalOrientation.transition, comparison, northFrame, northMatrix,
      Matrix.mul_apply, Fin.sum_univ_three, mirror, across] <;>
    field_simp <;> rw [he] <;> ring_nf <;> rw [hw] <;> ring

open SurfaceComparison SurfaceStableFrame SurfacePinReturn PinPlusSymbol

/-- Opposite-sheet lift. Its scalar is the sign in the ambient deck action. -/
def flip (l : Deck.Sign) (x : S2) : Mat :=
  (-(l.firstSign : ℂ)) • lift (-x.val 2 / rho x) (x.val 1 / rho x)

theorem flip_neg (l : Deck.Sign) (x : S2) : flip l (-x) = -flip l x := by
  simp [flip, rho, lift, neg_div, ← neg_smul]
  module

theorem flip_cancel (l : Deck.Sign) (x : S2) (p : rho x ≠ 0) :
    flip l (-x) * flip l x = 1 := by
  rw [flip_neg, neg_mul, flip, smul_mul_assoc, mul_smul_comm,
    square (-x.val 2 / rho x) (x.val 1 / rho x) (across x p).unit, smul_smul]
  cases l <;> simp [PinPlusSpectralResponse.Lift.firstSign]

theorem orbit_pair {x y : S2} (h : (Quotient.mk'' x : RP2) = Quotient.mk'' y) :
    y = x ∨ y = -x := by
  obtain ⟨z,hz⟩ : y ∈ MulAction.orbit ℤˣ x := Quotient.eq''.mp h.symm
  change z • x = y at hz
  rcases Int.units_eq_one_or z with rfl|rfl
  · left; simpa using hz.symm
  · right; rw [← hz]; apply Subtype.ext; rw [smul_coe]; norm_num

open Classical in
def changeLift (l : Deck.Sign) (x y : S2) : Mat := if y = x then 1 else flip l x

theorem compose_lift (l : Deck.Sign) {x y z : S2}
    (hx : 1 + x.val 0 ≠ 0) (hy : 1 + y.val 0 ≠ 0)
    (h : (Quotient.mk'' x : RP2) = Quotient.mk'' y)
    (k : (Quotient.mk'' y : RP2) = Quotient.mk'' z) :
    changeLift l y z * changeLift l x y = changeLift l x z := by
  by_cases he : y = x
  · subst y; simp [changeLift]
  by_cases hf : z = y
  · subst z; simp [changeLift]
  have ey := (orbit_pair h).resolve_left he
  have ez := (orbit_pair k).resolve_left hf
  rw [changeLift, if_neg hf, changeLift, if_neg he, changeLift, if_pos (by rw [ez,ey,neg_neg])]
  rw [ey]
  exact flip_cancel l x (rho_ne x hx (ey ▸ hy))

theorem flip_over (l : Deck.Sign) (x : S2) (h : 1 + x.val 0 ≠ 0) (k : 1 + (-x).val 0 ≠ 0) :
    Over (SurfaceNormalOrientation.transition (northFrame (-x) k) (northFrame x h) (-1))
      (flip l x) := by
  rw [opposite]
  have he := over_word [across x (rho_ne x h k)]
  simp only [SurfaceDoubleLift.transition, mul_one, word, one_mul] at he
  exact he.signed (s := -(l.firstSign : ℂ)) (by cases l <;> simp [PinPlusSpectralResponse.Lift.firstSign])

theorem equatorial_flip (l : Deck.Sign) :
    flip l (SurfaceMeridian.curve (Real.pi/2)) = (-(l.firstSign : ℂ)) • triple := by
  simp [flip, rho, lift, SurfaceMeridian.curve]

theorem midpoint_return (l : Deck.Sign) (v : PinPlusSpinorTower.Spinor) :
    flip l (SurfaceMeridian.curve (Real.pi/2)) *ᵥ v =
      Semicircle.returned l 0 v := by
  rw [equatorial_flip, returned_zero, smul_mulVec, neg_smul, neg_mulVec, smul_neg]

open RP2Manifold
def sheet (i : S2) (p : RP2) : S2 := (Φ i).symm (rp2Chart i p)

/-- Restrict the chosen hemisphere representative to the domain of the frame. -/
def region (i : S2) : Set RP2 := Quotient.mk (MulAction.orbitRel ℤˣ S2) ''
  (hemi i ∩ {x | 1 + x.val 0 ≠ 0})

theorem region_open (i : S2) : IsOpen (region i) := by
  apply isOpenMap_mk
  exact (hemi_isOpen i).inter (isOpen_ne_fun (by fun_prop) continuous_const)

theorem region_cover (p : RP2) : ∃ i, p ∈ region i := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep p
  by_cases h : 1 + x.val 0 = 0
  · refine ⟨-x,-x,⟨mem_hemi_self _,?_⟩,mk_neg x⟩
    change 1 + -x.val 0 ≠ 0
    linarith
  · exact ⟨x,x,⟨mem_hemi_self _,h⟩,rfl⟩

theorem sheet_info {i : S2} {p : RP2} (hp : p ∈ region i) :
    p ∈ (rp2Chart i).source ∧ (Quotient.mk'' (sheet i p) : RP2) = p ∧
    1 + (sheet i p).val 0 ≠ 0 := by
  obtain ⟨x,⟨hx,h⟩,rfl⟩ := hp
  have hs : sheet i (Quotient.mk'' x) = x := by
    unfold sheet
    rw [rp2Chart_apply_mk i hx, (Φ i).left_inv (hemi_subset_source _ hx)]
  refine ⟨?_,?_,?_⟩
  · rw [rp2Chart_source]; exact ⟨x,hx,rfl⟩
  · exact congrArg (fun y : S2 ↦ (Quotient.mk'' y : RP2)) hs
  · change 1 + (sheet i (Quotient.mk'' x)).val 0 ≠ 0
    rw [hs]; exact h

theorem sheet_cont (i : S2) : ContinuousOn (sheet i) (region i) := by
  apply (Φ i).symm.continuousOn.comp ((rp2Chart i).continuousOn.mono (fun _ hp ↦ (sheet_info hp).1))
  intro p hp
  exact rp2Chart_target_subset i ((rp2Chart i).map_source (sheet_info hp).1)

private theorem cont_scale_pair {X : Type*} [TopologicalSpace X] {x : X}
    {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    [SMul ℂ E] [ContinuousSMul ℂ E] {a b : X → ℝ} (z : ℂ) (A B : E) (ha : ContinuousAt a x) (hb : ContinuousAt b x) :
    ContinuousAt (fun y ↦ z • ((a y : ℂ) • A + (b y : ℂ) • B)) x :=
  continuousAt_const.smul
    (((Complex.continuous_ofReal.continuousAt.comp ha).smul continuousAt_const).add
      ((Complex.continuous_ofReal.continuousAt.comp hb).smul continuousAt_const))

theorem flip_cont (l : Deck.Sign) {x : S2} (h : rho x ≠ 0) : ContinuousAt (flip l) x := by
  have hc : Continuous rho := by unfold rho; fun_prop
  have ca : ContinuousAt (fun y : S2 ↦ -y.val 2 / rho y) x := by
    apply ContinuousAt.div _ hc.continuousAt h
    fun_prop
  have cb : ContinuousAt (fun y : S2 ↦ y.val 1 / rho y) x := by
    apply ContinuousAt.div _ hc.continuousAt h
    fun_prop
  exact cont_scale_pair (-(l.firstSign : ℂ)) detAxis triple ca cb

def lifts (l : Deck.Sign) (i j : S2) (p : RP2) :=
  changeLift l (sheet i p) (sheet j p)

theorem lift_cont (l : Deck.Sign) (i j : S2) :
    Continuous (fun p : ↥(region i ∩ region j) ↦ lifts l i j p) := by
  let X := ↥(region i ∩ region j)
  let a : X → S2 := fun p ↦ sheet i p
  let b : X → S2 := fun p ↦ sheet j p
  have ca : Continuous a := continuousOn_iff_continuous_restrict.mp
    ((sheet_cont i).mono Set.inter_subset_left)
  have cb : Continuous b := continuousOn_iff_continuous_restrict.mp
    ((sheet_cont j).mono Set.inter_subset_right)
  have hp (p : X) : b p = a p ∨ b p = -a p :=
    orbit_pair ((sheet_info p.property.1).2.1.trans (sheet_info p.property.2).2.1.symm)
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : b p = a p
  · have hn : b p ≠ -a p := by rw [h]; exact ne_neg_of_mem_unit_sphere ℝ (a p)
    have cn : Continuous (fun q ↦ -a q) := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp ca).neg
    apply (continuousAt_const (y := (1 : Mat))).congr
    filter_upwards [(isOpen_ne_fun cb cn).eventually_mem hn] with q hq
    exact (if_pos ((hp q).resolve_right hq)).symm
  · have hx : rho (a p) ≠ 0 := by
      apply rho_ne _ (sheet_info p.property.1).2.2
      rw [← (hp p).resolve_left h]
      exact (sheet_info p.property.2).2.2
    apply ((flip_cont l hx).comp ca.continuousAt).congr
    filter_upwards [(isOpen_ne_fun cb ca).eventually_mem h] with q hq
    exact (if_neg (show b q ≠ a q from hq)).symm

open Classical in
/-- Source frame at y, destination frame at x. The zero value outside the frame
domain is never used on the overlaps. -/
def planeChange (x y : S2) : Plane :=
  if h : 1 + x.val 0 ≠ 0 ∧ 1 + y.val 0 ≠ 0 then
    SurfaceNormalOrientation.transition (northFrame y h.2) (northFrame x h.1)
      (if y = x then 1 else -1)
  else 0

def charts (i j : S2) (p : RP2) := planeChange (sheet i p) (sheet j p)

theorem planeChange_self (x : S2) (h : 1 + x.val 0 ≠ 0) : planeChange x x = 1 := by
  rw [planeChange, dif_pos ⟨h,h⟩, if_pos rfl]
  unfold SurfaceNormalOrientation.transition comparison
  rw [one_smul, (northFrame x h).orthogonal]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem over_change (l : Deck.Sign) {x y : S2} (hx : 1 + x.val 0 ≠ 0) (hy : 1 + y.val 0 ≠ 0)
    (h : (Quotient.mk'' x : RP2) = Quotient.mk'' y) :
    Over (planeChange x y) (changeLift l x y) := by
  rw [changeLift]
  split_ifs with hxy
  · subst y
    rw [planeChange_self x hx]
    exact over_word []
  · have hh := (orbit_pair h).resolve_left hxy
    subst y
    rw [planeChange, dif_pos ⟨hx,hy⟩, if_neg hxy]
    exact flip_over l x hx hy

/-- Both choices of deck sign give continuous normalized lifts with exact composition. -/
theorem equatorial_family (l : Deck.Sign) :
    Family region charts (lifts l) ∧ Composes region (lifts l) := by
  constructor
  · intro i j
    refine ⟨lift_cont l i j, fun p hi hj ↦ ?_⟩
    exact over_change l (sheet_info hi).2.2 (sheet_info hj).2.2
      ((sheet_info hi).2.1.trans (sheet_info hj).2.1.symm)
  · intro i j k p hi hj hk
    exact compose_lift l (sheet_info hi).2.2 (sheet_info hj).2.2
      ((sheet_info hi).2.1.trans (sheet_info hj).2.1.symm)
      ((sheet_info hj).2.1.trans (sheet_info hk).2.1.symm)

open scoped Matrix.Norms.Elementwise
theorem flip_analytic (l : Deck.Sign) (i : S2) (u : E2)
    (h : rho ((Φ i).symm u) ≠ 0) :
    ContDiffAt ℝ ⊤ (fun v ↦ flip l ((Φ i).symm v)) u := by
  have hc (a : Fin 3) : ContDiffAt ℝ ⊤ (fun v ↦ ((Φ i).symm v).val a) u :=
    ((EuclideanSpace.proj a).contDiff.comp (contDiff_chartSymm_coe_S2 i)).contDiffAt
  have hp : ((Φ i).symm u).val 1 ^ 2 + ((Φ i).symm u).val 2 ^ 2 ≠ 0 := by
    rw [← rho_sq]; exact pow_ne_zero _ h
  have hr : ContDiffAt ℝ ⊤ (fun v ↦ rho ((Φ i).symm v)) u :=
    (((hc 1).pow 2).add ((hc 2).pow 2)).sqrt hp
  have h1 := (hc 1).div hr h
  have h2 := (hc 2).neg.div hr h
  unfold flip lift
  exact (contDiffAt_const (c := -(l.firstSign : ℂ))).smul
    (((Complex.ofRealCLM.contDiff.contDiffAt.comp u h2).smul (contDiffAt_const (c := detAxis))).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp u h1).smul (contDiffAt_const (c := triple))))

theorem sheet_mk (j : S2) {x : S2} (h : x ∈ hemi j) :
    sheet j (Quotient.mk'' x) = x := by
  unfold sheet
  rw [rp2Chart_apply_mk j h, (Φ j).left_inv (hemi_subset_source _ h)]

theorem coord_left {i : S2} {u : E2} (hu : u ∈ (rp2Chart i).target) :
    sheet i ((rp2Chart i).symm u) = (Φ i).symm u := by
  rw [sheet, (rp2Chart i).right_inv hu]

theorem coord_right {i j : S2} {u : E2} (hu : u ∈ (rp2Chart i).target)
    (h : (Φ i).symm u ∈ hemi (-j)) :
    sheet j ((rp2Chart i).symm u) = -(Φ i).symm u := by
  rw [rp2Chart_symm_apply i hu, ← mk_neg ((Φ i).symm u)]
  exact sheet_mk _ ((mem_hemi_neg j _).mp h)

/-- Real analyticity in the coordinates of the first projective chart. -/
theorem lifts_analytic (l : Deck.Sign) (i j : S2) {u : E2}
    (hu : u ∈ (rp2Chart i).target)
    (hp : (rp2Chart i).symm u ∈ region i ∩ region j) :
    ContDiffAt ℝ ⊤ (fun v ↦ lifts l i j ((rp2Chart i).symm v)) u := by
  have hj := (sheet_info hp.2).1
  rw [rp2Chart_symm_apply i hu] at hj
  rcases (mk_mem_source_iff j (s := (Φ i).symm u)).mp hj with hs|hs
  · apply (contDiffAt_const (c := (1 : Mat))).congr_of_eventuallyEq
    filter_upwards [(isOpen_VA i j).eventually_mem ⟨hu,hs⟩] with v hv
    have he : sheet j ((rp2Chart i).symm v) = (Φ i).symm v := by
      rw [rp2Chart_symm_apply i hv.1]
      exact sheet_mk _ hv.2
    rw [lifts, coord_left hv.1, he, changeLift, if_pos rfl]
  · have hx := (sheet_info hp.1).2.2
    have hy := (sheet_info hp.2).2.2
    rw [coord_left hu] at hx
    rw [coord_right hu ((mem_hemi_neg j _).mpr hs)] at hy
    apply (flip_analytic l i u (rho_ne _ hx hy)).congr_of_eventuallyEq
    filter_upwards [(isOpen_VB i j).eventually_mem ⟨hu,(mem_hemi_neg j _).mpr hs⟩] with v hv
    rw [lifts, coord_left hv.1, coord_right hv.1 hv.2, changeLift,
      if_neg (Ne.symm (ne_neg_of_mem_unit_sphere ℝ _))]

set_option backward.isDefEq.respectTransparency false in
/-- Both charts meet at the projective midpoint of the meridian.
The transition from the two opposite representatives implements the
existing spinor return on the generator. -/
theorem meridian_overlap (l : Deck.Sign) :
    let x := SurfaceMeridian.curve (Real.pi / 2)
    let p := (Quotient.mk'' x : RP2)
    p ∈ region x ∩ region (-x) ∧
      ∀ v : PinPlusSpinorTower.Spinor, lifts l x (-x) p *ᵥ v = Semicircle.returned l 0 v := by
  let x := SurfaceMeridian.curve (Real.pi / 2)
  let p := (Quotient.mk'' x : RP2)
  have hx : 1 + x.val 0 ≠ 0 := by simp [x,SurfaceMeridian.curve]
  have hy : 1 + (-x).val 0 ≠ 0 := by simp [x,SurfaceMeridian.curve]
  refine ⟨⟨⟨x,⟨mem_hemi_self _,hx⟩,rfl⟩,⟨-x,⟨mem_hemi_self _,hy⟩,mk_neg x⟩⟩,?_⟩
  intro v
  have he : sheet (-x) p = -x := by
    exact (congrArg (sheet (-x)) (mk_neg x).symm).trans (sheet_mk _ (mem_hemi_self _))
  change lifts l x (-x) p *ᵥ v = _
  have h₀ : sheet x p = x := sheet_mk _ (mem_hemi_self _)
  unfold lifts
  rw [h₀,he,changeLift,if_neg (Ne.symm (ne_neg_of_mem_unit_sphere ℝ x))]
  exact midpoint_return l v

theorem across_eq (x : S2) (h : 1 + x.val 0 ≠ 0) (k : 1 + (-x).val 0 ≠ 0) :
    planeChange x (-x) = mirror (across x (rho_ne x h k)) := by
  rw [planeChange, dif_pos ⟨h,k⟩, if_neg (Ne.symm (ne_neg_of_mem_unit_sphere ℝ x)), opposite]

theorem change_inv (x : S2) (h : 1 + x.val 0 ≠ 0) (k : 1 + (-x).val 0 ≠ 0) :
    planeChange x (-x) * planeChange (-x) x = 1 := by
  have he : planeChange (-x) x = planeChange x (-x) := by
    have e := across_eq (-x) k (by rw [neg_neg]; exact h)
    conv_lhs at e => rw [neg_neg]
    rw [e, across_eq x h k]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mirror, across, rho, neg_div]
  rw [he, across_eq x h k, involutive]

theorem charts_compose (i j k : S2) (p : RP2)
    (hi : p ∈ region i) (hj : p ∈ region j) (hk : p ∈ region k) :
    charts i j p * charts j k p = charts i k p := by
  have ha := (sheet_info hi).2.2
  have hb := (sheet_info hj).2.2
  unfold charts
  rcases orbit_pair ((sheet_info hi).2.1.trans (sheet_info hj).2.1.symm) with h|h
  · rw [h, planeChange_self _ ha, one_mul]
  rcases orbit_pair ((sheet_info hj).2.1.trans (sheet_info hk).2.1.symm) with e|e
  · rw [e,planeChange_self _ hb,mul_one]
  rw [e,h,neg_neg,planeChange_self _ ha]
  exact change_inv _ ha (h ▸ hb)

end
end SKEFTHawking.SurfaceNormalOrientation
