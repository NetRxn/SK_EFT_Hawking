import SKEFTHawking.PinPlusRimQuadratic

/-!
# The quadratic handle face as a closed tube

Split the ambient five coordinates into a plane and a transverse three-space.
On the closed side the planar norm dominates the normal norm and cannot vanish.
Dividing both parts by the planar norm gives an S¹ and a closed unit three-ball.
The inverse normalizes the joined vector. The same formulas before restricting
the fibre give an open spherical patch with a full three-space of normal vectors.

Given an open embedding of S¹ × ℝ³ in the specified ambient four-manifold, we
construct a spatial attachment at height one and extend it across the rim. The conclusion
gives a local topological boundary chart in the existing quotient. Neither smooth
chart compatibility nor the direction of the bordism is inferred.
-/

namespace SKEFTHawking.PinPlusRimQuadratic
open Set Topology Metric DiskChartGeneric PinPlusTraceDiskSphereCycle PinPlusRimChart
open RP4Manifold
open scoped RealInnerProductSpace Manifold
noncomputable section

abbrev Tube := NSphere 1 × NDisk 2
abbrev Face := ↥(side splitSign)
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

def core (x : E5) : V 2 := WithLp.toLp 2 ![x 0, x 1]
def normalPart (x : E5) : V 3 := WithLp.toLp 2 ![x 2, x 3, x 4]
def joinCoords (u : V 2) (v : V 3) : E5 :=
  WithLp.toLp 2 ![u 0, u 1, v 0, v 1, v 2]

theorem split_norm (x : E5) : ‖core x‖^2 + ‖normalPart x‖^2 = ‖x‖^2 := by
  simp [EuclideanSpace.norm_sq_eq, core, normalPart, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.sum_univ_five, Real.norm_eq_abs]
  ring

theorem split_level (x : E5) : ⟪x, splitSign x⟫ = ‖core x‖^2 - ‖normalPart x‖^2 := by
  simp [splitSign_inner, EuclideanSpace.norm_sq_eq, core, normalPart, Fin.sum_univ_two,
    Fin.sum_univ_three, Real.norm_eq_abs]

theorem core_join (u : V 2) (v : V 3) : core (joinCoords u v) = u := by
  ext i
  fin_cases i <;> rfl

theorem normal_join (u : V 2) (v : V 3) : normalPart (joinCoords u v) = v := by
  ext i
  fin_cases i <;> rfl

theorem join_split (x : E5) : joinCoords (core x) (normalPart x) = x := by
  ext i
  fin_cases i <;> rfl

def point (x : Face) : E5 := x.val.val

theorem control (x : Face) :
    ‖point x‖ = 1 ∧ 0 < ‖core (point x)‖ ∧ ‖normalPart (point x)‖ ≤ ‖core (point x)‖ := by
  have h : ‖point x‖ = 1 := x.property.1
  have h' : 0 ≤ ⟪point x, splitSign (point x)⟫ := x.property.2
  rw [split_level] at h'
  have he := split_norm (point x)
  rw [h] at he
  exact ⟨h, by nlinarith [norm_nonneg (core (point x))],
    by nlinarith [norm_nonneg (core (point x)), norm_nonneg (normalPart (point x))]⟩

def unpack (x : Face) : Tube :=
  (⟨‖core (point x)‖⁻¹ • core (point x), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (control x).2.1.ne']⟩,
   ⟨‖core (point x)‖⁻¹ • normalPart (point x), by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (control x).2.1, mul_one]
    exact (control x).2.2⟩)

theorem parts_smul (x : E5) (a : ℝ) :
    core (a • x) = a • core x ∧ normalPart (a • x) = a • normalPart x := by
  constructor <;> ext i <;> fin_cases i <;> rfl

namespace Wide
abbrev Domain := NSphere 1 × V 3
abbrev Patch := {p : NSphere 4 // 0 < ‖core p.val‖}
abbrev point (x : Patch) : E5 := x.val.val

def unpack (x : Patch) : Domain :=
  (⟨‖core (point x)‖⁻¹ • core (point x), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (show ‖core (point x)‖ ≠ 0 from x.property.ne')]⟩,
   ‖core (point x)‖⁻¹ • normalPart (point x))

def rayPoint (z : Domain) := joinCoords z.1.val z.2

theorem ray_core (z : Domain) : ‖core (rayPoint z)‖ = 1 := by
  rw [rayPoint, core_join]
  exact mem_sphere_zero_iff_norm.mp z.1.property

theorem ray_pos (z : Domain) : 0 < ‖rayPoint z‖ := by
  have h := split_norm (rayPoint z)
  rw [ray_core] at h
  nlinarith [sq_nonneg ‖normalPart (rayPoint z)‖, norm_nonneg (rayPoint z)]

def atRadius (z : Domain) := ‖rayPoint z‖⁻¹ • rayPoint z

theorem atRadius_norm (z : Domain) : ‖atRadius z‖ = 1 := by
  rw [atRadius, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ray_pos z).ne']

def roll (z : Domain) : Patch :=
  ⟨⟨atRadius z, mem_sphere_zero_iff_norm.mpr (atRadius_norm z)⟩, by
    change 0 < ‖core (atRadius z)‖
    rw [atRadius, (parts_smul _ _).1, norm_smul, norm_inv, norm_norm, ray_core, mul_one]
    exact inv_pos.mpr (ray_pos z)⟩

theorem unpack_roll (z : Domain) : unpack (roll z) = z := by
  have hc : core (point (roll z)) = ‖rayPoint z‖⁻¹ • z.1.val := by
    change core (atRadius z) = _
    rw [atRadius, (parts_smul _ _).1, rayPoint, core_join]
  have hn : normalPart (point (roll z)) = ‖rayPoint z‖⁻¹ • z.2 := by
    change normalPart (atRadius z) = _
    rw [atRadius, (parts_smul _ _).2, rayPoint, normal_join]
  have h : ‖core (point (roll z))‖ = ‖rayPoint z‖⁻¹ := by
    rw [hc, norm_smul, norm_inv, norm_norm, mem_sphere_zero_iff_norm.mp z.1.property, mul_one]
  apply Prod.ext
  · apply Subtype.ext
    change ‖core (point (roll z))‖⁻¹ • core (point (roll z)) = _
    rw [h, hc, inv_inv, smul_inv_smul₀ (ray_pos z).ne']
  · change ‖core (point (roll z))‖⁻¹ • normalPart (point (roll z)) = _
    rw [h, hn, inv_inv, smul_inv_smul₀ (ray_pos z).ne']

theorem roll_unpack (x : Patch) : roll (unpack x) = x := by
  have hr : rayPoint (unpack x) = ‖core (point x)‖⁻¹ • point x := by
    rw [← join_split (‖core (point x)‖⁻¹ • point x), (parts_smul _ _).1, (parts_smul _ _).2]
    rfl
  apply Subtype.ext
  apply Subtype.ext
  change atRadius (unpack x) = point x
  rw [atRadius, hr, norm_smul, norm_inv, norm_norm,
    show ‖point x‖ = 1 from mem_sphere_zero_iff_norm.mp x.val.property, mul_one, inv_inv,
    smul_inv_smul₀ (show ‖core (point x)‖ ≠ 0 from x.property.ne')]

theorem continuous_roll : Continuous roll := by
  have h : Continuous rayPoint := by
    let f : Domain → Fin 5 → ℝ := fun z ↦ ![z.1.val 0, z.1.val 1, z.2 0, z.2 1, z.2 2]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 5 ↦ ℝ)).comp (f := f) ?_
    apply continuous_pi
    intro j
    fin_cases j <;> simp [f, Matrix.cons_val] <;> fun_prop
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (h.norm.inv₀ fun z ↦ (ray_pos z).ne').smul h

theorem continuous_core : Continuous core := by
  let f : E5 → Fin 2 → ℝ := fun x ↦ ![x 0, x 1]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (f := f) ?_
  apply continuous_pi
  intro j
  fin_cases j <;> simp [f] <;> fun_prop

theorem continuous_normal : Continuous normalPart := by
  let f : E5 → Fin 3 → ℝ := fun x ↦ ![x 2, x 3, x 4]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (f := f) ?_
  apply continuous_pi
  intro j
  fin_cases j <;> simp [f, Matrix.cons_val] <;> fun_prop

def coordsEquiv : Domain ≃ₜ Patch where
  toFun := roll
  invFun := unpack
  left_inv := unpack_roll
  right_inv := roll_unpack
  continuous_toFun := continuous_roll
  continuous_invFun := by
    have h : Continuous point := continuous_subtype_val.comp continuous_subtype_val
    have i := (continuous_core.comp h).norm.inv₀ (fun x ↦ x.property.ne')
    exact ((i.smul (continuous_core.comp h)).subtype_mk _).prodMk (i.smul (continuous_normal.comp h))

def sphereMap (z : Domain) : NSphere 4 := (roll z).val

theorem open_map : IsOpenEmbedding sphereMap := by
  have ho : IsOpen {p : NSphere 4 | 0 < ‖core p.val‖} :=
    isOpen_lt continuous_const (continuous_core.comp continuous_subtype_val).norm
  exact ho.isOpenEmbedding_subtypeVal.comp coordsEquiv.isOpenEmbedding

def extend (z : Tube) : Domain := (z.1, z.2.val)

theorem extend_continuous : Continuous extend := by
  exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem extend_injective : Function.Injective extend := by
  intro a b h
  exact Prod.ext (congrArg (fun t : Domain ↦ t.1) h) (Subtype.ext (congrArg (fun t : Domain ↦ t.2) h))

def inside (x : Face) : Patch :=
  ⟨⟨PinPlusRimQuadratic.point x, mem_sphere_zero_iff_norm.mpr (control x).1⟩, (control x).2.1⟩

theorem inside_inj : Function.Injective inside := by
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg point h))

theorem atRadius_level (z : Domain) :
    ⟪atRadius z, splitSign (atRadius z)⟫ = ‖rayPoint z‖⁻¹ ^ 2 * (1 - ‖z.2‖^2) := by
  rw [split_level, atRadius, (parts_smul _ _).1, (parts_smul _ _).2, norm_smul, norm_smul,
    norm_inv, norm_norm, ray_core, rayPoint, normal_join]
  ring

def closedRoll (z : Tube) : Face :=
  ⟨rimInclusion (sphereMap (extend z)), atRadius_norm (extend z), by
    change 0 ≤ ⟪atRadius (extend z), splitSign (atRadius (extend z))⟫
    rw [atRadius_level]
    apply mul_nonneg (sq_nonneg _)
    have he : ‖(extend z).2‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2.property
    nlinarith [norm_nonneg (extend z).2]⟩

theorem rim_test (z : Tube) :
    ⟪PinPlusRimQuadratic.point (closedRoll z), splitSign (PinPlusRimQuadratic.point (closedRoll z))⟫ = 0 ↔
      ‖z.2.val‖ = 1 := by
  change ⟪atRadius (extend z), splitSign (atRadius (extend z))⟫ = 0 ↔ ‖(extend z).2‖ = 1
  rw [atRadius_level, mul_eq_zero, or_iff_right (pow_ne_zero 2 (inv_ne_zero (ray_pos _).ne'))]
  constructor <;> intro h <;> nlinarith [norm_nonneg (extend z).2]

/-- The ordinary closed product, with inverse given by rescaling both blocks. -/
def tubeEquiv : Tube ≃ₜ Face :=
  Continuous.homeoOfEquivCompactToT2 (f := ({
    toFun := closedRoll
    invFun := PinPlusRimQuadratic.unpack
    left_inv := fun z ↦ extend_injective (unpack_roll (extend z))
    right_inv := fun x ↦ inside_inj (roll_unpack (inside x))
  } : Tube ≃ Face)) (by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (open_map.continuous.comp extend_continuous).subtype_val)
def widePoint (x : Face) := extend (tubeEquiv.symm x)

theorem point_on_sphere (p : NSphere 4) (h : rimInclusion p ∈ side splitSign) :
    sphereMap (widePoint ⟨_, h⟩) = p := by
  apply Subtype.ext
  exact congrArg PinPlusRimQuadratic.point (tubeEquiv.apply_symm_apply ⟨_, h⟩)

open SurgeryFoundation
variable {M : Type} [TopologicalSpace M]
variable (tube : Domain → M)

def attach (x : Face) : M × Icc (0 : ℝ) 1 :=
  (tube (widePoint x), ⟨1, by simp⟩)

theorem attach_continuous (he : IsOpenEmbedding tube) : Continuous (attach tube) :=
  (he.continuous.comp (extend_continuous.comp tubeEquiv.symm.continuous)).prodMk continuous_const

theorem attach_inj (he : IsOpenEmbedding tube) : Function.Injective (attach tube) := by
  intro x y h
  exact tubeEquiv.symm.injective (extend_injective (he.injective (congrArg Prod.fst h)))

/-- The full tube supplies the local spatial extension. No directly postulated
invertible derivative at individual attachment points is needed at this level. -/
theorem chart_of_tube [T2Space M] [CompactSpace M] (he : IsOpenEmbedding tube)
    (p : NSphere 4) (hp : ⟪(p : E5), splitSign p⟫ = 0) :
    let H := ktHandleAttachment M D5 (side splitSign) (isClosed_side splitSign)
      (attach tube) (attach_continuous tube he) (attach_inj tube he)
    ∃ c : OpenPartialHomeomorph H.carrier KTModel,
      H.fromHandle (rimInclusion p) ∈ c.source ∧
      (c (H.fromHandle (rimInclusion p))).2.val 0 = 0 := by
  obtain ⟨hf0, hf, hL, hU⟩ := regular_level splitSign splitSign_involutive p hp
  have h : rimInclusion p ∈ side splitSign := hU.self_of_nhds.mpr hf0.ge
  letI : Nonempty Domain := ⟨widePoint ⟨_, h⟩⟩
  let j := (open_map.toOpenPartialHomeomorph sphereMap).symm.trans
    (he.toOpenPartialHomeomorph tube)
  have hj : p ∈ j.source := by
    rw [← point_on_sphere p h]
    exact ⟨(open_map.toOpenPartialHomeomorph sphereMap).map_source (Set.mem_univ _),
      Set.mem_univ _⟩
  have ha : ∀ᶠ q in 𝓝 p, ∀ k : rimInclusion q ∈ side splitSign,
      (attach tube ⟨_, k⟩).1 = j q := by
    apply Filter.Eventually.of_forall
    intro q k
    change tube (widePoint ⟨_, k⟩) = tube ((open_map.toOpenPartialHomeomorph sphereMap).symm q)
    exact congrArg tube (by
      have ht := open_map.toOpenPartialHomeomorph_left_inv (f := sphereMap) (x := widePoint ⟨_, k⟩)
      rw [point_on_sphere] at ht
      exact ht.symm)
  obtain ⟨d, hd⟩ := exists_rimData_of_regular_level (isClosed_side splitSign)
    (attach_continuous tube he) (attach_inj tube he) (fun _ ↦ rfl) (side_subset_sphere splitSign)
    p (level splitSign p) hf0 hf hL hU j hj ha
  have hc := d.ambientChart_handle (0, 0, ⟨0, mem_Ici.mpr le_rfl⟩)
  rw [hd] at hc
  exact ⟨d.ambientChart, hc.1, hc.2.mpr ⟨le_rfl, rfl⟩⟩

/-- Every unit transverse vector gives a boundary point on the actual quotient. -/
theorem chart_on_rim [T2Space M] [CompactSpace M] (he : IsOpenEmbedding tube)
    (z : Tube) (hz : ‖z.2.val‖ = 1) :
    let H := ktHandleAttachment M D5 (side splitSign) (isClosed_side splitSign)
      (attach tube) (attach_continuous tube he) (attach_inj tube he)
    ∃ c : OpenPartialHomeomorph H.carrier KTModel,
      H.fromHandle (tubeEquiv z).val ∈ c.source ∧
      (c (H.fromHandle (tubeEquiv z).val)).2.val 0 = 0 :=
  chart_of_tube tube he (sphereMap (extend z)) ((rim_test z).mpr hz)

end Wide
end
end SKEFTHawking.PinPlusRimQuadratic
