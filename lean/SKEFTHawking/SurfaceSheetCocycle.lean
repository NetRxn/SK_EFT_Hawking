import SKEFTHawking.SurfaceEquatorialLift
import SKEFTHawking.RP2SphereHomology

/-!
# Same-sheet signs on the north chart of the sphere

Pull the actual projective chart overlaps back to the sphere with the south pole
removed. On each resulting overlap both charts choose the same representative.
Their matrix transition is a scalar sign, and exact composition of the matrices
gives the scalar cocycle on the triple intersections.
-/

namespace SKEFTHawking.SurfaceNormalOrientation

open RP2PointSet SurfaceComparison SurfaceDoubleLift
noncomputable section

/-- The domain of the north frame on the unit sphere. -/
abbrev NorthChart := {x : S2 // 1 + x.val 0 ≠ 0}

private def southPole : S2 :=
  ⟨EuclideanSpace.single (0 : Fin 3) (-1 : ℝ), by
    rw [mem_sphere_zero_iff_norm]
    simp⟩

private theorem mem_northChart_iff (x : S2) :
    (1 + x.val 0 ≠ 0) ↔ x ∈ ({southPole}ᶜ : Set S2) := by
  change _ ↔ x ≠ southPole
  have hp : southPole.val 0 = -1 := by simp [southPole]
  constructor
  · intro hx h
    rw [h, hp, add_neg_cancel] at hx
    exact hx rfl
  · intro hx h
    apply hx
    have h0 : x.val 0 = -1 := by linarith
    have hsq := coords_sq x
    rw [h0] at hsq
    have h1 : x.val 1 = 0 := by nlinarith [sq_nonneg (x.val 2)]
    have h2 : x.val 2 = 0 := by nlinarith [sq_nonneg (x.val 1)]
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [southPole, h0, h1, h2]

/-- Stereographic coordinates on the full domain of the north frame. -/
def northHomeo : NorthChart ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (Homeomorph.setCongr (show {x : S2 | 1 + x.val 0 ≠ 0} = {southPole}ᶜ from
    Set.ext mem_northChart_iff)).trans
    (RP2SphereHomology.punctSphereHomeo southPole)

/-- Pull back the open hemisphere indexed by `i` to the north chart. -/
def northPatch (i : S2) : Set NorthChart := {x | x.val ∈ hemi i}

theorem northPatch_isOpen (i : S2) : IsOpen (northPatch i) :=
  (hemi_isOpen i).preimage continuous_subtype_val

theorem northPatch_cover (x : NorthChart) : ∃ i, x ∈ northPatch i :=
  ⟨x.val, mem_hemi_self _⟩

/-- Membership in a north patch gives membership in the actual projective chart. -/
theorem northPatch_region {i : S2} {x : NorthChart} (hi : x ∈ northPatch i) :
    (Quotient.mk'' x.val : RP2) ∈ region i :=
  ⟨x.val, ⟨hi, x.property⟩, rfl⟩

/-- The scalar of the lift where the two patches choose the same sphere point. -/
def sheetSign (A : S2 → S2 → RP2 → Mat) (i j : S2) (x : NorthChart) : ℂ :=
  A i j (Quotient.mk'' x.val) 0 0

theorem sheetSign_continuousOn {A : S2 → S2 → RP2 → Mat} (ha : Family region charts A)
    (i j : S2) : ContinuousOn (sheetSign A i j) (northPatch i ∩ northPatch j) := by
  let q : NorthChart → RP2 := fun x ↦ Quotient.mk'' x.val
  have hq : Continuous q := continuous_quotient_mk'.comp continuous_subtype_val
  let f : ↥(northPatch i ∩ northPatch j) → ↥(region i ∩ region j) :=
    fun x ↦ ⟨q x.val, northPatch_region x.property.1, northPatch_region x.property.2⟩
  have hf : Continuous f := (hq.comp continuous_subtype_val).subtype_mk _
  rw [continuousOn_iff_continuous_restrict]
  exact (((ha i j).1.comp hf).matrix_elem 0 0)

set_option backward.isDefEq.respectTransparency false in
private theorem sameSheet_eq_one_or_neg_one {A : S2 → S2 → RP2 → Mat}
    (ha : Family region charts A) {i j : S2} {x : NorthChart}
    (hi : x ∈ northPatch i) (hj : x ∈ northPatch j) :
    A i j (Quotient.mk'' x.val) = 1 ∨ A i j (Quotient.mk'' x.val) = -1 := by
  have h := (ha i j).2 _ (northPatch_region hi) (northPatch_region hj)
  rw [charts, sheet_mk i hi, sheet_mk j hj, planeChange_self _ x.property] at h
  have hone : Over 1 1 := over_word []
  have hleft : Over ((1 : Plane) * 1) (1 : Mat) := by simpa only [mul_one] using hone
  obtain ⟨hs, he⟩ := triangle h hone hleft
  rw [one_mul] at he
  rcases hs with hs | hs
  · left; rw [he, hs, one_smul]
  · right; rw [he, hs, neg_smul, one_smul]

theorem sheetSign_eq_one_or_neg_one {A : S2 → S2 → RP2 → Mat}
    (ha : Family region charts A) {i j : S2} {x : NorthChart}
    (hi : x ∈ northPatch i) (hj : x ∈ northPatch j) :
    sheetSign A i j x = 1 ∨ sheetSign A i j x = -1 := by
  rcases sameSheet_eq_one_or_neg_one ha hi hj with h | h
  · left; simp [sheetSign, h]
  · right; simp [sheetSign, h]

theorem sheetSign_smul {A : S2 → S2 → RP2 → Mat} (ha : Family region charts A)
    {i j : S2} {x : NorthChart} (hi : x ∈ northPatch i) (hj : x ∈ northPatch j) :
    A i j (Quotient.mk'' x.val) = sheetSign A i j x • (1 : Mat) := by
  rcases sameSheet_eq_one_or_neg_one ha hi hj with h | h <;> simp [sheetSign, h]

/-- On triple north-patch intersections, the scalar signs compose in chart order. -/
theorem sheetSign_mul {A : S2 → S2 → RP2 → Mat}
    (ha : Family region charts A) (hc : Composes region A)
    {i j k : S2} {x : NorthChart}
    (hi : x ∈ northPatch i) (hj : x ∈ northPatch j) (hk : x ∈ northPatch k) :
    sheetSign A j k x * sheetSign A i j x = sheetSign A i k x := by
  have h := hc i j k _ (northPatch_region hi) (northPatch_region hj) (northPatch_region hk)
  rw [sheetSign_smul ha hj hk, sheetSign_smul ha hi hj, sheetSign_smul ha hi hk,
    smul_mul_smul_comm, mul_one] at h
  simpa using congrArg (fun M : Mat ↦ M 0 0) h

end

end SKEFTHawking.SurfaceNormalOrientation
