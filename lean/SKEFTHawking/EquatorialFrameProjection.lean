import SKEFTHawking.AmbientPinCover

/-!
# The four-dimensional frame action on equatorial projective overlaps

Project the real lifts of the supplied compatible family. The same tangent
matrix appears in the two embedded tangent columns, and its determinant
transports the two normal coordinates. The transition takes j to i.
This identifies the action of the given lifts without choosing a deck sign.
-/

namespace SKEFTHawking.AmbientPin
open CliffordAlgebra SurfaceDoubleLift SurfaceNormalOrientation Matrix
open RP2PointSet SurfaceNormal RP2EquatorialInclusion
noncomputable section

def inverseWord (x : CliffordAlgebra Q) (hx : x ∈ positiveWords) : Pos :=
  ⟨reverse x, reverse_mem hx⟩

theorem inverseWord_action {x : CliffordAlgebra Q} (hx : x ∈ positiveWords) (v : E) :
    ι Q (projection (inverseWord x hx) v) = star x * ι Q v * x := by
  have h := project_spec (inverseWord x hx) v
  change star (reverse (reverse x)) * _ * reverse (reverse x) = _ at h
  rw [reverse_reverse] at h
  exact h.symm

theorem full_action {x : CliffordAlgebra Q} {T : Plane} (h : Over T (reprCl x)) (v : E) :
    projection (inverseWord x (positive_of_over h)) v =
      tangentVector (T *ᵥ ![v 0, v 1]) + v 2 • (T.det • e 2) + v 3 • (T.det • e 3) := by
  let L := projection (inverseWord x (positive_of_over h))
  have ht (u) : L (tangentVector u) = tangentVector (T *ᵥ u) := by
    apply vector_injective
    unfold L
    rw [inverseWord_action, star_of_over h, smul_mul_assoc, smul_mul_assoc]
    exact (twisted_action h).1 u
  have hn (i : Fin 4) (hi : i = 2 ∨ i = 3) : L (e i) = T.det • e i := by
    apply vector_injective
    unfold L
    rw [inverseWord_action, star_of_over h, smul_mul_assoc, smul_mul_assoc, map_smul]
    exact (twisted_action h).2 i hi
  have he : v = tangentVector ![v 0, v 1] + v 2 • e 2 + v 3 • e 3 := by
    ext i
    fin_cases i <;> simp [tangentVector, e]
  change L v = _
  conv_lhs => rw [he, map_add, map_add, ht, map_smul, map_smul, hn 2 (.inl rfl), hn 3 (.inr rfl)]

theorem embedded_transport {i j : S2} {p : RP2} (hi : p ∈ region i) (hj : p ∈ region j) :
    let F := northFrame (sheet j p) (sheet_info hj).2.2
    let G := northFrame (sheet i p) (sheet_info hi).2.2
    let s := (charts i j p).det
    s • (sheet j p).val = (sheet i p).val ∧
      s • euclIncl (sheet j p).val = euclIncl (sheet i p).val ∧
      (∀ w : ℝ × ℝ, s • normal w = normal (s • w)) ∧
      ∀ k : Fin 3, ∀ l : Fin 2, s * F.basis k l.succ =
        ∑ m : Fin 2, G.basis k m.succ * charts i j p m l := by
  intro F G s
  let t : ℝ := if sheet j p = sheet i p then 1 else -1
  have ht : t = 1 ∨ t = -1 := by unfold t; split <;> simp
  have he : t • (sheet j p).val = (sheet i p).val := by
    unfold t
    split
    · rename_i h; rw [h, one_smul]
    · rename_i h
      have h' := (orbit_pair ((sheet_info hi).2.1.trans (sheet_info hj).2.1.symm)).resolve_left h
      rw [h', neg_one_smul]
      exact neg_neg _
  have hc : charts i j p = SurfaceNormalOrientation.transition F G t := by
    rw [charts, planeChange, dif_pos ⟨(sheet_info hi).2.2,(sheet_info hj).2.2⟩]
  have hd : s = t := by unfold s; rw [hc, transition_det F G he ht]
  rw [hd, hc]
  refine ⟨he, ?_, fun w ↦ (map_smul normal t w).symm, tangent_columns F G he ht⟩
  rw [← euclIncl_smul, he]

/-- Inverse words project from chart j into chart i, with a common sign on both normals. -/
theorem realized_action {A B} (ha : Family region charts A) (hb : Realizes A B)
    {i j : S2} {p : RP2} (hi : p ∈ region i) (hj : p ∈ region j) :
    let T := charts i j p
    ∃ hx : B i j p ∈ positiveWords, ∀ v : E,
      projection (inverseWord (B i j p) hx) v =
        tangentVector (T *ᵥ ![v 0, v 1]) + v 2 • (T.det • e 2) + v 3 • (T.det • e 3) := by
  have h : Over (charts i j p) (reprCl (B i j p)) := by
    rw [hb i j p hi hj]
    exact (ha i j).2 p hi hj
  exact ⟨positive_of_over h, full_action h⟩

end
end SKEFTHawking.AmbientPin
