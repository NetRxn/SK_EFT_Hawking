import SKEFTHawking.EquatorialFrameProjection

/-!
# Real Pin frame families on the equatorial projective plane

A frame transition carries coordinates from chart j to chart i. Reversion
converts its positive-square word to the matrix acting on spinors in the
opposite direction. A coherent family determines a unique lowest-mode sign,
and both signs occur.

Agreement on same-sheet overlaps fixes the product of chart signs used
to normalize a crossing. The embedded meridian uses axis zero. Its return
and the oriented closing test here apply to a supplied family on this atlas.
-/

namespace SKEFTHawking.AmbientPin
open CliffordAlgebra Topology
noncomputable section

theorem Acts.project_inverse {x : CliffordAlgebra Q} {T : Orth} (h : Acts x T)
    (hx : x ∈ positiveWords) : projection (inverseWord x hx) = T := by
  apply (project_spec (inverseWord x hx)).unique
  change Acts (reverse (reverse x)) _
  rwa [reverse_reverse]

/-- The open quotient projection transfers the topological group laws to the frame group. -/
scoped instance orthTopGroup : IsTopologicalGroup Orth := by
  have h : IsOpenQuotientMap projection := ⟨onto, projection_cont, cover.isOpenMap⟩
  refine {continuous_mul := ?_, continuous_inv := ?_}
  · apply (h.prodMap h).continuous_comp_iff.mp
    simpa only [Function.comp_def, Prod.map, ← map_mul] using
      projection_cont.comp (continuous_mul (M := Pos))
  · apply h.continuous_comp_iff.mp
    simpa only [Function.comp_def, ← map_inv] using projection_cont.comp (continuous_inv (G := Pos))

theorem inverseWord_mul {x y : CliffordAlgebra Q} (hx : x ∈ positiveWords)
    (hy : y ∈ positiveWords) :
    inverseWord (y * x) (positiveWords.mul_mem hy hx) =
      inverseWord x hx * inverseWord y hy := by
  exact Subtype.ext (reverse.map_mul y x)

open SurfaceNormalOrientation SurfaceDoubleLift RP2PointSet

/-- Reversing the real words gives the triangle law in frame order, also after projection. -/
theorem projected_triangle {A B} (ha : Family region charts A) (hc : Composes region A)
    (hb : Realizes A B) {i j k : S2} {p : RP2} (hi : p ∈ region i) (hj : p ∈ region j)
    (hk : p ∈ region k) :
    ∃ (u v w : Pos), u.val = reverse (B i j p) ∧ v.val = reverse (B j k p) ∧
      w.val = reverse (B i k p) ∧ u * v = w ∧ projection u * projection v = projection w := by
  have he : B j k p * B i j p = B i k p := by
    apply reprCl_injective
    rw [map_mul, hb j k p hj hk, hb i j p hi hj, hb i k p hi hk, hc i j k p hi hj hk]
  have hp (r s) (hr : p ∈ region r) (hs : p ∈ region s) : B r s p ∈ positiveWords := by
    apply positive_of_over (T := charts r s p)
    rw [hb r s p hr hs]
    exact (ha r s).2 p hr hs
  refine ⟨inverseWord _ (hp i j hi hj), inverseWord _ (hp j k hj hk),
    inverseWord _ (hp i k hi hk), rfl, rfl, rfl, ?_, ?_⟩
  · rw [← inverseWord_mul]
    exact Subtype.ext (congrArg reverse he)
  · rw [← map_mul, ← inverseWord_mul]
    exact congrArg projection (Subtype.ext (congrArg reverse he))

open PinPlusAngularOperator SurfaceNormal

/-- The tangent component in row k of the embedded spherical frame. -/
def columnSum {x : S2} (F : Frame x) (v : E) (k : Fin 3) : ℝ :=
  F.basis k 1 * v 0 + F.basis k 2 * v 1

/-- Two tangent columns followed by the two ordered normal columns in the ambient space. -/
def ambientFrame {x : S2} (F : Frame x) (v : E) : R5 :=
  (columnSum F v 0, ![columnSum F v 1, columnSum F v 2, 0, 0]) +
    normal (v 2, v 3)

theorem ambient_action {A B} (ha : Family region charts A) (hb : Realizes A B)
    {i j : S2} {p : RP2} (hi : p ∈ region i) (hj : p ∈ region j) :
    let F := northFrame (sheet j p) (sheet_info hj).2.2
    let G := northFrame (sheet i p) (sheet_info hi).2.2
    ∃ hx : B i j p ∈ positiveWords, ∀ v : E,
      (charts i j p).det • ambientFrame F v =
      ambientFrame G (projection (inverseWord (B i j p) hx) v) := by
  intro F G
  obtain ⟨hx, hv⟩ := realized_action ha hb hi hj
  obtain ⟨_, _, _, hc⟩ := embedded_transport hi hj
  refine ⟨hx, fun v ↦ ?_⟩
  let T := charts i j p
  let w := projection (inverseWord (B i j p) hx) v
  have hw : w 0 = T 0 0 * v 0 + T 0 1 * v 1 ∧
      w 1 = T 1 0 * v 0 + T 1 1 * v 1 ∧
      w 2 = T.det * v 2 ∧ w 3 = T.det * v 3 := by
    unfold w
    rw [hv]
    simp [tangentVector, e, EuclideanSpace.single, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, T, mul_comm]
  have col (k : Fin 3) : T.det * columnSum F v k = columnSum G w k := by
    have h0 : T.det * F.basis k 1 = G.basis k 1 * T 0 0 + G.basis k 2 * T 1 0 :=
      (hc k 0).trans (Fin.sum_univ_two _)
    have h1 : T.det * F.basis k 2 = G.basis k 1 * T 0 1 + G.basis k 2 * T 1 1 :=
      (hc k 1).trans (Fin.sum_univ_two _)
    rw [columnSum, columnSum, hw.1, hw.2.1, mul_add, ← mul_assoc, h0, ← mul_assoc, h1]
    ring
  change T.det • ambientFrame F v = ambientFrame G w
  have hp : (w 2, w 3) = T.det • (v 2, v 3) := Prod.ext hw.2.2.1 hw.2.2.2
  rw [ambientFrame, ambientFrame, smul_add, hp, ← map_smul]
  congr 1
  ext k
  · exact col 0
  fin_cases k
  · exact col 1
  · exact col 2
  · exact mul_zero _
  · exact mul_zero _

open PinPlusSymbol SurfaceComparison Matrix
open scoped Matrix.Norms.Elementwise

theorem frame_injective {x : S2} (F : Frame x) : Function.Injective (ambientFrame F) := by
  intro u v he
  have hc (k : Fin 3) : columnSum F u k = columnSum F v k := by
    fin_cases k
    · simpa [ambientFrame, SurfaceNormal.normal] using congrArg Prod.fst he
    · simpa [ambientFrame, SurfaceNormal.normal] using congrArg (fun z ↦ z.2 0) he
    · simpa [ambientFrame, SurfaceNormal.normal] using congrArg (fun z ↦ z.2 1) he
  have hg : F.basis *ᵥ ![0, u 0, u 1] = F.basis *ᵥ ![0, v 0, v 1] := by
    funext k
    simpa [columnSum, mulVec, dotProduct, Fin.sum_univ_three] using hc k
  have h := congrArg (fun z ↦ F.basisᵀ *ᵥ z) hg
  simp only [mulVec_mulVec, F.orthogonal, one_mulVec] at h
  ext i
  fin_cases i
  · exact congrFun h 1
  · exact congrFun h 2
  · simpa [ambientFrame, SurfaceNormal.normal] using congrArg (fun z ↦ z.2 2) he
  · simpa [ambientFrame, SurfaceNormal.normal] using congrArg (fun z ↦ z.2 3) he

/-- Continuous Pin transitions on overlaps, with the determinant sign for the change of sheet. -/
structure FrameFamily (U : S2 → S2 → RP2 → Pos) : Prop where
  continuous : ∀ i j, Continuous (fun p : ↥(region i ∩ region j) ↦ U i j p)
  mul : ∀ i j k p, p ∈ region i → p ∈ region j → p ∈ region k →
    U i j p * U j k p = U i k p
  transport : ∀ i j p (hi : p ∈ region i) (hj : p ∈ region j) (v : E),
    (charts i j p).det • ambientFrame (northFrame (sheet j p) (sheet_info hj).2.2) v =
    ambientFrame (northFrame (sheet i p) (sheet_info hi).2.2) (projection (U i j p) v)

/-- The spinor matrix carries chart i to chart j, reversing the frame transition. -/
def readFrames (U : S2 → S2 → RP2 → Pos) (i j : S2) (p : RP2) : Mat :=
  reprCl (reverse (U i j p).val)

theorem FrameFamily.family {U} (hu : FrameFamily U) : Family region charts (readFrames U) := by
  obtain ⟨B, hb, _⟩ := equatorial_real .positive
  have ha := (equatorial_family .positive).1
  intro i j
  constructor
  · have ht : Continuous (fun x : Pos ↦ reprCl (reverse x.val)) :=
      reprCl.toLinearMap.continuous_of_finiteDimensional.comp
        ((IsModuleTopology.continuous_of_linearMap (reverse (Q := Q))).comp continuous_subtype_val)
    exact ht.comp (hu.continuous i j)
  intro p hi hj
  obtain ⟨hx, hact⟩ := ambient_action ha hb hi hj
  have he : projection (U i j p) = projection (inverseWord _ hx) :=
    LinearIsometryEquiv.ext fun v ↦
      frame_injective _ ((hu.transport i j p hi hj v).symm.trans (hact v))
  have h : Over (charts i j p) (reprCl (B i j p)) := by
    rw [hb i j p hi hj]
    exact (ha i j).2 p hi hj
  unfold readFrames
  rcases (projection_sign _ _).mp he with h' | h'
  · change (U i j p).val = reverse (B i j p) at h'
    rwa [h', reverse_reverse]
  · change (U i j p).val = -reverse (B i j p) at h'
    rw [h', map_neg, reverse_reverse, map_neg]
    simpa using h.signed (s := (-1 : ℂ)) (.inr rfl)

theorem FrameFamily.composes {U} (hu : FrameFamily U) : Composes region (readFrames U) := by
  intro i j k p hi hj hk
  rw [readFrames, readFrames, readFrames, ← map_mul, ← reverse.map_mul]
  exact congrArg (fun x : Pos ↦ reprCl (reverse x.val)) (hu.mul i j k p hi hj hk)

theorem classify_frames {U} (hu : FrameFamily U) : ∃! l, LowestMatch (readFrames U) l := by
  simp_rw [lowestMatch_iff]
  exact classify_chart_signs hu.family hu.composes

/-- Realize a composing matrix family by real frame transitions on all overlaps. -/
theorem lift_to_frames {A} (ha : Family region charts A) (hc : Composes region A) :
    ∃ U, FrameFamily U ∧ ∀ i j p, p ∈ region i → p ∈ region j → readFrames U i j p = A i j p := by
  classical
  obtain ⟨B, hb, hcont, hpos, hm, _⟩ := real_cocycle ha hc
  let U (i j p) : Pos :=
    if h : p ∈ region i ∩ region j then inverseWord _ (hpos i j p h.1 h.2) else 1
  have he (i j p) (hi : p ∈ region i) (hj : p ∈ region j) :
      U i j p = inverseWord _ (hpos i j p hi hj) := by
    unfold U
    rw [dif_pos (show p ∈ region i ∩ region j from ⟨hi, hj⟩)]
  refine ⟨U, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    apply continuous_induced_rng.mpr
    have hrev : Continuous (reverse (Q := Q)) :=
      IsModuleTopology.continuous_of_linearMap _
    apply (hrev.comp (hcont i j)).congr
    intro p
    exact (congrArg Subtype.val (he i j p p.property.1 p.property.2)).symm
  · intro i j k p hi hj hk
    rw [he i j p hi hj, he j k p hj hk, he i k p hi hk, ← inverseWord_mul]
    exact Subtype.ext (congrArg reverse (hm i j k p hi hj hk))
  · intro i j p hi hj v
    obtain ⟨_, h⟩ := ambient_action ha hb hi hj
    rw [he i j p hi hj]
    exact h v
  · intro i j p hi hj
    rw [readFrames, he i j p hi hj]
    change reprCl (reverse (reverse (B i j p))) = _
    rw [reverse_reverse, hb i j p hi hj]

theorem both_frame_signs (l : Deck.Sign) :
    ∃ U, FrameFamily U ∧ LowestMatch (readFrames U) l := by
  obtain ⟨U, hu, h⟩ := lift_to_frames (equatorial_family l).1 (equatorial_family l).2
  refine ⟨U, hu, lowestMatch_iff.mpr ⟨fun _ _ ↦ 1, ⟨fun _ ↦ continuousOn_const,
    fun _ _ _ ↦ .inl rfl⟩, ?_⟩⟩
  intro i j p hi hj
  simpa only [inSigns, mul_one, one_smul] using h i j p hi hj

open SurfacePinReturn PinPlusSpinorTower Brown Brown.Z4Quadratic SurfaceAdapted

variable {U : S2 → S2 → RP2 → Pos} {s t : S2 → RP2 → ℂ} {l : Deck.Sign}

theorem normalized_match (hu : FrameFamily U) (hl : LowestMatch (readFrames U) l)
    (hs : ChartSigns s) (he : SameSheet (inSigns s (readFrames U))) :
    MatchesLift (inSigns s (readFrames U)) l := by
  obtain ⟨k, hk, _⟩ := classify_same_sheet_lifts (inSigns_family hu.family hs)
    (inSigns_composes hu.composes hs) he
  obtain ⟨_, _, uniq⟩ := classify_frames hu
  have e := (uniq k (lowestMatch_iff.mpr ⟨s, hs, hk⟩)).trans (uniq l hl).symm
  exact e ▸ hk

theorem product_independent (hu : FrameFamily U)
    (hs : ChartSigns s) (he : SameSheet (inSigns s (readFrames U)))
    (ht : ChartSigns t) (hf : SameSheet (inSigns t (readFrames U)))
    {i j p} (hi : p ∈ region i) (hj : p ∈ region j) :
    s j p * s i p = t j p * t i p := by
  obtain ⟨l, hl, _⟩ := classify_frames hu
  apply ((hu.family i j).2 p hi hj).cancel
  exact (normalized_match hu hl hs he i j p hi hj).trans
    (normalized_match hu hl ht hf i j p hi hj).symm

/-- At the equatorial midpoint the normalized return is the signed negative triple product. -/
theorem axis_zero (hu : FrameFamily U) (hl : LowestMatch (readFrames U) l)
    (hs : ChartSigns s) (he : SameSheet (inSigns s (readFrames U))) :
    let x := SurfaceMeridian.curve (Real.pi / 2)
    let p := (Quotient.mk'' x : RP2)
    ∀ v : Spinor, inSigns s (readFrames U) x (-x) p *ᵥ v =
      (l.firstSign : ℂ) • ((-triple) *ᵥ v) := by
  intro x p v
  obtain ⟨hp, h⟩ := meridian_overlap l
  rw [normalized_match hu hl hs he x (-x) p hp.1 hp.2, h, returned_zero]

/-- Every same-sheet normalization gives the same oriented rank-one closing test. -/
theorem intrinsic_closing (hu : FrameFamily U) :
    ∃! l, LowestMatch (readFrames U) l ∧
      ∀ s, ChartSigns s → SameSheet (inSigns s (readFrames U)) →
      ∀ i j p, p ∈ region i ∩ region j → sheet j p = -sheet i p →
      ∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 →
      ∀ (V W : Matˣ) (Q : Z4Quadratic (Fin 1)),
      ((↑W * readFrames U i j p * ↑V⁻¹) *
        (↑V * ((s i p * s j p) • turn (transverseReference (sheet i p) R)
          ((Q.q testVector).val * Real.pi)) * ↑W⁻¹) = -1 ↔
          Q = if R.det = 1 then candidate l else neg (candidate l)) := by
  obtain ⟨l, hl, huniq⟩ := classify_frames hu
  refine ⟨l, ⟨hl, ?_⟩, fun k hk ↦ huniq k hk.1⟩
  intro s hs he i j p hp ho R hR V W Q
  exact closing_in_chart_signs (normalized_match hu hl hs he) hp ho R hR V W Q (rank_one_polar Q)

/-- The normalizing sign product uses only same-sheet entries. The comparison matrices
may be arbitrary on the opposite sheet, even when they fail the cocycle law. -/
theorem fixed_before_crossing (hu : FrameFamily U)
    {i j p} (hi : p ∈ region i) (hj : p ∈ region j) :
    ∃! z : ℂ, ∀ A : S2 → S2 → RP2 → Mat,
      (∀ a b q, q ∈ region a → q ∈ region b → sheet a q = sheet b q →
        A a b q = readFrames U a b q) →
      ∀ t, ChartSigns t → SameSheet (inSigns t A) → t j p * t i p = z := by
  obtain ⟨s, hs, he⟩ := normalize_sameSheet hu.family hu.composes
  refine ⟨s j p * s i p, ?_, fun z hz ↦
    (hz (readFrames U) (fun _ _ _ _ _ _ ↦ rfl) s hs he).symm⟩
  intro A h t ht hf
  apply product_independent hu ht _ hs he hi hj
  intro a b q ha hb hab
  rw [inSigns, ← h a b q ha hb hab]
  exact hf a b q ha hb hab

end
end SKEFTHawking.AmbientPin
