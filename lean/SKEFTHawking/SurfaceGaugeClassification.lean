import SKEFTHawking.RP2CohomologyLadder
import SKEFTHawking.SurfaceOrientedReference
import SKEFTHawking.SurfaceSectionReadout
import SKEFTHawking.SignCoverSection
import SKEFTHawking.SurfaceSheetCocycle
import SKEFTHawking.SurfaceGaugeUniqueness

/-!
# Equatorial lifts up to continuous changes of sign

Restrict a composing family to the overlaps where the chosen representatives
agree. Those comparison signs live on the sphere minus the excluded pole.
Split them on its stereographic plane, then pull the section back along the
individual chart representatives. The resulting family obeys the same-sheet
convention. No continuity of the chart index is assumed.
-/

namespace SKEFTHawking.SurfaceNormalOrientation
open SurfacePinReturn SurfaceComparison SurfaceDoubleLift ADW.FiniteGrassmannCoframe Matrix
open RP2PointSet PinPlusSymbol RP2Manifold PinPlusSpinorTower
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

/-- A change of sign in each chart, continuous on its own domain. -/
def ChartSigns (s : S2 → RP2 → ℂ) : Prop :=
  (∀ i, ContinuousOn (s i) (region i)) ∧
  ∀ i p, p ∈ region i → s i p = 1 ∨ s i p = -1

private theorem ChartSigns.square {s : S2 → RP2 → ℂ} (hs : ChartSigns s)
    {i : S2} {p : RP2} (hi : p ∈ region i) : s i p * s i p = 1 := by
  rcases hs.2 i p hi with h|h <;> simp [h]

/-- With signs the coordinate change on the source is its own inverse. -/
def inSigns (s : S2 → RP2 → ℂ) (A : S2 → S2 → RP2 → Mat) (i j : S2) (p : RP2) :=
  (s j p * s i p) • A i j p

variable {A : S2 → S2 → RP2 → Mat} {s : S2 → RP2 → ℂ}

theorem inSigns_family (ha : Family region charts A) (hs : ChartSigns s) :
    Family region charts (inSigns s A) := by
  intro i j
  constructor
  · have h : ContinuousOn (fun p ↦ s j p * s i p) (region i ∩ region j) :=
      ((hs.1 j).mono Set.inter_subset_right).mul ((hs.1 i).mono Set.inter_subset_left)
    exact (continuousOn_iff_continuous_restrict.mp h).smul (ha i j).1
  · intro p hi hj
    apply ((ha i j).2 p hi hj).signed
    rcases hs.2 i p hi with h|h <;> rcases hs.2 j p hj with k|k <;> simp [h,k]

theorem inSigns_composes (hc : Composes region A) (hs : ChartSigns s) :
    Composes region (inSigns s A) := by
  intro i j k p hi hj hk
  have h : s k p * s j p * (s j p * s i p) = s k p * s i p := by
    rw [mul_assoc, ← mul_assoc (s j p), hs.square hj, one_mul]
  unfold inSigns
  rw [smul_mul_assoc, mul_smul_comm, hc i j k p hi hj hk, smul_smul, h]

/-- A sign witness compares matrices only on genuine chart intersections. -/
def SignMatch (A : S2 → S2 → RP2 → Mat) (l : Deck.Sign) : Prop :=
  ∃ s, ChartSigns s ∧ MatchesLift (inSigns s A) l

theorem SignMatch.scalar {l : Deck.Sign} (h : SignMatch A l) : ScalarMatch A l := by
  obtain ⟨s, hs, hl⟩ := h
  refine ⟨s, hs.1, ?_, ?_⟩
  · intro i p hi
    rcases hs.2 i p hi with e|e <;> simp [e]
  · intro i j p hi hj
    rw [← hl i j p hi hj, inSigns, smul_smul, mul_left_comm, hs.square hi, mul_one]

/-- Return the section to each projective chart along its chosen representative. -/
private def representative (i : S2) (p : region i) : NorthChart :=
  ⟨sheet i p.val, (sheet_info p.property).2.2⟩

private theorem representative_mem (i : S2) (p : region i) :
    representative i p ∈ northPatch i := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hp
  change sheet i (Quotient.mk'' x) ∈ hemi i
  rwa [sheet_mk _ hx]

private def back (u : S2 → NorthChart → ℂ) (i : S2) (p : RP2) : ℂ := by
  classical
  exact if h : p ∈ region i then u i (representative i ⟨p,h⟩) else 1

private theorem back_eq (u : S2 → NorthChart → ℂ) {i : S2} {p : RP2} (hi : p ∈ region i) :
    back u i p = u i (representative i ⟨p,hi⟩) := by simp [back, hi]

private theorem back_chartSigns {u : S2 → NorthChart → ℂ}
    (hu : ∀ i, ContinuousOn (u i) (northPatch i))
    (hs : ∀ i x, x ∈ northPatch i → u i x = 1 ∨ u i x = -1) :
    ChartSigns (back u) := by
  constructor
  · intro i
    have h : Continuous (representative i) :=
      (continuousOn_iff_continuous_restrict.mp (sheet_cont i)).subtype_mk _
    apply continuousOn_iff_continuous_restrict.mpr
    exact ((hu i).comp_continuous h (representative_mem i)).congr
      (fun p ↦ (back_eq u p.property).symm)
  · intro i p hi
    rw [back_eq u hi]
    exact hs _ _ (representative_mem i _)

private theorem back_sameSheet {u : S2 → NorthChart → ℂ}
    (ha : Family region charts A)
    (hs : ChartSigns (back u))
    (hm : ∀ i j x, x ∈ northPatch i → x ∈ northPatch j →
      u j x = sheetSign A i j x * u i x) : SameSheet (inSigns (back u) A) := by
  intro i j p hi hj he
  let x := representative i ⟨p,hi⟩
  have hi' : x ∈ northPatch i := representative_mem _ _
  have e : representative j ⟨p,hj⟩ = x := Subtype.ext he.symm
  have hj' : x ∈ northPatch j := e ▸ representative_mem j ⟨p,hj⟩
  have hq : (Quotient.mk'' x.val : RP2) = p := (sheet_info hi).2.1
  have hA := sheetSign_smul ha hi' hj'
  rw [hq] at hA
  have heq : back u j p = sheetSign A i j x * back u i p := by
    rw [back_eq u hj, back_eq u hi, e]
    exact hm i j x hi' hj'
  rw [inSigns, hA, smul_smul, mul_assoc, mul_comm (back u i p), ← heq, hs.square hj, one_smul]

/-- Normalize equal representatives without assuming that the original charts
chose compatible signs. -/
theorem normalize_sameSheet (ha : Family region charts A) (hc : Composes region A) :
    ∃ s, ChartSigns s ∧ SameSheet (inSigns s A) := by
  letI : SimplyConnectedSpace NorthChart := northHomeo.toHomotopyEquiv.simplyConnectedSpace
  letI : LocallyPathConnectedSpace NorthChart := northHomeo.isOpenEmbedding.locallyPathConnectedSpace
  obtain ⟨u, hu, hs, hm⟩ := sign_section northPatch northPatch_isOpen northPatch_cover
    (sheetSign A) (sheetSign_continuousOn ha)
    (fun _ _ _ hi hj ↦ sheetSign_eq_one_or_neg_one ha hi hj)
    (fun _ _ _ _ hi hj hk ↦ sheetSign_mul ha hc hi hj hk)
  have hb := back_chartSigns hu hs
  exact ⟨back u, hb, back_sameSheet ha hb hm⟩

/-- Every continuous normalized lift family with exact composition on this
atlas comes from precisely one deck sign up to continuous chart signs. -/
theorem classify_chart_signs (ha : Family region charts A) (hc : Composes region A) :
    ∃! l, SignMatch A l := by
  obtain ⟨s,hs,he⟩ := normalize_sameSheet ha hc
  obtain ⟨l,hl,_⟩ := classify_same_sheet_lifts (inSigns_family ha hs) (inSigns_composes hc hs) he
  have h : SignMatch A l := ⟨s,hs,hl⟩
  exact ⟨l, h, fun _ hk ↦ scalarMatch_unique hk.scalar h.scalar⟩

/-- An overlap test using only the lowest eigenspace of the actual signed tower.
The same signs must work for every point and every field on the atlas. -/
def LowestMatch (A : S2 → S2 → RP2 → Mat) (l : Deck.Sign) : Prop :=
  ∃ s, ChartSigns s ∧
    ∀ i j p (hi : p ∈ region i) (hj : p ∈ region j),
    ∀ f : Deck.Signed l, (Deck.dirac f).val = ((l.firstSign : ℂ) * 2) • f.val →
      A i j p *ᵥ (s i p • movingSection f hi) = s j p • movingSection f hj

theorem lowestMatch_iff {l : Deck.Sign} : LowestMatch A l ↔ SignMatch A l := by
  constructor
  · rintro ⟨s,hs,h⟩
    refine ⟨s,hs,?_⟩
    intro i j p hi hj
    apply Matrix.mulVec_injective
    apply transitions_detected_on_lowest l hi hj
    intro f hf
    have e := congrArg (fun v : Spinor ↦ s j p • v) (h i j p hi hj f hf)
    simpa only [inSigns, smul_mulVec, mulVec_smul, smul_smul, hs.square hj, one_smul] using e
  · rintro ⟨s,hs,h⟩
    refine ⟨s,hs,?_⟩
    intro i j p hi hj f _
    rw [movingSection_change f hi hj, ← h i j p hi hj, inSigns, smul_mulVec,
      mulVec_smul, smul_smul, ← mul_assoc, hs.square hj, one_mul]

theorem ScalarMatch.frameFixed {l : Deck.Sign} (h : ScalarMatch A l) : FrameFixedMatch A l := by
  obtain ⟨s,hs,hn,he⟩ := h
  refine ⟨fun i p ↦ s i p • (1 : Mat), fun i ↦ (hs i).smul continuousOn_const, ?_, ?_, ?_⟩
  · intro i p hi hz
    apply hn i p hi
    simpa using congrArg (fun M : Mat ↦ M 0 0) hz
  · intro i p _ a
    show _ * gamma a = gamma a * _
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  · intro i j p hi hj
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, he i j p hi hj]

/-- Enlarging the comparison to arbitrary nowhere-zero commuting matrices
does not change which signed lowest eigenspace is detected. -/
theorem frameFixed_iff_lowest (ha : Family region charts A) (hc : Composes region A)
    (l : Deck.Sign) : FrameFixedMatch A l ↔ LowestMatch A l := by
  rw [lowestMatch_iff]
  constructor
  · intro h
    obtain ⟨k,hk,_⟩ := classify_chart_signs ha hc
    rwa [frameFixedMatch_unique h hk.scalar.frameFixed]
  · exact fun h ↦ h.scalar.frameFixed

private theorem ChartSigns.constant_near (hs : ChartSigns s) {i : S2} {p : RP2}
    (hi : p ∈ region i) : ∀ᶠ q in 𝓝 p, s i q = s i p := by
  have hc := (hs.1 i).continuousAt ((region_open i).mem_nhds hi)
  have hn : s i p ≠ -s i p := by
    rcases hs.2 i p hi with h|h <;> rw [h] <;> norm_num
  filter_upwards [(region_open i).eventually_mem hi,
    hc.preimage_mem_nhds (isOpen_ne.mem_nhds hn)] with q hq he
  change s i q ≠ -s i p at he
  exact (eq_or_eq_neg_of_sq_eq_sq (s i q) (s i p) (by rw [sq, sq, hs.square hq, hs.square hi])).resolve_right he

/-- Continuity and exact gluing already force analytic overlap matrices
in these chart coordinates. -/
theorem SignMatch.analytic {l : Deck.Sign} (h : SignMatch A l) (i j : S2) {u : E2}
    (hu : u ∈ (rp2Chart i).target)
    (hp : (rp2Chart i).symm u ∈ region i ∩ region j) :
    ContDiffAt ℝ ⊤ (fun v ↦ A i j ((rp2Chart i).symm v)) u := by
  obtain ⟨s, hs, hl⟩ := h
  let p := (rp2Chart i).symm u
  have hc := (rp2Chart i).symm.continuousAt hu
  apply ((contDiffAt_const (c := s j p * s i p)).smul
    (lifts_analytic l i j hu hp)).congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (((region_open i).inter (region_open j)).mem_nhds hp),
    hc.preimage_mem_nhds (hs.constant_near hp.1),
    hc.preimage_mem_nhds (hs.constant_near hp.2)] with v hv hi hj
  let q := (rp2Chart i).symm v
  change q ∈ region i ∩ region j at hv
  change s i q = s i p at hi
  change s j q = s j p at hj
  change A i j q = (s j p * s i p) • lifts l i j q
  rw [← hl _ _ _ hv.1 hv.2, inSigns, hi, hj, smul_smul, mul_mul_mul_comm,
    hs.square hp.2, hs.square hp.1, one_mul, one_smul]

/-- Two chart sign choices recovering standard lifts differ by just one
overall sign, including on charts with different chosen representatives. -/
theorem chart_signs_rigidity {t : S2 → RP2 → ℂ} {l k : Deck.Sign}
    (ha : Family region charts A) (hs : ChartSigns s) (ht : ChartSigns t)
    (hl : MatchesLift (inSigns s A) l) (hk : MatchesLift (inSigns t A) k) :
    ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ ∀ i p, p ∈ region i → t i p = z * s i p := by
  have e := scalarMatch_unique (SignMatch.scalar (A := A) (l := l) ⟨s,hs,hl⟩)
    (SignMatch.scalar (A := A) (l := k) ⟨t,ht,hk⟩)
  subst k
  choose a ha' using region_cover
  let f : RP2 → ℂ := fun p ↦ t (a p) p * s (a p) p
  have hf (i p) (hi : p ∈ region i) : f p = t i p * s i p := by
    have h : s (a p) p * s i p = t (a p) p * t i p :=
      ((ha i (a p)).2 p hi (ha' p)).cancel
        ((hl _ _ _ hi (ha' p)).trans (hk _ _ _ hi (ha' p)).symm)
    calc
      f p = t (a p) p * (s (a p) p * s i p) * s i p := by
        rw [mul_assoc, mul_assoc, hs.square hi, mul_one]
      _ = t i p * s i p := by rw [h, ← mul_assoc, ht.square (ha' p), one_mul]
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).2
    intro p
    filter_upwards [(region_open (a p)).eventually_mem (ha' p),
      hs.constant_near (ha' p), ht.constant_near (ha' p)] with q hq h₁ h₂
    rw [hf (a p) q hq, h₁, h₂]
  obtain ⟨p₀⟩ := PathConnectedSpace.nonempty (X := RP2)
  refine ⟨f p₀, ?_, ?_⟩
  · rcases hs.2 _ _ (ha' p₀) with h|h <;> rcases ht.2 _ _ (ha' p₀) with g|g <;>
      simp [f,h,g]
  · intro i p hi
    rw [hloc.apply_eq_of_preconnectedSpace p₀ p, hf i p hi, mul_assoc, hs.square hi, mul_one]

open Brown Brown.Z4Quadratic

/-- Use the original family for the outward change and transport the closing
test back in the same chart signs. Its result depends only on the recovered
deck sign and transverse orientation. -/
theorem closing_in_chart_signs {l : Deck.Sign} (hl : MatchesLift (inSigns s A) l)
    {i j : S2} {p : RP2} (hp : p ∈ region i ∩ region j) (hop : sheet j p = -sheet i p)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R * Rᵀ = 1) (U V : Matˣ)
    (Q : Z4Quadratic (Fin 1)) (hQ : Q.B = (stdQuadratic 1).B) :
    (↑V * A i j p * ↑U⁻¹) *
      (↑U * ((s i p * s j p) • turn (transverseReference (sheet i p) R)
        ((Q.q testVector).val * Real.pi)) * ↑V⁻¹) = -1 ↔
      Q = if R.det = 1 then candidate l else neg (candidate l) := by
  have h := transverse_overlap_selects l hp hop R hR U V Q hQ
  rw [closing_invariant, ← hl _ _ _ hp.1 hp.2, inSigns, smul_mul_assoc] at h
  rwa [closing_invariant, mul_smul_comm, mul_comm (s i p)]

end
end SKEFTHawking.SurfaceNormalOrientation
