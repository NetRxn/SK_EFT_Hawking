import SKEFTHawking.PinPlusRimDisk
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Local coordinates at a regular attaching level

The implicit function theorem straightens a defining function in a four-dimensional
chart. Radial compression preserves the sign of the normal coordinate, so the full
parameter space can be used in the topological rim construction.

For the spherical attachment, the spatial map must extend locally across the rim.
An invertible strict derivative of a coordinate extension supplies this via the inverse
function theorem. Compactness excludes extra hits from the rest of the attachment.
This constructs a boundary chart on the quotient. Smooth compatibility of charts and
the geometric input for a particular surgery remain separate obligations.
-/

namespace SKEFTHawking.PinPlusRimChart
open Set Topology Metric Filter DiskChartGeneric
noncomputable section

/-- Three tangential coordinates and one signed normal coordinate on the attaching face. -/
abbrev RimSpace := Tangent × ℝ

/-- The ordinary four-dimensional model of the sphere charts. -/
abbrev RimModel := EuclideanSpace ℝ (Fin 4)

private theorem ball_sign (z : RimSpace) {r : ℝ} (hr : 0 < r) :
    0 ≤ (OpenPartialHomeomorph.univBall (0 : RimSpace) r z).2 ↔ 0 ≤ z.2 := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hr]
  change 0 ≤ (r • ((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z) + (0 : RimSpace)).2 ↔ _
  rw [add_zero, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
    mul_nonneg_iff_of_pos_left hr, mul_nonneg_iff_of_pos_left (by positivity)]

private theorem compress_rim {X : Type} [TopologicalSpace X] {U : Set X}
    (c : OpenPartialHomeomorph RimSpace X) (hc : 0 ∈ c.source)
    {P : X → Prop} (hP : ∀ᶠ z in 𝓝 (0 : RimSpace), P (c z))
    (hu : ∀ᶠ z in 𝓝 (0 : RimSpace), c z ∈ U ↔ 0 ≤ z.2) :
    ∃ s : RimSpace → X, IsOpenEmbedding s ∧ s 0 = c 0 ∧ (∀ z, P (s z)) ∧
      s ⁻¹' U = {z | 0 ≤ z.2} := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (inter_mem (c.open_source.mem_nhds hc) (hP.and hu))
  let b := OpenPartialHomeomorph.univBall (0 : RimSpace) r
  have hb (z : RimSpace) : b z ∈ ball (0 : RimSpace) r := by
    rw [← OpenPartialHomeomorph.univBall_target (0 : RimSpace) hr]
    exact b.map_source (by simp [b])
  refine ⟨b.trans c, (b.trans c).to_isOpenEmbedding ?_, ?_, fun z ↦ (hball (hb z)).2.1, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact eq_univ_of_forall fun z ↦ ⟨by simp [b], (hball (hb z)).1⟩
  · simp [b]
  · ext z
    exact (hball (hb z)).2.2.trans (ball_sign z hr)

private theorem ker_dim {L : RimModel →L[ℝ] ℝ} (hL : L.range = ⊤) :
    Module.finrank ℝ Tangent = Module.finrank ℝ L.ker := by
  have h := L.toLinearMap.finrank_range_add_finrank_ker
  rw [hL, finrank_top] at h
  simp only [RimModel, Tangent, finrank_euclideanSpace_fin, Module.finrank_self] at h ⊢
  omega

/-- A regular scalar level in an ordinary four-dimensional chart provides a centred open
embedding with the prescribed half-space pullback. The entire image may be kept inside
any prescribed neighbourhood condition `P`. -/
theorem regular_boundary_coordinates {X : Type} [TopologicalSpace X] {U : Set X}
    (c : OpenPartialHomeomorph X RimModel) {p : X} (hp : p ∈ c.source)
    (f : RimModel → ℝ) (hf0 : f (c p) = 0)
    {L : RimModel →L[ℝ] ℝ} (hf : HasStrictFDerivAt f L (c p)) (hL : L.range = ⊤)
    {P : X → Prop} (hP : ∀ᶠ x in 𝓝 p, P x)
    (hU : ∀ᶠ x in 𝓝 p, x ∈ U ↔ 0 ≤ f (c x)) :
    ∃ s : RimSpace → X, IsOpenEmbedding s ∧ s 0 = p ∧ (∀ z, P (s z)) ∧
      s ⁻¹' U = {z | 0 ≤ z.2} := by
  let d := hf.implicitToOpenPartialHomeomorph f L hL
  let k : Tangent ≃L[ℝ] L.ker := ContinuousLinearEquiv.ofFinrankEq (ker_dim hL)
  let a := (Homeomorph.prodComm Tangent ℝ).trans
    ((Homeomorph.refl ℝ).prodCongr k.toHomeomorph)
  have ha : a 0 = d (c p) := by
    rw [show d (c p) = (f (c p), 0) from hf.implicitToOpenPartialHomeomorph_self hL, hf0]
    exact Prod.ext rfl (map_zero k)
  let e := c.trans d
  have he : p ∈ e.source := ⟨hp, hf.mem_implicitToOpenPartialHomeomorph_source hL⟩
  have he0 : a 0 = e p := ha
  let b := a.toOpenPartialHomeomorph.trans e.symm
  have hb : (0 : RimSpace) ∈ b.source :=
    ⟨mem_univ _, show a 0 ∈ e.target by rw [he0]; exact e.map_source he⟩
  have hb0 : b 0 = p := by
    change e.symm (a 0) = p
    rw [he0, e.left_inv he]
  have ht : Tendsto b (𝓝 0) (𝓝 p) := hb0 ▸ b.continuousAt hb
  have hu : ∀ᶠ z in 𝓝 (0 : RimSpace), b z ∈ U ↔ 0 ≤ z.2 := by
    filter_upwards [ht.eventually hU, b.open_source.mem_nhds hb] with z hz hzb
    have hez : f (c (b z)) = z.2 := congrArg Prod.fst (e.right_inv hzb.2)
    exact hz.trans (by rw [hez])
  exact hb0 ▸ compress_rim b hb (ht.eventually hP) hu

open SurgeryFoundation PinPlusTraceDiskSphereCycle

variable {M : Type} [TopologicalSpace M] [T2Space M]
variable {S : Set D5} {φ : S → M × Icc (0 : ℝ) 1}

/-- Near an attaching point the extension cannot hit a distant part of the attachment.
Compactness and injectivity make the spatial attaching map an embedding. -/
private theorem local_no_extra_hits
    (hS : IsClosed S) (hφ : Continuous φ) (hi : Function.Injective φ)
    (htop : ∀ a, (φ a).2.val = 1) (hb : S ⊆ Ssph)
    {p : NSphere 4} (hp : rimInclusion p ∈ S)
    (j : OpenPartialHomeomorph (NSphere 4) M) (hj : p ∈ j.source)
    (ha : ∀ᶠ q in 𝓝 p, ∀ h : rimInclusion q ∈ S, (φ ⟨_, h⟩).1 = j q) :
    ∀ᶠ q in 𝓝 p, j q ∈ range (Prod.fst ∘ φ) → rimInclusion q ∈ S := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let F := Prod.fst ∘ φ
  have hF : IsClosedEmbedding F :=
    hφ.fst.isClosedEmbedding fun x y h ↦
      hi (Prod.ext h (Subtype.ext ((htop x).trans (htop y).symm)))
  let a : S := ⟨rimInclusion p, hp⟩
  let g : S → NSphere 4 := fun x ↦ ⟨x.val.val, mem_sphere_zero_iff_norm.mpr (hb x.property)⟩
  have hg : Continuous g :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have ht : Tendsto g (𝓝 a) (𝓝 p) := hg.continuousAt
  have hn : {x | g x ∈ j.source ∧ F x = j (g x)} ∈ 𝓝 a := by
    filter_upwards [ht (j.open_source.mem_nhds hj), ht.eventually ha] with x hx h
    exact ⟨hx, h x.property⟩
  rw [hF.isEmbedding.isInducing.nhds_eq_comap, show F a = j p from ha.self_of_nhds hp] at hn
  obtain ⟨V, hV, hsub⟩ := Filter.mem_comap.mp hn
  filter_upwards [(j.continuousAt hj).preimage_mem_nhds hV, j.open_source.mem_nhds hj]
    with q hq hqj
  rintro ⟨x, hx⟩
  have hv : F x ∈ V := (show F x = j q from hx).symm ▸ (show j q ∈ V from hq)
  have he := hsub (show x ∈ F ⁻¹' V from hv)
  have heq : g x = q := j.injOn he.1 hqj (he.2.symm.trans hx)
  rw [← heq]
  exact x.property

/-- A defining function on the sphere and a local extension of the spatial attaching map
give a rim chart centred at the specified point. No straightening of either face or
separate control of the global image of the attachment is assumed. -/
theorem exists_rimData_of_regular_level [CompactSpace M]
    (hS : IsClosed S) (hφ : Continuous φ) (hi : Function.Injective φ)
    (htop : ∀ a, (φ a).2.val = 1) (hb : S ⊆ Ssph)
    (p : NSphere 4) (f : RimModel → ℝ) (hf0 : f (chartAt RimModel p p) = 0)
    {L : RimModel →L[ℝ] ℝ} (hf : HasStrictFDerivAt f L (chartAt RimModel p p))
    (hL : L.range = ⊤)
    (hU : ∀ᶠ q in 𝓝 p, rimInclusion q ∈ S ↔ 0 ≤ f (chartAt RimModel p q))
    (j : OpenPartialHomeomorph (NSphere 4) M) (hj : p ∈ j.source)
    (ha : ∀ᶠ q in 𝓝 p, ∀ h : rimInclusion q ∈ S, (φ ⟨_, h⟩).1 = j q) :
    ∃ d : RimData (ktHandleAttachment M D5 S hS φ hφ hi),
      d.disk (0, 0, ⟨0, mem_Ici.mpr le_rfl⟩) = rimInclusion p := by
  have hp : rimInclusion p ∈ S := hU.self_of_nhds.mpr hf0.ge
  have hn := local_no_extra_hits hS hφ hi htop hb hp j hj ha
  have hv := (eventually_mem_set.mpr (j.open_source.mem_nhds hj)).and (ha.and hn)
  obtain ⟨s, hs, hs0, hV, hd⟩ := regular_boundary_coordinates
    (U := rimInclusion ⁻¹' S) (chartAt RimModel p) (mem_chart_source _ p) f hf0 hf hL hv hU
  have he : IsOpenEmbedding (j ∘ s) := by
    let t : RimSpace → j.source := fun z ↦ ⟨s z, (hV z).1⟩
    exact j.isOpenEmbedding_restrict.comp
      (IsOpenEmbedding.of_comp t j.open_source.isOpenEmbedding_subtypeVal hs)
  have hc : (j ∘ s) ⁻¹' range (Prod.fst ∘ φ) = {z | 0 ≤ z.2} := by
    rw [← hd]
    ext z
    exact ⟨(hV z).2.2, fun h ↦ ⟨⟨_, h⟩, (hV z).2.1 h⟩⟩
  refine ⟨RimData.ofBoundaryCoordinates hS hφ hi htop hb (j ∘ s) s he hs hc hd
    (fun z ↦ (hV z).2.1), ?_⟩
  exact (diskFace_at_rim s (0, 0, ⟨0, mem_Ici.mpr le_rfl⟩) rfl).trans (congrArg rimInclusion hs0)

namespace RimData

variable {H : HandleAttachment} (d : RimData H)

/-- The rim chart with source in the glued carrier, ready to use as a local chart. -/
def ambientChart : OpenPartialHomeomorph H.carrier KTModel :=
  letI : Nonempty (Weld Tangent) := ⟨R (0, 0, ⟨0, mem_Ici.mpr le_rfl⟩)⟩
  d.embedding.toOpenPartialHomeomorph.symm.transHomeomorph traceChart

/-- The chart sees both free face and rim as boundary, and the positive attached ray as
interior. This statement uses the chart's own height only. -/
theorem ambientChart_handle (x : Half Tangent) :
    H.fromHandle (d.disk x) ∈ d.ambientChart.source ∧
    ((d.ambientChart (H.fromHandle (d.disk x))).2.val 0 = 0 ↔
      x.2.1 ≤ 0 ∧ x.2.2.val = 0) := by
  letI : Nonempty (Weld Tangent) := ⟨R x⟩
  let e := d.embedding.toOpenPartialHomeomorph
  have h : d.into (R x) ∈ e.target := e.map_source (mem_univ (R x))
  refine ⟨?_, ?_⟩
  · change d.into (R x) ∈ (e.symm.transHomeomorph traceChart).source
    exact h
  · change (traceChart (e.symm (d.into (R x)))).2.val 0 = 0 ↔ _
    rw [show e.symm (d.into (R x)) = R x from
      d.embedding.toOpenPartialHomeomorph_left_inv _]
    exact (trace_boundary x).2

end RimData

/-- Regular defining level and invertible spatial derivative suffice in ordinary charts.
The spatial extension need only represent the attaching map on the attached side of the
rim. The resulting boundary statement is local to this chart on the actual quotient. -/
theorem exists_regular_boundary_chart [CompactSpace M]
    (hS : IsClosed S) (hφ : Continuous φ) (hi : Function.Injective φ)
    (htop : ∀ a, (φ a).2.val = 1) (hb : S ⊆ Ssph)
    (p : NSphere 4) (f : RimModel → ℝ) (hf0 : f (chartAt RimModel p p) = 0)
    {L : RimModel →L[ℝ] ℝ} (hf : HasStrictFDerivAt f L (chartAt RimModel p p))
    (hL : L.range = ⊤)
    (hU : ∀ᶠ q in 𝓝 p, rimInclusion q ∈ S ↔ 0 ≤ f (chartAt RimModel p q))
    (m : OpenPartialHomeomorph M RimModel) (F : RimModel → RimModel)
    {A : RimModel ≃L[ℝ] RimModel}
    (hF : HasStrictFDerivAt F (A : RimModel →L[ℝ] RimModel) (chartAt RimModel p p))
    (ha : ∀ᶠ q in 𝓝 p, ∀ h : rimInclusion q ∈ S,
      (φ ⟨_, h⟩).1 ∈ m.source ∧ m (φ ⟨_, h⟩).1 = F (chartAt RimModel p q)) :
    let H := ktHandleAttachment M D5 S hS φ hφ hi
    ∃ c : OpenPartialHomeomorph H.carrier KTModel,
      H.fromHandle (rimInclusion p) ∈ c.source ∧
      (c (H.fromHandle (rimInclusion p))).2.val 0 = 0 := by
  let j := (chartAt RimModel p).trans ((hF.toOpenPartialHomeomorph F).trans m.symm)
  have hj : p ∈ j.source := by
    obtain ⟨hm, he⟩ := ha.self_of_nhds (hU.self_of_nhds.mpr hf0.ge)
    refine ⟨mem_chart_source _ p, hF.mem_toOpenPartialHomeomorph_source, ?_⟩
    change F (chartAt RimModel p p) ∈ m.target
    rw [← he]
    exact m.map_source hm
  have hjφ : ∀ᶠ q in 𝓝 p, ∀ h : rimInclusion q ∈ S, (φ ⟨_, h⟩).1 = j q := by
    filter_upwards [ha] with q hq
    intro h
    obtain ⟨hm, he⟩ := hq h
    change _ = m.symm (F (chartAt RimModel p q))
    rw [← he, m.left_inv hm]
  obtain ⟨d, hd⟩ :=
    exists_rimData_of_regular_level hS hφ hi htop hb p f hf0 hf hL hU j hj hjφ
  have h := d.ambientChart_handle (0, 0, ⟨0, mem_Ici.mpr le_rfl⟩)
  rw [hd] at h
  exact ⟨d.ambientChart, h.1, h.2.mpr ⟨le_rfl, rfl⟩⟩

end
end SKEFTHawking.PinPlusRimChart
