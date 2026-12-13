import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Shrinking a tube around a compact core

A local homeomorphism along the zero section that separates its points is injective
on a uniform tube. Radial compression then gives an open embedding on the whole
product with the same core. This topological step requires local charts along the
core and leaves the construction of those charts to the geometric application.
-/

namespace SKEFTHawking.PinPlusTube

open Set Topology

/-- Around a compact set on which the map is injective, choose a single open
neighbourhood where both injectivity and the local charts hold. -/
private theorem exists_injective_neighbourhood {X M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [T2Space M] {F : X → M} {s : Set X} (hs : IsCompact s)
    (hi : InjOn F s) (hl : IsLocalHomeomorphOn F s) :
    ∃ U, IsOpen U ∧ s ⊆ U ∧ InjOn F U ∧ IsLocalHomeomorphOn F U := by
  have hnear (x : X) (hx : x ∈ s) : ∃ u ∈ 𝓝 x, InjOn F u := by
    obtain ⟨e, he, hF⟩ := hl x hx
    exact ⟨e.source, e.open_source.mem_nhds he, hF.symm ▸ e.injOn⟩
  obtain ⟨U, hU, hsU, hiU⟩ :=
    hi.exists_isOpen_superset hs (fun _ hx ↦ hl.continuousAt hx) hnear
  let L := {x | ∃ e : OpenPartialHomeomorph X M, x ∈ e.source ∧ F = e}
  have hL : IsOpen L := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨e, he, hF⟩
    exact Filter.mem_of_superset (e.open_source.mem_nhds he) fun _ hy ↦ ⟨e, hy, hF⟩
  exact ⟨U ∩ L, hU.inter hL, fun x hx ↦ ⟨hsU hx, hl x hx⟩,
    hiU.mono inter_subset_left, fun _ hx ↦ hx.2⟩

/-- A uniform positive radius gives an open embedding after radial compression
of each fibre. The compressed map agrees pointwise with the original zero section. -/
theorem exists_openEmbedding_tube {K V M : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M] [T2Space M]
    (F : K × V → M) (hinj : Function.Injective (fun x ↦ F (x, 0)))
    (hloc : IsLocalHomeomorphOn F (range fun x : K ↦ (x, (0 : V)))) :
    ∃ r : ℝ, 0 < r ∧
      IsOpenEmbedding (fun z : K × V ↦ F (z.1, OpenPartialHomeomorph.univBall (0 : V) r z.2)) ∧
      ∀ x : K, F (x, OpenPartialHomeomorph.univBall (0 : V) r (0 : V)) = F (x, 0) := by
  have hi : InjOn F (range fun x : K ↦ (x, (0 : V))) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    exact congrArg (fun x : K ↦ (x, (0 : V))) (hinj h)
  obtain ⟨U, hU, hsU, hiU, hlU⟩ := exists_injective_neighbourhood
    (isCompact_range (continuous_id.prodMk continuous_const)) hi hloc
  have hcore : (univ : Set K) ×ˢ ({0} : Set V) ⊆ U := by
    rintro ⟨x, v⟩ ⟨_, hv⟩
    exact hsU ⟨x, Prod.ext rfl (Eq.symm (show v = 0 from hv))⟩
  obtain ⟨A, B, _, hB, hA, h0, hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU hcore
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h0 (mem_singleton 0)))
  let b := OpenPartialHomeomorph.univBall (0 : V) r
  let g : K × V → K × V := Prod.map id b
  have hg : IsOpenEmbedding g :=
    IsOpenEmbedding.id.prodMap (b.to_isOpenEmbedding (by simp [b]))
  have hmaps : MapsTo g univ U := by
    intro z _
    refine hAB ⟨hA (mem_univ z.1), hball ?_⟩
    rw [← OpenPartialHomeomorph.univBall_target (0 : V) hr]
    exact b.map_source (by simp [b])
  have hcomp : IsLocalHomeomorph (F ∘ g) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hlU.comp hg.isLocalHomeomorph.isLocalHomeomorphOn hmaps)
  exact ⟨r, hr, hcomp.isOpenEmbedding_of_injective
    (injOn_univ.mp (hiU.comp hg.injective.injOn hmaps)), fun x ↦ by simp⟩

end SKEFTHawking.PinPlusTube
