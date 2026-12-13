import SKEFTHawking.KTCompletenessProvider
import SKEFTHawking.PinPlusKTSurgeryTrace
import SKEFTHawking.PinPlusCircleDual
import SKEFTHawking.PinPlusRimTube
import SKEFTHawking.PinPlusTubeDerivative
import SKEFTHawking.PinPlusTubeShrink
import SKEFTHawking.PinPlusTraceDiskRelFundReduce
import SKEFTHawking.SingularLineMinusPoint

/-!
# Testing a surgery circle and attaching along its ambient extension

The Brown-zero calculation produces a nonzero target in the homology of the
carried surface. A proposed circle can be tested on finitely many covectors.
Given an injective representative and an ambient extension passing a local
four-column test along its core, the forward quotient has topological rim charts
by `Wide.chart_on_rim`. The selected H₁ class maps to zero in this quotient.
The hypotheses do not assert existence of a representative, a smooth framing,
a compatible smooth atlas on the quotient, or a rank-dropping tethered bordism.
-/

namespace SKEFTHawking.PinPlusCircleAttachment
open scoped Manifold
open Topology BordismTheory PinPlusCharPairData PinPlusCircleDual SingularHomologyMod2
open SingularFunctoriality SingularCohomologyMod2 SingularKroneckerBasisBridge SingularSphereAcyclic
open DiskChartGeneric PinPlusRimQuadratic PinPlusRimQuadratic.Wide SurgeryFoundation
open PinPlusTraceDiskSphereCycle PinPlusRimChart
noncomputable section

variable {k : WithTop ℕ∞} {s : SingularManifold PUnit k (𝓡 4)}
variable (σ : CharPairStrBundled (𝓡 4) s)

/-- Positive rank and Brown zero produce a nonzero surface class with zero
self-pairing against its defining covector, before choosing any circle. -/
theorem exists_isotropic_target (hb : σ.q.brown = 0) (hn : 0 < σ.n) :
    ∃ x : Fin σ.n → ZMod 2, x ≠ 0 ∧ σ.q.q x = 0 ∧ dualClass σ x ≠ 0 ∧
      kroneckerH 1 (σ.basis.symm x) (dualClass σ x) = 0 := by
  obtain ⟨x, hx, hq⟩ := KTCompletenessProvider.exists_isotropic_of_brown_zero σ.q hb
    (by rw [Fintype.card_fin]; exact hn)
  refine ⟨x, hx, hq, dualClass_ne_zero σ x hx, ?_⟩
  rw [kroneckerH_dualClass, σ.basis.apply_symm_apply, σ.q.B_self_eq_zero_of_q_eq_zero hq]

variable (γ : C(↑(Sph 1), ↑(TopCat.of σ.surf.M)))

/-- Push the unique nonzero mod-two circle class to the carried surface. -/
def circleImage : Homology (TopCat.of σ.surf.M) 1 :=
  Homology.map γ 1 (SingularLineMinusPoint.circleH1Equiv.symm 1)

/-- Test exactly the basis covectors, using the polar matrix on the right. -/
theorem circleImage_eq_iff (x : Fin σ.n → ZMod 2) :
    circleImage σ γ = dualClass σ x ↔
      ∀ i, kroneckerH 1 (σ.basis.symm (Pi.single i 1)) (circleImage σ γ) =
        σ.q.B (Pi.single i 1) x := by
  constructor
  · intro h i
    rw [h, kroneckerH_dualClass, σ.basis.apply_symm_apply]
  · intro h
    apply homologyCoords_injective σ.basis
    funext i
    rw [homologyCoords_apply, homologyCoords_apply, h, kroneckerH_dualClass,
      σ.basis.apply_symm_apply]

/-- The spatial projection of the actual attaching map on the zero section. -/
def attachedCore (tube : Domain → s.M) (he : IsOpenEmbedding tube) :
    C(↑(Sph 1), ↑(TopCat.of s.M)) where
  toFun u := (attach tube (tubeEquiv (u, ⟨0, by simp⟩))).1
  continuous_toFun := (attach_continuous tube he).fst.comp
    (tubeEquiv.continuous.comp (continuous_id.prodMk continuous_const))

theorem attachedCore_apply (tube : Domain → s.M) (he : IsOpenEmbedding tube) (u : Sph 1) :
    attachedCore tube he u = tube (u, 0) := by
  change tube (extend (tubeEquiv.symm (tubeEquiv (u, ⟨0, by simp⟩)))) = _
  rw [tubeEquiv.symm_apply_apply]
  rfl

/-- A local test on a proposed ambient extension gives an open tube with
the prescribed characteristic circle as its actual attaching core. -/
theorem exists_tube_of_columns [T2Space s.M] (hγ : Function.Injective γ)
    (F : Domain → s.M) (hcore : ∀ u : NSphere 1, F (u, 0) = σ.emb (γ u))
    (hcols : ∀ p ∈ Set.range (fun u : NSphere 1 ↦ (u, (0 : V 3))),
      ∃ (a : OpenPartialHomeomorph Domain (V 4)) (b : OpenPartialHomeomorph s.M (V 4)),
        p ∈ a.source ∧ (∀ᶠ z in 𝓝 p, F z ∈ b.source) ∧
        ContDiffAt ℝ 1 (b ∘ F ∘ a.symm) (a p) ∧
        LinearIndependent ℝ (fderiv ℝ (b ∘ F ∘ a.symm) (a p) ∘
          EuclideanSpace.basisFun (Fin 4) ℝ)) :
    ∃ (tube : Domain → s.M) (he : IsOpenEmbedding tube),
      ∀ u, attachedCore tube he u = σ.emb (γ u) := by
  have hi : Function.Injective (fun u : NSphere 1 ↦ F (u, 0)) := by
    rw [show (fun u : NSphere 1 ↦ F (u, 0)) = σ.emb ∘ γ from funext hcore]
    exact σ.embInj.comp hγ
  obtain ⟨r, _, he, h⟩ := PinPlusTube.exists_openEmbedding_tube F hi
    (PinPlusTube.isLocalHomeomorphOn_of_independent_columns hcols)
  refine ⟨_, he, fun u ↦ ?_⟩
  rw [attachedCore_apply]
  exact (h u).trans (hcore u)

/-- For a circle passing the basis tests, compute the pushed-forward class
on the attaching core. The ambient pushforward itself may vanish. -/
theorem attachedCore_class (x : Fin σ.n → ZMod 2)
    (htest : ∀ i, kroneckerH 1 (σ.basis.symm (Pi.single i 1)) (circleImage σ γ) =
      σ.q.B (Pi.single i 1) x)
    (tube : Domain → s.M) (he : IsOpenEmbedding tube)
    (hcore : ∀ u, attachedCore tube he u = σ.emb (γ u)) :
    Homology.map (attachedCore tube he) 1 (SingularLineMinusPoint.circleH1Equiv.symm 1) =
      Homology.map (⟨σ.emb, σ.embSmooth.continuous⟩ :
        C(↑(TopCat.of σ.surf.M), ↑(TopCat.of s.M))) 1 (dualClass σ x) := by
  let e : C(↑(TopCat.of σ.surf.M), ↑(TopCat.of s.M)) := ⟨σ.emb, σ.embSmooth.continuous⟩
  have h : attachedCore tube he = e.comp γ := ContinuousMap.ext hcore
  rw [h, Homology.map_comp, LinearMap.comp_apply, ← (circleImage_eq_iff σ γ x).mpr htest]
  rfl

open SingularHomotopyInvariance

variable [T2Space s.M] (tube : Domain → s.M) (he : IsOpenEmbedding tube)

/-- The forward topological attachment to the original carrier. -/
abbrev trace := ktHandleAttachment s.M D5 (side splitSign) (isClosed_side splitSign)
  (attach tube) (attach_continuous tube he) (attach_inj tube he)

/-- Cylinder homotopy from the incoming slice to the attaching slice. -/
def cylinder : C(↑(TopCat.of s.M) × unitInterval, ↑(TopCat.of (trace tube he).carrier)) :=
  ⟨_, (trace tube he).continuous_fromCyl⟩

/-- The attached circle at height one factors through the disk by the glue
equation. Sliding from height zero to height one kills its class in the trace. -/
theorem core_maps_to_zero (c : Homology (Sph 1) 1) :
    Homology.map (slice (cylinder tube he) 0) 1
      (Homology.map (attachedCore tube he) 1 c) = 0 := by
  let j : C(↑(TopCat.of D5), ↑(TopCat.of (trace tube he).carrier)) :=
    ⟨_, (trace tube he).continuous_fromHandle⟩
  let d : C(↑(Sph 1), ↑(TopCat.of D5)) :=
    ⟨fun u ↦ (tubeEquiv (u, ⟨0, by simp⟩)).val,
      continuous_subtype_val.comp
        (tubeEquiv.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have glue : (slice (cylinder tube he) 1).comp (attachedCore tube he) = j.comp d := by
    apply ContinuousMap.ext
    intro u
    exact (trace tube he).glue (tubeEquiv (u, ⟨0, by simp⟩))
  have ht := Homology.map_slice_eq (cylinder tube he) 0
  rw [← ht, ← LinearMap.comp_apply, ← Homology.map_comp, glue, Homology.map_comp,
    LinearMap.comp_apply, PinPlusTraceDiskRelFundReduce.disk_homology_zero 0 (Homology.map d 1 c),
    map_zero]

/-- The incoming surface-to-trace map kills the selected dual class. This
identifies a kernel element, without claiming the full kernel or a rank drop. -/
theorem dual_maps_to_zero (x : Fin σ.n → ZMod 2)
    (htest : ∀ i, kroneckerH 1 (σ.basis.symm (Pi.single i 1)) (circleImage σ γ) =
      σ.q.B (Pi.single i 1) x)
    (hcore : ∀ u, attachedCore tube he u = σ.emb (γ u)) :
    Homology.map (slice (cylinder tube he) 0) 1
      (Homology.map (⟨σ.emb, σ.embSmooth.continuous⟩ :
        C(↑(TopCat.of σ.surf.M), ↑(TopCat.of s.M))) 1 (dualClass σ x)) = 0 := by
  rw [← attachedCore_class σ γ x htest tube he hcore]
  exact core_maps_to_zero tube he _

end
end SKEFTHawking.PinPlusCircleAttachment

/-! A forward, already tethered trace can be consumed in the required direction.
The trace, rank drop and tether are inputs. The tube alone supplies none of them. -/

open scoped Manifold
open Topology
open SKEFTHawking.Brown SKEFTHawking.Brown.Z4Quadratic
open SKEFTHawking.PinPlusCharPairData
open SKEFTHawking.RP4CharPairWitness
open SKEFTHawking.PinPlusCharPairBorTethered
open SKEFTHawking.T2TangentialBordism SKEFTHawking.TangentialDataBordism
open SKEFTHawking.BordismTheory
open SKEFTHawking.PinPlusKTExtension
open SKEFTHawking.PinPlusKTKernelSector
open SKEFTHawking.PinPlusKTKernelSpinRoute

namespace SKEFTHawking.PinPlusKTSurgeryTrace

variable {k : WithTop ℕ∞} {prov : CharPairWProviderPerOp (𝓡 4) k}
variable {p p' : StrMfd (pinPlusCharPairData prov).toTangentialData}

/-- Reverse the supplied forward bordism together with its genuine tether. -/
noncomputable def fromForwardTrace
    (x : Fin p.2.n → ZMod 2) (hx0 : x ≠ 0) (hxq : p.2.q.q x = 0)
    (hrank : p'.2.n + 2 = p.2.n)
    (b : Bordism ((𝓡 4).prod (𝓡∂ 1)) p.1 p'.1) (ht : T2Space b.W)
    (t : CharPairBorRealizedTethered b p.2 p'.2) :
    AmbientSurgeryDatum prov p :=
  ⟨x, hx0, hxq, p', hrank, b.symm, ht, ⟨symmBorTethered t⟩⟩

end SKEFTHawking.PinPlusKTSurgeryTrace
