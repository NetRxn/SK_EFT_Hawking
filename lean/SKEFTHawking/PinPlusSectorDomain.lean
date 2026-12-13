import SKEFTHawking.PinPlusRoundSurface
import SKEFTHawking.KineticEssentialSelfAdjoint

/-!
# The polynomial angular domain in each round signed sector

The nonreal shifts are bijective on the finite-sum tower. Their inverses preserve
the deck condition by uniqueness. This gives both dense ranges before taking the
graph closure. Symmetry for the round inner product remains an explicit input.
-/

namespace SKEFTHawking.PinPlusPolynomialSpan

open PinPlusSpectralRealization PinPlusAngularOperator PinPlusSymbol PinPlusSymbol.Deck
open PinPlusSpinorRestriction MeasureTheory

noncomputable section

/-- The deck condition as a closed complex subspace of round L². -/
def sectorSpace (l : Sign) : Submodule ℂ Hilbert :=
  Module.End.eigenspace
    (-(l.firstSign : ℂ) • (Lp.compMeasurePreservingₗ ℂ antipode surface_antipode :
      Module.End ℂ Hilbert)) 1

theorem sectorSpace_eq (l : Sign) : (sectorSpace l : Set Hilbert) = sector l := by
  ext f
  rw [SetLike.mem_coe, sectorSpace, Module.End.mem_eigenspace_iff, one_smul]
  rfl

instance sectorSpace_closed (l : Sign) : IsClosed (sectorSpace l : Set Hilbert) := by
  rw [sectorSpace_eq]
  exact sector_closed l

instance sectorSpace_complete (l : Sign) : CompleteSpace (sectorSpace l) :=
  (sectorSpace_closed l).isComplete.completeSpace_coe

/-- The original signed fields bundled with their complex linear structure. -/
def signedTower (l : Sign) : Submodule ℂ tower :=
  (invariantFields (fun _ ↦ action l)).comap tower.subtype

/-- The signed inclusion uses exactly the same round measure as the full tower. -/
def includeSector (l : Sign) : signedTower l →ₗ[ℂ] sectorSpace l :=
  (includeMode.comp (signedTower l).subtype).codRestrict (sectorSpace l) fun f ↦ by
    rw [← SetLike.mem_coe, sectorSpace_eq]
    exact include_signed l f

theorem includeSector_injective (l : Sign) : Function.Injective (includeSector l) := by
  intro f g h
  exact Subtype.ext (includeMode_injective (congrArg Subtype.val h))

theorem includeSector_dense (l : Sign) : DenseRange (includeSector l) := by
  intro f
  rw [closure_subtype]
  have hf : f.val ∈ sector l := by rw [← sectorSpace_eq]; exact f.property
  rw [← signed_closure] at hf
  apply closure_mono _ hf
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g, rfl⟩, rfl⟩

/-- The angular action preserving the deck condition by covariant contraction. -/
def signedAngular (l : Sign) : Module.End ℂ (signedTower l) :=
  operator.restrict fun f hf ↦ (dirac (l := l) ⟨f, hf⟩).property

private theorem shift_bijective {z : ℂ} (hz : z ∉ Set.range frequency) :
    Function.Bijective (⇑(operator - z • (1 : Module.End ℂ tower) : Module.End ℂ tower)) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rw [← no_extra hz]
    ext f
    rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
    exact sub_eq_zero
  · apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← embed_span]
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨u, rfl⟩
    have h : frequency i - z ≠ 0 := sub_ne_zero.mpr fun e ↦ hz ⟨i, e⟩
    have he : operator (embed i u) = frequency i • embed i u :=
      Subtype.ext (angular_mode i u)
    refine ⟨(frequency i - z)⁻¹ • embed i u, ?_⟩
    rw [map_smul]
    change _ • (operator (embed i u) - z • embed i u) = _
    rw [he]
    exact (congrArg (fun x : tower ↦ (frequency i - z)⁻¹ • x)
      (sub_smul (frequency i) z (embed i u)).symm).trans (inv_smul_smul₀ h _)

private theorem nonreal_shift (μ : ℝ) (hμ : μ ≠ 0) :
    Complex.I * (μ : ℂ) ∉ Set.range frequency := by
  rintro ⟨⟨b, n⟩, he⟩
  apply hμ
  have hi := congrArg Complex.im he.symm
  cases b <;> simpa [frequency] using hi

private theorem signed_shift (l : Sign) {z : ℂ} (hz : z ∉ Set.range frequency)
    (g : signedTower l) : ∃ f : signedTower l, signedAngular l f - z • f = g := by
  obtain ⟨hinj, hsurj⟩ := shift_bijective hz
  obtain ⟨f, hf⟩ := hsurj g.val
  let A := -(l.firstSign : ℂ) • deckOp
  have ha : A f = f := by
    apply hinj
    have hc : operator (A f) = A (operator f) :=
      DFunLike.congr_fun (both_signs l).2.2.2.eq f
    rw [hf]
    change operator (A f) - z • A f = _
    rw [hc, ← map_smul, ← map_sub]
    exact (congrArg A hf).trans (fixed (l := l) g)
  have hm : f ∈ signedTower l := fun p ↦ congrArg (fun x : tower ↦ x.val p) ha
  exact ⟨⟨f, hm⟩, Subtype.ext hf⟩
section Transport

variable {V H : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (j : V →ₗ[ℂ] H) (hj : Function.Injective j) (D : Module.End ℂ V)

private def onRange : H →ₗ.[ℂ] H where
  domain := LinearMap.range j
  toFun := (j.comp D).comp (LinearEquiv.ofInjective j hj).symm.toLinearMap

private theorem onRange_apply (f : V) :
    onRange j hj D (LinearEquiv.ofInjective j hj f) = j (D f) := by
  change j (D ((LinearEquiv.ofInjective j hj).symm (LinearEquiv.ofInjective j hj f))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem onRange_dense_shift (hd : DenseRange j) (μ : ℝ)
    (hs : ∀ g : V, ∃ f : V, D f - (Complex.I * (μ : ℂ)) • f = g) :
    Dense {w : H | ∃ x : (onRange j hj D).domain,
      onRange j hj D x - (Complex.I * (μ : ℂ)) • (x : H) = w} := by
  refine Dense.mono ?_ hd
  rintro _ ⟨g, rfl⟩
  obtain ⟨f, hf⟩ := hs g
  refine ⟨LinearEquiv.ofInjective j hj f, ?_⟩
  rw [onRange_apply, LinearEquiv.ofInjective_apply, ← map_smul, ← map_sub, hf]

private theorem onRange_selfAdjoint [CompleteSpace H] (hd : DenseRange j)
    (hs : ∀ z : ℂ, z ∉ Set.range frequency → ∀ g : V, ∃ f : V, D f - z • f = g)
    (h : ∀ f g : V, inner ℂ (j (D f)) (j g) = inner ℂ (j f) (j (D g))) :
    IsSelfAdjoint (onRange j hj D).closure := by
  refine DFT.isSelfAdjoint_closure_of_dense_range ?_ hd one_ne_zero
    (onRange_dense_shift j hj D hd 1 (hs _ (nonreal_shift _ one_ne_zero)))
    (onRange_dense_shift j hj D hd (-1) (hs _ (nonreal_shift _ (by norm_num))))
  intro x y
  obtain ⟨f, rfl⟩ := (LinearEquiv.ofInjective j hj).surjective x
  obtain ⟨g, rfl⟩ := (LinearEquiv.ofInjective j hj).surjective y
  rw [onRange_apply, onRange_apply]
  exact h f g

end Transport

/-- The angular operator with the included tower as its exact domain in the cover. -/
def coverOperator : Hilbert →ₗ.[ℂ] Hilbert :=
  onRange includeMode includeMode_injective operator

theorem coverOperator_apply (f : tower) :
    coverOperator ⟨includeMode f, LinearMap.mem_range_self includeMode f⟩ =
      includeMode (operator f) :=
  onRange_apply includeMode includeMode_injective operator f

theorem coverOperator_closure_selfAdjoint
    (h : ∀ f g : tower, inner ℂ (includeMode (operator f)) (includeMode g) =
      inner ℂ (includeMode f) (includeMode (operator g))) :
    IsSelfAdjoint coverOperator.closure :=
  onRange_selfAdjoint includeMode includeMode_injective operator includeMode_dense
    (fun _ hz ↦ (shift_bijective hz).surjective) h

/-- The domain consists of exactly the included signed polynomial fields. -/
def sectorOperator (l : Sign) : sectorSpace l →ₗ.[ℂ] sectorSpace l :=
  onRange (V := signedTower l) (H := sectorSpace l)
    (includeSector l) (includeSector_injective l) (signedAngular l)

theorem sectorOperator_domain (l : Sign) (x : sectorSpace l) :
    x ∈ (sectorOperator l).domain ↔ ∃ f : Signed l, includeMode f.val = x.val := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, Subtype.ext hf⟩

theorem sectorOperator_dense (l : Sign) :
    Dense ((sectorOperator l).domain : Set (sectorSpace l)) :=
  includeSector_dense l

theorem sectorOperator_apply (l : Sign) (f : Signed l) :
    sectorOperator l ⟨includeSector l f, LinearMap.mem_range_self (includeSector l) f⟩ =
      includeSector l (dirac f) := by
  have he := onRange_apply (V := signedTower l) (H := sectorSpace l)
    (includeSector l) (includeSector_injective l) (signedAngular l) (show signedTower l from f)
  exact he

/-- Symmetry on the round cover suffices for essential self-adjointness for either sign. -/
theorem sectorOperator_closure_selfAdjoint (l : Sign)
    (h : ∀ f g : tower, inner ℂ (includeMode (operator f)) (includeMode g) =
      inner ℂ (includeMode f) (includeMode (operator g))) :
    IsSelfAdjoint (sectorOperator l).closure := by
  have hd := onRange_selfAdjoint (V := signedTower l) (H := sectorSpace l)
    (includeSector l) (includeSector_injective l) (signedAngular l)
    (includeSector_dense l) (fun _ hz ↦ signed_shift l hz)
  apply hd
  intro f g
  exact h f.val g.val

end
end SKEFTHawking.PinPlusPolynomialSpan
