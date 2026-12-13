import SKEFTHawking.PinPlusGaussDeck
import SKEFTHawking.RP4Manifold

/-!
# Signed spinor fields in the projective atlas

The antipodal quotient carrying the signed fibres agrees with the orbit space used for
the hemisphere charts. Reading a descended section at the chart lift recovers its sphere
representative. The two open pieces of a chart overlap have constant transitions given
by the identity and the chosen deck action.
-/

namespace SKEFTHawking.PinPlusSymbol.Deck

open RP4PointSet RP4Manifold PinPlusSpinorTower PinPlusSpinorRestriction

noncomputable section

/-- The unit action and the two-sheet relation have the same orbits on the sphere. -/
theorem orbit_iff_antipodal (p q : S4) :
    (MulAction.orbitRel ℤˣ S4).r p q ↔ SymTFT.antipodalSetoidS4.r p q := by
  constructor
  · rintro ⟨u, hu⟩
    change u • q = p at hu
    rcases Int.units_eq_one_or u with h | h
    · left
      rw [h, one_smul] at hu
      exact hu.symm
    · right
      rw [← hu, h]
      apply Subtype.ext
      rw [smul_coe, coe_neg_S4]
      norm_num
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact Quotient.exact (mk_neg _)

/-- Transport a point in the charted projective space to the base of the signed fibres. -/
def toDeckBase : RP4 ≃ₜ SymTFT.RP4 :=
  Homeomorph.Quotient.congrRight (r := MulAction.orbitRel ℤˣ S4)
    (r' := SymTFT.antipodalSetoidS4) orbit_iff_antipodal

/-- The sphere lift selected by the inverse projective chart. -/
def chartSheet (x : S4) {t : E4} (ht : t ∈ (rp4Chart x).target) :
    Sheet (toDeckBase ((rp4Chart x).symm t)) :=
  ⟨(Φ x).symm t, by rw [rp4Chart_symm_apply x ht]; rfl⟩

variable {l : Sign}

/-- Evaluate on the stereographic lift. Its restriction to the chart target reads the
section on the hemisphere selected by the chart. -/
def chartField (f : Signed l) (x : S4) (t : E4) : Spinor :=
  f.val.val (splitSphere ((Φ x).symm t))

/-- Fibre coordinates of the descended section in the projective chart. -/
theorem readAt_chartSheet (f : Signed l) (x : S4) {t : E4} (ht : t ∈ (rp4Chart x).target) :
    readAt l (chartSheet x ht) (sectionValue f (toDeckBase ((rp4Chart x).symm t))) =
      chartField f x t := by
  rw [section_at f (chartSheet x ht)]
  exact (Equiv.ofBijective _ (place_bijective l (chartSheet x ht))).symm_apply_apply _

/-- On the first open piece both charts select the same lift. -/
theorem chartField_transition_A (f : Signed l) (x y : S4) :
    Set.EqOn (fun t ↦ chartField f y (rp4Chart y ((rp4Chart x).symm t))) (chartField f x)
      ((rp4Chart x).target ∩ ↑(Φ x).symm ⁻¹' (hemi y)) := by
  intro t ht
  have hy : (Φ x).symm t ∈ hemi y := ht.2
  dsimp only [chartField]
  rw [rp4Chart_symm_apply x ht.1, rp4Chart_apply_mk y hy,
    (Φ y).left_inv (hemi_subset_source y hy)]

/-- On the second open piece the lifts are antipodal, giving the signed action. -/
theorem chartField_transition_B (f : Signed l) (x y : S4) :
    Set.EqOn (fun t ↦ chartField f y (rp4Chart y ((rp4Chart x).symm t)))
      (fun t ↦ action l (chartField f x t))
      ((rp4Chart x).target ∩ ↑(Φ x).symm ⁻¹' (hemi (-y))) := by
  intro t ht
  have hy := (mem_hemi_neg y ((Φ x).symm t)).mp ht.2
  dsimp only [chartField]
  rw [rp4Chart_symm_apply x ht.1, ← mk_neg ((Φ x).symm t), rp4Chart_apply_mk y hy,
    (Φ y).left_inv (hemi_subset_source y hy), split_neg]
  exact (action_twice l).eq_iff.mp (f.property _)

open scoped Topology

/-- Around each point of the full overlap the same transition works for both signs
and all fields. Its choice depends only on the lifts of the base point. -/
theorem chartField_transition_local (x y : S4) {t : E4} (ht : t ∈ (rp4Chart x).target)
    (hy : (rp4Chart x).symm t ∈ (rp4Chart y).source) :
    (∀ᶠ u in 𝓝 t, ∀ (l : Sign) (f : Signed l),
      chartField f y (rp4Chart y ((rp4Chart x).symm u)) = chartField f x u) ∨
    (∀ᶠ u in 𝓝 t, ∀ (l : Sign) (f : Signed l),
      chartField f y (rp4Chart y ((rp4Chart x).symm u)) = action l (chartField f x u)) := by
  rw [rp4Chart_symm_apply x ht] at hy
  rcases (mk_mem_source_iff y).mp hy with h | h
  · left
    filter_upwards [(isOpen_VA x y).mem_nhds ⟨ht, h⟩] with u hu l f
    exact chartField_transition_A f x y hu
  · right
    have hb := (mem_hemi_neg y ((Φ x).symm t)).mpr h
    filter_upwards [(isOpen_VB x y).mem_nhds ⟨ht, hb⟩] with u hu l f
    exact chartField_transition_B f x y hu

end

end SKEFTHawking.PinPlusSymbol.Deck
