import SKEFTHawking.CrossBridges.NbReDIIIToPinPlusZ16
/-!
# Parity obstruction for the modeled DIII readout

Reduction from `ZMod 16` to `ZMod 2` has no additive section. The existing
DIII readout takes only the values zero and one. Adding two copies of its
NbRe value in `ZMod 16` gives a class outside the readout's image with the
same parity as its elemental Nb value. The addition here is addition of
classes in `ZMod 16`.
-/

namespace SKEFTHawking.CrossBridges.DIIIParityObstruction

open SKEFTHawking.NbReTripletSPT
open SKEFTHawking.CrossBridges.NbReDIIIToPinPlusZ16

/-- Zero and eight are the classes in `ZMod 16` annihilated by doubling. -/
private theorem z16_double_eq_zero_iff :
    ∀ x : ZMod 16, x + x = 0 ↔ x = 0 ∨ x = 8 := by decide

/-- A section would have to send one to a class annihilated by doubling and
of odd parity. Both classes annihilated by doubling have even parity. -/
theorem z16ToZ2_no_additive_section (s : ZMod 2 →+ ZMod 16) :
    ¬ Function.RightInverse s z16ToZ2 := by
  intro hs
  have hadd : s 1 + s 1 = 0 := by
    rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  have hparity : z16ToZ2 (s 1) = 0 := by
    rcases (z16_double_eq_zero_iff _).mp hadd with h | h
    · rw [h]
      decide
    · rw [h]
      decide
  exact (by decide : (0 : ZMod 2) ≠ 1) (hparity.symm.trans (hs 1))

/-- The two branches of the modeled DIII readout have values zero and one. -/
theorem diiiBdGToZ16_eq_zero_or_one (sc : SCParameters) :
    diiiBdGToZ16 sc = 0 ∨ diiiBdGToZ16 sc = 1 := by
  unfold diiiBdGToZ16
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The sum of two copies of the modeled NbRe class is outside the image of
the single-capsule readout. -/
theorem nbRe_two_copies_outside_diii_readout (sc : SCParameters) :
    diiiBdGToZ16 sc ≠ diiiBdGToZ16 nbReParameters + diiiBdGToZ16 nbReParameters := by
  rw [nbRe_diiiBdGToZ16]
  rcases diiiBdGToZ16_eq_zero_or_one sc with h | h
  · rw [h]
    decide
  · rw [h]
    decide

/-- Two copies of the modeled NbRe class and the modeled elemental Nb class
are distinct in `ZMod 16` and have the same reduction in `ZMod 2`. -/
theorem nbRe_two_copies_same_parity_as_elementalNb :
    z16ToZ2 (diiiBdGToZ16 nbReParameters + diiiBdGToZ16 nbReParameters) =
      z16ToZ2 (diiiBdGToZ16 elementalNbParameters) ∧
    diiiBdGToZ16 nbReParameters + diiiBdGToZ16 nbReParameters ≠
      diiiBdGToZ16 elementalNbParameters := by
  rw [nbRe_diiiBdGToZ16, elementalNb_diiiBdGToZ16]
  decide

/-- The classes fourteen and zero also have the same parity. -/
theorem z16_fourteen_same_parity_as_zero :
    z16ToZ2 (14 : ZMod 16) = z16ToZ2 0 ∧ (14 : ZMod 16) ≠ 0 := by decide

/-- The parity of an arbitrary `ZMod 16` class does not determine that class. -/
theorem z16ToZ2_not_injective : ¬ Function.Injective z16ToZ2 := by
  intro h
  exact z16_fourteen_same_parity_as_zero.2 (h z16_fourteen_same_parity_as_zero.1)

end SKEFTHawking.CrossBridges.DIIIParityObstruction
