/-
# Wave 1b.5.11 and 1b.5.12: pseudo-unitary data and restricted schemas

## Data level

* `PreModularData.IsPseudoUnitary D`: the `S`-matrix satisfies `S Sᵀ = 1`,
  `det S ≠ 0` and `Sᵀ = S`. The name is the library's own. In the literature a
  fusion category is pseudo-unitary when its global dimension equals its
  Frobenius-Perron dimension, which is a different condition.
* `PreModularData.IsPseudoUnitary.S_squared_eq_one`: then `S² = 1`.
* `trivialPreModular` (rank 1) and `su2k1_data` (rank 2) are examples.

## Category level

`IsPseudoUnitary C` and `IsStrictlyPseudoUnitary C` do not mention `C` in their
bodies. Each asks for the existence of some data, so each holds for every
monoidal category (`isPseudoUnitary_of_trivial`, `isStrictlyPseudoUnitary_all`).
The schemas restricted to these predicates are therefore equivalent to the
unrestricted schema of `DrinfeldCenter.lean`
(`central_charge_braided_iff_pseudoUnitary`,
`central_charge_braided_iff_strictlyPseudoUnitary`).

None of these schemas is a statement of Davydov, Müger, Nikshych and Ostrik
(arXiv:1009.2117). They ask that an integer attached to a monoidal category be
constant modulo 24 under `BraidedCenterEquivalentMTC`, and the chiral central
charge does not satisfy them, because it depends on the braiding (`DrinfeldCenter.lean`, §10).

## What modular data do determine

The Gauss sum fixes `c` modulo 8. The last section restates the consequence for
gapped boundaries from `GappedWalls.lean`: if `c` is not a multiple of 8 there is
no boundary vector, and a boundary vector does not force `24 ∣ c`.
-/

import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Data.Matrix.Basic
import SKEFTHawking.RibbonCategory
import SKEFTHawking.GappedWalls
import SKEFTHawking.SymTFTAudit.WittClass
import SKEFTHawking.SymTFTAudit.DrinfeldCenter

namespace SKEFTHawking.SymTFTAudit

open CategoryTheory SKEFTHawking

universe v₁ v₂ v₃ u₁ u₂ u₃

/-! ## §1 Pseudo-unitary pre-modular data (data level) -/

/-- The `S`-matrix satisfies `S Sᵀ = 1`, `det S ≠ 0` and `Sᵀ = S`. This is the library's own use of
the word pseudo-unitary; see the module header. -/
def _root_.SKEFTHawking.PreModularData.IsPseudoUnitary
    {R : Type*} [CommRing R] [Nontrivial R]
    (D : PreModularData R) : Prop :=
  D.unitary ∧ D.modular ∧ D.symmetric

namespace PreModularData

/-- `S² = 1` from `S Sᵀ = 1` and `Sᵀ = S`. -/
theorem IsPseudoUnitary.S_squared_eq_one
    {R : Type*} [CommRing R] [Nontrivial R]
    {D : PreModularData R} (h : D.IsPseudoUnitary) :
    D.S * D.S = 1 := by
  have hu : D.S * D.S.transpose = 1 := h.1
  have hs : D.S.transpose = D.S := h.2.2
  rw [hs] at hu
  exact hu

end PreModularData

/-! ## §2 The rank-1 datum -/

/-- **Trivial pre-modular data**: rank 1 (only the unit object), `S`-matrix the 1×1 identity. -/
noncomputable def trivialPreModular : PreModularData ℝ where
  n := 1
  hn := by norm_num
  S := !![1]
  d := ![1]
  N := fun _ _ _ => 1

/-- Trivial pre-modular S-matrix is symmetric. -/
theorem trivialPreModular_symmetric : trivialPreModular.symmetric := by
  show (!![1] : Matrix (Fin 1) (Fin 1) ℝ).transpose = !![1]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.transpose_apply]

/-- Trivial pre-modular S-matrix is unitary (`S * Sᵀ = 1`). -/
theorem trivialPreModular_unitary : trivialPreModular.unitary := by
  show (!![1] : Matrix (Fin 1) (Fin 1) ℝ) *
       (!![1] : Matrix (Fin 1) (Fin 1) ℝ).transpose = 1
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]

/-- Trivial pre-modular S-matrix is non-degenerate (`det S ≠ 0`). -/
theorem trivialPreModular_modular : trivialPreModular.modular := by
  show (!![1] : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0
  simp

/-- Trivial pre-modular data is pseudo-unitary. -/
theorem trivialPreModular_isPseudoUnitary :
    trivialPreModular.IsPseudoUnitary :=
  ⟨trivialPreModular_unitary, trivialPreModular_modular,
   trivialPreModular_symmetric⟩

/-! ## §2′ The rank-2 datum SU(2)₁

The semion `S`-matrix `(1/√2) · !![1, 1; 1, -1]`. The central charge of SU(2)₁ is
1. -/

/-- SU(2)₁ Hadamard S-matrix is unitary (`S * Sᵀ = 1`). Substantive
arithmetic identity using `(√2)² = 2` and the off-diagonal Hadamard
cancellation. -/
theorem su2k1_unitary : SKEFTHawking.su2k1_data.unitary := by
  unfold PreModularData.unitary SKEFTHawking.su2k1_data
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp <;>
    rw [show (Real.sqrt 2 : ℝ)^2 = 2 from
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
    ring

/-- SU(2)₁ pre-modular data is pseudo-unitary. Combines the substantive
`su2k1_unitary` with the pre-existing `su2k1_modular` and
`su2k1_symmetric` from `RibbonCategory.lean`. -/
theorem su2k1_isPseudoUnitary :
    SKEFTHawking.su2k1_data.IsPseudoUnitary :=
  ⟨su2k1_unitary, SKEFTHawking.su2k1_modular, SKEFTHawking.su2k1_symmetric⟩

/-! ## §3 The category-level predicate does not depend on the category -/

/-- Some pre-modular datum over ℝ is pseudo-unitary. The category `C` does not occur in the body, so
this is a true statement for every `C` (`isPseudoUnitary_of_trivial`) and says nothing about
`C`. -/
def IsPseudoUnitary (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C] :
    Prop :=
  ∃ D : PreModularData ℝ, D.IsPseudoUnitary

/-- `IsPseudoUnitary C` holds for every monoidal category `C`, by the rank-1 datum. -/
theorem isPseudoUnitary_of_trivial
    (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C] :
    IsPseudoUnitary C :=
  ⟨trivialPreModular, trivialPreModular_isPseudoUnitary⟩

/-! ## §4 The schema restricted to `IsPseudoUnitary` -/

/-- `CentralChargePreservesDrinfeldCenter_braided` with the extra hypotheses `IsPseudoUnitary C` and
`IsPseudoUnitary D`. These always hold, so the restriction is empty
(`central_charge_braided_iff_pseudoUnitary`). This is not a statement of Davydov, Müger, Nikshych
and Ostrik. -/
def CentralChargePreservesDrinfeldCenter_pseudoUnitary
    (cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ) :
    Prop :=
  ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C]
    (D : Type u₁) [Category.{v₁, u₁} D] [MonoidalCategory D],
    IsPseudoUnitary C → IsPseudoUnitary D →
    BraidedCenterEquivalentMTC C D → WittEquivalent (cc C) (cc D)

/-! ## §5 The restricted schema is the unrestricted one -/

/-- The unrestricted braided schema implies the one restricted to `IsPseudoUnitary`. -/
theorem CentralChargePreservesDrinfeldCenter_braided.toPseudoUnitary
    {cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ}
    (h : CentralChargePreservesDrinfeldCenter_braided cc) :
    CentralChargePreservesDrinfeldCenter_pseudoUnitary cc := by
  intros C _ _ D _ _ _ _ hbr
  exact h C D hbr

/-- The schema restricted to `IsPseudoUnitary` implies the unrestricted one, because
`IsPseudoUnitary` holds for every category. -/
theorem CentralChargePreservesDrinfeldCenter_pseudoUnitary.toBraided
    {cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ}
    (h : CentralChargePreservesDrinfeldCenter_pseudoUnitary cc) :
    CentralChargePreservesDrinfeldCenter_braided cc := by
  intros C _ _ D _ _ hbr
  exact h C D (isPseudoUnitary_of_trivial C) (isPseudoUnitary_of_trivial D) hbr

/-- The unrestricted schema and the one restricted to `IsPseudoUnitary` are equivalent. The
restriction adds nothing. -/
theorem central_charge_braided_iff_pseudoUnitary
    (cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ) :
    CentralChargePreservesDrinfeldCenter_braided cc ↔
    CentralChargePreservesDrinfeldCenter_pseudoUnitary cc :=
  ⟨CentralChargePreservesDrinfeldCenter_braided.toPseudoUnitary,
   CentralChargePreservesDrinfeldCenter_pseudoUnitary.toBraided⟩

/-! ## §6 Consequence for `WittClass` -/

/-- Under the schema, categories related by `BraidedCenterEquivalentMTC` have the same class
`WittClass.mk (cc C)`. The hypotheses `hC` and `hD` always hold, and the chiral central charge does
not satisfy the schema. -/
theorem wittEquivalentMTC_braided_pseudoUnitary_implies_wittClass_eq
    {cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ}
    (hcc : CentralChargePreservesDrinfeldCenter_pseudoUnitary cc)
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
    {D : Type u₁} [Category.{v₁, u₁} D] [MonoidalCategory D]
    (hC : IsPseudoUnitary C) (hD : IsPseudoUnitary D)
    (h : BraidedCenterEquivalentMTC C D) :
    WittClass.mk (cc C) = WittClass.mk (cc D) :=
  Quotient.sound (hcc C D hC hD h)

/-! ## §7 Stage 5.11 summary -/

/-- Four facts: `S² = 1` for pseudo-unitary data, the rank-1 datum is pseudo-unitary, the schema
restricted to `IsPseudoUnitary` is equivalent to the unrestricted one, and under it categories
related by `BraidedCenterEquivalentMTC` have the same `WittClass.mk (cc C)`. -/
theorem stage5_11_pseudoUnitary_closure
    {cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ}
    (hcc : CentralChargePreservesDrinfeldCenter_pseudoUnitary cc) :
    (∀ {R : Type} [CommRing R] [Nontrivial R] {D : PreModularData R},
      D.IsPseudoUnitary → D.S * D.S = 1) ∧
    trivialPreModular.IsPseudoUnitary ∧
    (CentralChargePreservesDrinfeldCenter_braided cc ↔
      CentralChargePreservesDrinfeldCenter_pseudoUnitary cc) ∧
    (∀ {C D : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
       [Category.{v₁, u₁} D] [MonoidalCategory D],
      IsPseudoUnitary C → IsPseudoUnitary D →
      BraidedCenterEquivalentMTC C D →
      WittClass.mk (cc C) = WittClass.mk (cc D)) := by
  refine ⟨?_, trivialPreModular_isPseudoUnitary,
          central_charge_braided_iff_pseudoUnitary cc, ?_⟩
  · intros R _ _ D h
    exact PreModularData.IsPseudoUnitary.S_squared_eq_one h
  · intros C D _ _ _ _ hC hD hbr
    exact wittEquivalentMTC_braided_pseudoUnitary_implies_wittClass_eq
      hcc hC hD hbr

/-! ## §8 The predicate with rank at least 2 -/

/-- Some pre-modular datum over ℝ of rank at least 2 is pseudo-unitary. As for `IsPseudoUnitary`,
the category `C` does not occur in the body, so this holds for every `C`
(`isStrictlyPseudoUnitary_all`) and says nothing about `C`. -/
def IsStrictlyPseudoUnitary (C : Type u₁) [Category.{v₁, u₁} C]
    [MonoidalCategory C] : Prop :=
  ∃ D : PreModularData ℝ, D.IsPseudoUnitary ∧ D.n ≥ 2

/-- `IsStrictlyPseudoUnitary C` implies `IsPseudoUnitary C`. Both hold for every `C`. -/
theorem IsStrictlyPseudoUnitary.toIsPseudoUnitary
    {C : Type u₁} [Category.{v₁, u₁} C] [MonoidalCategory C]
    (h : IsStrictlyPseudoUnitary C) : IsPseudoUnitary C :=
  let ⟨D, hD, _⟩ := h
  ⟨D, hD⟩

/-- The rank-1 datum `trivialPreModular` is not a witness for `IsStrictlyPseudoUnitary`, since its
rank is 1. Another witness, `su2k1_data`, works for every category. -/
theorem trivialPreModular_not_strict :
    ¬ (trivialPreModular.IsPseudoUnitary ∧ trivialPreModular.n ≥ 2) := by
  intro ⟨_, hn⟩
  -- trivialPreModular.n = 1 by rfl
  have h1 : trivialPreModular.n = 1 := rfl
  rw [h1] at hn
  omega

/-- The rank-2 datum `su2k1_data` is pseudo-unitary. -/
theorem su2k1_data_isStrictlyPseudoUnitary_witness :
    SKEFTHawking.su2k1_data.IsPseudoUnitary ∧ SKEFTHawking.su2k1_data.n ≥ 2 :=
  ⟨su2k1_isPseudoUnitary, by show 2 ≥ 2; omega⟩

/-- **`IsStrictlyPseudoUnitary C` holds for every monoidal category `C`**, by the datum
`su2k1_data`. The rank condition does not make the predicate depend on `C`. -/
theorem isStrictlyPseudoUnitary_all
    (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C] : IsStrictlyPseudoUnitary C :=
  ⟨SKEFTHawking.su2k1_data, su2k1_data_isStrictlyPseudoUnitary_witness⟩

/-- `CentralChargePreservesDrinfeldCenter_braided` with the extra hypotheses
`IsStrictlyPseudoUnitary C` and `IsStrictlyPseudoUnitary D`. These always hold, so the restriction
is empty (`central_charge_braided_iff_strictlyPseudoUnitary`). This is not a statement of Davydov,
Müger, Nikshych and Ostrik. -/
def CentralChargePreservesDrinfeldCenter_strictlyPseudoUnitary
    (cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ) :
    Prop :=
  ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C]
    (D : Type u₁) [Category.{v₁, u₁} D] [MonoidalCategory D],
    IsStrictlyPseudoUnitary C → IsStrictlyPseudoUnitary D →
    BraidedCenterEquivalentMTC C D → WittEquivalent (cc C) (cc D)

/-- The schema restricted to `IsPseudoUnitary` implies the one restricted to
`IsStrictlyPseudoUnitary`. The two are equivalent, see
`central_charge_braided_iff_strictlyPseudoUnitary`. -/
theorem CentralChargePreservesDrinfeldCenter_pseudoUnitary.toStrictly
    {cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ}
    (h : CentralChargePreservesDrinfeldCenter_pseudoUnitary cc) :
    CentralChargePreservesDrinfeldCenter_strictlyPseudoUnitary cc := by
  intros C _ _ D _ _ hCs hDs hbr
  exact h C D hCs.toIsPseudoUnitary hDs.toIsPseudoUnitary hbr

/-- The unrestricted schema and the one restricted to `IsStrictlyPseudoUnitary` are equivalent,
because `IsStrictlyPseudoUnitary` holds for every category. -/
theorem central_charge_braided_iff_strictlyPseudoUnitary
    (cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ) :
    CentralChargePreservesDrinfeldCenter_braided cc ↔
    CentralChargePreservesDrinfeldCenter_strictlyPseudoUnitary cc :=
  ⟨fun h => h.toPseudoUnitary.toStrictly, fun h C _ _ D _ _ hbr =>
    h C D (isStrictlyPseudoUnitary_all C) (isStrictlyPseudoUnitary_all D) hbr⟩

/-- The same statement as `trivialPreModular_not_strict`. Despite the name it does not say that
`IsStrictlyPseudoUnitary` depends on the category: another datum is a witness for every category
(`isStrictlyPseudoUnitary_all`). -/
theorem strict_no_universal_trivial_witness :
    ¬ (trivialPreModular.IsPseudoUnitary ∧ trivialPreModular.n ≥ 2) :=
  trivialPreModular_not_strict

/-! ## §9 Stage 5.12 summary -/

/-- Three facts: the rank-1 datum is not a witness for `IsStrictlyPseudoUnitary`, `su2k1_data` is,
and the schema restricted to `IsPseudoUnitary` implies the one restricted to
`IsStrictlyPseudoUnitary`. The reverse implication also holds
(`central_charge_braided_iff_strictlyPseudoUnitary`). -/
theorem stage5_12_strictlyPseudoUnitary_closure
    (cc : ∀ (C : Type u₁) [Category.{v₁, u₁} C] [MonoidalCategory C], ℤ) :
    (¬ (trivialPreModular.IsPseudoUnitary ∧ trivialPreModular.n ≥ 2)) ∧
    (SKEFTHawking.su2k1_data.IsPseudoUnitary ∧
      SKEFTHawking.su2k1_data.n ≥ 2) ∧
    (CentralChargePreservesDrinfeldCenter_pseudoUnitary cc →
      CentralChargePreservesDrinfeldCenter_strictlyPseudoUnitary cc) :=
  ⟨trivialPreModular_not_strict,
   su2k1_data_isStrictlyPseudoUnitary_witness,
   CentralChargePreservesDrinfeldCenter_pseudoUnitary.toStrictly⟩

/-! ## §10 What modular data say: `c` modulo 8 -/

open GappedWalls in
/-- **If `c` is not a multiple of 8, there is no nonzero boundary vector**, hence no gapped
boundary. This is `GappedWalls.IsBoundaryVector.eq_zero` in existential form. It is a condition
modulo 8, not modulo 24. Instance: `su2kModular k` for `k ≥ 1`. -/
theorem no_boundaryVector_of_not_eight_dvd (D : SelfDualModularData)
    (hc : ¬ ∃ m : ℤ, D.c = 8 * m) : ¬ ∃ z, IsBoundaryVector D z ∧ z ≠ 0 :=
  fun ⟨_, h, hz⟩ => hz (h.eq_zero (not_exists.mp hc))

open GappedWalls in
/-- **A boundary vector does not force `24 ∣ c`.** There is a datum with central charge 8 and a
nonzero boundary vector, while 8 is not `WittTrivial`, the library's condition modulo 24. The datum
is `rankOneModular 1`, with `S = (1)` and `θ = (1)`, and the vector is `(1)`. These are the modular
data of the E8 level 1 state, which has `c = 8` and no gapped boundary. So the equations are not
sufficient for a boundary. -/
theorem boundaryVector_not_wittTrivial :
    ∃ (D : SelfDualModularData) (z : Fin D.n → ℂ),
      IsBoundaryVector D z ∧ z ≠ 0 ∧ D.c = ((8 : ℤ) : ℚ) ∧ ¬ WittTrivial 8 := by
  obtain ⟨hc, hz, h0⟩ := rankOne_boundary 1
  refine ⟨_, _, hz, h0, ?_, one_generation_not_wittTrivial⟩
  rw [hc]
  norm_num

end SKEFTHawking.SymTFTAudit
