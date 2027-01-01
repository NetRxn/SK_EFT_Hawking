/-
# Lagrangian sets of toric-code anyons

The predicate `IsLagrangianAnyonSet` on sets of the four labels of
`ToricCodeCenter.lean`, and the theorem that exactly two sets satisfy it.

## The conditions

1. The set contains the vacuum.
2. It is closed under fusion.
3. `braidingPhase a b = 1` for all `a`, `b` in the set. For `a = b` this is the
   condition that the twist is trivial.
4. It has two elements. This is the dimension condition `∑_{a ∈ S} d_a = D`:
   all quantum dimensions are 1 and `D = √4 = 2`.

The two solutions are `lagrangianElectricSet = {vacuum, electric}` and
`lagrangianMagneticSet = {vacuum, magnetic}`. The set `{vacuum, fermion}`
satisfies conditions 1, 2 and 4 and violates condition 3
(`fermion_self_braiding` in `ToricCodeCenter.lean`).

## What is and is not proved

The theorems of this file are about sets of labels. No algebra object `𝟙 ⊕ e`
or `𝟙 ⊕ m` is constructed here, and no gapped boundary. In the literature the two
sets are the supports of the two Lagrangian algebras of the toric code, and these
correspond to its two gapped boundaries (Bravyi and Kitaev,
arXiv:quant-ph/9811052; Kitaev and Kong, arXiv:1104.5047; for the general theorem
Davydov, Müger, Nikshych and Ostrik, arXiv:1009.2117). Neither correspondence is
formalized. `SymTFT/ToricCodeBulk.lean` proves that the two sets are the solutions
of the boundary equations `S z = z`, `T z = z` for the toric-code modular data in
nonnegative integers with vacuum entry 1
(`ToricCodeBulk.isBoundaryVector_iff_lagrangianAnyonSet`).

## References

- Kitaev-Kong, "Models for gapped boundaries and domain walls," Commun.
  Math. Phys. 313 (2012) 351; arXiv:1104.5047 (§3, Theorem 5.4).
- Bombin-Martín-Delgado, "Family of non-Abelian Kitaev models on a
  lattice: Topological condensation and confinement," Phys. Rev. B 78
  (2008) 115421; arXiv:0803.5046.
- Kong, "Anyon condensation and tensor categories," Nucl. Phys. B 886
  (2014) 436; arXiv:1307.8244.
- Substrate: `lean/SKEFTHawking/ToricCodeCenter.lean` (ToricAnyon,
  toricFusion, braidingPhase, toric_global_dim_sq).
-/
import Mathlib
import SKEFTHawking.ToricCodeCenter

namespace SKEFTHawking.SymTFT

open SKEFTHawking

/-! ## §1. Lagrangian-anyon-set predicate -/

/-- **`IsLagrangianAnyonSet S`**: the set of labels `S` contains the vacuum, is closed under
`toricFusion`, satisfies `braidingPhase a b = 1` for all `a`, `b` in `S`, and has two elements.

The last condition is the dimension condition, since all quantum dimensions are 1 and the total
quantum dimension is 2. The sets that satisfy the four conditions are `{vacuum, electric}` and
`{vacuum, magnetic}` (`c1_classification_closure`). This is a condition on labels and not the
definition of a Lagrangian algebra in a category. -/
structure IsLagrangianAnyonSet (S : Finset ToricAnyon) : Prop where
  vacuum_mem : ToricAnyon.vacuum ∈ S
  fusion_closed : ∀ a ∈ S, ∀ b ∈ S, toricFusion a b ∈ S
  braiding_trivial : ∀ a ∈ S, ∀ b ∈ S, braidingPhase a b = 1
  correct_dimension : S.card = 2

/-! ## §2. Concrete Lagrangian-algebra-anyon-set witnesses -/

/-- **`lagrangianElectricSet`** — the electric Lagrangian-algebra anyon
set `{vacuum, electric}`. Per Bombin-Martín-Delgado 0803.5046 + Kitaev-
Kong, this is the boundary condensation that condenses the `e` anyon. -/
def lagrangianElectricSet : Finset ToricAnyon :=
  {ToricAnyon.vacuum, ToricAnyon.electric}

/-- **`lagrangianMagneticSet`** — the magnetic Lagrangian-algebra anyon
set `{vacuum, magnetic}`. Symmetric counterpart to electric: condenses
the `m` anyon. -/
def lagrangianMagneticSet : Finset ToricAnyon :=
  {ToricAnyon.vacuum, ToricAnyon.magnetic}

/-! ## §3. Substantive witness: electric set is Lagrangian -/

/-- **C1.1 electric witness**: `lagrangianElectricSet = {vacuum, electric}`
is a Lagrangian-algebra anyon set. The proof verifies all 4 Kitaev-Kong
criteria via `decide` on the concrete 4-element ToricAnyon inductive. -/
theorem isLagrangianAnyonSet_electric :
    IsLagrangianAnyonSet lagrangianElectricSet := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- vacuum_mem
    decide
  · -- fusion_closed: ∀ a, b ∈ S, toricFusion a b ∈ S
    intro a ha b hb
    fin_cases ha <;> fin_cases hb <;> decide
  · -- braiding_trivial: all pairs braid to +1
    intro a ha b hb
    fin_cases ha <;> fin_cases hb <;> rfl
  · -- correct_dimension: card = 2
    decide

/-! ## §4. Substantive witness: magnetic set is Lagrangian -/

/-- **C1.1 magnetic witness**: `lagrangianMagneticSet = {vacuum, magnetic}`
is a Lagrangian-algebra anyon set. Symmetric to the electric case;
proof uses the same `decide`-based verification on the 4 Kitaev-Kong
criteria. -/
theorem isLagrangianAnyonSet_magnetic :
    IsLagrangianAnyonSet lagrangianMagneticSet := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro a ha b hb
    fin_cases ha <;> fin_cases hb <;> decide
  · intro a ha b hb
    fin_cases ha <;> fin_cases hb <;> rfl
  · decide

/-! ## §5. Substantive distinctness: electric ≠ magnetic -/

/-- **C1.1 distinctness**: the two Lagrangian-algebra anyon sets are
distinct. This is the *substantive* electric/magnetic distinction at
the anyon-set level (not just inductive-label distinctness). -/
theorem lagrangianElectricSet_ne_magneticSet :
    lagrangianElectricSet ≠ lagrangianMagneticSet := by
  decide

/-! ## §6. Falsifier: fermion set fails braiding triviality -/

/-- The set `{vacuum, fermion}`. It contains the vacuum, is closed under fusion and has two elements,
and it violates the braiding condition of `IsLagrangianAnyonSet`. -/
def brokenFermionSet : Finset ToricAnyon :=
  {ToricAnyon.vacuum, ToricAnyon.fermion}

/-- The set `{vacuum, fermion}` does not satisfy `IsLagrangianAnyonSet`, because the self-braiding
phase of the fermion is -1. So the braiding condition cannot be dropped. -/
theorem not_isLagrangianAnyonSet_brokenFermion :
    ¬ IsLagrangianAnyonSet brokenFermionSet := by
  intro h
  have hmem : ToricAnyon.fermion ∈ brokenFermionSet := by decide
  have hbraid : braidingPhase ToricAnyon.fermion ToricAnyon.fermion = 1 :=
    h.braiding_trivial _ hmem _ hmem
  have : (-1 : ℤ) = 1 := by
    rw [← fermion_self_braiding]; exact hbraid
  exact absurd this (by decide)

/-! ## §7. C1.1 closure theorem -/

/-- The sets `{vacuum, electric}` and `{vacuum, magnetic}` satisfy `IsLagrangianAnyonSet` and are
different, and `{vacuum, fermion}` does not satisfy it. That there is no other set is
`isLagrangianAnyonSet_classification`. -/
theorem c1_1_closure :
    IsLagrangianAnyonSet lagrangianElectricSet ∧
    IsLagrangianAnyonSet lagrangianMagneticSet ∧
    lagrangianElectricSet ≠ lagrangianMagneticSet ∧
    ¬ IsLagrangianAnyonSet brokenFermionSet :=
  ⟨isLagrangianAnyonSet_electric,
   isLagrangianAnyonSet_magnetic,
   lagrangianElectricSet_ne_magneticSet,
   not_isLagrangianAnyonSet_brokenFermion⟩

/-! ## §8. C1.2 classification theorem -/

/-- **C1.2 enumeration lemma**: every 2-element subset of `ToricAnyon`
containing `vacuum` is one of `{vacuum, electric}`, `{vacuum, magnetic}`,
or `{vacuum, fermion}`. Discharged via finite case analysis on the
3 non-vacuum anyons (the 2-element set with vacuum is uniquely
determined by its other element). -/
theorem twoElementSetContainingVacuum_classification
    (S : Finset ToricAnyon) (hvac : ToricAnyon.vacuum ∈ S)
    (hcard : S.card = 2) :
    S = lagrangianElectricSet ∨
    S = lagrangianMagneticSet ∨
    S = brokenFermionSet := by
  -- Since |S| = 2 and vacuum ∈ S, S = {vacuum, x} for unique x ≠ vacuum.
  -- The other element x must be in {electric, magnetic, fermion}.
  -- Enumerate via the membership of each non-vacuum anyon.
  by_cases he : ToricAnyon.electric ∈ S
  · -- S contains vacuum and electric, |S| = 2 ⇒ S = {vacuum, electric}
    left
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      fin_cases a
      · exact (by decide : ToricAnyon.vacuum ∈ lagrangianElectricSet)
      · exact (by decide : ToricAnyon.electric ∈ lagrangianElectricSet)
      · -- magnetic ∈ S would force |S| ≥ 3
        exfalso
        have : ({ToricAnyon.vacuum, ToricAnyon.electric, ToricAnyon.magnetic} : Finset _) ⊆ S := by
          intro b hb; fin_cases hb <;> first | exact hvac | exact he | exact ha
        have h3 : S.card ≥ 3 := by
          have : ({ToricAnyon.vacuum, ToricAnyon.electric, ToricAnyon.magnetic} : Finset _).card = 3 := by decide
          calc S.card ≥ ({ToricAnyon.vacuum, ToricAnyon.electric, ToricAnyon.magnetic} : Finset _).card :=
                Finset.card_le_card ‹_›
            _ = 3 := this
        omega
      · -- fermion ∈ S would force |S| ≥ 3
        exfalso
        have : ({ToricAnyon.vacuum, ToricAnyon.electric, ToricAnyon.fermion} : Finset _) ⊆ S := by
          intro b hb; fin_cases hb <;> first | exact hvac | exact he | exact ha
        have h3 : S.card ≥ 3 := by
          have : ({ToricAnyon.vacuum, ToricAnyon.electric, ToricAnyon.fermion} : Finset _).card = 3 := by decide
          calc S.card ≥ ({ToricAnyon.vacuum, ToricAnyon.electric, ToricAnyon.fermion} : Finset _).card :=
                Finset.card_le_card ‹_›
            _ = 3 := this
        omega
    · rw [hcard]; decide
  · -- electric ∉ S; check magnetic
    by_cases hm : ToricAnyon.magnetic ∈ S
    · -- S contains vacuum and magnetic, |S| = 2 ⇒ S = {vacuum, magnetic}
      right; left
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        fin_cases a
        · decide
        · exact absurd ha he
        · decide
        · exfalso
          have : ({ToricAnyon.vacuum, ToricAnyon.magnetic, ToricAnyon.fermion} : Finset _) ⊆ S := by
            intro b hb; fin_cases hb <;> first | exact hvac | exact hm | exact ha
          have h3 : S.card ≥ 3 := by
            have : ({ToricAnyon.vacuum, ToricAnyon.magnetic, ToricAnyon.fermion} : Finset _).card = 3 := by decide
            calc S.card ≥ ({ToricAnyon.vacuum, ToricAnyon.magnetic, ToricAnyon.fermion} : Finset _).card :=
                  Finset.card_le_card ‹_›
              _ = 3 := this
          omega
      · rw [hcard]; decide
    · -- electric ∉ S, magnetic ∉ S; the only other element is fermion
      by_cases hf : ToricAnyon.fermion ∈ S
      · right; right
        apply Finset.eq_of_subset_of_card_le
        · intro a ha
          fin_cases a
          · decide
          · exact absurd ha he
          · exact absurd ha hm
          · decide
        · rw [hcard]; decide
      · -- All non-vacuum anyons not in S ⇒ S = {vacuum} ⇒ |S| = 1, contradiction
        exfalso
        have : S = {ToricAnyon.vacuum} := by
          apply Finset.eq_of_subset_of_card_le
          · intro a ha
            fin_cases a
            · decide
            · exact absurd ha he
            · exact absurd ha hm
            · exact absurd ha hf
          · have : ({ToricAnyon.vacuum} : Finset _).card = 1 := by decide
            rw [this]; omega
        rw [this] at hcard
        simp at hcard

/-- **Classification of the sets.** A set of labels that satisfies `IsLagrangianAnyonSet` is
`lagrangianElectricSet` or `lagrangianMagneticSet`.

The vacuum and the cardinality leave three candidates, and the braiding condition excludes
`{vacuum, fermion}`. The statement is about sets of labels. That the toric code has exactly two
Lagrangian algebras, or two gapped boundaries, is a theorem of the literature (arXiv:1104.5047)
which is not proved here. -/
theorem isLagrangianAnyonSet_classification (S : Finset ToricAnyon)
    (h : IsLagrangianAnyonSet S) :
    S = lagrangianElectricSet ∨ S = lagrangianMagneticSet := by
  rcases twoElementSetContainingVacuum_classification S h.vacuum_mem h.correct_dimension with
    helec | hmag | hfer
  · left; exact helec
  · right; exact hmag
  · -- The fermion case is ruled out by braiding triviality
    exfalso
    apply not_isLagrangianAnyonSet_brokenFermion
    rw [← hfer]
    exact h

/-- Exactly two sets of labels satisfy `IsLagrangianAnyonSet`: `{vacuum, electric}` and
`{vacuum, magnetic}`. -/
theorem c1_classification_closure :
    IsLagrangianAnyonSet lagrangianElectricSet ∧
    IsLagrangianAnyonSet lagrangianMagneticSet ∧
    lagrangianElectricSet ≠ lagrangianMagneticSet ∧
    (∀ S : Finset ToricAnyon, IsLagrangianAnyonSet S →
      S = lagrangianElectricSet ∨ S = lagrangianMagneticSet) :=
  ⟨isLagrangianAnyonSet_electric,
   isLagrangianAnyonSet_magnetic,
   lagrangianElectricSet_ne_magneticSet,
   isLagrangianAnyonSet_classification⟩

end SKEFTHawking.SymTFT
