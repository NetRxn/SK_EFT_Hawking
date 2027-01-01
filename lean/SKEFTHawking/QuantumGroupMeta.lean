/-
Phase 5m Wave 4: Exceptional Types & Named Generators for Quantum Groups

Provides:
1. Exceptional Cartan matrices (E₆, E₇, E₈, F₄) with verification
2. CartanTypeData for all exceptional types
3. Named generator abbreviations for SU(4) and E₆ (pattern for auto-generation)
4. E₆/E₇/E₈ level 1 alcove structure verified
5. Generic theorems applied to named generators without re-proof
6. Consistency of the marks and comarks with the node order of the Cartan matrix, for every entry;
   the highest root is dominant with comark level 2, and the affine reflection is an involution
7. Central charges and spins at level 1 for the pairs E₇/SU(2), E₆/SU(3), F₄/G₂

Zero sorry.
-/

import Mathlib
import SKEFTHawking.KacWaltonFusion
import SKEFTHawking.QuantumGroupGeneric

open LaurentPolynomial

universe u

noncomputable section

namespace SKEFTHawking

/-! ## 1. Exceptional Cartan Matrices -/

/-- Type E₆ Cartan matrix (rank 6). Bourbaki numbering.
    Dynkin diagram: 1-3-4-5-6 with 2 branching from 4. -/
def cartanE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![  2, 0,-1, 0, 0, 0;
       0, 2, 0,-1, 0, 0;
      -1, 0, 2,-1, 0, 0;
       0,-1,-1, 2,-1, 0;
       0, 0, 0,-1, 2,-1;
       0, 0, 0, 0,-1, 2]

/-- Type E₇ Cartan matrix (rank 7). -/
def cartanE7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![  2, 0,-1, 0, 0, 0, 0;
       0, 2, 0,-1, 0, 0, 0;
      -1, 0, 2,-1, 0, 0, 0;
       0,-1,-1, 2,-1, 0, 0;
       0, 0, 0,-1, 2,-1, 0;
       0, 0, 0, 0,-1, 2,-1;
       0, 0, 0, 0, 0,-1, 2]

/-- Type E₈ Cartan matrix (rank 8). -/
def cartanE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![  2, 0,-1, 0, 0, 0, 0, 0;
       0, 2, 0,-1, 0, 0, 0, 0;
      -1, 0, 2,-1, 0, 0, 0, 0;
       0,-1,-1, 2,-1, 0, 0, 0;
       0, 0, 0,-1, 2,-1, 0, 0;
       0, 0, 0, 0,-1, 2,-1, 0;
       0, 0, 0, 0, 0,-1, 2,-1;
       0, 0, 0, 0, 0, 0,-1, 2]

/-- Type F₄ Cartan matrix (rank 4). Double bond between nodes 2-3. -/
def cartanF4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![  2,-1, 0, 0;
      -1, 2,-2, 0;
       0,-1, 2,-1;
       0, 0,-1, 2]

/-! ### Cartan Matrix Verification -/

theorem exceptional_diag_two :
    (∀ i : Fin 6, cartanE6 i i = 2) ∧
    (∀ i : Fin 7, cartanE7 i i = 2) ∧
    (∀ i : Fin 8, cartanE8 i i = 2) ∧
    (∀ i : Fin 4, cartanF4 i i = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> native_decide

theorem cartanE6_symmetric : ∀ i j : Fin 6, cartanE6 i j = cartanE6 j i := by
  intro i j; fin_cases i <;> fin_cases j <;> native_decide

theorem cartanE7_symmetric : ∀ i j : Fin 7, cartanE7 i j = cartanE7 j i := by
  intro i j; fin_cases i <;> fin_cases j <;> native_decide

theorem cartanE8_symmetric : ∀ i j : Fin 8, cartanE8 i j = cartanE8 j i := by
  intro i j; fin_cases i <;> fin_cases j <;> native_decide

theorem cartanF4_asymmetric : cartanF4 1 2 ≠ cartanF4 2 1 := by native_decide

/-! ### CartanTypeData for Exceptional Types -/

open KacWaltonFusion in
/-- E₆: marks and comarks (1,2,2,3,2,1) in the node order of `cartanE6`, h∨ = 12. -/
def dataE6 : CartanTypeData 6 where
  cartan := cartanE6; marks := ![1, 2, 2, 3, 2, 1]; comarks := ![1, 2, 2, 3, 2, 1]; hDual := 12

open KacWaltonFusion in
/-- E₇: marks and comarks (2,2,3,4,3,2,1) in the node order of `cartanE7`, h∨ = 18. -/
def dataE7 : CartanTypeData 7 where
  cartan := cartanE7
  marks := ![2, 2, 3, 4, 3, 2, 1]; comarks := ![2, 2, 3, 4, 3, 2, 1]; hDual := 18

open KacWaltonFusion in
/-- E₈: marks and comarks (2,3,4,6,5,4,3,2) in the node order of `cartanE8`, h∨ = 30. -/
def dataE8 : CartanTypeData 8 where
  cartan := cartanE8
  marks := ![2, 3, 4, 6, 5, 4, 3, 2]; comarks := ![2, 3, 4, 6, 5, 4, 3, 2]; hDual := 30

open KacWaltonFusion in
/-- F₄ in the node order of `cartanF4` (`α₁, α₂` long, `α₃, α₄` short): marks (2,3,4,2), comarks
(2,3,2,1), h∨ = 9. -/
def dataF4 : CartanTypeData 4 where
  cartan := cartanF4; marks := ![2, 3, 4, 2]; comarks := ![2, 3, 2, 1]; hDual := 9

theorem hDual_E6 : dataE6.hDual = 1 + 1 + 2 + 2 + 3 + 2 + 1 := by native_decide

/-- h∨ consistency for E₈. The sum does not see the order of the nodes; the order is fixed by
`cartanTypeData_isHighestRootData`. -/
theorem hDual_E8 : dataE8.hDual = 1 + 2 + 3 + 4 + 6 + 5 + 4 + 3 + 2 := by decide

/-! ### Node order of the comarks

Row `i` of a Cartan matrix of this library lists the Dynkin labels of the simple root `αᵢ`
(`KacWaltonFusion.simpleRefl` subtracts row `i`), so `Aᵢⱼ = 2(αᵢ, αⱼ)/(αⱼ, αⱼ)`. With marks `aᵢ`
and comarks `aᵢ∨` the highest root is `θ = ∑ aᵢ αᵢ` and its coroot is `θ∨ = ∑ aᵢ∨ αᵢ∨`. Hence

* `(A a∨)ᵢ` is the pairing of `αᵢ` with `θ∨`, which is nonnegative because `θ` is dominant;
* `∑ aᵢ (A a∨)ᵢ` is the pairing of `θ` with `θ∨`, which is `2` for every type.

In the simply laced case `a = a∨`, so `a∨ · A a∨ = 2`. These are standard facts (Kac,
"Infinite-dimensional Lie Algebras", Ch. 6). -/

open Matrix

/-- Lengths of the simple roots. The structure only carries the numbers; `IsHighestRootData` demands
that they symmetrize the Cartan matrix, that some simple root has `len = 1` (short), that some
simple root has `len = lace` (long), and that no length lies outside this range. -/
structure RootNormData (r : ℕ) where
  /-- Half squared lengths of the simple roots, in units of a short root. -/
  len : Fin r → ℤ
  /-- Ratio of the squared length of a long root to that of a short root. -/
  lace : ℤ

open KacWaltonFusion in
/-- The marks and comarks of `d`, in the node order of its Cartan matrix, belong to a dominant long
root, for the root lengths `R`. -/
structure IsHighestRootData {r : ℕ} (d : CartanTypeData r) (R : RootNormData r) : Prop where
  /-- `len` symmetrizes the Cartan matrix: both sides are `2(αᵢ, αⱼ)` in the same units. -/
  symmetrizes : ∀ i j, d.cartan i j * R.len j = d.cartan j i * R.len i
  /-- Each simple root has a length between short and long. -/
  len_range : ∀ i, 1 ≤ R.len i ∧ R.len i ≤ R.lace
  /-- Some simple root is short. -/
  short_attained : ∃ i, R.len i = 1
  /-- Some simple root is long. -/
  long_attained : ∃ i, R.len i = R.lace
  /-- A comark is the mark times the squared length relative to a long root. -/
  comark_eq : ∀ i, R.lace * (d.comarks i : ℤ) = d.marks i * R.len i
  /-- The highest root is dominant. -/
  dominant : ∀ i, 0 ≤ (d.cartan *ᵥ fun j => (d.comarks j : ℤ)) i
  /-- The highest root pairs to `2` with its coroot. -/
  pairing : (fun i => (d.marks i : ℤ)) ⬝ᵥ (d.cartan *ᵥ fun j => (d.comarks j : ℤ)) = 2
  /-- `h∨ = 1 + ∑ aᵢ∨`. -/
  dual_coxeter : (d.hDual : ℤ) = 1 + ∑ i, (d.comarks i : ℤ)

/-- Root lengths of a simply laced type: all roots have the same length. With these lengths
`IsHighestRootData.comark_eq` says that the marks are the comarks. -/
def RootNormData.simplyLaced {r : ℕ} : RootNormData r where
  len := fun _ => 1
  lace := 1

/-- B₂ in the order of `dataB2` (`α₁` short, `α₂` long): `θ = 2α₁ + α₂`. -/
def rootNormB2 : RootNormData 2 where
  len := ![1, 2]; lace := 2

/-- G₂ in the order of `dataG2` (`α₁` short, `α₂` long): `θ = 3α₁ + 2α₂`. -/
def rootNormG2 : RootNormData 2 where
  len := ![1, 3]; lace := 3

/-- F₄ in the order of `cartanF4` (`α₁, α₂` long, `α₃, α₄` short): `θ = 2α₁ + 3α₂ + 4α₃ + 2α₄`. -/
def rootNormF4 : RootNormData 4 where
  len := ![2, 2, 1, 1]; lace := 2

open KacWaltonFusion in
/-- **Every `CartanTypeData` entry of the library is consistent.** The marks and comarks are listed
in the node order of the Cartan matrix and belong to a dominant long root. The sum rule for h∨ alone
does not test the order of the nodes; `old_comarks_E7_E8_inconsistent` is the control. -/
theorem cartanTypeData_isHighestRootData :
    IsHighestRootData dataA1 .simplyLaced ∧
    IsHighestRootData dataA2 .simplyLaced ∧
    IsHighestRootData dataA3 .simplyLaced ∧
    IsHighestRootData dataA4 .simplyLaced ∧
    IsHighestRootData dataB2 rootNormB2 ∧
    IsHighestRootData dataG2 rootNormG2 ∧
    IsHighestRootData dataE6 .simplyLaced ∧
    IsHighestRootData dataE7 .simplyLaced ∧
    IsHighestRootData dataE8 .simplyLaced ∧
    IsHighestRootData dataF4 rootNormF4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

open KacWaltonFusion in
/-- The comarks paired with themselves: `a∨ · A a∨ = 2` for the simply laced entries, and also for
G₂ and F₄, where only a long simple root pairs with the highest root. For B₂ the value is `1`,
because there the simple root that pairs with the highest root is short. For B₂ the identity with
value `2` needs the marks (`IsHighestRootData.pairing`). -/
theorem comarks_pairing_values :
    let q {r : ℕ} (d : CartanTypeData r) : ℤ :=
      (fun i => (d.comarks i : ℤ)) ⬝ᵥ (d.cartan *ᵥ fun j => (d.comarks j : ℤ))
    q dataA1 = 2 ∧ q dataA2 = 2 ∧ q dataA3 = 2 ∧ q dataA4 = 2 ∧
    q dataE6 = 2 ∧ q dataE7 = 2 ∧ q dataE8 = 2 ∧ q dataG2 = 2 ∧ q dataF4 = 2 ∧
    q dataB2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

open KacWaltonFusion in
/-- Control: with the comarks of E₇ and E₈ listed along the long arm of the diagram first,
`(2,3,4,3,2,1,2)` and `(2,3,4,5,6,4,2,3)`, the data are inconsistent for every choice of marks `a`
and lengths `R`, although the sums still give h∨ = 18 and h∨ = 30. -/
theorem old_comarks_E7_E8_inconsistent :
    (∀ a R, ¬ IsHighestRootData
      { dataE7 with marks := a, comarks := ![2, 3, 4, 3, 2, 1, 2] } R) ∧
    (∀ a R, ¬ IsHighestRootData
      { dataE8 with marks := a, comarks := ![2, 3, 4, 5, 6, 4, 2, 3] } R) := by
  refine ⟨fun a R h => ?_, fun a R h => ?_⟩
  · have h3 : 0 ≤ (cartanE7 *ᵥ fun j => ((![2, 3, 4, 3, 2, 1, 2] : Fin 7 → ℕ) j : ℤ)) 3 :=
      h.dominant 3
    exact absurd h3 (by decide)
  · have h3 : 0 ≤ (cartanE8 *ᵥ fun j => ((![2, 3, 4, 5, 6, 4, 2, 3] : Fin 8 → ℕ) j : ℤ)) 3 :=
      h.dominant 3
    exact absurd h3 (by decide)

open KacWaltonFusion in
/-- The Dynkin labels of the highest root, `θⱼ = ∑ᵢ aᵢ Aᵢⱼ`, are the coroot pairings rescaled by
the length of the node: `lenⱼ θⱼ = lace · (A a∨)ⱼ`. In particular they are nonnegative. -/
theorem IsHighestRootData.len_mul_labels {r : ℕ} {d : CartanTypeData r} {R : RootNormData r}
    (h : IsHighestRootData d R) (j : Fin r) :
    R.len j * highestRoot d j =
      R.lace * (d.cartan *ᵥ fun i => (d.comarks i : ℤ)) j := by
  simp only [highestRoot, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (d.marks i : ℤ) * h.symmetrizes i j - d.cartan j i * h.comark_eq i

open KacWaltonFusion in
/-- For consistent data `KacWaltonFusion.highestRoot` is a dominant weight. -/
theorem IsHighestRootData.highestRoot_nonneg {r : ℕ} {d : CartanTypeData r} {R : RootNormData r}
    (h : IsHighestRootData d R) (j : Fin r) : 0 ≤ highestRoot d j := by
  obtain ⟨h1, h2⟩ := h.len_range j
  refine nonneg_of_mul_nonneg_right ?_ (show 0 < R.len j by omega)
  rw [h.len_mul_labels j]
  exact mul_nonneg (by omega) (h.dominant j)

open KacWaltonFusion in
/-- For consistent data `KacWaltonFusion.highestRoot` has comark level `2`: the level is the pairing
with the coroot of the highest root. -/
theorem IsHighestRootData.comarkLevel_highestRoot {r : ℕ} {d : CartanTypeData r}
    {R : RootNormData r} (h : IsHighestRootData d R) : comarkLevel d (highestRoot d) = 2 := by
  rw [← h.pairing]
  simp only [comarkLevel, highestRoot, mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

open KacWaltonFusion in
/-- **For every `CartanTypeData` entry of the library the highest root is dominant and has comark
level 2.** The affine reflection is then an involution for every entry and every level
(`affineRefl_involutive_all`). -/
theorem highestRoot_dominant_comarkLevel_two :
    let P {r : ℕ} (d : CartanTypeData r) : Prop :=
      (∀ j, 0 ≤ highestRoot d j) ∧ comarkLevel d (highestRoot d) = 2
    P dataA1 ∧ P dataA2 ∧ P dataA3 ∧ P dataA4 ∧ P dataB2 ∧ P dataG2 ∧ P dataE6 ∧ P dataE7 ∧
      P dataE8 ∧ P dataF4 := by
  obtain ⟨a1, a2, a3, a4, b2, g2, e6, e7, e8, f4⟩ := cartanTypeData_isHighestRootData
  exact ⟨⟨a1.highestRoot_nonneg, a1.comarkLevel_highestRoot⟩,
    ⟨a2.highestRoot_nonneg, a2.comarkLevel_highestRoot⟩,
    ⟨a3.highestRoot_nonneg, a3.comarkLevel_highestRoot⟩,
    ⟨a4.highestRoot_nonneg, a4.comarkLevel_highestRoot⟩,
    ⟨b2.highestRoot_nonneg, b2.comarkLevel_highestRoot⟩,
    ⟨g2.highestRoot_nonneg, g2.comarkLevel_highestRoot⟩,
    ⟨e6.highestRoot_nonneg, e6.comarkLevel_highestRoot⟩,
    ⟨e7.highestRoot_nonneg, e7.comarkLevel_highestRoot⟩,
    ⟨e8.highestRoot_nonneg, e8.comarkLevel_highestRoot⟩,
    ⟨f4.highestRoot_nonneg, f4.comarkLevel_highestRoot⟩⟩

open KacWaltonFusion in
/-- **The affine reflection is an involution for every `CartanTypeData` entry of the library**, at
every level and for every weight. `KacWaltonFusion.comarks_affineRefl_not_involutive` is the control
with the comarks of B₂ in place of its marks. -/
theorem affineRefl_involutive_all (k : ℕ) :
    Function.Involutive (affineRefl dataA1 k) ∧ Function.Involutive (affineRefl dataA2 k) ∧
    Function.Involutive (affineRefl dataA3 k) ∧ Function.Involutive (affineRefl dataA4 k) ∧
    Function.Involutive (affineRefl dataB2 k) ∧ Function.Involutive (affineRefl dataG2 k) ∧
    Function.Involutive (affineRefl dataE6 k) ∧ Function.Involutive (affineRefl dataE7 k) ∧
    Function.Involutive (affineRefl dataE8 k) ∧ Function.Involutive (affineRefl dataF4 k) := by
  obtain ⟨a1, a2, a3, a4, b2, g2, e6, e7, e8, f4⟩ := highestRoot_dominant_comarkLevel_two
  exact ⟨affineRefl_affineRefl _ a1.2 k, affineRefl_affineRefl _ a2.2 k,
    affineRefl_affineRefl _ a3.2 k, affineRefl_affineRefl _ a4.2 k,
    affineRefl_affineRefl _ b2.2 k, affineRefl_affineRefl _ g2.2 k,
    affineRefl_affineRefl _ e6.2 k, affineRefl_affineRefl _ e7.2 k,
    affineRefl_affineRefl _ e8.2 k, affineRefl_affineRefl _ f4.2 k⟩

open KacWaltonFusion in
/-- The highest root of the entries with two root lengths: `(2,0)` for B₂, `(0,1)` for G₂ and
`(1,0,0,0)` for F₄, the adjoint weight in each case. -/
theorem highestRoot_B2_G2_F4 :
    highestRoot dataB2 = ![2, 0] ∧ highestRoot dataG2 = ![0, 1] ∧
    highestRoot dataF4 = ![1, 0, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

open KacWaltonFusion in
/-- Control: with the comarks in place of the marks the three entries give `(0,1)` for B₂, which has
comark level 1, and `(-4,3)` for G₂ and `(1,2,-3,0)` for F₄, which are not dominant. -/
theorem comarks_not_highestRoot_B2_G2_F4 :
    highestRoot { dataB2 with marks := dataB2.comarks } = ![0, 1] ∧
    comarkLevel dataB2 ![0, 1] = 1 ∧
    highestRoot { dataG2 with marks := dataG2.comarks } = ![-4, 3] ∧
    highestRoot { dataF4 with marks := dataF4.comarks } = ![1, 2, -3, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

open KacWaltonFusion in
/-- For the exceptional simply laced entries `KacWaltonFusion.highestRoot` is the adjoint weight:
the node next to the affine node is the second of E₆, the first of E₇ and the eighth of E₈. -/
theorem highestRoot_E6_E7_E8 :
    highestRoot dataE6 = ![0, 1, 0, 0, 0, 0] ∧
    highestRoot dataE7 = ![1, 0, 0, 0, 0, 0, 0] ∧
    highestRoot dataE8 = ![0, 0, 0, 0, 0, 0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## 2. Named Generator Abbreviations

Pattern: for each Cartan matrix, define `{Prefix}_Ei, _Fi, _Ki, _Kinvi`
as abbreviations for `qgE/F/K/Kinv k A (i-1)`. These are definitionally
equal to the generic generators, so all generic theorems apply directly.

This pattern could be automated by a Lean.Elab meta-command (see Phase 5m
roadmap for future work). -/

variable (k : Type u) [CommRing k]

/-! ### SU(4) = A₃ named generators -/
abbrev Uqsl4_E1 := qgE k cartanA3 0
abbrev Uqsl4_E2 := qgE k cartanA3 1
abbrev Uqsl4_E3 := qgE k cartanA3 2
abbrev Uqsl4_F1 := qgF k cartanA3 0
abbrev Uqsl4_F2 := qgF k cartanA3 1
abbrev Uqsl4_F3 := qgF k cartanA3 2
abbrev Uqsl4_K1 := qgK k cartanA3 0
abbrev Uqsl4_K2 := qgK k cartanA3 1
abbrev Uqsl4_K3 := qgK k cartanA3 2
abbrev Uqsl4_Kinv1 := qgKinv k cartanA3 0
abbrev Uqsl4_Kinv2 := qgKinv k cartanA3 1
abbrev Uqsl4_Kinv3 := qgKinv k cartanA3 2

/-! ### E₆ named generators -/
abbrev UqE6_E1 := qgE k cartanE6 0
abbrev UqE6_E2 := qgE k cartanE6 1
abbrev UqE6_E3 := qgE k cartanE6 2
abbrev UqE6_E4 := qgE k cartanE6 3
abbrev UqE6_E5 := qgE k cartanE6 4
abbrev UqE6_E6 := qgE k cartanE6 5
abbrev UqE6_F1 := qgF k cartanE6 0
abbrev UqE6_F2 := qgF k cartanE6 1
abbrev UqE6_F3 := qgF k cartanE6 2
abbrev UqE6_F4 := qgF k cartanE6 3
abbrev UqE6_F5 := qgF k cartanE6 4
abbrev UqE6_F6 := qgF k cartanE6 5
abbrev UqE6_K1 := qgK k cartanE6 0
abbrev UqE6_K2 := qgK k cartanE6 1
abbrev UqE6_K3 := qgK k cartanE6 2
abbrev UqE6_K4 := qgK k cartanE6 3
abbrev UqE6_K5 := qgK k cartanE6 4
abbrev UqE6_K6 := qgK k cartanE6 5
abbrev UqE6_Kinv1 := qgKinv k cartanE6 0
abbrev UqE6_Kinv2 := qgKinv k cartanE6 1
abbrev UqE6_Kinv3 := qgKinv k cartanE6 2
abbrev UqE6_Kinv4 := qgKinv k cartanE6 3
abbrev UqE6_Kinv5 := qgKinv k cartanE6 4
abbrev UqE6_Kinv6 := qgKinv k cartanE6 5

/-! ## 3. Generic Theorems on Named Generators -/

theorem Uqsl4_K1_inv : Uqsl4_K1 k * Uqsl4_Kinv1 k = 1 :=
  qg_K_mul_Kinv k cartanA3 0

theorem Uqsl4_K_comm : Uqsl4_K1 k * Uqsl4_K2 k = Uqsl4_K2 k * Uqsl4_K1 k :=
  qg_KK_comm k cartanA3 0 1

theorem UqE6_K1_inv : UqE6_K1 k * UqE6_Kinv1 k = 1 :=
  qg_K_mul_Kinv k cartanE6 0

theorem UqE6_KK_comm : UqE6_K1 k * UqE6_K2 k = UqE6_K2 k * UqE6_K1 k :=
  qg_KK_comm k cartanE6 0 1

/-! ## 4. Level 1 Alcove Structure -/

open KacWaltonFusion in
/-- E₆ level 1: 3 integrable reps (ℤ₃ fusion, same structure as SU(3)_1). -/
theorem e6k1_alcove :
    inAlcove dataE6 1 ![0, 0, 0, 0, 0, 0] = true ∧
    inAlcove dataE6 1 ![1, 0, 0, 0, 0, 0] = true ∧
    inAlcove dataE6 1 ![0, 0, 0, 0, 0, 1] = true ∧
    inAlcove dataE6 1 ![0, 0, 0, 0, 1, 0] = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

open KacWaltonFusion in
/-- E₇ level 1: the integrable weights are `0` and `(0,0,0,0,0,0,1)`, the highest weight of the
56-dimensional representation (ℤ₂ fusion, same as SU(2)_1). The dimension and the fusion rule are
standard values, not proved here. -/
theorem e7k1_alcove (wt : Fin 7 → ℤ) :
    inAlcove dataE7 1 wt = true ↔ wt = 0 ∨ wt = ![0, 0, 0, 0, 0, 0, 1] := by
  constructor
  · intro h
    obtain ⟨hp, hl⟩ := of_decide_eq_true h
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    have h4 := hp 4
    have h5 := hp 5
    have h6 := hp 6
    simp [comarkLevel, dataE7, Fin.sum_univ_seven] at hl
    have h6' : wt 6 = 0 ∨ wt 6 = 1 := by omega
    rcases h6' with h6' | h6'
    · left
      funext i
      fin_cases i <;> simp <;> omega
    · right
      funext i
      fin_cases i <;> simp <;> omega
  · rintro (rfl | rfl) <;> decide

open KacWaltonFusion in
/-- The weight `(0,0,0,0,0,1,0)` of E₇, the 1539-dimensional representation, and the adjoint weight
`(1,0,0,0,0,0,0)` have comark level 2, so they enter only from level 2. The dimension 1539 is the
standard value, not proved here. -/
theorem e7_comarkLevel_two :
    comarkLevel dataE7 ![0, 0, 0, 0, 0, 1, 0] = 2 ∧
    comarkLevel dataE7 ![1, 0, 0, 0, 0, 0, 0] = 2 := by
  refine ⟨?_, ?_⟩ <;> decide

open KacWaltonFusion in
/-- E₈ level 1: only the trivial weight is integrable. -/
theorem e8k1_alcove (wt : Fin 8 → ℤ) :
    inAlcove dataE8 1 wt = true ↔ wt = 0 := by
  constructor
  · intro h
    obtain ⟨hp, hl⟩ := of_decide_eq_true h
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    have h4 := hp 4
    have h5 := hp 5
    have h6 := hp 6
    have h7 := hp 7
    simp [comarkLevel, dataE8, Fin.sum_univ_eight] at hl
    funext i
    fin_cases i <;> simp <;> omega
  · rintro rfl
    decide

open KacWaltonFusion in
/-- F₄ level 1: 2 integrable reps (comarks (2,3,2,1), only (0,0,0,1) fits). -/
theorem f4k1_alcove :
    inAlcove dataF4 1 ![0, 0, 0, 0] = true ∧
    inAlcove dataF4 1 ![0, 0, 0, 1] = true ∧
    inAlcove dataF4 1 ![1, 0, 0, 0] = false := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-! ## 5. Mirror partners at level 1

Central charges and spins are computed from the Cartan matrices and the root lengths above. -/

open KacWaltonFusion in
/-- Central charge `k dim g / (k + h∨)` of the level `k` current algebra, with
`dim g = r (h + 1)` and the Coxeter number `h = 1 + ∑ marks`. -/
def sugawaraCentralCharge {r : ℕ} (d : CartanTypeData r) (k : ℕ) : ℚ :=
  k * (r * (2 + ∑ i, (d.marks i : ℚ))) / (k + d.hDual)

open KacWaltonFusion in
/-- Spin `(λ, λ + 2ρ) / (2 (k + h∨))` of the primary with Dynkin labels `wt`, for the invariant form
in which a long root has squared length 2. The labels times the inverse Cartan matrix are the
coefficients of `λ` in the simple roots, and `(αⱼ, μ) = (lenⱼ / lace) μⱼ`. -/
def affinePrimarySpin {r : ℕ} (d : CartanTypeData r) (R : RootNormData r) (k : ℕ)
    (wt : Fin r → ℤ) : ℚ :=
  (((fun i => (wt i : ℚ)) ᵥ* (d.cartan.map (Int.cast : ℤ → ℚ))⁻¹) ⬝ᵥ
    fun j => (R.len j : ℚ) / R.lace * (wt j + 2)) / (2 * (k + d.hDual))

open KacWaltonFusion in
/-- Evaluation of `affinePrimarySpin` from an integer matrix `B` with `B A = n`, that is
`B = n A⁻¹`. -/
theorem affinePrimarySpin_eq {r : ℕ} (d : CartanTypeData r) (R : RootNormData r) (k : ℕ)
    (wt : Fin r → ℤ) (B : Matrix (Fin r) (Fin r) ℤ) {n : ℤ} (hn : n ≠ 0)
    (hB : B * d.cartan = n • 1) :
    affinePrimarySpin d R k wt =
      ((∑ j, (wt ᵥ* B) j * (R.len j * (wt j + 2)) : ℤ) : ℚ) /
        (n * R.lace * (2 * (k + d.hDual))) := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hinv : (d.cartan.map (Int.cast : ℤ → ℚ))⁻¹ =
      (n : ℚ)⁻¹ • B.map (Int.cast : ℤ → ℚ) := by
    refine Matrix.inv_eq_left_inv ?_
    have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℤ => M.map (Int.cast : ℤ → ℚ)) hB
    have h1 : B.map (Int.cast : ℤ → ℚ) * d.cartan.map (Int.cast : ℤ → ℚ) = (n : ℚ) • 1 := by
      ext i j
      have h2 := congrFun (congrFun hB i) j
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at h2 ⊢
      split_ifs at h2 ⊢ <;> exact_mod_cast h2
    rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hnQ, one_smul]
  have hsum : ((fun i => (wt i : ℚ)) ᵥ* (d.cartan.map (Int.cast : ℤ → ℚ))⁻¹) ⬝ᵥ
      (fun j => (R.len j : ℚ) / R.lace * (wt j + 2)) =
      ((∑ j, (wt ᵥ* B) j * (R.len j * (wt j + 2)) : ℤ) : ℚ) / (n * R.lace) := by
    rw [hinv, Matrix.vecMul_smul]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, vecMul, Matrix.map_apply]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [affinePrimarySpin, hsum, div_div]

open KacWaltonFusion in
/-- E₇ and SU(2) at level 1: the central charges are `7` and `1`, and the nontrivial primaries
(the 56 of E₇, the doublet of SU(2)) have spins `3/4` and `1/4`. -/
theorem e7_su2_level_one_values :
    sugawaraCentralCharge dataE7 1 = 7 ∧
    sugawaraCentralCharge dataA1 1 = 1 ∧
    affinePrimarySpin dataE7 .simplyLaced 1 ![0, 0, 0, 0, 0, 0, 1] = 3 / 4 ∧
    affinePrimarySpin dataA1 .simplyLaced 1 ![1] = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [sugawaraCentralCharge, dataE7, Fin.sum_univ_succ]
    norm_num
  · simp [sugawaraCentralCharge, dataA1]
    norm_num
  · rw [affinePrimarySpin_eq _ _ _ _
      !![4, 4, 6, 8, 6, 4, 2;
         4, 7, 8, 12, 9, 6, 3;
         6, 8, 12, 16, 12, 8, 4;
         8, 12, 16, 24, 18, 12, 6;
         6, 9, 12, 18, 15, 10, 5;
         4, 6, 8, 12, 10, 8, 4;
         2, 3, 4, 6, 5, 4, 3] (n := 2) (by decide) (by decide)]
    rw [show (∑ j, _ : ℤ) = 57 by decide]
    norm_num [RootNormData.simplyLaced, dataE7]
  · rw [affinePrimarySpin_eq _ _ _ _ !![1] (n := 2) (by decide) (by decide)]
    rw [show (∑ j, _ : ℤ) = 3 by decide]
    norm_num [RootNormData.simplyLaced, dataA1]

open KacWaltonFusion in
/-- E₆ and SU(3) at level 1: the central charges are `6` and `2`, and the fundamental
representations (the 27 of E₆, the triplet of SU(3)) have spins `2/3` and `1/3`. -/
theorem e6_su3_level_one_values :
    sugawaraCentralCharge dataE6 1 = 6 ∧
    sugawaraCentralCharge dataA2 1 = 2 ∧
    affinePrimarySpin dataE6 .simplyLaced 1 ![1, 0, 0, 0, 0, 0] = 2 / 3 ∧
    affinePrimarySpin dataA2 .simplyLaced 1 ![1, 0] = 1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [sugawaraCentralCharge, dataE6, Fin.sum_univ_succ]
    norm_num
  · simp [sugawaraCentralCharge, dataA2]
    norm_num
  · rw [affinePrimarySpin_eq _ _ _ _
      !![4, 3, 5, 6, 4, 2;
         3, 6, 6, 9, 6, 3;
         5, 6, 10, 12, 8, 4;
         6, 9, 12, 18, 12, 6;
         4, 6, 8, 12, 10, 5;
         2, 3, 4, 6, 5, 4] (n := 3) (by decide) (by decide)]
    rw [show (∑ j, _ : ℤ) = 52 by decide]
    norm_num [RootNormData.simplyLaced, dataE6]
  · rw [affinePrimarySpin_eq _ _ _ _ !![2, 1; 1, 2] (n := 3) (by decide) (by decide)]
    rw [show (∑ j, _ : ℤ) = 8 by decide]
    norm_num [RootNormData.simplyLaced, dataA2]

open KacWaltonFusion in
/-- F₄ and G₂ at level 1: the central charges are `26/5` and `14/5`, and the nontrivial primaries
(the 26 of F₄, the 7 of G₂) have spins `3/5` and `2/5`. -/
theorem f4_g2_level_one_values :
    sugawaraCentralCharge dataF4 1 = 26 / 5 ∧
    sugawaraCentralCharge dataG2 1 = 14 / 5 ∧
    affinePrimarySpin dataF4 rootNormF4 1 ![0, 0, 0, 1] = 3 / 5 ∧
    affinePrimarySpin dataG2 rootNormG2 1 ![1, 0] = 2 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [sugawaraCentralCharge, dataF4, Fin.sum_univ_succ]
    norm_num
  · simp [sugawaraCentralCharge, dataG2]
    norm_num
  · rw [affinePrimarySpin_eq _ _ _ _
      !![2, 3, 4, 2;
         3, 6, 8, 4;
         2, 4, 6, 3;
         1, 2, 3, 2] (n := 1) (by decide) (by decide)]
    rw [show (∑ j, _ : ℤ) = 24 by decide]
    norm_num [rootNormF4, dataF4]
  · rw [affinePrimarySpin_eq _ _ _ _ !![2, 1; 3, 2] (n := 1) (by decide) (by decide)]
    rw [show (∑ j, _ : ℤ) = 12 by decide]
    norm_num [rootNormG2, dataG2]

open KacWaltonFusion in
/-- **Mirror partners at level 1.** In each of the pairs E₇ and SU(2), E₆ and SU(3), F₄ and G₂ the
central charges add up to `8`, the value of `E₈` at level 1, and the spins of the nontrivial
primaries add up to `1`. Standard facts, here computed from the Cartan data of the library. -/
theorem mirror_partners_level_one :
    sugawaraCentralCharge dataE8 1 = 8 ∧
    (sugawaraCentralCharge dataE7 1 +
        sugawaraCentralCharge dataA1 1 = 8 ∧
      affinePrimarySpin dataE7 .simplyLaced 1 ![0, 0, 0, 0, 0, 0, 1] +
        affinePrimarySpin dataA1 .simplyLaced 1 ![1] = 1) ∧
    (sugawaraCentralCharge dataE6 1 +
        sugawaraCentralCharge dataA2 1 = 8 ∧
      affinePrimarySpin dataE6 .simplyLaced 1 ![1, 0, 0, 0, 0, 0] +
        affinePrimarySpin dataA2 .simplyLaced 1 ![1, 0] = 1) ∧
    (sugawaraCentralCharge dataF4 1 + sugawaraCentralCharge dataG2 1 = 8 ∧
      affinePrimarySpin dataF4 rootNormF4 1 ![0, 0, 0, 1] +
        affinePrimarySpin dataG2 rootNormG2 1 ![1, 0] = 1) := by
  obtain ⟨a1, a2, a3, a4⟩ := e7_su2_level_one_values
  obtain ⟨b1, b2, b3, b4⟩ := e6_su3_level_one_values
  obtain ⟨c1, c2, c3, c4⟩ := f4_g2_level_one_values
  rw [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4]
  refine ⟨?_, ?_⟩
  · simp [sugawaraCentralCharge, dataE8, Fin.sum_univ_succ]
    norm_num
  · norm_num

/-! ## 6. Module Summary -/

/-! ## Module summary

QuantumGroupMeta module: exceptional types + named generators.
  - Exceptional Cartan matrices: E₆, E₇, E₈, F₄ with symmetry verification
  - CartanTypeData: all exceptional types with h∨ consistency
  - Node order of the marks and comarks fixed by the highest root, which is dominant with
    comark level 2, for every CartanTypeData entry
  - Mirror partners at level 1: E₇ and SU(2), E₆ and SU(3), F₄ and G₂
  - Named generators: SU(4) (12 abbrevs), E₆ (24 abbrevs)
  - Generic theorems apply to named generators via definitional equality
  - Alcove structure: E₆₁ = ℤ₃, E₇₁ = ℤ₂, E₈₁ = trivial,
    F₄₁: two weights (Fibonacci, like G₂₁)
  - Zero sorry.
-/
end SKEFTHawking
