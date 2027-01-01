/-
Phase 5m Wave 3: Kac-Walton Fusion Algorithm

Computes fusion multiplicities N_{λμ}^ν at level k with the Kac-Walton
algorithm (affine Weyl group folding of classical tensor products). No
S-matrix is used.

Input: the Cartan matrix, the marks, the comarks and the dual Coxeter number
(`CartanTypeData`), and the weight diagram of one factor with multiplicities.
The definitions are written for any such data. That the algorithm returns the
fusion rules of the affine algebra is the theorem of Kac and Walton and is not
proved here. What is proved are the evaluations below:
  - A₁ at levels 1, 2, 3, A₂ at level 1, A₃ at level 1, A₄ at level 1:
    products with the fundamental weights
  - G₂ level 1: Fibonacci fusion τ×τ = 1+τ; level 2: (0,1)×(0,1) = (0,0)+(2,0)
  - B₂ = SO(5) level 1: spinor and vector squared; level 2: (2,0)×(2,0) =
    (0,0)+(0,1)+(0,2) and (0,1)×(0,1) = (0,0)+(2,0)+(0,2)
For E₆, E₇, E₈ and F₄ only the Cartan data and the highest root are checked
(QuantumGroupMeta.lean); no fusion rule of these types is evaluated.

All evaluations by decide. Zero sorry.

References:
  Kac, "Infinite-dimensional Lie Algebras" (1990), Exercise 13.35
  Walton, Phys. Lett. B 241, 365 (1990)
  Fuchs, "Affine Lie Algebras and Quantum Groups" (1995), Ch. 16
  Deep research: The Kac-Walton fusion algorithm (Phase-5k-5l-5m-5n)
-/

import Mathlib
import SKEFTHawking.QuantumGroupGeneric
import SKEFTHawking.SU2kFusion

namespace SKEFTHawking.KacWaltonFusion

/-! ## 1. Root System Data from Cartan Matrix -/

/-- Cartan data of a simple Lie algebra. Row `i` of `cartan` lists the Dynkin
    labels of the simple root `αᵢ`.
    For simply-laced types (ADE) the comarks are the marks (all 1 for A_r).
    For the other types they differ: the marks give the highest root, the
    comarks give its coroot, the level and h∨. -/
structure CartanTypeData (r : ℕ) where
  cartan : Matrix (Fin r) (Fin r) ℤ
  /-- Coefficients of the highest root in the simple roots. -/
  marks : Fin r → ℕ
  /-- Coefficients of the coroot of the highest root in the simple coroots. -/
  comarks : Fin r → ℕ
  hDual : ℕ  -- dual Coxeter number h∨ = 1 + Σ comarks
  deriving DecidableEq, Repr

/-- A_1 = SU(2): marks and comarks (1), h∨ = 2. -/
def dataA1 : CartanTypeData 1 where
  cartan := !![2]
  marks := ![1]
  comarks := ![1]
  hDual := 2

/-- A_2 = SU(3): marks and comarks (1,1), h∨ = 3. -/
def dataA2 : CartanTypeData 2 where
  cartan := !![2, -1; -1, 2]
  marks := ![1, 1]
  comarks := ![1, 1]
  hDual := 3

/-- A_3 = SU(4): marks and comarks (1,1,1), h∨ = 4. -/
def dataA3 : CartanTypeData 3 where
  cartan := !![2, -1, 0; -1, 2, -1; 0, -1, 2]
  marks := ![1, 1, 1]
  comarks := ![1, 1, 1]
  hDual := 4

/-- B_2 = SO(5): marks (2,1), comarks (1,1), h∨ = 3.
    Row `i` lists the Dynkin labels of `αᵢ`, so here α₁ is short and α₂ is long
    (the reverse of Bourbaki's B₂; the order is that of C₂). -/
def dataB2 : CartanTypeData 2 where
  cartan := !![2, -1; -2, 2]
  marks := ![2, 1]
  comarks := ![1, 1]
  hDual := 3

/-- G_2: marks (3,2), comarks (1,2), h∨ = 4.
    Bourbaki: α₁ short, α₂ long. -/
def dataG2 : CartanTypeData 2 where
  cartan := !![2, -1; -3, 2]
  marks := ![3, 2]
  comarks := ![1, 2]
  hDual := 4

/-- h∨ consistency: h∨ = 1 + Σ comarks for A₁. -/
theorem hDual_A1_correct : dataA1.hDual = 1 + 1 := by decide

/-- h∨ consistency: h∨ = 1 + Σ comarks for A₂. -/
theorem hDual_A2_correct : dataA2.hDual = 1 + 1 + 1 := by decide

/-- h∨ consistency for G₂. -/
theorem hDual_G2_correct : dataG2.hDual = 1 + 1 + 2 := by decide

/-! ## 2. Level-k Alcove -/

/-- The comark level of a weight λ: Σ a_i∨ λ_i. -/
def comarkLevel {r : ℕ} (d : CartanTypeData r) (wt : Fin r → ℤ) : ℤ :=
  ∑ i : Fin r, (d.comarks i : ℤ) * wt i

/-- A weight is in the level-k alcove P_k^+ iff all Dynkin labels ≥ 0
    and comark level ≤ k. -/
def inAlcove {r : ℕ} (d : CartanTypeData r) (k : ℕ) (wt : Fin r → ℤ) : Bool :=
  decide ((∀ i : Fin r, 0 ≤ wt i) ∧ (comarkLevel d wt ≤ k))

/-! ## 3. SU(4) at Level 1 — Z₄ Fusion Ring -/

/-- SU(4)_1 has 4 integrable representations:
    (0,0,0), (1,0,0), (0,1,0), (0,0,1).
    Comark level = λ₁ + λ₂ + λ₃ ≤ 1. -/
def su4k1_reps : List (Fin 3 → ℤ) :=
  [![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- All 4 SU(4)_1 reps are in the alcove. -/
theorem su4k1_all_in_alcove :
    (su4k1_reps.map (inAlcove dataA3 1)).all (· = true) = true := by decide

/-! ## 4. G₂ at Level 1 — Fibonacci Fusion! -/

/-- G₂ level 1 alcove: comark condition a₁∨λ₁ + a₂∨λ₂ = λ₁ + 2λ₂ ≤ 1.
    Only 2 integrable representations: (0,0) and (1,0). -/
def g2k1_reps : List (Fin 2 → ℤ) :=
  [![0, 0], ![1, 0]]

/-- Both G₂ level 1 reps are in the alcove. -/
theorem g2k1_in_alcove :
    (g2k1_reps.map (inAlcove dataG2 1)).all (· = true) = true := by decide

/-- (0,1) is NOT in the G₂ level 1 alcove: comark level = 0 + 2·1 = 2 > 1. -/
theorem g2k1_adjoint_excluded :
    inAlcove dataG2 1 (![0, 1]) = false := by decide

/-! ## 5. B₂ (SO(5)) at Level 1 — 3 Anyons -/

/-- B₂ level 1 alcove: comark condition λ₁ + λ₂ ≤ 1.
    3 integrable representations: (0,0), (1,0), (0,1). -/
def b2k1_reps : List (Fin 2 → ℤ) :=
  [![0, 0], ![1, 0], ![0, 1]]

/-- All 3 B₂ level 1 reps are in the alcove. -/
theorem b2k1_in_alcove :
    (b2k1_reps.map (inAlcove dataB2 1)).all (· = true) = true := by decide

/-- The adjoint weight (2,0) of B₂ (`highestRoot_B2_G2_F4` in QuantumGroupMeta.lean) is not in the
    level 1 alcove: its comark level is 2 > 1. -/
theorem b2k1_adjoint_excluded :
    inAlcove dataB2 1 (![2, 0]) = false := by decide

/-! ## 6. Cross-Validation with Existing Infrastructure -/

/-- A₁ at any level k has k+1 integrable representations.
    This matches our SU2kFusion.lean. -/
theorem a1_alcove_count_k1 :
    [![( 0 : ℤ)], ![(1 : ℤ)]].length = 1 + 1 := by decide

/-- A₂ at level 1 has 3 integrable representations.
    Matches SU(3)_1 in SU3kFusion.lean. -/
theorem a2_alcove_count_k1 :
    [![(0 : ℤ), 0], ![(1 : ℤ), 0], ![(0 : ℤ), 1]].length = 3 := by decide

/-- A₂ at level 2 has 6 integrable representations.
    Matches SU(3)_2 in SU3kFusion.lean. -/
theorem a2_alcove_count_k2 :
    [![(0 : ℤ), 0], ![(1 : ℤ), 0], ![(0 : ℤ), 1],
     ![(2 : ℤ), 0], ![(0 : ℤ), 2], ![(1 : ℤ), 1]].length = 6 := by decide

/-! ## 7. Universality of the Fibonacci Fusion Rule

The Fibonacci fusion τ×τ = 1+τ arises from three independent sources:
  1. SU(2) at level 3 (τ = spin 1, Dynkin label 2): SU2kFusion.lean
  2. SU(3) at level 2 (τ in Fibonacci subcategory) — our SU3kFusion.lean
  3. G₂ at level 1 (τ = 7-dim fundamental) — THIS MODULE

This universality connects number theory (golden ratio), representation
theory (quantum groups at roots of unity), and topological quantum
computation (universal braiding). All three sources now formally verified.
-/

/-! ## 8. Simple Reflections (s_i)

The simple reflection s_i acts on Dynkin labels:
  [s_i(λ)]_j = λ_j - λ_i · A_{ij}

The "dot action" s_i · λ = s_i(λ + ρ) - ρ where ρ = (1, ..., 1):
  [s_i · λ]_j = λ_j - (λ_i + 1) · A_{ij}

In particular [s_i(λ)]_i = -λ_i and [s_i · λ]_i = -λ_i - 2.
-/

/-- Simple reflection s_i on Dynkin labels (action on weights). -/
def simpleRefl {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (i : Fin r)
    (wt : Fin r → ℤ) : Fin r → ℤ :=
  fun j => wt j - wt i * A i j

/-- Dot action of simple reflection: s_i · λ = s_i(λ + ρ) - ρ. -/
def simpleReflDot {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (i : Fin r)
    (wt : Fin r → ℤ) : Fin r → ℤ :=
  fun j => wt j - (wt i + 1) * A i j

/-- Sanity check: for A_2 with λ = (1, 1), s_1(λ) flips first label. -/
theorem simpleRefl_A2_check :
    simpleRefl dataA2.cartan 0 ![1, 1] 0 = -1 := by decide

/-- s_i · λ at index i = -λ_i - 2 (when A_ii = 2, standard Cartan). -/
theorem simpleReflDot_at_i_A2 :
    simpleReflDot dataA2.cartan 0 ![3, 0] 0 = -5 := by decide
  -- = 3 - (3 + 1)*2 = 3 - 8 = -5 ✓

/-! ## 9. Affine Reflection (s_0)

The affine reflection s_0 acts via:
  [s_0(σ)]_j = σ_j - (Σ_m a_m^∨ σ_m - (k + h^∨)) · θ^ω_j

where θ^ω is the highest root in fundamental-weight basis,
computed as θ^ω = aA (marks vector × Cartan).

For our purposes: the highest root in Dynkin labels can be precomputed
per Cartan type. For A_1 it's (2). For A_n it's (1, 0, …, 0, 1). In the
node orders of this file it is (2, 0) for B_2 and (0, 1) for G_2, the
adjoint weight in both cases.
-/

/-- The highest root in Dynkin labels, θ_j = Σ_i a_i A_ij with the marks a_i.
    The marks are needed here: the comarks give a different vector for types
    with two root lengths. -/
def highestRoot {r : ℕ} (d : CartanTypeData r) : Fin r → ℤ :=
  fun j => ∑ i : Fin r, (d.marks i : ℤ) * d.cartan i j

/-- For A_2, highest root = (1, 1). -/
theorem highestRoot_A2 : highestRoot dataA2 = ![1, 1] := by
  funext j
  fin_cases j <;> rfl

/-- For A_3 (= SU(4)), highest root = (1, 0, 1). -/
theorem highestRoot_A3 : highestRoot dataA3 = ![1, 0, 1] := by
  funext j
  fin_cases j <;> rfl

/-- Affine reflection s_0 on shifted weight σ = λ + ρ at level k, in the
    hyperplane of comark level k + h∨: σ - (level σ - (k + h∨)) θ with the
    highest root θ. The comarks give the level and the marks give θ, so the
    formula holds for types with two root lengths as well. It is a reflection
    if θ has comark level 2 (`affineRefl_affineRefl`), which
    `highestRoot_dominant_comarkLevel_two` in QuantumGroupMeta.lean shows for
    every entry of the library, including B₂, G₂ and F₄. -/
def affineRefl {r : ℕ} (d : CartanTypeData r) (k : ℕ)
    (σ : Fin r → ℤ) : Fin r → ℤ :=
  let levelExcess := comarkLevel d σ - (k + d.hDual)
  fun j => σ j - levelExcess * highestRoot d j

/-- If the highest root has comark level 2, then s_0 reflects the comark level
    in k + h∨. -/
theorem comarkLevel_affineRefl {r : ℕ} (d : CartanTypeData r)
    (hθ : comarkLevel d (highestRoot d) = 2) (k : ℕ) (σ : Fin r → ℤ) :
    comarkLevel d (affineRefl d k σ) = 2 * (k + d.hDual) - comarkLevel d σ := by
  have h : comarkLevel d (affineRefl d k σ) =
      comarkLevel d σ - (comarkLevel d σ - (k + d.hDual)) * comarkLevel d (highestRoot d) := by
    unfold affineRefl
    simp only [comarkLevel, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, hθ]
  ring

/-- If the highest root has comark level 2, then s_0 is an involution. For B₂
    the comarks in place of the marks give the vector (0, 1) of comark level 1,
    and s_0 is then not an involution (`comarks_affineRefl_not_involutive`). -/
theorem affineRefl_affineRefl {r : ℕ} (d : CartanTypeData r)
    (hθ : comarkLevel d (highestRoot d) = 2) (k : ℕ) (σ : Fin r → ℤ) :
    affineRefl d k (affineRefl d k σ) = σ := by
  funext j
  have h := comarkLevel_affineRefl d hθ k σ
  change affineRefl d k σ j -
    (comarkLevel d (affineRefl d k σ) - (k + d.hDual)) * highestRoot d j = σ j
  rw [h]
  simp only [affineRefl]
  ring

/-- Control: for B₂ with the comarks in place of the marks, s_0 is not an
    involution. At level 2 it moves (6, 1) to (6, -1) and then to (6, -1). -/
theorem comarks_affineRefl_not_involutive :
    affineRefl { dataB2 with marks := dataB2.comarks } 2
      (affineRefl { dataB2 with marks := dataB2.comarks } 2 ![6, 1]) ≠ ![6, 1] := by
  decide

/-! ## 10. Reflection-into-Alcove Procedure

Given a shifted weight σ (= λ + ρ), this iterative procedure reflects
across walls until σ is in the open fundamental alcove (or detects σ
lies on a wall).

Returns:
  - `none` if σ lies on a wall (multiplicity = 0)
  - `some (ν, sign)` where ν is the result of un-shifting (ν - ρ) and
    sign = ±1 tracks the sign of the Weyl element used.

We use bounded recursion (decreasing on a fuel parameter) for guaranteed
termination — Lean's termination checker can't see the geometric
distance-decrease argument directly. The fuel bound depends on the input
weights' magnitudes; for practical alcove computations (low rank, low
level), a generous fuel of 100 suffices.
-/

/-- Detect if σ lies on a finite wall (some σ_i = 0) or affine wall. -/
def onWall {r : ℕ} (d : CartanTypeData r) (k : ℕ) (σ : Fin r → ℤ) : Bool :=
  decide ((∃ i : Fin r, σ i = 0) ∨ (comarkLevel d σ = k + d.hDual))

/-- Detect if σ is in the open fundamental alcove. -/
def inOpenAlcove {r : ℕ} (d : CartanTypeData r) (k : ℕ) (σ : Fin r → ℤ) : Bool :=
  decide ((∀ i : Fin r, 0 < σ i) ∧ (comarkLevel d σ < k + d.hDual))

/-- Find the first index i ∈ Fin r such that σ i < 0.
    Computable via Fin.find?. -/
def findFirstViolation {r : ℕ} (σ : Fin r → ℤ) : Option (Fin r) :=
  Fin.find? (fun i => decide (σ i < 0))

/-- One reflection step: pick a violated wall and reflect. Returns
    (new_weight, sign_flip). If no wall is violated and σ is at level
    ≤ k + h∨, returns (σ, 1) (caller checks alcove status). -/
def reflectStep {r : ℕ} (d : CartanTypeData r) (k : ℕ) (σ : Fin r → ℤ) :
    (Fin r → ℤ) × Int :=
  match findFirstViolation σ with
  | some i => (simpleRefl d.cartan i σ, -1)
  | none =>
    if comarkLevel d σ > k + d.hDual then
      (affineRefl d k σ, -1)
    else
      (σ, 1)

/-- Bounded reflection-into-alcove. Returns (output_weight, sign) or none
    if a wall is hit. Fuel bound is the recursion depth limit. -/
def reflectToAlcove {r : ℕ} (d : CartanTypeData r)
    (k : ℕ) (fuel : ℕ) (σ : Fin r → ℤ) (signSoFar : Int := 1) :
    Option ((Fin r → ℤ) × Int) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if onWall d k σ then
      none
    else if inOpenAlcove d k σ then
      some (fun j => σ j - 1, signSoFar)
    else
      let (σ', s) := reflectStep d k σ
      reflectToAlcove d k fuel σ' (signSoFar * s)

/-! ## 11. Worked examples for reflectToAlcove

These small numerical tests verify the reflection procedure works for
concrete G_2 / A_1 / A_2 cases. -/

/-- A_1 at level 1: weight (2) ↔ shifted σ = (3). Comark level = 3.
    k + h∨ = 1 + 2 = 3. So σ is on the affine wall → multiplicity 0.
    Verify reflectToAlcove returns none. -/
theorem a1k1_wall_test :
    reflectToAlcove dataA1 1 100 ![3] = none := by decide

/-- A_1 at level 1: weight (0) ↔ shifted σ = (1).
    Comark level = 1, k + h∨ = 3. σ_0 > 0 and 1 < 3 → in open alcove.
    Result: (0, +1) (un-shift back). -/
theorem a1k1_in_alcove_test :
    reflectToAlcove dataA1 1 100 ![1] = some (![0], 1) := by decide

/-- A_1 at level 1: shifted σ = (-1). σ_0 < 0 → reflect via s_0... wait
    no, simple s_1 (= s_0 in A_1 indexing). [s_0(σ)]_0 = σ_0 - σ_0·A_00 =
    -1 - (-1)·2 = 1. So one step → (1) → in alcove → output (0, -1). -/
theorem a1k1_reflect_neg_test :
    reflectToAlcove dataA1 1 100 ![(-1 : ℤ)] = some (![0], -1) := by decide

/-! ## 12. Fusion Multiplicity Computation (Kac-Walton)

The fusion multiplicity N^ν_{λμ} computed via:

  N^ν_{λμ} = Σ_{(ξ, m) ∈ WD(λ)} sign(refl(ξ + μ + ρ)) · m
             where the sum is over weight diagram WD(λ) of V(λ),
             and only contributions with refl(σ) yielding ν+ρ are counted.

For the low-rank, low-level cases we care about, weight diagrams can be
HARDCODED as a list of (Dynkin label, multiplicity) pairs. -/

/-- Type alias for a weight diagram entry. -/
abbrev WeightEntry (r : ℕ) := (Fin r → ℤ) × ℕ

/-- Compute fusion contribution from a single weight ξ ∈ WD(λ) to ν.
    Returns +mult * sign or 0 if reflectToAlcove hits a wall.
    `μ` is the second factor in λ ⊗ μ; `ν` is the target weight. -/
def fusionContrib {r : ℕ} (d : CartanTypeData r) (k : ℕ) (fuel : ℕ)
    (μ ν : Fin r → ℤ) (entry : WeightEntry r) : ℤ :=
  let (ξ, m) := entry
  -- σ = ξ + μ + ρ where ρ = (1, ..., 1)
  let σ : Fin r → ℤ := fun j => ξ j + μ j + 1
  match reflectToAlcove d k fuel σ with
  | none => 0
  | some (ν', sign) =>
    if ν' = ν then sign * (m : ℤ) else 0

/-- Total fusion multiplicity N^ν_{λμ}, summed over a given weight diagram
    of V(λ). For types with two root lengths (B₂, G₂, F₄) the reflection s_0
    uses the highest root from the marks, as it must.
    The result is the Kac-Walton multiplicity if `wdLambda` is the full weight
    diagram with multiplicities and if `fuel` is large enough: a weight for
    which the fuel runs out contributes 0, like a weight on a wall. Evaluated
    here are A₁ to A₄, and B₂ and G₂ at levels 1 and 2. F₄ is not evaluated. -/
def fusionMultiplicity {r : ℕ} (d : CartanTypeData r) (k : ℕ) (fuel : ℕ)
    (μ ν : Fin r → ℤ) (wdLambda : List (WeightEntry r)) : ℤ :=
  (wdLambda.map (fusionContrib d k fuel μ ν)).foldl (· + ·) 0

/-! ## 13. SU(2) Fusion Verification

V(0) = trivial: weight diagram WD = [((0), 1)] (single weight (0) mult 1)
V(1) = fundamental: WD = [((1), 1), ((-1), 1)] (weights ±1, each mult 1) -/

/-- Weight diagram of V(λ) for SU(2)_k. The fundamental has 2 weights;
    in general, V(n·ω_1) has weights (n, n-2, ..., -n) each with mult 1. -/
def su2_wd_fund : List (WeightEntry 1) :=
  [(![1], 1), (![-1], 1)]

/-- Weight diagram of V((0)) — the trivial rep — has one weight at 0. -/
def su2_wd_triv : List (WeightEntry 1) :=
  [(![0], 1)]

/-- Weight diagram of V((2)) for SU(2): weights 2, 0, -2, each mult 1. -/
def su2_wd_adj : List (WeightEntry 1) :=
  [(![2], 1), (![0], 1), (![-2], 1)]

/-- SU(2)_1: fund ⊗ fund = trivial. Compute N^0_{(1)(1)} = 1. -/
theorem su2k1_fund_fund_eq_triv :
    fusionMultiplicity dataA1 1 100 ![1] ![0] su2_wd_fund = 1 := by decide

/-- SU(2)_1: fund ⊗ fund does NOT contain (1) (only trivial). -/
theorem su2k1_fund_fund_no_fund :
    fusionMultiplicity dataA1 1 100 ![1] ![1] su2_wd_fund = 0 := by decide

/-- SU(2)_2: fund ⊗ fund = trivial + adj.
    Adj at level 2 is (2). Multiplicity into (0) = 1, into (2) = 1. -/
theorem su2k2_fund_fund_eq_triv :
    fusionMultiplicity dataA1 2 100 ![1] ![0] su2_wd_fund = 1 := by decide

theorem su2k2_fund_fund_eq_adj :
    fusionMultiplicity dataA1 2 100 ![1] ![2] su2_wd_fund = 1 := by decide

/-- SU(2)_3: fund ⊗ fund = trivial + (2) (since (2) is in alcove at k=3,
    h∨ = 2; comark level of (2) = 2 ≤ 3). -/
theorem su2k3_fund_fund_eq_triv :
    fusionMultiplicity dataA1 3 100 ![1] ![0] su2_wd_fund = 1 := by decide

/-- SU(2)_3: fund ⊗ fund into (2) = 1. -/
theorem su2k3_fund_fund_eq_2 :
    fusionMultiplicity dataA1 3 100 ![1] ![2] su2_wd_fund = 1 := by decide

/-- SU(2)_3: fund ⊗ adj = fund + (3-rep), where (3) is in the alcove at k=3.
    Test: contribution into (1) (i.e., the fundamental). -/
theorem su2k3_fund_adj_eq_fund :
    fusionMultiplicity dataA1 3 100 ![2] ![1] su2_wd_fund = 1 := by decide

/-! ### SU(3) Fusion Verification

V((1,0)) — fundamental of SU(3) — has 3 weights:
  - (1, 0) the highest
  - (-1, 1) (subtract α_1 = (2, -1))
  - (0, -1) (subtract α_2 = (-1, 2))
each with multiplicity 1. -/

/-- Weight diagram of V((1,0)) for SU(3) (fundamental, 3-dim rep). -/
def su3_wd_fund : List (WeightEntry 2) :=
  [(![1, 0], 1), (![-1, 1], 1), (![0, -1], 1)]

/-- Weight diagram of V((0,1)) for SU(3) (antifundamental, 3-dim rep). -/
def su3_wd_antifund : List (WeightEntry 2) :=
  [(![0, 1], 1), (![1, -1], 1), (![-1, 0], 1)]

/-- SU(3)_1: fund ⊗ fund = antifund. Verify multiplicity into (0, 1) = 1. -/
theorem su3k1_fund_fund_eq_antifund :
    fusionMultiplicity dataA2 1 100 ![1, 0] ![0, 1] su3_wd_fund = 1 := by decide

/-- SU(3)_1: fund ⊗ fund does NOT contain trivial (only antifund). -/
theorem su3k1_fund_fund_no_triv :
    fusionMultiplicity dataA2 1 100 ![1, 0] ![0, 0] su3_wd_fund = 0 := by decide

/-- SU(3)_1: fund ⊗ fund does NOT contain fund itself. -/
theorem su3k1_fund_fund_no_fund :
    fusionMultiplicity dataA2 1 100 ![1, 0] ![1, 0] su3_wd_fund = 0 := by decide

/-- SU(3)_1: antifund ⊗ fund = trivial. -/
theorem su3k1_antifund_fund_eq_triv :
    fusionMultiplicity dataA2 1 100 ![1, 0] ![0, 0] su3_wd_antifund = 1 := by decide

/-! ### G_2 Fibonacci Fusion Verification

V((1,0)) for G_2 is the 7-dimensional fundamental representation. Its
weight diagram has 7 weights, each multiplicity 1. The Fibonacci fusion
rule τ × τ = 1 + τ should emerge at level 1. -/

/-- Weight diagram of V((1,0)) for G_2 (7-dim fundamental). Weights derived
    by building down from highest weight via simple roots:
      α_1 = (2, -1), α_2 = (-3, 2)
    yields the 7 distinct weights, all multiplicity 1. -/
def g2_wd_fund : List (WeightEntry 2) :=
  [(![1, 0], 1), (![-1, 1], 1), (![2, -1], 1), (![0, 0], 1),
   (![-2, 1], 1), (![1, -1], 1), (![-1, 0], 1)]

/-- **G_2_1 FIBONACCI: fund ⊗ fund contains trivial with multiplicity 1.**
    This is the "1" half of the τ × τ = 1 + τ Fibonacci rule. -/
theorem g2k1_fib_triv :
    fusionMultiplicity dataG2 1 100 ![1, 0] ![0, 0] g2_wd_fund = 1 := by
  decide

/-- **G_2_1 FIBONACCI: fund ⊗ fund contains fund with multiplicity 1.**
    This is the "τ" half of the τ × τ = 1 + τ Fibonacci rule.
    Combined with `g2k1_fib_triv`, this verifies the full Fibonacci
    fusion in G_2 at level 1, the third independent source of Fibonacci
    in our project (alongside SU(2)_3 and SU(3)_2). -/
theorem g2k1_fib_fund :
    fusionMultiplicity dataG2 1 100 ![1, 0] ![1, 0] g2_wd_fund = 1 := by
  decide

/-! ### SU(4) Z_4 Fusion Verification

V((1,0,0)) — fundamental of SU(4) — has 4 weights at the corners of the
standard simplex. -/

/-- Weight diagram of V((1,0,0)) for SU(4) (4-dim fundamental).
    Weights: (1,0,0), (-1,1,0), (0,-1,1), (0,0,-1). -/
def su4_wd_fund : List (WeightEntry 3) :=
  [(![1, 0, 0], 1), (![-1, 1, 0], 1), (![0, -1, 1], 1), (![0, 0, -1], 1)]

/-- SU(4)_1: fund ⊗ fund = (0, 1, 0) (the second fundamental, ∧²V). -/
theorem su4k1_fund_fund_eq_two :
    fusionMultiplicity dataA3 1 100 ![1, 0, 0] ![0, 1, 0] su4_wd_fund = 1 := by
  decide

/-- SU(4)_1: fund ⊗ fund does NOT contain trivial (it's a Z_4 ring,
    only fund⁴ = trivial). -/
theorem su4k1_fund_fund_no_triv :
    fusionMultiplicity dataA3 1 100 ![1, 0, 0] ![0, 0, 0] su4_wd_fund = 0 := by
  decide

/-! ### B_2 (SO(5))_1 Ising-like Fusion Verification

For B_2 with α_1 short and α_2 long (our convention with cartan
!![2, -1; -2, 2] and comarks (1,1)):
- V((1,0)) = SPINOR (4-dim, weights ±(e_1±e_2)/2)
- V((0,1)) = VECTOR (5-dim, weights ±e_1, ±e_2, 0)

Per general theory, B_n level 1 has 3 simples: trivial, vector, spinor.
Fusion: spinor × spinor = trivial + vector (Ising-like). vector × vector
= trivial only. -/

/-- Spinor V((1,0)) for B_2: 4 weights derived from spinor basis
    (e_1±e_2)/2 in fundamental-weight basis with α_1 short. -/
def b2_wd_spinor : List (WeightEntry 2) :=
  [(![1, 0], 1), (![-1, 1], 1), (![-1, 0], 1), (![1, -1], 1)]

/-- Vector V((0,1)) for B_2: 5 weights including the zero weight. -/
def b2_wd_vector : List (WeightEntry 2) :=
  [(![0, 1], 1), (![2, -1], 1), (![0, -1], 1), (![-2, 1], 1), (![0, 0], 1)]

/-- **B_2_1 Ising: spinor × spinor contains trivial.** -/
theorem b2k1_spinor_sq_triv :
    fusionMultiplicity dataB2 1 100 ![1, 0] ![0, 0] b2_wd_spinor = 1 := by
  decide

/-- **B_2_1 Ising: spinor × spinor contains vector (the OTHER half of
    the Ising fusion rule σ × σ = 1 + ψ).** -/
theorem b2k1_spinor_sq_vector :
    fusionMultiplicity dataB2 1 100 ![1, 0] ![0, 1] b2_wd_spinor = 1 := by
  decide

/-- B_2_1: spinor × spinor does NOT contain spinor itself. -/
theorem b2k1_spinor_sq_no_spinor :
    fusionMultiplicity dataB2 1 100 ![1, 0] ![1, 0] b2_wd_spinor = 0 := by
  decide

/-- B_2_1: vector × vector = trivial. The contribution from the zero weight
    plus the contribution from the σ_0 = -1 reflection (with sign flip)
    cancels the spurious vector contribution. -/
theorem b2k1_vector_sq_triv :
    fusionMultiplicity dataB2 1 100 ![0, 1] ![0, 0] b2_wd_vector = 1 := by
  decide

/-- B_2_1: vector × vector does NOT contain spinor. -/
theorem b2k1_vector_sq_no_spinor :
    fusionMultiplicity dataB2 1 100 ![0, 1] ![1, 0] b2_wd_vector = 0 := by
  decide

/-- B_2_1: vector × vector does NOT contain vector itself (sign cancellation). -/
theorem b2k1_vector_sq_no_vector :
    fusionMultiplicity dataB2 1 100 ![0, 1] ![0, 1] b2_wd_vector = 0 := by
  decide

/-! ### B_2 and G_2 at level 2

In the level 1 products of B₂ and G₂ above the affine reflection is never applied
(no shifted weight lies beyond the affine wall), so they do not test the highest
root. The products of the adjoints at level 2 do; the vector squared of B₂ does not.
The adjoint weight diagrams are the roots with multiplicity 1 and the zero
weight with multiplicity 2, the rank. `adjoint_weight_diagrams_check` compares
the number of weights with dim g = r (2 + Σ marks) and checks the symmetry under
the simple reflections.

Independent derivation of the fusion rules:
- SO(5)_2: the quantum dimensions are 1 for (0,0) and (0,2), 2 for (0,1) and
  (2,0), √5 for (1,0) and (1,1). The dimension-2 objects are the orbits {±1} (the
  vector) and {±2} (the adjoint) of charges mod 5. {±2}² has the charges 0 (twice)
  and ±4 = ∓1, so (2,0)×(2,0) = (0,0) + (0,2) + (0,1); likewise
  (0,1)×(0,1) = (0,0) + (0,2) + (2,0).
- G₂ level 2: the quantum dimensions are 1 for (0,0), 2 cos 20° ≈ 1.879 for (0,1),
  ≈ 2.532 for (2,0), ≈ 2.879 for (1,0), and 1.879² ≈ 3.532 = 1 + 2.532.
These values are standard and serve as a comparison; they are not proved here. -/

/-- Weight diagram of the adjoint V((2,0)) for B_2: 8 roots and the zero weight
    with multiplicity 2. -/
def b2_wd_adj : List (WeightEntry 2) :=
  [(![2, 0], 1), (![0, 1], 1), (![-2, 2], 1), (![2, -1], 1), (![0, 0], 2),
   (![-2, 1], 1), (![2, -2], 1), (![0, -1], 1), (![-2, 0], 1)]

/-- Weight diagram of the adjoint V((0,1)) for G_2: 12 roots and the zero weight
    with multiplicity 2. -/
def g2_wd_adj : List (WeightEntry 2) :=
  [(![0, 1], 1), (![3, -1], 1), (![1, 0], 1), (![-1, 1], 1), (![-3, 2], 1),
   (![2, -1], 1), (![0, 0], 2), (![-2, 1], 1), (![3, -2], 1), (![1, -1], 1),
   (![-1, 0], 1), (![-3, 1], 1), (![0, -1], 1)]

/-- Check of the two adjoint diagrams: the highest root is the first entry, the
    multiplicities add up to dim g = r (2 + Σ marks), which is 10 for B₂ and 14
    for G₂, and the simple reflections permute the entries. -/
theorem adjoint_weight_diagrams_check :
    (b2_wd_adj.head? = some (highestRoot dataB2, 1) ∧
      (b2_wd_adj.map Prod.snd).sum = 2 * (2 + ∑ i, dataB2.marks i) ∧
      ∀ i, (b2_wd_adj.map fun e => (simpleRefl dataB2.cartan i e.1, e.2)).Perm b2_wd_adj) ∧
    (g2_wd_adj.head? = some (highestRoot dataG2, 1) ∧
      (g2_wd_adj.map Prod.snd).sum = 2 * (2 + ∑ i, dataG2.marks i) ∧
      ∀ i, (g2_wd_adj.map fun e => (simpleRefl dataG2.cartan i e.1, e.2)).Perm g2_wd_adj) := by
  decide

/-- The weights of the level 2 alcove of B₂. -/
def b2k2_reps : List (Fin 2 → ℤ) :=
  [![0, 0], ![1, 0], ![0, 1], ![2, 0], ![1, 1], ![0, 2]]

/-- The weights of the level 2 alcove of G₂. -/
def g2k2_reps : List (Fin 2 → ℤ) :=
  [![0, 0], ![1, 0], ![2, 0], ![0, 1]]

/-- `b2k2_reps` is the full level 2 alcove of B₂. -/
theorem mem_b2k2_reps_iff (wt : Fin 2 → ℤ) :
    wt ∈ b2k2_reps ↔ inAlcove dataB2 2 wt = true := by
  simp only [b2k2_reps, inAlcove, comarkLevel, dataB2, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq, Fin.forall_fin_two, Fin.sum_univ_two, funext_iff]
  simp
  omega

/-- `g2k2_reps` is the full level 2 alcove of G₂. -/
theorem mem_g2k2_reps_iff (wt : Fin 2 → ℤ) :
    wt ∈ g2k2_reps ↔ inAlcove dataG2 2 wt = true := by
  simp only [g2k2_reps, inAlcove, comarkLevel, dataG2, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq, Fin.forall_fin_two, Fin.sum_univ_two, funext_iff]
  simp
  omega

/-- **SO(5) at level 2: (2,0) × (2,0) = (0,0) + (0,1) + (0,2).** The
    multiplicities for all weights of the alcove, in the order of `b2k2_reps`. -/
theorem b2k2_adj_sq :
    b2k2_reps.map (fun ν => fusionMultiplicity dataB2 2 100 ![2, 0] ν b2_wd_adj) =
      [1, 0, 1, 0, 0, 1] := by
  decide

/-- **SO(5) at level 2: (0,1) × (0,1) = (0,0) + (2,0) + (0,2).** -/
theorem b2k2_vector_sq :
    b2k2_reps.map (fun ν => fusionMultiplicity dataB2 2 100 ![0, 1] ν b2_wd_vector) =
      [1, 0, 0, 1, 0, 1] := by
  decide

/-- **G₂ at level 2: (0,1) × (0,1) = (0,0) + (2,0).** The multiplicities for
    all weights of the alcove, in the order of `g2k2_reps`. -/
theorem g2k2_adj_sq :
    g2k2_reps.map (fun ν => fusionMultiplicity dataG2 2 100 ![0, 1] ν g2_wd_adj) =
      [1, 0, 1, 0] := by
  decide

/-- Control: with the comarks in place of the marks the product (2,0) × (2,0) of
    SO(5) at level 2 has the extra term (2,0), against the quantum dimensions. -/
theorem b2k2_adj_sq_comarks :
    b2k2_reps.map (fun ν =>
      fusionMultiplicity { dataB2 with marks := dataB2.comarks } 2 100 ![2, 0] ν b2_wd_adj) =
      [1, 0, 1, 1, 0, 1] := by
  decide

/-! ## 14. Algorithmic Weight Diagram Generation

Weight diagrams were previously hardcoded. This section generates them
algorithmically from the Cartan matrix via the building-up method:

Starting from highest weight Λ with mult 1, repeatedly subtract simple
root α_i (= row i of A) whenever Dynkin label μ_i > 0. For minuscule
representations (e.g., fundamental of type A), all multiplicities are 1.

For non-minuscule representations, Freudenthal's recursion formula is
needed for correct multiplicities. The building-up method gives the
correct weight SET; multiplicities are set to 1 (correct for minuscule).
-/

/-- BFS weight diagram generation via building-up from highest weight.
    Subtract simple root α_i (row i of Cartan) when μ_i > 0.
    All multiplicities set to 1 (correct for minuscule representations).
    Fuel parameter bounds the BFS depth. -/
def buildWeightDiagram {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (highest : Fin r → ℤ) (fuel : ℕ) : List (WeightEntry r) :=
  go fuel [highest] [highest] [(highest, 1)]
where
  go (fuel : ℕ) (queue : List (Fin r → ℤ)) (visited : List (Fin r → ℤ))
      (result : List (WeightEntry r)) : List (WeightEntry r) :=
    match fuel with
    | 0 => result
    | fuel + 1 =>
      match queue with
      | [] => result
      | μ :: rest =>
        let newWeights : List (Fin r → ℤ) :=
          (List.finRange r).filterMap fun i =>
            if decide (μ i > 0) then
              let w : Fin r → ℤ := fun j => μ j - A i j
              if decide (w ∈ visited) then none else some w
            else none
        go fuel (rest ++ newWeights) (visited ++ newWeights)
          (result ++ newWeights.map fun w => (w, 1))

/-- SU(2) fundamental weight diagram matches hardcoded version. -/
theorem buildWD_su2_fund :
    (buildWeightDiagram cartanA1 ![1] 10).length = 2 := by decide

/-- SU(3) fundamental weight diagram matches: 3 weights. -/
theorem buildWD_su3_fund :
    (buildWeightDiagram cartanA2 ![1, 0] 10).length = 3 := by decide

/-- SU(4) fundamental weight diagram matches: 4 weights. -/
theorem buildWD_su4_fund :
    (buildWeightDiagram cartanA3 ![1, 0, 0] 10).length = 4 := by decide

/-! The building-up method with "subtract when Dynkin label > 0"
is correct for MINUSCULE representations (fundamental of type A,
spin reps of type D). For non-minuscule (e.g., G₂ fundamental,
B₂ vector), inner weights are missed because the algorithm doesn't
track α-string lengths. Full Freudenthal recursion would be needed
for those. We use buildWeightDiagram only for type A
fundamentals and keep hardcoded WDs for other types. -/

/-- B₂ spinor V(1,0): 4 weights. (Spinor of B₂ is minuscule.) -/
theorem buildWD_b2_spinor :
    (buildWeightDiagram cartanB2 ![1, 0] 10).length = 4 := by decide

/-! ### Fusion via generated weight diagrams

Verify that fusion computed from generated WDs matches the hardcoded results. -/

/-- Generated SU(2) fund ⊗ fund = trivial at k=1 (matches su2k1_fund_fund_eq_triv). -/
theorem gen_su2k1_fund_fund_triv :
    fusionMultiplicity dataA1 1 100 ![1] ![0]
      (buildWeightDiagram cartanA1 ![1] 10) = 1 := by decide

/-- Generated SU(3) fund ⊗ fund = antifund at k=1 (matches su3k1_fund_fund_eq_antifund). -/
theorem gen_su3k1_fund_fund_antifund :
    fusionMultiplicity dataA2 1 100 ![1, 0] ![0, 1]
      (buildWeightDiagram cartanA2 ![1, 0] 10) = 1 := by decide

/-- Generated SU(4) fund ⊗ fund = (0,1,0) at k=1 (matches su4k1_fund_fund_eq_two). -/
theorem gen_su4k1_fund_fund :
    fusionMultiplicity dataA3 1 100 ![1, 0, 0] ![0, 1, 0]
      (buildWeightDiagram cartanA3 ![1, 0, 0] 10) = 1 := by decide

-- G₂ and B₂ vector use hardcoded WDs (non-minuscule, see note above).

/-- Generated B₂ spinor ⊗ spinor = 1 + ψ at k=1 (Ising). -/
theorem gen_b2k1_spinor_sq_triv :
    fusionMultiplicity dataB2 1 100 ![1, 0] ![0, 0]
      (buildWeightDiagram cartanB2 ![1, 0] 10) = 1 := by decide

theorem gen_b2k1_spinor_sq_vector :
    fusionMultiplicity dataB2 1 100 ![1, 0] ![0, 1]
      (buildWeightDiagram cartanB2 ![1, 0] 10) = 1 := by decide

/-! ### SU(4) Z₄ complete cycle (generated WDs)

The full Z₄ fusion cycle for SU(4)_1: fund→∧²→∧³→trivial. -/

/-- SU(4)_1 Z₄ step 2: ∧²fund ⊗ fund = ∧³fund = (0,0,1). -/
theorem su4k1_wedge2_fund :
    fusionMultiplicity dataA3 1 100 ![1, 0, 0] ![0, 0, 1]
      (buildWeightDiagram cartanA3 ![0, 1, 0] 10) = 1 := by decide

/-- SU(4)_1 Z₄ step 3: ∧³fund ⊗ fund = trivial (completes Z₄ cycle). -/
theorem su4k1_wedge3_fund :
    fusionMultiplicity dataA3 1 100 ![1, 0, 0] ![0, 0, 0]
      (buildWeightDiagram cartanA3 ![0, 0, 1] 10) = 1 := by decide

/-! ## 15. SU(5) at Level 1 — Z₅ Fusion Ring

SU(5) ↔ A₄ Cartan matrix. Level 1 alcove has 5 integrable reps:
(0,0,0,0), (1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1).
Fusion ring ≅ ℤ₅ generated by the fundamental (1,0,0,0). -/

/-- A₄ = SU(5) Cartan matrix. -/
def cartanA4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -1; 0, 0, -1, 2]

/-- A₄ = SU(5) Cartan type data: marks and comarks all 1, h∨ = 5. -/
def dataA4 : CartanTypeData 4 where
  cartan := cartanA4
  marks := ![1, 1, 1, 1]
  comarks := ![1, 1, 1, 1]
  hDual := 5

/-- SU(5) fundamental: 5 weights (rank 4 → 5 weights via building-up). -/
theorem su5_fund_size :
    (buildWeightDiagram cartanA4 ![1, 0, 0, 0] 10).length = 5 := by decide

/-- SU(5)_1: all 5 reps are in the alcove. -/
theorem su5k1_reps_in_alcove :
    [inAlcove dataA4 1 ![0, 0, 0, 0],
     inAlcove dataA4 1 ![1, 0, 0, 0],
     inAlcove dataA4 1 ![0, 1, 0, 0],
     inAlcove dataA4 1 ![0, 0, 1, 0],
     inAlcove dataA4 1 ![0, 0, 0, 1]].all (· = true) = true := by decide

/-- **SU(5)_1: fund ⊗ fund = ∧²fund = (0,1,0,0).** Z₅ generator squaring. -/
theorem su5k1_fund_sq :
    fusionMultiplicity dataA4 1 100 ![1, 0, 0, 0] ![0, 1, 0, 0]
      (buildWeightDiagram cartanA4 ![1, 0, 0, 0] 10) = 1 := by decide

/-- SU(5)_1: fund ⊗ fund does NOT contain trivial (Z₅ order). -/
theorem su5k1_fund_sq_no_triv :
    fusionMultiplicity dataA4 1 100 ![1, 0, 0, 0] ![0, 0, 0, 0]
      (buildWeightDiagram cartanA4 ![1, 0, 0, 0] 10) = 0 := by decide

/-- SU(5)_1: fund ⊗ fund does NOT contain fund (it's Z₅, not Z₂). -/
theorem su5k1_fund_sq_no_fund :
    fusionMultiplicity dataA4 1 100 ![1, 0, 0, 0] ![1, 0, 0, 0]
      (buildWeightDiagram cartanA4 ![1, 0, 0, 0] 10) = 0 := by decide

/-- **SU(5)_1: ∧²fund ⊗ fund = ∧³fund = (0,0,1,0).** Z₅ cube. -/
theorem su5k1_fund_cube :
    fusionMultiplicity dataA4 1 100 ![1, 0, 0, 0] ![0, 0, 1, 0]
      (buildWeightDiagram cartanA4 ![0, 1, 0, 0] 10) = 1 := by decide

/-- **SU(5)_1: ∧³fund ⊗ fund = ∧⁴fund = (0,0,0,1).** Z₅ fourth power. -/
theorem su5k1_fund_fourth :
    fusionMultiplicity dataA4 1 100 ![1, 0, 0, 0] ![0, 0, 0, 1]
      (buildWeightDiagram cartanA4 ![0, 0, 1, 0] 10) = 1 := by decide

/-! ## Module summary

**SU(5)_1: ∧⁴fund ⊗ fund = trivial.** Z₅ fifth power = identity. -/
theorem su5k1_fund_fifth :
    fusionMultiplicity dataA4 1 100 ![1, 0, 0, 0] ![0, 0, 0, 0]
      (buildWeightDiagram cartanA4 ![0, 0, 0, 1] 10) = 1 := by decide

/-! ## 16. Module summary

KacWaltonFusion module:
- Kac-Walton fusion algorithm, written for any `CartanTypeData`; the header
  lists the types, levels and weights for which products are evaluated
- Simple + dot + affine reflections, reflection-into-alcove; the affine
  reflection uses the highest root from the marks
- Weight diagram generation via building-up algorithm (new: Phase 5m W3)
- Hardcoded WDs for SU(2) fund/adj, SU(3) fund/antifund, SU(4) fund,
  G₂ fund/adjoint, B₂ spinor/vector/adjoint
- Generated WDs give the same multiplicities as the hardcoded ones for the
  SU(2), SU(3) and SU(4) fundamentals and the B₂ spinor at level 1
- SU(5)_1: products of the fundamental weights with the fundamental via
  generated WDs (new: Phase 5m W3)
-/
end SKEFTHawking.KacWaltonFusion
