/-
The toric code on an `L × L` torus, and its noise threshold.

Qubits sit on the edges of the square lattice `ZMod L × ZMod L`: `((x, y), false)`
is the horizontal edge from `(x, y)` to `(x + 1, y)`, and `((x, y), true)` the
vertical edge from `(x, y)` to `(x, y + 1)`. The `X`-type checks are the vertex
stars and the `Z`-type checks the faces. The matrices are written as sums of
indicators, so the definitions make sense for every `L ≥ 1`; for `L ≥ 2` each
check contains four distinct edges.

* `distanceAtLeast`: every nontrivial logical operator has weight at least `L`,
  and `exists_logical_card_eq` gives a `Z`-type one of weight `L`.
* `toric_measure_failure_le`: local stochastic noise at rate `p < 1/(10e)²`,
  one round of perfect syndrome measurement and separate minimum-weight decoding
  of the two types give failure probability at most
  `(4/5) L² (p/p₀)^(L/2) / (1 - (p/p₀)^(1/2))`.
* `exists_forall_toric_failure_le`: below `p₀` the failure probability is
  arbitrarily small for large `L`, uniformly over all such noise.

`p₀ = 1/(10e)² > 1.353 × 10⁻³`. This lower bound on the threshold comes from a
count of connected sets that ignores the lattice geometry; `ToricMatchingThreshold`
counts paths instead and has `1/36`. For independent
bit flips the threshold of minimum-weight decoding is found numerically at
`0.1031 ± 0.0001`, the zero-temperature transition of the random-bond Ising
model (Wang, Harrington and Preskill, arXiv:quant-ph/0207088).
-/

import SKEFTHawking.FaultTolerance.BoundedDegreeThreshold

namespace SKEFTHawking.FaultTolerance.ToricCode

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

variable (L : ℕ)

/-- Vertices, and faces labelled by their lower left corner. -/
abbrev Site := ZMod L × ZMod L

/-- Edges: `false` for horizontal, `true` for vertical. -/
abbrev Edge := Site L × Bool

variable {L}

/-- Vertex checks: the edges `(x,y) → (x+1,y)`, `(x-1,y) → (x,y)`,
`(x,y) → (x,y+1)` and `(x,y-1) → (x,y)` at the vertex `(x,y)`. -/
def starMatrix : Matrix (Site L) (Edge L) (ZMod 2) := fun s e =>
  match e with
  | (a, false) => (if a = s then 1 else 0) + if a = (s.1 - 1, s.2) then 1 else 0
  | (a, true) => (if a = s then 1 else 0) + if a = (s.1, s.2 - 1) then 1 else 0

/-- Face checks: the four edges around the face with lower left corner `s`. -/
def faceMatrix : Matrix (Site L) (Edge L) (ZMod 2) := fun s e =>
  match e with
  | (a, false) => (if s = a then 1 else 0) + if s = (a.1, a.2 - 1) then 1 else 0
  | (a, true) => (if s = a then 1 else 0) + if s = (a.1 - 1, a.2) then 1 else 0

theorem starMatrix_mulVec [NeZero L] (c : Edge L → ZMod 2) (s : Site L) :
    (starMatrix *ᵥ c) s = c (s, false) + c ((s.1 - 1, s.2), false) +
      (c (s, true) + c ((s.1, s.2 - 1), true)) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool, starMatrix, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
    sum_ite_eq', mem_univ, ite_true]
  ring

theorem sum_smul_faceMatrix [NeZero L] (f : Site L → ZMod 2) (a : Site L) :
    (∑ s, f s • (faceMatrix s : Edge L → ZMod 2)) (a, false) = f a + f (a.1, a.2 - 1) ∧
    (∑ s, f s • (faceMatrix s : Edge L → ZMod 2)) (a, true) = f a + f (a.1 - 1, a.2) := by
  constructor <;>
  · rw [Finset.sum_apply]
    simp [faceMatrix, mul_add, sum_add_distrib]

/-! ### Functions on a cycle -/

/-- A function on the cycle with zero sum is a difference. -/
theorem exists_primitive [NeZero L] (a : ZMod L → ZMod 2) (ha : ∑ x, a x = 0) :
    ∃ f : ZMod L → ZMod 2, ∀ x, f x + f (x - 1) = a x := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  -- partial sums over representatives
  let S : ℕ → ZMod 2 := fun k => ∑ j ∈ range k, a (j : ZMod (n + 1))
  have hS : S (n + 1) = 0 := by
    rw [← ha]
    exact (Fin.sum_univ_eq_sum_range (fun j => a (j : ZMod (n + 1))) (n + 1)).symm.trans
      (sum_congr rfl fun i _ => by
        congr 1; exact Fin.cast_val_eq_self i)
  refine ⟨fun x => S (x.val + 1), fun x => ?_⟩
  have hstep : S (x.val + 1) = S x.val + a x := by
    simp only [S, sum_range_succ, ZMod.natCast_zmod_val]
  have hprev : S ((x - 1).val + 1) = S x.val := by
    by_cases hx : x = 0
    · subst hx
      have : (0 - 1 : ZMod (n + 1)).val = n := by rw [zero_sub]; exact ZMod.val_neg_one n
      rw [this, hS, ZMod.val_zero]; simp [S]
    · have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx ((ZMod.val_eq_zero x).1 h)
      have h1 : (x - 1).val = x.val - 1 := by
        have hx' : x - 1 = ((x.val - 1 : ℕ) : ZMod (n + 1)) := by
          rw [Nat.cast_sub hpos, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [hx', ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt x; omega)]
      rw [h1, Nat.sub_add_cancel hpos]
  simp only [hstep, hprev]
  rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]

/-- A function on the cycle with zero differences is constant. -/
theorem const_of_diff_zero [NeZero L] {a : ZMod L → ZMod 2} (h : ∀ x, a x + a (x - 1) = 0)
    (x y : ZMod L) : a x = a y := by
  have key : ∀ n : ℕ, a (n : ZMod L) = a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h ((n + 1 : ℕ) : ZMod L)
      rw [Nat.cast_succ, add_sub_cancel_right, ih] at this
      rw [Nat.cast_succ]
      exact CharTwo.add_eq_zero.1 this
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, key, key]

theorem sum_shift [NeZero L] (a : ZMod L → ZMod 2) : ∑ x, a (x - 1) = ∑ x, a x :=
  Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ => rfl

/-! ### Distance -/

/-- A cycle with zero winding numbers is a sum of faces. -/
theorem mem_rowSpace_of_winding_zero [NeZero L] {c : Edge L → ZMod 2}
    (hc : starMatrix *ᵥ c = 0) {x₀ y₀ : ZMod L} (hA : ∑ y, c ((x₀, y), false) = 0)
    (hB : ∑ x, c ((x, y₀), true) = 0) : c ∈ CSSCode.rowSpace (faceMatrix (L := L)) := by
  have hstar : ∀ x y : ZMod L, c ((x, y), false) + c ((x - 1, y), false) +
      (c ((x, y), true) + c ((x, y - 1), true)) = 0 := fun x y => by
    have := congrFun hc (x, y)
    rwa [starMatrix_mulVec] at this
  -- the horizontal winding number does not depend on the column
  have hA' : ∀ x, ∑ y, c ((x, y), false) = 0 := fun x => by
    rw [← hA]
    refine const_of_diff_zero (a := fun x => ∑ y, c ((x, y), false)) (fun x => ?_) x x₀
    have h1 : ∑ y, (c ((x, y), false) + c ((x - 1, y), false) +
        (c ((x, y), true) + c ((x, y - 1), true))) = 0 := sum_eq_zero fun y _ => hstar x y
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_shift (fun y => c ((x, y), true)), CharTwo.add_self_eq_zero, add_zero] at h1
    exact h1
  choose f₀ hf₀ using fun x => exists_primitive (fun y => c ((x, y), false)) (hA' x)
  -- what is left on the vertical edges depends on the column only
  let u : ZMod L → ZMod L → ZMod 2 := fun x y => c ((x, y), true) + f₀ x y + f₀ (x - 1) y
  have hu : ∀ x y, u x y = u x y₀ := fun x y => by
    refine const_of_diff_zero (a := u x) (fun y => ?_) y y₀
    have h1 := hstar x y
    rw [← hf₀ x y, ← hf₀ (x - 1) y] at h1
    simp only [u]
    rw [← h1]; ring
  have hB' : ∑ x, u x y₀ = 0 := by
    simp only [u, sum_add_distrib, hB]
    rw [sum_shift (fun x => f₀ x y₀), zero_add, CharTwo.add_self_eq_zero]
  obtain ⟨g, hg⟩ := exists_primitive (fun x => u x y₀) hB'
  have hfinal : c = ∑ s : Site L, (f₀ s.1 s.2 + g s.1) • (faceMatrix s : Edge L → ZMod 2) := by
    funext ⟨⟨x, y⟩, b⟩
    obtain ⟨h1, h2⟩ := sum_smul_faceMatrix (fun s : Site L => f₀ s.1 s.2 + g s.1) (x, y)
    cases b
    · rw [h1]
      calc c ((x, y), false) = f₀ x y + f₀ x (y - 1) + (g x + g x) := by
            rw [CharTwo.add_self_eq_zero, add_zero]; exact (hf₀ x y).symm
        _ = _ := by ring
    · rw [h2]
      have h3 : g x + g (x - 1) = u x y := (hg x).trans (hu x y).symm
      calc c ((x, y), true) = c ((x, y), true) + (f₀ x y + f₀ x y) +
              (f₀ (x - 1) y + f₀ (x - 1) y) := by
            rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
        _ = f₀ x y + f₀ (x - 1) y + u x y := by simp only [u]; ring
        _ = _ := by rw [← h3]; ring
  rw [hfinal]
  exact Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- With fewer than `L` nonzero entries, some line of edges is missed. -/
private theorem exists_line_zero [NeZero L] {c : Edge L → ZMod 2} (h : (binSupp c).card < L)
    (π : Edge L → ZMod L) : ∃ t, ∀ e, π e = t → c e = 0 := by
  classical
  have h1 : ((binSupp c).image π).card < (univ : Finset (ZMod L)).card := by
    rw [card_univ, ZMod.card]; exact card_image_le.trans_lt h
  obtain ⟨t, -, ht⟩ := exists_mem_notMem_of_card_lt_card h1
  refine ⟨t, fun e he => ?_⟩
  by_contra hne
  exact ht (mem_image.2 ⟨e, mem_binSupp.2 hne, he⟩)

theorem le_card_of_star [NeZero L] {c : Edge L → ZMod 2} (hc : starMatrix *ᵥ c = 0)
    (hW : c ∉ CSSCode.rowSpace (faceMatrix (L := L))) : L ≤ (binSupp c).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x₀, hx⟩ := exists_line_zero hlt fun e => e.1.1
  obtain ⟨y₀, hy⟩ := exists_line_zero hlt fun e => e.1.2
  exact hW (mem_rowSpace_of_winding_zero hc (x₀ := x₀) (y₀ := y₀)
    (sum_eq_zero fun y _ => hx _ rfl) (sum_eq_zero fun x _ => hy _ rfl))

/-! ### Duality -/

/-- The map exchanging the lattice with its dual: it exchanges horizontal and
vertical edges and inverts the torus through the origin. -/
def dual : Edge L ≃ Edge L where
  toFun e := (-e.1, !e.2)
  invFun e := (-e.1, !e.2)
  left_inv e := by simp
  right_inv e := by simp

theorem faceMatrix_dual (s : Site L) (e : Edge L) :
    faceMatrix (-s) (dual e) = starMatrix s e := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  obtain ⟨a, b'⟩ := s
  have h1 : ∀ u v : ZMod L, (-u = -v) = (v = u) := fun u v => by rw [neg_inj]; exact propext eq_comm
  have h2 : ∀ u v : ZMod L, (-u = -v - 1) = (v = u - 1) := fun u v => by
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · linear_combination h
    · rw [h]; ring
  cases b <;> simp [faceMatrix, starMatrix, dual, Prod.ext_iff, h1, h2]

theorem starMatrix_dual (s : Site L) (e : Edge L) :
    starMatrix (-s) (dual e) = faceMatrix s e := by
  have h := faceMatrix_dual (-s) (dual e)
  rw [neg_neg] at h
  rw [← h]
  congr 1
  exact dual.left_inv e

/-- Composing with the duality turns face syndromes into vertex syndromes. -/
theorem starMatrix_mulVec_dual [NeZero L] (c : Edge L → ZMod 2) (s : Site L) :
    (starMatrix *ᵥ (c ∘ dual)) s = (faceMatrix *ᵥ c) (-s) := by
  simp only [mulVec, dotProduct]
  exact Fintype.sum_equiv dual _ _ fun e => by rw [faceMatrix_dual]; rfl

theorem mem_rowSpace_dual {c : Edge L → ZMod 2}
    (h : c ∘ dual ∈ CSSCode.rowSpace (faceMatrix (L := L))) :
    c ∈ CSSCode.rowSpace (starMatrix (L := L)) := by
  have hle : CSSCode.rowSpace (faceMatrix (L := L)) ≤
      (CSSCode.rowSpace (starMatrix (L := L))).comap
        (LinearMap.funLeft (ZMod 2) (ZMod 2) (dual (L := L))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    refine Submodule.subset_span ⟨-s, funext fun e => ?_⟩
    simpa using (faceMatrix_dual (-s) e).symm
  have h1 := hle h
  have h2 : LinearMap.funLeft (ZMod 2) (ZMod 2) (dual (L := L)) (c ∘ dual) = c := by
    funext e
    exact congrArg c (dual.left_inv e)
  rwa [Submodule.mem_comap, h2] at h1

theorem card_binSupp_dual [NeZero L] (c : Edge L → ZMod 2) :
    (binSupp (c ∘ dual)).card = (binSupp c).card :=
  card_equiv dual fun e => by simp

/-! ### The code -/

theorem starMatrix_mul_faceMatrix_transpose [NeZero L] :
    starMatrix (L := L) * (faceMatrix (L := L))ᵀ = 0 := by
  ext s t
  change (starMatrix *ᵥ (faceMatrix t : Edge L → ZMod 2)) s = 0
  rw [starMatrix_mulVec]
  simp only [faceMatrix]
  have h2 : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  generalize (if t = s then (1 : ZMod 2) else 0) = p
  generalize (if t = (s.1, s.2 - 1) then (1 : ZMod 2) else 0) = q
  generalize (if t = (s.1 - 1, s.2) then (1 : ZMod 2) else 0) = r
  generalize (if t = (s.1 - 1, s.2 - 1) then (1 : ZMod 2) else 0) = z
  linear_combination h2 p + h2 q + h2 r + h2 z

/-- The toric code. -/
def code (L : ℕ) [NeZero L] : CSSCode (Site L) (Site L) (Edge L) where
  HX := starMatrix
  HZ := faceMatrix
  orthogonal := starMatrix_mul_faceMatrix_transpose

/-- Every nontrivial logical operator of the toric code has weight at least `L`. -/
theorem distanceAtLeast (L : ℕ) [NeZero L] : (code L).DistanceAtLeast L := by
  refine ⟨fun c hc hW => ?_, fun c hc hW => le_card_of_star hc hW⟩
  rw [← card_binSupp_dual]
  refine le_card_of_star ?_ fun h => hW (mem_rowSpace_dual h)
  funext s
  rw [starMatrix_mulVec_dual]
  exact congrFun hc _

/-- The horizontal loop is a nontrivial `Z`-type logical operator of weight `L`, so the
bound of `distanceAtLeast` is attained and the code is not trivial. -/
theorem exists_logical_card_eq (L : ℕ) [NeZero L] :
    ∃ c : Edge L → ZMod 2, (code L).HX *ᵥ c = 0 ∧ c ∉ CSSCode.rowSpace (code L).HZ ∧
      (binSupp c).card = L := by
  classical
  refine ⟨fun e => if e.1.2 = 0 ∧ e.2 = false then 1 else 0, ?_, fun h => ?_, ?_⟩
  · funext s
    change (starMatrix *ᵥ _) s = 0
    rw [starMatrix_mulVec]
    simp only [and_true, Bool.true_eq_false, and_false, ite_false, add_zero]
    exact CharTwo.add_self_eq_zero _
  · -- the winding number vanishes on faces and is one on the loop
    let φ : (Edge L → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      ∑ y, LinearMap.proj (((0, y), false) : Edge L)
    have hφ : ∀ c : Edge L → ZMod 2, φ c = ∑ y, c ((0, y), false) := fun c => by
      simp [φ]
    have hle : CSSCode.rowSpace (code L).HZ ≤ LinearMap.ker φ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, rfl⟩
      change φ (faceMatrix s) = 0
      rw [hφ]
      simp only [faceMatrix, sum_add_distrib]
      rw [sum_shift (fun y => if s = ((0 : ZMod L), y) then (1 : ZMod 2) else 0)]
      exact CharTwo.add_self_eq_zero _
    have h1 : φ _ = 0 := hle h
    rw [hφ] at h1
    simp at h1
  · have : binSupp (fun e : Edge L => if e.1.2 = 0 ∧ e.2 = false then (1 : ZMod 2) else 0) =
        univ.image fun x : ZMod L => (((x, 0), false) : Edge L) := by
      ext ⟨⟨x, y⟩, b⟩
      simp only [mem_binSupp, mem_image, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · intro h
        by_cases hy : y = 0 ∧ b = false
        · exact ⟨x, ⟨rfl, hy.1.symm⟩, hy.2.symm⟩
        · exact absurd (ite_eq_right hy) h
      · rintro ⟨x', ⟨-, hy⟩, hb⟩
        simp [← hy, ← hb]
    have hinj : Function.Injective fun x : ZMod L => (((x, 0), false) : Edge L) :=
      fun x y h => congrArg (fun e : Edge L => e.1.1) h
    rw [this, card_image_of_injective _ hinj, card_univ, ZMod.card]

theorem starMatrix_row_card [NeZero L] (s : Site L) :
    (univ.filter fun e : Edge L => starMatrix s e ≠ 0).card ≤ 4 := by
  classical
  refine (card_le_card (t := {(s, false), ((s.1 - 1, s.2), false), (s, true),
    ((s.1, s.2 - 1), true)}) ?_).trans card_le_four
  rintro ⟨a, b⟩ he
  by_contra hcon
  simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and] at hcon
  refine (mem_filter.1 he).2 ?_
  cases b <;> simp [starMatrix, Prod.ext_iff] at hcon ⊢ <;> grind

theorem starMatrix_col_card [NeZero L] (e : Edge L) :
    (univ.filter fun s : Site L => starMatrix s e ≠ 0).card ≤ 2 := by
  classical
  obtain ⟨⟨x, y⟩, b⟩ := e
  refine (card_le_card (t := {(x, y), if b then (x, y + 1) else (x + 1, y)}) ?_).trans card_le_two
  rintro ⟨a, a'⟩ he
  by_contra hcon
  refine (mem_filter.1 he).2 ?_
  cases b <;>
    simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, ite_true, Bool.false_eq_true,
      ite_false] at hcon <;>
    simp [starMatrix, Prod.ext_iff, eq_sub_iff_add_eq] <;> grind

theorem faceMatrix_row_card [NeZero L] (s : Site L) :
    (univ.filter fun e : Edge L => faceMatrix s e ≠ 0).card ≤ 4 := by
  refine le_trans (le_of_eq ?_) (starMatrix_row_card (-s))
  exact card_equiv dual fun e => by simp [starMatrix_dual]

theorem faceMatrix_col_card [NeZero L] (e : Edge L) :
    (univ.filter fun s : Site L => faceMatrix s e ≠ 0).card ≤ 2 := by
  refine le_trans (le_of_eq ?_) (starMatrix_col_card (dual e))
  exact card_equiv (Equiv.neg _) fun s => by simp [starMatrix_dual]

/-! ### Threshold -/

/-- `p₀ = 1/(10e)²` lies between `1.353 × 10⁻³` and `1.354 × 10⁻³`. -/
theorem clusterThreshold_five_bounds :
    1.353e-3 < clusterThreshold 5 ∧ clusterThreshold 5 < 1.354e-3 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < (2 * Real.exp 1 * (5 : ℕ)) ^ 2 := by positivity
  rw [clusterThreshold]
  constructor
  · rw [lt_div_iff₀ hpos]; push_cast; nlinarith
  · rw [div_lt_iff₀ hpos]; push_cast; nlinarith

/-- **Threshold for the toric code.** Local stochastic noise at rate
`p < p₀ = 1/(10e)²` on the `2L²` edges, perfect syndrome measurement and
separate minimum-weight decoding of the two error types give a wrong outcome
with probability at most `(4/5) L² (p/p₀)^(L/2) / (1 - (p/p₀)^(1/2))`. -/
theorem toric_measure_failure_le (L : ℕ) [NeZero L]
    {DX DZ : (Site L → ZMod 2) → Edge L → ZMod 2}
    (hDX : IsMinWeightDecoder (code L).HZ DX) (hDZ : IsMinWeightDecoder (code L).HX DZ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {fail : Edge L → Set Ω} {p : ℝ≥0}
    (hloc : LocalStoch μ fail p) (hp : (p : ℝ) < clusterThreshold 5)
    {eX eZ : Ω → Edge L → ZMod 2} (heX : ∀ ω i, eX ω i ≠ 0 → ω ∈ fail i)
    (heZ : ∀ ω i, eZ ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | (code L).LogicalFailure DX DZ (eX ω) (eZ ω)} ≤
      ENNReal.ofReal (4 / 5 * (L : ℝ) ^ 2 *
        (((p : ℝ) / clusterThreshold 5) ^ ((L : ℝ) / 2) / (1 - √(p / clusterThreshold 5)))) := by
  refine ((code L).measure_failure_le (d := L) (w := 4) (c := 2) (k := 5) (distanceAtLeast L)
    (by norm_num) (by norm_num)
    starMatrix_row_card starMatrix_col_card faceMatrix_row_card faceMatrix_col_card
    hDX hDZ hloc hp heX heZ).trans_eq ?_
  have hcard : (Fintype.card (Edge L) : ℝ) = 2 * (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast; ring
  rw [hcard]
  congr 1; push_cast; ring

/-- **Vanishing failure probability below `p₀`.** For each `p < p₀` and each
`ε > 0`, every sufficiently large torus fails with probability at most `ε`, for
all local stochastic noise at rate `p` and all minimum-weight decoders. -/
theorem exists_forall_toric_failure_le {p : ℝ≥0} (hp : (p : ℝ) < clusterThreshold 5) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {DX DZ : (Site L → ZMod 2) → Edge L → ZMod 2},
        IsMinWeightDecoder (code L).HZ DX → IsMinWeightDecoder (code L).HX DZ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {fail : Edge L → Set Ω},
        LocalStoch μ fail p →
      ∀ {eX eZ : Ω → Edge L → ZMod 2}, (∀ ω i, eX ω i ≠ 0 → ω ∈ fail i) →
        (∀ ω i, eZ ω i ≠ 0 → ω ∈ fail i) →
        μ {ω | (code L).LogicalFailure DX DZ (eX ω) (eZ ω)} ≤ ENNReal.ofReal ε := by
  have hp0 : 0 < clusterThreshold 5 := clusterThreshold_pos (by norm_num)
  set x := √((p : ℝ) / clusterThreshold 5) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x < 1 := by
    rw [hx, Real.sqrt_lt' one_pos, one_pow, div_lt_one hp0]; exact hp
  have hlim : Filter.Tendsto (fun L : ℕ => 4 / 5 / (1 - x) * ((L : ℝ) ^ 2 * x ^ L))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2 hx0 hx1).const_mul (4 / 5 / (1 - x))
  obtain ⟨L₀, hL₀⟩ := (hlim.eventually_le_const hε).exists_forall_of_atTop
  refine ⟨L₀, fun L _ hL DX DZ hDX hDZ Ω _ μ fail hloc eX eZ heX heZ =>
    (toric_measure_failure_le L hDX hDZ hloc hp heX heZ).trans
      (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hL₀ L hL)))⟩
  rw [← sqrt_div_pow_eq_rpow (by norm_num), ← hx]
  ring

end SKEFTHawking.FaultTolerance.ToricCode
