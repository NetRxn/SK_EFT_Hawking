import SKEFTHawking.QuantumNetwork.FiniteLocalChannelLayer
import SKEFTHawking.QuantumNetwork.BinaryMemoryRobustness
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A symmetric ordered state cannot be prepared by a shallow circuit

A circuit of local channels acts on a finite set of wires. Each layer is a product of channels on
disjoint blocks, and the input is a product state. The backward light cone of a wire is the set of
input wires that can influence it. This file proves three steps.

* `trace_mul_run_of_disjoint_cones`: observables with disjoint backward cones are uncorrelated in
  the output state.
* `variance_average_le`: if every output wire has at most `N` partners with an overlapping cone,
  itself included, the average of `n` single-wire observables with values in `[-1, 1]` has
  variance at most `N / n`. With blocks of at most `b` wires and depth `D`, `N ≤ (b ^ (2 D) + b) /
  (b + 1)` (`card_overlap_le`).
* `circuit_traceDist_ge`: a state in which the average `M` has a symmetric law and `E[M²] ≥ q` is at
  trace distance at least `(q - s²) / (2 (1 - s²)) - N / (N + n s²)` from the circuit output, for
  every `0 < s < 1`. So the depth grows at least like `log n` (`logb_le_depth`).

The mixture of the two fully polarized states is an instance with `q = 1`. For two-wire blocks and
depth at most three, its distance from every circuit output is at least `2 / 5` on `199` wires
(`catLaw_traceDist_ge`). A circuit of depth `D` prepares this mixture on `2 ^ D` wires
(`exists_circuit_catLaw`), so the logarithm is the right order for this target.

## Scope

The input is a product state. A block channel is an arbitrary Kraus channel on the wires of the
block. This includes gates with fresh ancillas that are discarded inside the same block and layer.
Ancillas that are kept between the layers are covered as well: the output wires `W` are embedded in
the set `V` of all wires, the average and the target refer to `W` only, and the output is the
reduced state on `W` (`reducedState`). The kept ancillas start in the product input, and their
number does not enter the bounds. If all wires are outputs, the embedding can be taken to be the
identity, and the reduced state is then the full state (`reducedState_refl`).

There is no randomness shared between blocks. This matters: if all wires read one shared random bit,
they prepare the mixture of the two polarized states without any gate between wires. The averaged
observables are diagonal in the computational basis. The ordered state of the Ising model is treated
in `IsingCircuitDepth`. Light-cone bounds of this kind are due to S. Bravyi, M. B. Hastings and
F. Verstraete, Phys. Rev. Lett. 97 (2006) 050401. For phases of mixed states defined by local
channels see M. B. Hastings, Phys. Rev. Lett. 107 (2011) 210501, and A. Coser and D. Pérez-García,
Quantum 3 (2019) 174. No novelty is claimed.
-/

noncomputable section

open scoped BigOperators ComplexOrder
open Matrix

namespace SKEFTHawking.QuantumNetwork.ShallowCircuitOrder

open FiniteLocalChannelLayer

/-! ## Finite probability laws -/

section Probability

variable {Ω : Type*} [Fintype Ω]

/-- Nonnegative weights with sum one on a finite set. -/
structure IsLaw (p : Ω → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  sum_eq_one : ∑ x, p x = 1

/-- The expectation of `X` under the weights `p`. -/
def mean (p X : Ω → ℝ) : ℝ := ∑ x, p x * X x

/-- The variance of `X` under the weights `p`. -/
def variance (p X : Ω → ℝ) : ℝ := mean p (fun x ↦ X x ^ 2) - mean p X ^ 2

/-- The probability of the event `A` under the weights `p`. -/
def prob (p : Ω → ℝ) (A : Set Ω) : ℝ := ∑ x, A.indicator p x

private theorem mean_sub_sq {p : Ω → ℝ} (hp : IsLaw p) (X : Ω → ℝ) (a c : ℝ) :
    ∑ x, p x * (a * X x + c) ^ 2 =
      a ^ 2 * mean p (fun x ↦ X x ^ 2) + 2 * a * c * mean p X + c ^ 2 := by
  have h : ∀ x, p x * (a * X x + c) ^ 2 =
      a ^ 2 * (p x * X x ^ 2) + 2 * a * c * (p x * X x) + c ^ 2 * p x := fun x ↦ by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_eq_one, mean, mul_one]

/-- **Weight of the tails.** If `|X| ≤ 1`, a large second moment forces `|X| ≥ s` with probability
at least `(E[X²] - s²) / (1 - s²)`. -/
theorem prob_abs_ge {p X : Ω → ℝ} (hp : IsLaw p) (hX : ∀ x, |X x| ≤ 1) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) :
    (mean p (fun x ↦ X x ^ 2) - s ^ 2) / (1 - s ^ 2) ≤ prob p {x | s ≤ |X x|} := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  rw [div_le_iff₀ h1]
  have h2 : mean p (fun x ↦ X x ^ 2) - s ^ 2 = ∑ x, p x * (X x ^ 2 - s ^ 2) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul, mean]
  rw [h2, prob, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hx := hX x
  have h0 := abs_nonneg (X x)
  rw [← sq_abs (X x)]
  by_cases h : s ≤ |X x|
  · rw [Set.indicator_of_mem (by exact h)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (hp.nonneg x)
  · rw [Set.indicator_of_notMem (by exact h), zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hp.nonneg x) (by nlinarith [not_le.mp h])

/-- **Half of the weight on each side.** If in addition the two tails `X ≥ s` and `X ≤ -s` have the
same probability, each of them has at least half of the bound of `prob_abs_ge`. -/
theorem prob_ge_of_symmetric {p X : Ω → ℝ} (hp : IsLaw p) (hX : ∀ x, |X x| ≤ 1) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hsymm : prob p {x | s ≤ X x} = prob p {x | X x ≤ -s}) :
    (mean p (fun x ↦ X x ^ 2) - s ^ 2) / (2 * (1 - s ^ 2)) ≤ prob p {x | s ≤ X x} := by
  have h := prob_abs_ge hp hX hs0 hs1
  have h2 : prob p {x | s ≤ |X x|} = prob p {x | s ≤ X x} + prob p {x | X x ≤ -s} := by
    have hu : {x | s ≤ |X x|} = {x | s ≤ X x} ∪ {x | X x ≤ -s} := by
      ext x
      change s ≤ |X x| ↔ s ≤ X x ∨ X x ≤ -s
      rw [le_abs, le_neg]
    have hd : Disjoint {x | s ≤ X x} {x | X x ≤ -s} :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ by
        have h1' : s ≤ X x := h1
        have h2' : X x ≤ -s := h2
        linarith
    simp only [prob, hu, Set.indicator_union_of_disjoint hd, Finset.sum_add_distrib]
  rw [h2, ← hsymm] at h
  rw [mul_comm 2, ← div_div, div_le_iff₀ two_pos]
  linarith

private theorem upper_tail {p X : Ω → ℝ} (hp : IsLaw p) {s v : ℝ} (hs : 0 < s)
    (hm : mean p X ≤ 0) (hv : variance p X ≤ v) : prob p {x | s ≤ X x} ≤ v / (v + s ^ 2) := by
  have hV := mean_sub_sq hp X 1 (-mean p X)
  have hV0 : 0 ≤ variance p X := by
    have : 0 ≤ ∑ x, p x * (1 * X x + -mean p X) ^ 2 :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (sq_nonneg _)
    rw [variance]
    nlinarith
  have hv0 := hV0.trans hv
  have hpos : 0 < v + s ^ 2 := by positivity
  have h1 : (v + s ^ 2) ^ 2 * prob p {x | s ≤ X x} ≤
      ∑ x, p x * (s * X x + (v - s * mean p X)) ^ 2 := by
    rw [prob, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases h : s ≤ X x
    · rw [Set.indicator_of_mem (by exact h), mul_comm]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le ?_ 2) (hp.nonneg x)
      nlinarith
    · rw [Set.indicator_of_notMem (by exact h), mul_zero]
      exact mul_nonneg (hp.nonneg x) (sq_nonneg _)
  rw [mean_sub_sq hp] at h1
  have h2 : (v + s ^ 2) * ((v + s ^ 2) * prob p {x | s ≤ X x}) ≤ (v + s ^ 2) * v := by
    have h3 : s ^ 2 * variance p X ≤ s ^ 2 * v := mul_le_mul_of_nonneg_left hv (sq_nonneg s)
    rw [variance] at h3
    nlinarith
  rw [le_div_iff₀ hpos, mul_comm]
  exact le_of_mul_le_mul_left h2 hpos

/-- **One of the two tails is light.** If the variance of `X` is at most `v`, the tail on the side
away from the mean has probability at most `v / (v + s²)`. This is the one-sided Chebyshev
inequality, and the bound is smaller than `v / s²`. -/
theorem prob_tail_le_of_variance {p X : Ω → ℝ} (hp : IsLaw p) {s v : ℝ} (hs : 0 < s)
    (hv : variance p X ≤ v) :
    prob p {x | s ≤ X x} ≤ v / (v + s ^ 2) ∨ prob p {x | X x ≤ -s} ≤ v / (v + s ^ 2) := by
  rcases le_total (mean p X) 0 with hm | hm
  · exact Or.inl (upper_tail hp hs hm hv)
  · right
    have h1 : mean p (fun x ↦ -X x) = -mean p X := by simp [mean]
    have h2 : variance p (fun x ↦ -X x) = variance p X := by simp [variance, h1]
    have h := upper_tail (X := fun x ↦ -X x) hp hs (by rw [h1]; linarith) (h2.trans_le hv)
    simpa only [le_neg] using h

/-- **A law with two symmetric peaks differs from a law with one peak.** Let `|X| ≤ 1`. If under
`p'` the tails of `X` are symmetric and `E[X²] ≥ q`, and under `p` the variance of `X` is at most
`v`, then one of the two tails is an event whose probabilities differ by at least
`(q - s²) / (2 (1 - s²)) - v / (v + s²)`. -/
theorem exists_event_gap {p p' X : Ω → ℝ} (hp : IsLaw p) (hp' : IsLaw p') (hX : ∀ x, |X x| ≤ 1)
    {s v q : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hsymm : prob p' {x | s ≤ X x} = prob p' {x | X x ≤ -s})
    (hq : q ≤ mean p' (fun x ↦ X x ^ 2)) (hv : variance p X ≤ v) :
    ∃ A : Set Ω, (q - s ^ 2) / (2 * (1 - s ^ 2)) - v / (v + s ^ 2) ≤ prob p' A - prob p A := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have h2 : (q - s ^ 2) / (2 * (1 - s ^ 2)) ≤ prob p' {x | s ≤ X x} :=
    (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
      (prob_ge_of_symmetric hp' hX hs0 hs1 hsymm)
  rcases prob_tail_le_of_variance hp hs0 hv with h | h
  · exact ⟨_, sub_le_sub h2 h⟩
  · exact ⟨_, sub_le_sub (h2.trans_eq hsymm) h⟩

/-- The difference of the probabilities of one event is at most the total variation distance. -/
theorem prob_sub_prob_le {p p' : Ω → ℝ} (hp : IsLaw p) (hp' : IsLaw p') (A : Set Ω) :
    prob p' A - prob p A ≤ (∑ x, |p x - p' x|) / 2 := by
  have h : ∑ x, (p' x - p x) = 0 := by
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, hp'.sum_eq_one, sub_self]
  have h1 : 2 * (prob p' A - prob p A) ≤ ∑ x, (|p x - p' x| + (p' x - p x)) := by
    rw [prob, prob, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have h2 := neg_le_abs (p x - p' x)
    have h3 := le_abs_self (p x - p' x)
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      linarith
    · simp only [Set.indicator_of_notMem hx]
      linarith
  rw [Finset.sum_add_distrib, h, add_zero] at h1
  linarith

/-- **Total variation bound.** Under the hypotheses of `exists_event_gap` the total variation
distance of the two laws is at least `(q - s²) / (2 (1 - s²)) - v / (v + s²)`. -/
theorem totalVariation_ge {p p' X : Ω → ℝ} (hp : IsLaw p) (hp' : IsLaw p')
    (hX : ∀ x, |X x| ≤ 1) {s v q : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hsymm : prob p' {x | s ≤ X x} = prob p' {x | X x ≤ -s})
    (hq : q ≤ mean p' (fun x ↦ X x ^ 2)) (hv : variance p X ≤ v) :
    (q - s ^ 2) / (2 * (1 - s ^ 2)) - v / (v + s ^ 2) ≤ (∑ x, |p x - p' x|) / 2 := by
  obtain ⟨A, hA⟩ := exists_event_gap hp hp' hX hs0 hs1 hsymm hq hv
  exact hA.trans (prob_sub_prob_le hp hp' A)

/-! ## The variance of an average -/

variable {V : Type*} [Fintype V]

/-- The average of a finite family of random variables. -/
def average (f : V → Ω → ℝ) (x : Ω) : ℝ := (∑ v, f v x) / Fintype.card V

omit [Fintype Ω] in
/-- An average of variables with values in `[-1, 1]` has values in `[-1, 1]`. -/
theorem abs_average_le {f : V → Ω → ℝ} (hf : ∀ v x, |f v x| ≤ 1) (x : Ω) :
    |average f x| ≤ 1 := by
  rw [average, abs_div, Nat.abs_cast]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc |∑ v, f v x| ≤ ∑ v, |f v x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hf v x
    _ = Fintype.card V := by simp

private theorem mean_sq_le_one {p : Ω → ℝ} (hp : IsLaw p) {Z : Ω → ℝ} (hZ : ∀ x, |Z x| ≤ 1) :
    mean p (fun x ↦ Z x ^ 2) ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.sum_le_sum fun x _ ↦
    mul_le_of_le_one_right (hp.nonneg x) ((sq_le_one_iff_abs_le_one _).mpr (hZ x))

private theorem covariance_le_one {p : Ω → ℝ} (hp : IsLaw p) {X Y : Ω → ℝ} (hX : ∀ x, |X x| ≤ 1)
    (hY : ∀ x, |Y x| ≤ 1) : mean p (fun x ↦ X x * Y x) - mean p X * mean p Y ≤ 1 := by
  have h0 : 0 ≤ ∑ x, p x * (X x - mean p X - (Y x - mean p Y)) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (sq_nonneg _)
  have h (x) : p x * (X x - mean p X - (Y x - mean p Y)) ^ 2 =
      p x * X x ^ 2 + p x * Y x ^ 2 - 2 * (p x * (X x * Y x))
        - 2 * (mean p X - mean p Y) * (p x * X x) + 2 * (mean p X - mean p Y) * (p x * Y x)
        + (mean p X - mean p Y) ^ 2 * p x := by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hp.sum_eq_one] at h0
  change 0 ≤ mean p (fun x ↦ X x ^ 2) + mean p (fun x ↦ Y x ^ 2)
    - 2 * mean p (fun x ↦ X x * Y x) - 2 * (mean p X - mean p Y) * mean p X
    + 2 * (mean p X - mean p Y) * mean p Y + (mean p X - mean p Y) ^ 2 * 1 at h0
  nlinarith [mean_sq_le_one hp hX, mean_sq_le_one hp hY, sq_nonneg (mean p X),
    sq_nonneg (mean p Y)]

private theorem variance_average {p : Ω → ℝ} (f : V → Ω → ℝ) :
    variance p (average f) = (∑ v, ∑ u, (mean p (fun x ↦ f v x * f u x)
      - mean p (f v) * mean p (f u))) / (Fintype.card V : ℝ) ^ 2 := by
  have h1 : mean p (average f) = (∑ v, mean p (f v)) / Fintype.card V := by
    simp only [mean, average, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
  have h2 : mean p (fun x ↦ average f x ^ 2) =
      (∑ v, ∑ u, mean p (fun x ↦ f v x * f u x)) / (Fintype.card V : ℝ) ^ 2 := by
    simp only [mean, average, div_pow, mul_div_assoc', ← Finset.sum_div]
    congr 1
    have h (x) : p x * (∑ v, f v x) ^ 2 = ∑ v, ∑ u, p x * (f v x * f u x) := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.mul_sum _ _ _
    simp only [h]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
  rw [variance, h1, h2, div_pow, sq (∑ v, mean p (f v)), Finset.sum_mul_sum, ← sub_div]
  simp only [Finset.sum_sub_distrib]

/-- **The average of weakly correlated variables concentrates.** Let `f v` be variables with values
in `[-1, 1]`, and let `R v` be a set of at most `N` partners of `v` such that `f v` is uncorrelated
with `f u` whenever `u` is not in `R v`. Then the average has variance at most `N / n`. -/
theorem variance_average_le {p : Ω → ℝ} (hp : IsLaw p) {f : V → Ω → ℝ}
    (hf : ∀ v x, |f v x| ≤ 1) (R : V → Finset V) {N : ℕ} (hR : ∀ v, (R v).card ≤ N)
    (h0 : ∀ v u, u ∉ R v → mean p (fun x ↦ f v x * f u x) = mean p (f v) * mean p (f u)) :
    variance p (average f) ≤ N / Fintype.card V := by
  classical
  rw [variance_average]
  have h1 (v : V) : ∑ u, (mean p (fun x ↦ f v x * f u x) - mean p (f v) * mean p (f u)) ≤ N := by
    calc ∑ u, (mean p (fun x ↦ f v x * f u x) - mean p (f v) * mean p (f u))
        ≤ ∑ u, (if u ∈ R v then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          split_ifs with h
          · exact covariance_le_one hp (hf v) (hf u)
          · rw [h0 v u h, sub_self]
      _ = (R v).card := by simp
      _ ≤ N := Nat.cast_le.mpr (hR v)
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ h1 v
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card V)).eq_or_lt with hn | hn
  · simp [← hn]
  · rw [div_le_div_iff₀ (by positivity) hn]
    nlinarith

end Probability

/-! ## Layers of block channels -/

/-- One layer of a circuit on the wires `V` with local basis `Q`. The wires are split into blocks,
and every block has its own Kraus channel. -/
structure WireLayer (V Q : Type*) [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] where
  /-- The number of block labels. -/
  blocks : ℕ
  /-- The block of a wire. -/
  blockOf : V → Fin blocks
  /-- The number of Kraus operators of a block. -/
  count : Fin blocks → ℕ
  /-- The Kraus operators of a block. -/
  operator : ∀ j, Fin (count j) →
    Matrix ({w // blockOf w = j} → Q) ({w // blockOf w = j} → Q) ℂ
  /-- Every block channel preserves the trace. -/
  normalized : ∀ j, IsKrausChannel (operator j)

section Circuit

variable {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]

namespace WireLayer

variable (L : WireLayer V Q)

/-- The split of a basis state into its blocks. -/
def split : (V → Q) ≃ (∀ j, {w // L.blockOf w = j} → Q) :=
  Equiv.piCongrFiberwise (f := L.blockOf) (fun _ ↦ Equiv.refl _)

/-- One choice of a Kraus operator in every block. -/
abbrev Selector := ∀ j, Fin (L.count j)

/-- The global Kraus operator of a selector. -/
def physicalKraus (a : L.Selector) : Matrix (V → Q) (V → Q) ℂ :=
  pull L.split (tensor fun j ↦ L.operator j (a j))

/-- The Kraus family of the layer, enumerated by `Fin`. -/
def kraus (a : Fin (Fintype.card L.Selector)) : Matrix (V → Q) (V → Q) ℂ :=
  L.physicalKraus ((Fintype.equivFin L.Selector).symm a)

/-- The layer as a channel on states. -/
def action (X : Matrix (V → Q) (V → Q) ℂ) : Matrix (V → Q) (V → Q) ℂ := krausMap L.kraus X

/-- The layer in the Heisenberg picture, as a linear map on observables. -/
def heisenberg : Matrix (V → Q) (V → Q) ℂ →ₗ[ℂ] Matrix (V → Q) (V → Q) ℂ where
  toFun X := ∑ a, (L.physicalKraus a)ᴴ * X * L.physicalKraus a
  map_add' X Y := by simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

/-- The Heisenberg picture of a single block. -/
def blockHeisenberg (j : Fin L.blocks)
    (X : Matrix ({w // L.blockOf w = j} → Q) ({w // L.blockOf w = j} → Q) ℂ) :
    Matrix ({w // L.blockOf w = j} → Q) ({w // L.blockOf w = j} → Q) ℂ :=
  ∑ a, (L.operator j a)ᴴ * X * L.operator j a

/-- A block channel keeps the identity in the Heisenberg picture. -/
theorem blockHeisenberg_one (j : Fin L.blocks) : L.blockHeisenberg j 1 = 1 := by
  have h : ∑ a, (L.operator j a)ᴴ * L.operator j a = 1 := L.normalized j
  simpa only [blockHeisenberg, Matrix.mul_one] using h

/-- On a product of block observables the layer acts block by block. -/
theorem heisenberg_pull_tensor
    (R : ∀ j, Matrix ({w // L.blockOf w = j} → Q) ({w // L.blockOf w = j} → Q) ℂ) :
    L.heisenberg (pull L.split (tensor R)) =
      pull L.split (tensor fun j ↦ L.blockHeisenberg j (R j)) := by
  change ∑ a, (L.physicalKraus a)ᴴ * _ * L.physicalKraus a = _
  simp_rw [physicalKraus, ← pull_adjoint, ← pull_mul, tensor_conjTranspose, tensor_mul]
  rw [← pull_sum, tensor_sum fun j a ↦ (L.operator j a)ᴴ * R j * L.operator j a]
  rfl

/-- A tensor product over the wires is a tensor product over the blocks. -/
theorem tensor_eq_pull (A : V → Matrix Q Q ℂ) :
    tensor A = pull L.split
      (tensor fun j ↦ tensor fun w : {w // L.blockOf w = j} ↦ A w.val) := by
  ext x y
  exact (Fintype.prod_fiberwise L.blockOf (fun w ↦ A w (x w) (y w))).symm

/-- The Heisenberg picture of a layer on a tensor product of single-wire observables. -/
theorem heisenberg_tensor (A : V → Matrix Q Q ℂ) :
    L.heisenberg (tensor A) = pull L.split (tensor fun j ↦
      L.blockHeisenberg j (tensor fun w : {w // L.blockOf w = j} ↦ A w.val)) := by
  rw [L.tensor_eq_pull A, L.heisenberg_pull_tensor]

/-- A layer keeps the identity in the Heisenberg picture. -/
theorem heisenberg_one : L.heisenberg 1 = 1 := by
  rw [← tensor_one (α := fun _ : V ↦ Q), L.heisenberg_tensor]
  simp only [tensor_one, blockHeisenberg_one, pull_one]

/-- The global Kraus family of a layer preserves the trace. -/
theorem kraus_normalized : IsKrausChannel L.kraus := by
  refine ((Fintype.equivFin L.Selector).symm.sum_comp
    (fun a ↦ (L.physicalKraus a)ᴴ * L.physicalKraus a)).trans ?_
  have h := L.heisenberg_one
  change ∑ a, (L.physicalKraus a)ᴴ * 1 * L.physicalKraus a = 1 at h
  simpa only [Matrix.mul_one] using h

/-- The layer maps states to states. -/
theorem action_density {X : Matrix (V → Q) (V → Q) ℂ} (hX : IsDensityOperator X) :
    IsDensityOperator (L.action X) := krausMap_isDensityOperator L.kraus_normalized hX

/-- The two pictures give the same expectation values. -/
theorem trace_mul_action (X ρ : Matrix (V → Q) (V → Q) ℂ) :
    (X * L.action ρ).trace = (L.heisenberg X * ρ).trace := by
  have h1 : L.action ρ = ∑ a, L.physicalKraus a * ρ * (L.physicalKraus a)ᴴ :=
    (Fintype.equivFin L.Selector).symm.sum_comp
      (fun a ↦ L.physicalKraus a * ρ * (L.physicalKraus a)ᴴ)
  change _ = ((∑ a, (L.physicalKraus a)ᴴ * X * L.physicalKraus a) * ρ).trace
  rw [h1, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The union of the blocks that meet `S`. -/
def spread (S : Finset V) : Finset V :=
  Finset.univ.filter fun w ↦ ∃ v ∈ S, L.blockOf v = L.blockOf w

/-- A wire lies in the spread of `S` if it shares a block with a wire of `S`. -/
theorem mem_spread {S : Finset V} {w : V} :
    w ∈ L.spread S ↔ ∃ v ∈ S, L.blockOf v = L.blockOf w := by simp [spread]

/-- Every block has at most `b` wires. -/
def BlockSizeLE (b : ℕ) : Prop := ∀ j, Fintype.card {w // L.blockOf w = j} ≤ b

/-- A layer on four Boolean wires of `FiniteLocalChannelLayer` as a layer in the present sense. -/
def ofLayer (M : Layer) : WireLayer Wire Bool where
  blocks := M.partition.blocks
  blockOf := M.partition.blockOf
  count := M.count
  operator := M.operator
  normalized := M.normalized

/-- The embedding of the four-wire layers keeps the channel. -/
theorem ofLayer_action (M : Layer) (X : PhysicalMatrix) : (ofLayer M).action X = M.action X := rfl

/-- The four-wire layers have blocks of at most two wires. -/
theorem ofLayer_blockSizeLE (M : Layer) : (ofLayer M).BlockSizeLE 2 := M.partition.small

end WireLayer

/-! ## Operators supported on a set of wires -/

/-- The operators supported on `S`: an operator on the wires of `S` times the identity on the
other wires. -/
def localOperators (Q : Type*) (S : Finset V) : Submodule ℂ (Matrix (V → Q) (V → Q) ℂ) where
  carrier := {X | ∃ F : (S → Q) → (S → Q) → ℂ, ∀ x y,
    ((∀ w ∉ S, x w = y w) → X x y = F (fun w ↦ x w) fun w ↦ y w) ∧
      ((¬∀ w ∉ S, x w = y w) → X x y = 0)}
  zero_mem' := ⟨0, fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  add_mem' := by
    rintro X Y ⟨F, hF⟩ ⟨G, hG⟩
    exact ⟨F + G, fun x y ↦ ⟨fun h ↦ congrArg₂ (· + ·) ((hF x y).1 h) ((hG x y).1 h), fun h ↦ by
      rw [Matrix.add_apply, (hF x y).2 h, (hG x y).2 h, add_zero]⟩⟩
  smul_mem' := by
    rintro c X ⟨F, hF⟩
    exact ⟨c • F, fun x y ↦ ⟨fun h ↦ congrArg (c * ·) ((hF x y).1 h), fun h ↦ by
      rw [Matrix.smul_apply, (hF x y).2 h, smul_zero]⟩⟩

/-- The matrix units on `S` as tensor products. -/
private def unitFactor (S : Finset V) (s t : S → Q) (w : V) : Matrix Q Q ℂ :=
  if h : w ∈ S then Matrix.single (s ⟨w, h⟩) (t ⟨w, h⟩) 1 else 1

omit [Fintype Q] in
private theorem tensor_unitFactor {S : Finset V} {s t : S → Q} {x y : V → Q} :
    tensor (unitFactor S s t) x y =
      if (s = fun w : S ↦ x w) ∧ (t = fun w : S ↦ y w) ∧ ∀ w ∉ S, x w = y w then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl, h⟩ := h
    refine Finset.prod_eq_one fun w _ ↦ ?_
    by_cases hw : w ∈ S
    · simp [unitFactor, hw]
    · simp only [unitFactor, hw, dite_false, h w hw, Matrix.one_apply_eq]
  · by_contra hne
    have hf := fun w ↦ Finset.prod_ne_zero_iff.mp hne w (Finset.mem_univ w)
    refine h ⟨funext fun w ↦ ?_, funext fun w ↦ ?_, fun w hw ↦ ?_⟩
    · have := hf w
      simp only [unitFactor, w.2, dite_true, Matrix.single_apply, ne_eq, ite_eq_right_iff,
        Classical.not_imp] at this
      exact this.1.1
    · have := hf w
      simp only [unitFactor, w.2, dite_true, Matrix.single_apply, ne_eq, ite_eq_right_iff,
        Classical.not_imp] at this
      exact this.1.2
    · have := hf w
      simp only [unitFactor, hw, dite_false, Matrix.one_apply, ne_eq, ite_eq_right_iff,
        Classical.not_imp] at this
      exact this.1

/-- A property of operators that is linear and holds for tensor products with the identity outside
`S` holds for all operators supported on `S`. -/
theorem localOperators_induction {S : Finset V} {P : Matrix (V → Q) (V → Q) ℂ → Prop}
    (htensor : ∀ A : V → Matrix Q Q ℂ, (∀ w ∉ S, A w = 1) → P (tensor A)) (hzero : P 0)
    (hadd : ∀ X Y, P X → P Y → P (X + Y)) (hsmul : ∀ (c : ℂ) X, P X → P (c • X))
    {X : Matrix (V → Q) (V → Q) ℂ} (hX : X ∈ localOperators Q S) : P X := by
  obtain ⟨F, hF⟩ := hX
  have h : X = ∑ r : (S → Q) × (S → Q), F r.1 r.2 • tensor (unitFactor S r.1 r.2) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, tensor_unitFactor, smul_eq_mul]
    by_cases hxy : ∀ w ∉ S, x w = y w
    · rw [(hF x y).1 hxy, Fintype.sum_eq_single (fun w : S ↦ x w, fun w : S ↦ y w)]
      · rw [ite_eq_left ⟨rfl, rfl, hxy⟩, mul_one]
      · intro r hr
        rw [ite_eq_right fun h ↦ hr (Prod.ext h.1 h.2.1), mul_zero]
    · rw [(hF x y).2 hxy]
      exact (Finset.sum_eq_zero fun r _ ↦ by
        rw [ite_eq_right fun h ↦ hxy h.2.2, mul_zero]).symm
  rw [h]
  refine Finset.sum_induction _ P (fun X Y ↦ hadd X Y) hzero fun r _ ↦ hsmul _ _ (htensor _ ?_)
  intro w hw
  simp [unitFactor, hw]

namespace WireLayer

variable (L : WireLayer V Q)

private theorem pull_tensor_mem {T : Finset V}
    (hT : ∀ v ∈ T, ∀ w, L.blockOf v = L.blockOf w → w ∈ T)
    {B : ∀ j, Matrix ({w // L.blockOf w = j} → Q) ({w // L.blockOf w = j} → Q) ℂ}
    (hB : ∀ w ∉ T, B (L.blockOf w) = 1) :
    pull L.split (tensor B) ∈ localOperators Q T := by
  classical
  refine ⟨fun s t ↦ ∏ j : Fin L.blocks, if h : ∀ w : {w // L.blockOf w = j}, w.val ∈ T then
    B j (fun w ↦ s ⟨w, h w⟩) (fun w ↦ t ⟨w, h w⟩) else (1 : ℂ), fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · change ∏ j, B j (L.split x j) (L.split y j) = _
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · push Not at hj
      obtain ⟨⟨w, rfl⟩, hw⟩ := hj
      have hxy : L.split x (L.blockOf w) = L.split y (L.blockOf w) :=
        funext fun u ↦ h u.1 fun hu ↦ hw (hT u.1 hu w u.2)
      rw [hB w hw, hxy, Matrix.one_apply_eq]
  · push Not at h
    obtain ⟨w, hw, hne⟩ := h
    change ∏ j, B j (L.split x j) (L.split y j) = 0
    refine Finset.prod_eq_zero (Finset.mem_univ (L.blockOf w)) ?_
    rw [hB w hw]
    exact Matrix.one_apply_ne fun he ↦ hne (congrFun he ⟨w, rfl⟩)

private theorem blockTensor_eq_one {S : Finset V} {A : V → Matrix Q Q ℂ}
    (hA : ∀ w ∉ S, A w = 1) {j : Fin L.blocks} (hj : ∀ v ∈ S, L.blockOf v ≠ j) :
    (tensor fun w : {w // L.blockOf w = j} ↦ A w.val) = 1 := by
  rw [← tensor_one (α := fun _ : {w // L.blockOf w = j} ↦ Q)]
  exact congrArg tensor (funext fun w ↦ hA w.1 fun hw ↦ hj w.1 hw w.2)

/-- **Spread of the support.** In the Heisenberg picture a layer maps an observable supported on
`S` to an observable supported on the union of the blocks that meet `S`. -/
theorem heisenberg_mem {S : Finset V} {X : Matrix (V → Q) (V → Q) ℂ}
    (hX : X ∈ localOperators Q S) : L.heisenberg X ∈ localOperators Q (L.spread S) := by
  refine localOperators_induction (P := fun X ↦ L.heisenberg X ∈ localOperators Q (L.spread S))
    (fun A hA ↦ ?_) (by simp) (fun X Y h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
    (fun c X h ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ h) hX
  rw [L.heisenberg_tensor]
  refine L.pull_tensor_mem (fun v hv w hvw ↦ ?_) fun w hw ↦ ?_
  · obtain ⟨u, hu, huv⟩ := L.mem_spread.mp hv
    exact L.mem_spread.mpr ⟨u, hu, huv.trans hvw⟩
  · rw [L.blockTensor_eq_one hA fun v hv h ↦ hw (L.mem_spread.mpr ⟨v, hv, h⟩),
      blockHeisenberg_one]

/-- **Multiplicativity.** If no block meets both `S` and `T`, the Heisenberg picture of a layer is
multiplicative on products of observables supported on `S` and `T`. -/
theorem heisenberg_mul {S T : Finset V} (hST : ∀ v ∈ S, ∀ w ∈ T, L.blockOf v ≠ L.blockOf w)
    {X Y : Matrix (V → Q) (V → Q) ℂ} (hX : X ∈ localOperators Q S)
    (hY : Y ∈ localOperators Q T) :
    L.heisenberg (X * Y) = L.heisenberg X * L.heisenberg Y := by
  refine localOperators_induction
    (P := fun X ↦ L.heisenberg (X * Y) = L.heisenberg X * L.heisenberg Y) (fun A hA ↦ ?_)
    (by simp) (fun X X' h1 h2 ↦ by rw [add_mul, map_add, map_add, add_mul, h1, h2])
    (fun c X h ↦ by rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, h]) hX
  refine localOperators_induction
    (P := fun Y ↦ L.heisenberg (tensor A * Y) = L.heisenberg (tensor A) * L.heisenberg Y)
    (fun B hB ↦ ?_) (by simp) (fun X X' h1 h2 ↦ by rw [mul_add, map_add, map_add, mul_add, h1, h2])
    (fun c X h ↦ by rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, h]) hY
  rw [tensor_mul, L.heisenberg_tensor, L.heisenberg_tensor, L.heisenberg_tensor, ← pull_mul,
    tensor_mul]
  congr 2
  funext j
  rw [← tensor_mul (fun w : {w // L.blockOf w = j} ↦ A w.val) fun w ↦ B w.val]
  by_cases hj : ∀ v ∈ S, L.blockOf v ≠ j
  · rw [L.blockTensor_eq_one hA hj, blockHeisenberg_one, one_mul, one_mul]
  · push Not at hj
    obtain ⟨v, hv, rfl⟩ := hj
    rw [L.blockTensor_eq_one hB fun w hw h ↦ hST v hv w hw h.symm, blockHeisenberg_one, mul_one,
      mul_one]

end WireLayer

/-! ## Circuits and light cones -/

/-- The output of a circuit. The list is in chronological order: the head acts first. -/
def run (Ls : List (WireLayer V Q)) (X : Matrix (V → Q) (V → Q) ℂ) : Matrix (V → Q) (V → Q) ℂ :=
  Ls.foldl (fun state L ↦ L.action state) X

/-- A circuit maps states to states. -/
theorem run_density (Ls : List (WireLayer V Q)) {X : Matrix (V → Q) (V → Q) ℂ}
    (hX : IsDensityOperator X) : IsDensityOperator (run Ls X) := by
  induction Ls generalizing X with
  | nil => exact hX
  | cons L Ls ih => exact ih (L.action_density hX)

/-- On four Boolean wires the output agrees with that of the circuits of
`FiniteLocalChannelLayer`. -/
theorem run_ofLayer (Ls : List Layer) (X : PhysicalMatrix) :
    run (Ls.map WireLayer.ofLayer) X = FiniteLocalChannelLayer.run Ls X := List.foldl_map

/-- The backward light cone of `S`: the input wires that can influence the output wires `S`. -/
def cone : List (WireLayer V Q) → Finset V → Finset V
  | [], S => S
  | L :: Ls, S => L.spread (cone Ls S)

/-- The product of observables with disjoint supports factors in a product state. -/
private theorem trace_mul_product {ρ : V → Matrix Q Q ℂ} (hρ : ∀ w, (ρ w).trace = 1)
    {S T : Finset V} (hST : Disjoint S T) {X Y : Matrix (V → Q) (V → Q) ℂ}
    (hX : X ∈ localOperators Q S) (hY : Y ∈ localOperators Q T) :
    (X * Y * tensor ρ).trace = (X * tensor ρ).trace * (Y * tensor ρ).trace := by
  refine localOperators_induction
    (P := fun X ↦ (X * Y * tensor ρ).trace = (X * tensor ρ).trace * (Y * tensor ρ).trace)
    (fun A hA ↦ ?_) (by simp)
    (fun X X' h1 h2 ↦ by simp only [add_mul, Matrix.trace_add, h1, h2])
    (fun c X h ↦ by simp only [smul_mul_assoc, Matrix.trace_smul, h]) hX
  refine localOperators_induction
    (P := fun Y ↦ (tensor A * Y * tensor ρ).trace =
      (tensor A * tensor ρ).trace * (Y * tensor ρ).trace)
    (fun B hB ↦ ?_) (by simp)
    (fun X X' h1 h2 ↦ by simp only [add_mul, mul_add, Matrix.trace_add, h1, h2])
    (fun c X h ↦ by simp only [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, h]) hY
  simp only [tensor_mul, tensor_trace, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  by_cases hw : w ∈ S
  · simp [hB w (Finset.disjoint_left.mp hST hw), hρ]
  · simp [hA w hw, hρ]

/-- **Disjoint light cones give independence.** In the output of a circuit on a product state, two
observables whose backward light cones are disjoint are uncorrelated: the expectation of their
product is the product of their expectations. -/
theorem trace_mul_run_of_disjoint_cones {ρ : V → Matrix Q Q ℂ} (hρ : ∀ w, (ρ w).trace = 1)
    (Ls : List (WireLayer V Q)) {S T : Finset V} (hST : Disjoint (cone Ls S) (cone Ls T))
    {X Y : Matrix (V → Q) (V → Q) ℂ} (hX : X ∈ localOperators Q S)
    (hY : Y ∈ localOperators Q T) :
    (X * Y * run Ls (tensor ρ)).trace =
      (X * run Ls (tensor ρ)).trace * (Y * run Ls (tensor ρ)).trace := by
  suffices h : ∃ X' ∈ localOperators Q (cone Ls S), ∃ Y' ∈ localOperators Q (cone Ls T),
      ∀ σ, (X * Y * run Ls σ).trace = (X' * Y' * σ).trace ∧
        (X * run Ls σ).trace = (X' * σ).trace ∧ (Y * run Ls σ).trace = (Y' * σ).trace by
    obtain ⟨X', hX', Y', hY', h⟩ := h
    obtain ⟨h1, h2, h3⟩ := h (tensor ρ)
    rw [h1, h2, h3, trace_mul_product hρ hST hX' hY']
  induction Ls with
  | nil => exact ⟨X, hX, Y, hY, fun σ ↦ ⟨rfl, rfl, rfl⟩⟩
  | cons L Ls ih =>
    have hno : ∀ v ∈ cone Ls S, ∀ w ∈ cone Ls T, L.blockOf v ≠ L.blockOf w := fun v hv w hw h ↦
      Finset.disjoint_left.mp hST (L.mem_spread.mpr ⟨v, hv, rfl⟩) (L.mem_spread.mpr ⟨w, hw, h.symm⟩)
    obtain ⟨X', hX', Y', hY', h⟩ := ih (Finset.disjoint_left.mpr fun v hv hw ↦ hno v hv v hw rfl)
    refine ⟨L.heisenberg X', L.heisenberg_mem hX', L.heisenberg Y', L.heisenberg_mem hY',
      fun σ ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := h (L.action σ)
    rw [← L.heisenberg_mul hno hX' hY', ← L.trace_mul_action, ← L.trace_mul_action,
      ← L.trace_mul_action]
    exact ⟨h1, h2, h3⟩

/-! ## Counting overlapping cones -/

variable {W : Type*} [Fintype W]

/-- The output wires whose backward light cone meets that of the output wire `w`. The embedding `e`
selects the output wires `W` among all wires `V`; the other wires are ancillas. If every wire is an
output, `e` can be taken to be the identity. -/
def overlap (Ls : List (WireLayer V Q)) (e : W ↪ V) (w : W) : Finset W :=
  Finset.univ.filter fun u ↦ (cone Ls {e w} ∩ cone Ls {e u}).Nonempty

private theorem card_blockmates {L : WireLayer V Q} {b : ℕ} (hL : L.BlockSizeLE b) (v : V) :
    (Finset.univ.filter fun w ↦ L.blockOf w = L.blockOf v).card ≤ b := by
  rw [← Fintype.card_subtype]
  exact hL _

/-- With blocks of at most `b` wires the backward light cone of `S` has at most `b ^ D * |S|`
wires. -/
theorem card_cone_le {b : ℕ} (Ls : List (WireLayer V Q)) (hb : ∀ L ∈ Ls, L.BlockSizeLE b)
    (S : Finset V) : (cone Ls S).card ≤ b ^ Ls.length * S.card := by
  induction Ls with
  | nil => simp [cone]
  | cons L Ls ih =>
    have h : L.spread (cone Ls S) ⊆ (cone Ls S).biUnion fun v ↦
        Finset.univ.filter fun w ↦ L.blockOf w = L.blockOf v := fun w hw ↦ by
      obtain ⟨v, hv, hvw⟩ := L.mem_spread.mp hw
      exact Finset.mem_biUnion.mpr ⟨v, hv, by simp [hvw]⟩
    calc (cone (L :: Ls) S).card ≤ (cone Ls S).card * b := (Finset.card_le_card h).trans
          (Finset.card_biUnion_le_card_mul _ _ _ fun v _ ↦ card_blockmates (hb L (by simp)) v)
      _ ≤ b ^ Ls.length * S.card * b :=
          Nat.mul_le_mul_right _ (ih fun L' hL' ↦ hb L' (by simp [hL']))
      _ = b ^ (L :: Ls).length * S.card := by rw [List.length_cons]; ring

/-- With blocks of at most `b` wires an input wire lies in the backward cones of at most `b ^ D`
output wires. -/
theorem card_forward_le {b : ℕ} (Ls : List (WireLayer V Q)) (hb : ∀ L ∈ Ls, L.BlockSizeLE b)
    (x : V) : (Finset.univ.filter fun u ↦ x ∈ cone Ls {u}).card ≤ b ^ Ls.length := by
  induction Ls generalizing x with
  | nil => simp [cone, Finset.filter_eq]
  | cons L Ls ih =>
    have h : (Finset.univ.filter fun u ↦ x ∈ cone (L :: Ls) {u}) ⊆
        (Finset.univ.filter fun v ↦ L.blockOf v = L.blockOf x).biUnion fun v ↦
          Finset.univ.filter fun u ↦ v ∈ cone Ls {u} := fun u hu ↦ by
      obtain ⟨v, hv, hvx⟩ := L.mem_spread.mp (Finset.mem_filter.mp hu).2
      exact Finset.mem_biUnion.mpr ⟨v, by simp [hvx], by simp [hv]⟩
    calc _ ≤ _ := Finset.card_le_card h
      _ ≤ (Finset.univ.filter fun v ↦ L.blockOf v = L.blockOf x).card * b ^ Ls.length :=
          Finset.card_biUnion_le_card_mul _ _ _ fun v _ ↦ ih (fun L' hL' ↦ hb L' (by simp [hL'])) v
      _ ≤ b * b ^ Ls.length := Nat.mul_le_mul_right _ (card_blockmates (hb L (by simp)) x)
      _ = b ^ (L :: Ls).length := by rw [List.length_cons]; ring

/-- One more layer at the start of a circuit of depth `D` adds at most `(b - 1) b ^ (2 D)` overlaps:
if two cones meet only after the new layer, they enter one of its blocks at different wires. -/
private theorem card_overlap_cons_le {b : ℕ} {L : WireLayer V Q} {Ls : List (WireLayer V Q)}
    (hL : L.BlockSizeLE b) (hb : ∀ L ∈ Ls, L.BlockSizeLE b) (e : W ↪ V) (w : W) :
    (overlap (L :: Ls) e w).card ≤
      (overlap Ls e w).card + b ^ Ls.length * ((b - 1) * b ^ Ls.length) := by
  classical
  let F (x : V) : Finset W := Finset.univ.filter fun u ↦ x ∈ cone Ls {e u}
  let B (z : V) : Finset V := (Finset.univ.filter fun x ↦ L.blockOf x = L.blockOf z).erase z
  have hF (x : V) : (F x).card ≤ b ^ Ls.length :=
    (Finset.card_le_card_of_injOn e (fun u hu ↦ by simpa [F] using hu) e.injective.injOn).trans
      (card_forward_le Ls hb x)
  have hB (z : V) : (B z).card ≤ b - 1 := by
    rw [Finset.card_erase_of_mem (by simp)]
    exact Nat.sub_le_sub_right (card_blockmates hL z) 1
  have h : overlap (L :: Ls) e w ⊆ overlap Ls e w ∪
      (cone Ls {e w}).biUnion fun z ↦ (B z).biUnion F := fun u hu ↦ by
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨z, hz, hzy⟩ := L.mem_spread.mp (Finset.mem_inter.mp hy).1
    obtain ⟨x, hx, hxy⟩ := L.mem_spread.mp (Finset.mem_inter.mp hy).2
    by_cases hxz : x = z
    · subst hxz
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, x, Finset.mem_inter.mpr ⟨hz, hx⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hz,
        Finset.mem_biUnion.mpr ⟨x, ?_, by simp [F, hx]⟩⟩)
      simp [B, hxz, hxy.trans hzy.symm]
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ?_ _))
  refine (Finset.card_biUnion_le_card_mul _ _ ((b - 1) * b ^ Ls.length) fun z _ ↦
    (Finset.card_biUnion_le_card_mul _ _ _ fun x _ ↦ hF x).trans
      (Nat.mul_le_mul_right _ (hB z))).trans (Nat.mul_le_mul_right _ ?_)
  simpa using card_cone_le Ls hb {e w}

/-- **Number of overlapping cones.** In a circuit of depth `D` with blocks of at most `b` wires, the
backward cone of an output wire meets the cones of at most `(b ^ (2 D) + b) / (b + 1)` output wires,
itself included. The division is exact. For `b = 2` the values at `D = 0, 1, 2, 3` are
`1, 2, 6, 22`. -/
theorem card_overlap_le {b : ℕ} (Ls : List (WireLayer V Q)) (hb : ∀ L ∈ Ls, L.BlockSizeLE b)
    (e : W ↪ V) (w : W) :
    (overlap Ls e w).card ≤ (b ^ (2 * Ls.length) + b) / (b + 1) := by
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos b)]
  induction Ls with
  | nil =>
    have h : overlap ([] : List (WireLayer V Q)) e w ⊆ {w} := fun u hu ↦ by
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hu).2
      simp only [cone, Finset.mem_inter, Finset.mem_singleton] at hx
      exact Finset.mem_singleton.mpr (e.injective (hx.2.symm.trans hx.1))
    have h1 := Nat.mul_le_mul_right (b + 1) (Finset.card_le_card h)
    simp only [Finset.card_singleton] at h1
    simpa [add_comm] using h1
  | cons L Ls ih =>
    have hL := hb L (by simp)
    have hLs : ∀ L' ∈ Ls, L'.BlockSizeLE b := fun L' hL' ↦ hb L' (by simp [hL'])
    have h1 : 1 ≤ b := (Finset.card_pos.mpr ⟨e w, by simp⟩).trans_le (card_blockmates hL (e w))
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have h2 := Nat.mul_le_mul_right (c + 1 + 1) (card_overlap_cons_le hL hLs e w)
    refine h2.trans ?_
    rw [Nat.add_sub_cancel, add_mul]
    refine (Nat.add_le_add_right (ih hLs) _).trans_eq ?_
    rw [List.length_cons]
    ring

/-! ## Measurement in the computational basis -/

section Law

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The law of a measurement in the computational basis: the diagonal of the state. -/
def law (ρ : Matrix ι ι ℂ) (x : ι) : ℝ := (ρ x x).re

omit [DecidableEq ι] in
/-- The diagonal of a state is a probability law. -/
theorem isLaw_law {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) : IsLaw (law ρ) := by
  classical
  refine ⟨fun x ↦ (Complex.le_def.mp (hρ.1.diag_nonneg (i := x))).1, ?_⟩
  have h := congrArg Complex.re hρ.2
  rw [Matrix.trace, Complex.re_sum] at h
  exact h

private theorem trace_diagonal_mul {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (g : ι → ℝ) :
    (Matrix.diagonal (fun x ↦ (g x : ℂ)) * ρ).trace = (mean (law ρ) g : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, mean, law]
  push_cast
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : ((ρ x x).re : ℂ) = ρ x x := hρ.coe_re_apply_self x
  rw [h, mul_comm]

/-- A measurement in the computational basis cannot separate two states by more than their trace
distance. -/
theorem prob_sub_prob_le_traceDist {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (A : Set ι) :
    prob (law σ) A - prob (law ρ) A ≤ traceDist ρ σ := by
  classical
  let E : Matrix ι ι ℂ := Matrix.diagonal fun x ↦ ((A.indicator (1 : ι → ℝ) x : ℝ) : ℂ)
  have hE : IsBinaryPOVM E := by
    refine isBinaryPOVM_of_projection ?_ ?_
    · exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun x ↦ Complex.conj_ofReal _)
    · rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext x
      by_cases hx : x ∈ A <;> simp [hx]
  have hp {τ : Matrix ι ι ℂ} (hτ : IsDensityOperator τ) :
      binaryOutcomeProb E τ = prob (law τ) A := by
    rw [binaryOutcomeProb, trace_diagonal_mul hτ.1.isHermitian, Complex.ofReal_re, mean, prob]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx]
  have h := abs_le.mp (abs_binaryOutcomeProb_sub_le_traceDist hE hρ hσ)
  rw [hp hρ, hp hσ] at h
  linarith [h.1]

end Law

omit [Fintype Q] in
private theorem diagonal_mem (v : V) (g : Q → ℝ) :
    Matrix.diagonal (fun x : V → Q ↦ (g (x v) : ℂ)) ∈ localOperators Q {v} := by
  refine ⟨fun s t ↦ if s = t then (g (s ⟨v, by simp⟩) : ℂ) else 0,
    fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h1 : (fun w : ({v} : Finset V) ↦ x w) = (fun w : ({v} : Finset V) ↦ y w) ↔ x = y := by
      refine ⟨fun he ↦ funext fun w ↦ ?_, fun he ↦ by rw [he]⟩
      by_cases hw : w ∈ ({v} : Finset V)
      · exact congrFun he ⟨w, hw⟩
      · exact h w hw
    simp only [Matrix.diagonal_apply, h1]
  · exact Matrix.diagonal_apply_ne _ fun he ↦ h fun w _ ↦ by rw [he]

/-! ## The output on a part of the wires -/

section Reduced

variable {W : Type*} [Fintype W] [DecidableEq W]

open Classical in
/-- A basis state of all wires as a basis state of the output wires and one of the ancillas. -/
def splitWires (e : W ↪ V) : (V → Q) ≃ (W → Q) × ({v // v ∉ Set.range e} → Q) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) fun _ ↦ Q).trans
    (((Equiv.ofInjective e e.injective).symm.arrowCongr (Equiv.refl Q)).prodCongr (Equiv.refl _))

open Classical in
/-- The reduced state of the output wires: the partial trace over all wires outside the range of
`e`. -/
def reducedState (e : W ↪ V) (X : Matrix (V → Q) (V → Q) ℂ) : Matrix (W → Q) (W → Q) ℂ :=
  ∑ z, X.submatrix (fun a ↦ (splitWires e).symm (a, z)) fun a ↦ (splitWires e).symm (a, z)

omit [Fintype V] [Fintype Q] [DecidableEq Q] [DecidableEq W] in
private theorem splitWires_symm_apply (e : W ↪ V)
    (r : (W → Q) × ({v // v ∉ Set.range e} → Q)) (w : W) : (splitWires e).symm r (e w) = r.1 w :=
  congrFun (congrArg Prod.fst ((splitWires e).apply_symm_apply r)) w

omit [DecidableEq Q] in
/-- A mean in the reduced state is the mean of the same function of the output wires in the full
state. -/
theorem mean_law_reducedState (e : W ↪ V) (X : Matrix (V → Q) (V → Q) ℂ) (g : (W → Q) → ℝ) :
    mean (law (reducedState e X)) g = mean (law X) fun x ↦ g fun w ↦ x (e w) := by
  classical
  simp only [mean]
  rw [← (splitWires e).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [splitWires_symm_apply, ← Finset.sum_mul]
  congr 1
  simp only [law, reducedState, Matrix.sum_apply, Matrix.submatrix_apply, Complex.re_sum]

omit [DecidableEq Q] in
/-- The reduced state of a state is a state. -/
theorem reducedState_density (e : W ↪ V) {X : Matrix (V → Q) (V → Q) ℂ}
    (hX : IsDensityOperator X) : IsDensityOperator (reducedState e X) := by
  classical
  refine ⟨Matrix.posSemidef_sum _ fun z _ ↦ hX.1.submatrix _, ?_⟩
  rw [← hX.2, Matrix.trace, Matrix.trace, ← (splitWires e).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, reducedState, Matrix.sum_apply, Matrix.submatrix_apply]

omit [DecidableEq Q] in
/-- Without ancillas the reduced state is the full state. -/
theorem reducedState_refl (X : Matrix (V → Q) (V → Q) ℂ) :
    reducedState (Function.Embedding.refl V) X = X := by
  classical
  have : IsEmpty {v // v ∉ Set.range (Function.Embedding.refl V)} :=
    ⟨fun v ↦ v.2 ⟨v.1, rfl⟩⟩
  ext a b
  have h (a : V → Q) (z) : (splitWires (Function.Embedding.refl V)).symm (a, z) = a :=
    funext fun w ↦ splitWires_symm_apply (Function.Embedding.refl V) (a, z) w
  simp only [reducedState, Matrix.sum_apply, Matrix.submatrix_apply, h]
  rw [Fintype.sum_unique]

end Reduced

variable {W : Type*} [Fintype W]

/-- The average over the wires of the single-wire observables `f w`, as a function of the
measured basis state. -/
def wireAverage (f : W → Q → ℝ) : (W → Q) → ℝ := average fun w x ↦ f w (x w)

variable [DecidableEq W]

/-- **The average concentrates in a circuit output.** Let `W` be the output wires among the wires
`V` of a circuit, selected by `e`. If the backward cone of every output wire meets the cones of at
most `N` output wires, the average of `n = |W|` single-wire observables with values in `[-1, 1]` has
variance at most `N / n`. -/
theorem variance_run_le {ρ : V → Matrix Q Q ℂ} (hρ : ∀ w, IsDensityOperator (ρ w))
    (Ls : List (WireLayer V Q)) (e : W ↪ V) {f : W → Q → ℝ} (hf : ∀ w a, |f w a| ≤ 1) {N : ℕ}
    (hN : ∀ w, (overlap Ls e w).card ≤ N) :
    variance (law (reducedState e (run Ls (tensor ρ)))) (wireAverage f) ≤ N / Fintype.card W := by
  have hd := run_density Ls (tensor_density ρ hρ)
  rw [variance, mean_law_reducedState, mean_law_reducedState]
  refine variance_average_le (f := fun w x ↦ f w (x (e w))) (isLaw_law hd)
    (fun w x ↦ hf w (x (e w))) (overlap Ls e) hN fun w u hu ↦ ?_
  have hdis : Disjoint (cone Ls {e w}) (cone Ls {e u}) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    exact fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
  have h := trace_mul_run_of_disjoint_cones (fun w ↦ (hρ w).2) Ls hdis (diagonal_mem (e w) (f w))
    (diagonal_mem (e u) (f u))
  rw [Matrix.diagonal_mul_diagonal] at h
  simp only [← Complex.ofReal_mul] at h
  rw [trace_diagonal_mul hd.1.isHermitian, trace_diagonal_mul hd.1.isHermitian,
    trace_diagonal_mul hd.1.isHermitian] at h
  exact_mod_cast h

/-! ## Distance from a symmetric ordered state -/

/-- **A symmetric ordered state is far from every shallow circuit output.** Let `W` be the output
wires among the wires `V` of a circuit, selected by `e`, and let `M` be the average of `n = |W|`
single-wire observables with values in `[-1, 1]`. Let `σ` be a state of the output wires in which
the two tails `M ≥ s` and `M ≤ -s` have the same probability and `E[M²] ≥ q`. If the backward cone
of every output wire meets the cones of at most `N` output wires, the output of the circuit on any
product state has trace distance at least `(q - s²) / (2 (1 - s²)) - N / (N + n s²)` from `σ`. -/
theorem circuit_traceDist_ge {ρ : V → Matrix Q Q ℂ} (hρ : ∀ w, IsDensityOperator (ρ w))
    (Ls : List (WireLayer V Q)) (e : W ↪ V) {f : W → Q → ℝ} (hf : ∀ w a, |f w a| ≤ 1) {N : ℕ}
    (hN : ∀ w, (overlap Ls e w).card ≤ N) {σ : Matrix (W → Q) (W → Q) ℂ}
    (hσ : IsDensityOperator σ) {s q : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hsymm : prob (law σ) {x | s ≤ wireAverage f x} = prob (law σ) {x | wireAverage f x ≤ -s})
    (hq : q ≤ mean (law σ) (fun x ↦ wireAverage f x ^ 2)) :
    (q - s ^ 2) / (2 * (1 - s ^ 2)) - N / (N + Fintype.card W * s ^ 2) ≤
      traceDist (reducedState e (run Ls (tensor ρ))) σ := by
  have hd := reducedState_density e (run_density Ls (tensor_density ρ hρ))
  obtain ⟨A, hA⟩ := exists_event_gap (isLaw_law hd) (isLaw_law hσ)
    (abs_average_le fun v x ↦ hf v (x v)) hs0 hs1 hsymm hq (variance_run_le hρ Ls e hf hN)
  refine le_trans (sub_le_sub_left ?_ _) (hA.trans (prob_sub_prob_le_traceDist hd hσ A))
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card W)).eq_or_lt with hn | hn
  · rw [← hn, div_zero, zero_div]
    positivity
  · refine le_of_eq ?_
    have : 0 < s ^ 2 := by positivity
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    field_simp

/-- **Size against overlap.** Let `σ` be a state of the `n` output wires in which `M` has a
symmetric law and `E[M²] ≥ q`. If a circuit in which the cone of every output wire meets at most `N`
cones of output wires prepares `σ` up to a trace distance `δ` with `2 δ < q`, then
`n (q - 2 δ)² ≤ 8 N`. -/
theorem card_mul_sq_le_of_overlap {ρ : V → Matrix Q Q ℂ} (hρ : ∀ w, IsDensityOperator (ρ w))
    (Ls : List (WireLayer V Q)) (e : W ↪ V) {N : ℕ} (hN : ∀ w, (overlap Ls e w).card ≤ N)
    {f : W → Q → ℝ} (hf : ∀ w a, |f w a| ≤ 1)
    {σ : Matrix (W → Q) (W → Q) ℂ} (hσ : IsDensityOperator σ)
    (hsymm : ∀ s, prob (law σ) {x | s ≤ wireAverage f x} = prob (law σ) {x | wireAverage f x ≤ -s})
    {q δ : ℝ} (hq : q ≤ mean (law σ) (fun x ↦ wireAverage f x ^ 2)) (hqδ : 2 * δ < q)
    (hδ : traceDist (reducedState e (run Ls (tensor ρ))) σ ≤ δ) :
    Fintype.card W * (q - 2 * δ) ^ 2 ≤ 8 * N := by
  have hδ0 := (traceDist_nonneg _ _).trans hδ
  have hq1 : q ≤ 1 :=
    hq.trans (mean_sq_le_one (isLaw_law hσ) (abs_average_le fun v x ↦ hf v (x v)))
  obtain ⟨t, ht⟩ : ∃ t, t = (q - 2 * δ) / 2 := ⟨_, rfl⟩
  have ht0 : 0 < t := by linarith
  have ht1 : t ≤ 1 / 2 := by linarith
  have hst : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have hs1 : √t < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have h := (circuit_traceDist_ge hρ Ls e hf hN hσ (Real.sqrt_pos.mpr ht0) hs1
    (hsymm _) hq).trans hδ
  rw [hst] at h
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hn : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
  generalize (N : ℝ) = N at h hN ⊢
  generalize (Fintype.card W : ℝ) = n at h hn ⊢
  have h1 : (q - t) / 2 ≤ (q - t) / (2 * (1 - t)) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have h2 : t / 2 ≤ N / (N + n * t) := by linarith
  have h3 : 0 < N + n * t := by
    rcases (add_nonneg hN (mul_nonneg hn ht0.le)).eq_or_lt with h0 | h0
    · rw [← h0, div_zero] at h2
      linarith
    · exact h0
  rw [le_div_iff₀ h3] at h2
  have h4 : q - 2 * δ = 2 * t := by linarith
  rw [h4]
  nlinarith [mul_nonneg ht0.le hN]

/-- **A distance bound for every circuit.** If in the target `σ` the average `M` over the `n ≥ 1`
output wires has a symmetric law and `E[M²] ≥ q`, every circuit in which the cone of an output wire
meets at most `N` cones of output wires stays at trace distance at least `(q - √(8 N / n)) / 2` from
`σ`. -/
theorem half_sub_sqrt_le_traceDist [Nonempty W] {ρ : V → Matrix Q Q ℂ}
    (hρ : ∀ w, IsDensityOperator (ρ w)) (Ls : List (WireLayer V Q)) (e : W ↪ V) {N : ℕ}
    (hN : ∀ w, (overlap Ls e w).card ≤ N) {f : W → Q → ℝ} (hf : ∀ w a, |f w a| ≤ 1)
    {σ : Matrix (W → Q) (W → Q) ℂ} (hσ : IsDensityOperator σ)
    (hsymm : ∀ s, prob (law σ) {x | s ≤ wireAverage f x} = prob (law σ) {x | wireAverage f x ≤ -s})
    {q : ℝ} (hq : q ≤ mean (law σ) (fun x ↦ wireAverage f x ^ 2)) :
    (q - √(8 * N / Fintype.card W)) / 2 ≤
      traceDist (reducedState e (run Ls (tensor ρ))) σ := by
  have hn : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  by_contra! hlt
  have h0 := Real.sqrt_nonneg (8 * N / Fintype.card W : ℝ)
  have h := card_mul_sq_le_of_overlap hρ Ls e hN hf hσ hsymm hq (by linarith) le_rfl
  rw [mul_comm, ← le_div_iff₀ hn] at h
  have h1 := Real.le_sqrt_of_sq_le h
  linarith

/-- **Size against depth.** Let `σ` be a state of the `n` output wires in which `M` has a symmetric
law and `E[M²] ≥ q`. If a circuit of depth `D` with blocks of at most `b` wires prepares `σ` up to a
trace distance `δ` with `2 δ < q`, then `(b + 1) n (q - 2 δ)² ≤ 8 (b ^ (2 D) + b)`. -/
theorem card_mul_sq_le_of_traceDist_le {ρ : V → Matrix Q Q ℂ}
    (hρ : ∀ w, IsDensityOperator (ρ w)) (Ls : List (WireLayer V Q)) {b : ℕ}
    (hb : ∀ L ∈ Ls, L.BlockSizeLE b) (e : W ↪ V) {f : W → Q → ℝ} (hf : ∀ w a, |f w a| ≤ 1)
    {σ : Matrix (W → Q) (W → Q) ℂ} (hσ : IsDensityOperator σ)
    (hsymm : ∀ s, prob (law σ) {x | s ≤ wireAverage f x} = prob (law σ) {x | wireAverage f x ≤ -s})
    {q δ : ℝ} (hq : q ≤ mean (law σ) (fun x ↦ wireAverage f x ^ 2)) (hqδ : 2 * δ < q)
    (hδ : traceDist (reducedState e (run Ls (tensor ρ))) σ ≤ δ) :
    (b + 1) * (Fintype.card W * (q - 2 * δ) ^ 2) ≤ 8 * ((b : ℝ) ^ (2 * Ls.length) + b) := by
  have h := card_mul_sq_le_of_overlap hρ Ls e (card_overlap_le Ls hb e) hf hσ hsymm hq hqδ hδ
  have h1 := Nat.cast_div_le (α := ℝ) (m := b ^ (2 * Ls.length) + b) (n := b + 1)
  have hb0 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos b)
  rw [le_div_iff₀ hb0] at h1
  have h2 := mul_le_mul_of_nonneg_left h hb0.le
  push_cast at h1 h2 ⊢
  linarith

/-- **The depth grows at least like `log n`.** A circuit with blocks of at most `b ≥ 2` wires that
prepares a state of the `n` output wires with a symmetric law of `M` and `E[M²] ≥ q` up to a trace
distance `δ < q / 2` has depth at least `log (n (q - 2 δ)² / 8)` in base `b²`. -/
theorem logb_le_depth {ρ : V → Matrix Q Q ℂ} (hρ : ∀ w, IsDensityOperator (ρ w))
    (Ls : List (WireLayer V Q)) {b : ℕ} (hb2 : 2 ≤ b) (hb : ∀ L ∈ Ls, L.BlockSizeLE b)
    (e : W ↪ V) {f : W → Q → ℝ}
    (hf : ∀ w a, |f w a| ≤ 1) {σ : Matrix (W → Q) (W → Q) ℂ} (hσ : IsDensityOperator σ)
    (hsymm : ∀ s, prob (law σ) {x | s ≤ wireAverage f x} = prob (law σ) {x | wireAverage f x ≤ -s})
    {q δ : ℝ} (hq : q ≤ mean (law σ) (fun x ↦ wireAverage f x ^ 2)) (hqδ : 2 * δ < q)
    (hδ : traceDist (reducedState e (run Ls (tensor ρ))) σ ≤ δ) :
    Real.logb ((b : ℝ) ^ 2) (Fintype.card W * (q - 2 * δ) ^ 2 / 8) ≤ Ls.length := by
  have h := card_mul_sq_le_of_traceDist_le hρ Ls hb e hf hσ hsymm hq hqδ hδ
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb2
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card W)).eq_or_lt with hn | hn
  · simp [← hn]
  · have hpos : 0 < (q - 2 * δ) ^ 2 := pow_pos (by linarith) 2
    rw [Real.logb_le_iff_le_rpow (one_lt_pow₀ hb1 two_ne_zero) (by positivity),
      Real.rpow_natCast, ← pow_mul]
    have h1 : (1 : ℝ) ≤ (b : ℝ) ^ (2 * Ls.length) := one_le_pow₀ hb1.le
    have h2 : (b + 1 : ℝ) * (Fintype.card W * (q - 2 * δ) ^ 2) ≤
        (b + 1) * (8 * (b : ℝ) ^ (2 * Ls.length)) := h.trans (by nlinarith)
    linarith [le_of_mul_le_mul_left h2 (by linarith)]

end Circuit

/-! ## The mixture of the two polarized states -/

section Polarized

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The value `1` or `-1` of a spin. -/
def spin (_ : V) (a : Bool) : ℝ := if a then 1 else -1

/-- The state with the given probabilities in the computational basis and no coherence. -/
def diagonalState (p : (V → Bool) → ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.diagonal fun x ↦ (p x : ℂ)

/-- All spins up or all spins down, with probability one half each. -/
def catLaw (x : V → Bool) : ℝ :=
  (if x = fun _ ↦ true then 1 / 2 else 0) + if x = fun _ ↦ false then 1 / 2 else 0

/-- The polarized mixture with weight `c`, and a background law `r` with weight `1 - c`. -/
def orderedLaw (c : ℝ) (r : (V → Bool) → ℝ) (x : V → Bool) : ℝ := c * catLaw x + (1 - c) * r x

/-- The magnetization per spin. -/
def magnetization : (V → Bool) → ℝ := wireAverage (spin (V := V))

omit [Fintype V] [DecidableEq V] in
/-- The value of a spin lies in `[-1, 1]`. -/
theorem abs_spin_le (v : V) (a : Bool) : |spin v a| ≤ 1 := by
  cases a <;> simp [spin]

omit [DecidableEq V] in
private theorem magnetization_flip (x : V → Bool) :
    magnetization (fun w ↦ !x w) = -magnetization x := by
  have h (v : V) : spin v (!x v) = -spin v (x v) := by cases x v <;> simp [spin]
  simp only [magnetization, wireAverage, average, h, Finset.sum_neg_distrib, neg_div]

/-- The diagonal state of a law is a density operator. -/
theorem diagonalState_density {p : (V → Bool) → ℝ} (hp : IsLaw p) :
    IsDensityOperator (diagonalState p) := by
  refine ⟨Matrix.PosSemidef.diagonal fun x ↦ Complex.zero_le_real.mpr (hp.nonneg x), ?_⟩
  rw [diagonalState, Matrix.trace_diagonal]
  exact_mod_cast hp.sum_eq_one

omit [DecidableEq V] in
/-- The measured law of a diagonal state is the law on its diagonal. -/
theorem law_diagonalState (p : (V → Bool) → ℝ) : law (diagonalState p) = p := by
  funext x
  simp [law, diagonalState]

/-- If a law does not change when all spins are flipped, the magnetization has a symmetric law. -/
theorem prob_magnetization_symm {p : (V → Bool) → ℝ} (hp : ∀ x, p (fun w ↦ !x w) = p x) (s : ℝ) :
    prob p {x | s ≤ magnetization x} = prob p {x | magnetization x ≤ -s} := by
  classical
  have hinv : Function.Involutive fun (x : V → Bool) w ↦ !x w := fun x ↦ by simp
  rw [prob, prob, ← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change Set.indicator _ p (fun w ↦ !x w) = _
  simp only [Set.indicator_apply, hp]
  congr 1
  change (s ≤ magnetization fun w ↦ !x w) = (magnetization x ≤ -s)
  rw [magnetization_flip, le_neg]

/-- The law of the polarized mixture is a probability law. -/
theorem isLaw_catLaw : IsLaw (catLaw (V := V)) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · unfold catLaw
    split_ifs <;> norm_num
  · simp only [catLaw, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num

omit [DecidableEq V] in
private theorem catLaw_flip (x : V → Bool) : catLaw (fun w ↦ !x w) = catLaw x := by
  have h (a : Bool) : ((fun w ↦ !x w) = fun _ ↦ a) ↔ x = fun _ ↦ !a := by
    simp only [funext_iff, Bool.not_eq_eq_eq_not]
  simp only [catLaw, h, Bool.not_true, Bool.not_false]
  exact add_comm _ _

/-- A mixture of the polarized law with a background law is a probability law. -/
theorem isLaw_orderedLaw {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {r : (V → Bool) → ℝ}
    (hr : IsLaw r) : IsLaw (orderedLaw c r) := by
  refine ⟨fun x ↦ add_nonneg (mul_nonneg hc0 (isLaw_catLaw.nonneg x))
    (mul_nonneg (by linarith) (hr.nonneg x)), ?_⟩
  simp only [orderedLaw, Finset.sum_add_distrib, ← Finset.mul_sum, isLaw_catLaw.sum_eq_one,
    hr.sum_eq_one]
  ring

/-- The polarized part with weight `c` gives the squared magnetization at least the mean `c`. -/
theorem le_mean_orderedLaw [Nonempty V] {c : ℝ} (hc1 : c ≤ 1) {r : (V → Bool) → ℝ}
    (hr : IsLaw r) : c ≤ mean (orderedLaw c r) (fun x ↦ magnetization x ^ 2) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : magnetization (fun _ : V ↦ true) = 1 := by
    simp [magnetization, wireAverage, average, spin, hn]
  have h2 : magnetization (fun _ : V ↦ false) = -1 := by
    simp [magnetization, wireAverage, average, spin, hn]
  have h3 : mean (catLaw (V := V)) (fun x ↦ magnetization x ^ 2) = 1 := by
    simp only [mean, catLaw, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, h1, h2]
    norm_num
  have h4 : mean (orderedLaw c r) (fun x ↦ magnetization x ^ 2) =
      c * mean (catLaw (V := V)) (fun x ↦ magnetization x ^ 2) +
        (1 - c) * mean r (fun x ↦ magnetization x ^ 2) := by
    simp only [mean, orderedLaw, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have h5 : 0 ≤ mean r (fun x ↦ magnetization x ^ 2) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hr.nonneg x) (sq_nonneg _)
  rw [h4, h3]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc1) h5]

variable {W : Type*} [Fintype W] [DecidableEq W]

private theorem depth_three_bound {ρ : V → Matrix Bool Bool ℂ}
    (hρ : ∀ w, IsDensityOperator (ρ w)) {Ls : List (WireLayer V Bool)}
    (hb : ∀ L ∈ Ls, L.BlockSizeLE 2) (hD : Ls.length ≤ 3) (e : W ↪ V) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) {r : (W → Bool) → ℝ} (hr : IsLaw r) (hflip : ∀ x, r (fun w ↦ !x w) = r x)
    {m : ℕ} (hm : 0 < m) (hn : m ≤ Fintype.card W) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (c - s ^ 2) / (2 * (1 - s ^ 2)) - 22 / (22 + m * s ^ 2) ≤
      traceDist (reducedState e (run Ls (tensor ρ))) (diagonalState (orderedLaw c r)) := by
  have : Nonempty W := Fintype.card_pos_iff.mp (hm.trans_le hn)
  have hN (w : W) : (overlap Ls e w).card ≤ 22 :=
    (card_overlap_le Ls hb e w).trans (Nat.div_le_div_right (c := 3) (Nat.add_le_add_right
      (Nat.pow_le_pow_right two_pos (by omega) : _ ≤ 2 ^ 6) 2))
  have h := circuit_traceDist_ge hρ Ls e abs_spin_le hN
    (diagonalState_density (isLaw_orderedLaw hc0 hc1 hr)) hs0 hs1 (q := c)
    (by
      rw [law_diagonalState]
      exact prob_magnetization_symm (fun x ↦ by rw [orderedLaw, orderedLaw, catLaw_flip, hflip]) s)
    (by
      rw [law_diagonalState]
      exact le_mean_orderedLaw hc1 hr)
  refine le_trans (sub_le_sub_left ?_ _) h
  have hmn : (m : ℝ) ≤ Fintype.card W := Nat.cast_le.mpr hn
  push_cast
  gcongr

/-- **Explicit numbers for the polarized mixture.** On at least `199` output spins, every circuit of
depth at most three with blocks of at most two spins and a product input stays at trace distance at
least `2 / 5` from the mixture of the two fully polarized states, with any number of ancillas. The
bound of `circuit_traceDist_ge` with `q = 1` and `N = 22` tends to `1 / 2 - 22 / (22 + n)` for
`s → 1`, so it exceeds `2 / 5` for some `s` if and only if `n > 198`. -/
theorem catLaw_traceDist_ge {ρ : V → Matrix Bool Bool ℂ} (hρ : ∀ w, IsDensityOperator (ρ w))
    {Ls : List (WireLayer V Bool)} (hb : ∀ L ∈ Ls, L.BlockSizeLE 2) (hD : Ls.length ≤ 3)
    (e : W ↪ V) (hn : 199 ≤ Fintype.card W) :
    2 / 5 ≤ traceDist (reducedState e (run Ls (tensor ρ))) (diagonalState catLaw) := by
  have h := depth_three_bound hρ hb hD e zero_le_one le_rfl isLaw_catLaw catLaw_flip (by norm_num)
    hn (s := 999 / 1000) (by norm_num) (by norm_num)
  have he : orderedLaw 1 catLaw = catLaw (V := W) := funext fun x ↦ by simp [orderedLaw]
  rw [he] at h
  exact le_trans (by norm_num) h

/-- **Explicit numbers for a partially ordered mixture.** Let the target be the polarized mixture
with weight one half and any background that does not change when all spins are flipped, for
instance the uniform one. On at least `1148` output spins, every circuit of depth at most three with
blocks of at most two spins and a product input stays at trace distance at least `1 / 10` from it,
with any number of ancillas. With `q = 1 / 2` the bound of `circuit_traceDist_ge` stays below
`1 / 4` for every `n`. -/
theorem orderedLaw_half_traceDist_ge {ρ : V → Matrix Bool Bool ℂ}
    (hρ : ∀ w, IsDensityOperator (ρ w)) {Ls : List (WireLayer V Bool)}
    (hb : ∀ L ∈ Ls, L.BlockSizeLE 2) (hD : Ls.length ≤ 3) (e : W ↪ V) {r : (W → Bool) → ℝ}
    (hr : IsLaw r) (hflip : ∀ x, r (fun w ↦ !x w) = r x) (hn : 1148 ≤ Fintype.card W) :
    1 / 10 ≤
      traceDist (reducedState e (run Ls (tensor ρ))) (diagonalState (orderedLaw (1 / 2) r)) := by
  have h := depth_three_bound hρ hb hD e (c := 1 / 2) (by norm_num) (by norm_num) hr hflip
    (by norm_num) hn (s := 9 / 20) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h

/-- The uniform law is a probability law. -/
theorem isLaw_uniform : IsLaw (fun _ : V → Bool ↦ ((2 : ℝ) ^ Fintype.card V)⁻¹) := by
  refine ⟨fun _ ↦ by positivity, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- The uniform background satisfies both hypotheses of `orderedLaw_half_traceDist_ge`. -/
example {ρ : V → Matrix Bool Bool ℂ} (hρ : ∀ w, IsDensityOperator (ρ w))
    {Ls : List (WireLayer V Bool)} (hb : ∀ L ∈ Ls, L.BlockSizeLE 2) (hD : Ls.length ≤ 3)
    (e : W ↪ V) (hn : 1148 ≤ Fintype.card W) :
    1 / 10 ≤ traceDist (reducedState e (run Ls (tensor ρ)))
      (diagonalState (orderedLaw (1 / 2) fun _ ↦ ((2 : ℝ) ^ Fintype.card W)⁻¹)) :=
  orderedLaw_half_traceDist_ge hρ hb hD e isLaw_uniform (fun _ ↦ rfl) hn

/-- The blocks `{0, 1}`, `{2, 3}`, ... on `n` spins satisfy the hypothesis on the block size. The
channel is the identity here, and any other normalized channels on the blocks can take its place. -/
example (n : ℕ) : ∃ L : WireLayer (Fin n) Bool, L.BlockSizeLE 2 ∧
    ∀ v w : Fin n, L.blockOf v = L.blockOf w ↔ v.val / 2 = w.val / 2 := by
  refine ⟨⟨n, fun w ↦ ⟨w.val / 2, (Nat.div_le_self _ _).trans_lt w.2⟩, fun _ ↦ 1, fun _ _ ↦ 1,
    fun _ ↦ by simp [IsKrausChannel]⟩, fun j ↦ ?_, fun v w ↦ Fin.ext_iff⟩
  refine (Fintype.card_le_of_injective (β := Fin 2)
    (fun w ↦ ⟨w.1.val % 2, Nat.mod_lt _ two_pos⟩) ?_).trans_eq (Fintype.card_fin 2)
  rintro ⟨v, hv⟩ ⟨w, hw⟩ h
  have h1 : v.val / 2 = w.val / 2 := congrArg Fin.val (hv.trans hw.symm)
  have h2 : v.val % 2 = w.val % 2 := congrArg Fin.val h
  exact Subtype.ext (Fin.ext (show v.val = w.val by omega))

end Polarized

/-! ## A circuit that attains the logarithm -/

section Copy

/-- A tensor product of matrix units is a matrix unit. -/
theorem tensor_single {I : Type*} [Fintype I] [DecidableEq I] {α : I → Type*}
    [∀ i, DecidableEq (α i)] [DecidableEq (∀ i, α i)] (f g : ∀ i, α i) (c : I → ℂ) :
    tensor (fun i ↦ Matrix.single (f i) (g i) (c i)) = Matrix.single f g (∏ i, c i) := by
  ext x y
  simp only [tensor, Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · by_contra hne
    have hf := fun i ↦ Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
    refine h ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · by_contra hi
      exact hf i (ite_eq_right fun h' ↦ hi h'.1)
    · by_contra hi
      exact hf i (ite_eq_right fun h' ↦ hi h'.2)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The layer in which every wire `v` takes the value of the wire `src v` of its own block. Every
block is measured in the computational basis, and the new basis state is prepared. -/
def copyLayer {B : ℕ} (block : V → Fin B) (src : V → V) (h : ∀ v, block (src v) = block v) :
    WireLayer V Bool where
  blocks := B
  blockOf := block
  count j := Fintype.card ({w // block w = j} → Bool)
  operator j a := Matrix.single
    (fun w ↦ (Fintype.equivFin _).symm a ⟨src w.1, (h w.1).trans w.2⟩)
    ((Fintype.equivFin _).symm a) 1
  normalized j := by
    refine ((Fintype.equivFin ({w // block w = j} → Bool)).symm.sum_comp fun s ↦
      (Matrix.single (fun w : {w // block w = j} ↦ s ⟨src w.1, (h w.1).trans w.2⟩) s (1 : ℂ))ᴴ *
        Matrix.single (fun w : {w // block w = j} ↦ s ⟨src w.1, (h w.1).trans w.2⟩) s 1).trans ?_
    ext x y
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]

/-- The law of `x ∘ g` if `x` has the law `p`. -/
def pushLaw (g : V → V) (p : (V → Bool) → ℝ) (z : V → Bool) : ℝ :=
  ∑ y, if y ∘ g = z then p y else 0

/-- A copy layer acts on a diagonal state by `pushLaw`. -/
theorem copyLayer_action {B : ℕ} (block : V → Fin B) (src : V → V)
    (h : ∀ v, block (src v) = block v) (p : (V → Bool) → ℝ) :
    (copyLayer block src h).action (diagonalState p) = diagonalState (pushLaw src p) := by
  let L := copyLayer block src h
  let E : (V → Bool) ≃ L.Selector :=
    (Equiv.piCongrFiberwise (f := block) fun _ ↦ Equiv.refl _).trans
      (Equiv.piCongrRight fun j : Fin B ↦ Fintype.equivFin ({w // block w = j} → Bool))
  have hK (y : V → Bool) : L.physicalKraus (E y) = Matrix.single (y ∘ src) y 1 := by
    have h1 : (fun j ↦ L.operator j (E y j)) =
        fun j ↦ Matrix.single (L.split (y ∘ src) j) (L.split y j) 1 := by
      funext (j : Fin B)
      let s : {w // block w = j} → Bool := fun w ↦ y w.1
      have hs : (Fintype.equivFin ({w // block w = j} → Bool)).symm (Fintype.equivFin _ s) = s :=
        Equiv.symm_apply_apply _ s
      change Matrix.single (fun w : {w // block w = j} ↦
        (Fintype.equivFin ({w // block w = j} → Bool)).symm (Fintype.equivFin _ s)
          ⟨src w.1, (h w.1).trans w.2⟩)
        ((Fintype.equivFin ({w // block w = j} → Bool)).symm (Fintype.equivFin _ s)) 1 = _
      rw [hs]
      rfl
    rw [WireLayer.physicalKraus, h1, tensor_single]
    ext x z
    simp [pull, Matrix.single_apply]
  have h2 : L.action (diagonalState p) =
      ∑ a, L.physicalKraus a * diagonalState p * (L.physicalKraus a)ᴴ :=
    (Fintype.equivFin L.Selector).symm.sum_comp
      (fun a ↦ L.physicalKraus a * diagonalState p * (L.physicalKraus a)ᴴ)
  rw [h2, ← E.sum_comp]
  ext x z
  simp only [hK, diagonalState, Matrix.sum_apply, Matrix.conjTranspose_single, star_one,
    Matrix.single_mul_mul_single, Matrix.diagonal_apply_eq, one_mul, mul_one, Matrix.single_apply,
    Matrix.diagonal_apply, pushLaw]
  by_cases hxz : x = z
  · subst hxz
    simp only [and_self, ite_true]
    push_cast
    exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  · rw [ite_eq_right hxz]
    exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun hy ↦ hxz (hy.1.symm.trans hy.2)

private theorem pushLaw_pushLaw (g g' : V → V) (p : (V → Bool) → ℝ) :
    pushLaw g' (pushLaw g p) = pushLaw (g ∘ g') p := by
  funext z
  simp only [pushLaw, ← Finset.sum_filter]
  simp only [Finset.sum_filter]
  rw [show (∑ u : V → Bool, if u ∘ g' = z then ∑ y, (if y ∘ g = u then p y else 0) else 0) =
    ∑ u : V → Bool, ∑ y, if y ∘ g = u then (if u ∘ g' = z then p y else 0) else 0 from
      Finset.sum_congr rfl fun u _ ↦ by
        split_ifs with hu
        · rfl
        · simp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_ite_eq]
  simp [Function.comp_assoc]

private theorem pushLaw_id (p : (V → Bool) → ℝ) : pushLaw id p = p := by
  funext z
  simp [pushLaw]

/-- If every wire takes the value of the same wire, a flip invariant law becomes the polarized
mixture. -/
private theorem pushLaw_const (v₀ : V) {p : (V → Bool) → ℝ} (hp : IsLaw p)
    (hflip : ∀ x, p (fun w ↦ !x w) = p x) : pushLaw (fun _ ↦ v₀) p = catLaw := by
  have hinv : Function.Involutive fun (x : V → Bool) w ↦ !x w := fun x ↦ by simp
  have hconst (b : Bool) : pushLaw (fun _ ↦ v₀) p (fun _ ↦ b) = ∑ y, if y v₀ = b then p y else 0 :=
    Finset.sum_congr rfl fun y _ ↦ by
      have h : (y ∘ fun _ : V ↦ v₀) = (fun _ ↦ b) ↔ y v₀ = b :=
        ⟨fun h ↦ congrFun h v₀, fun h ↦ funext fun _ ↦ h⟩
      simp only [h]
  have h1 : ∑ y, (if y v₀ = true then p y else 0) = ∑ y, if y v₀ = false then p y else 0 := by
    rw [← Equiv.sum_comp hinv.toPerm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change (if (!y v₀) = true then p (fun w ↦ !y w) else 0) = _
    simp only [hflip, Bool.not_eq_true']
  have h2 : ∑ y, (if y v₀ = true then p y else 0) + ∑ y, (if y v₀ = false then p y else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hp.sum_eq_one]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    cases y v₀ <;> simp
  funext z
  by_cases hz : ∃ b, z = fun _ ↦ b
  · obtain ⟨b, rfl⟩ := hz
    have hne (a b : Bool) : ((fun _ : V ↦ a) = fun _ ↦ b) ↔ a = b :=
      ⟨fun h ↦ congrFun h v₀, fun h ↦ by rw [h]⟩
    rw [hconst]
    cases b <;> simp only [catLaw, hne] <;> norm_num <;> linarith
  · have h3 (b : Bool) : z ≠ fun _ ↦ b := fun h ↦ hz ⟨b, h⟩
    rw [catLaw, ite_eq_right (h3 true), ite_eq_right (h3 false), add_zero]
    exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ hz ⟨y v₀, h.symm⟩

omit [DecidableEq V] in
/-- The maximally mixed product state is the diagonal state of the uniform law. -/
theorem tensor_half : tensor (fun _ : V ↦ (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) =
    diagonalState fun _ ↦ ((2 : ℝ) ^ Fintype.card V)⁻¹ := by
  ext x y
  simp only [tensor, diagonalState, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨w, hw⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw])

/-- The maximally mixed state of one spin is a density operator. -/
theorem half_density : IsDensityOperator ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) := by
  refine ⟨Matrix.PosSemidef.one.smul (by norm_num [Complex.le_def]), ?_⟩
  simp [Matrix.trace_smul]

/-- On the `2 ^ D` wires `Fin D → Bool`, the layer that copies the wires with coordinate `k` equal
to zero to their neighbors in the direction `k`. -/
private def cubeLayer {D : ℕ} (k : Fin D) : WireLayer (Fin D → Bool) Bool :=
  copyLayer (fun w ↦ Fintype.equivFin (Fin D → Bool) (Function.update w k false))
    (fun w ↦ Function.update w k false) fun w ↦ by rw [Function.update_idem]

private theorem cubeLayer_blockSizeLE {D : ℕ} (k : Fin D) : (cubeLayer k).BlockSizeLE 2 := by
  intro j
  refine (Fintype.card_le_of_injective (fun w ↦ w.1 k) ?_).trans_eq Fintype.card_bool
  rintro ⟨v, hv⟩ ⟨w, hw⟩ hvw
  have h : Function.update v k false = Function.update w k false :=
    (Fintype.equivFin (Fin D → Bool)).injective (hv.trans hw.symm)
  refine Subtype.ext (funext fun i ↦ ?_)
  by_cases hi : i = k
  · exact hi ▸ hvw
  · simpa [hi] using congrFun h i

private theorem run_cubeLayers {D : ℕ} (ks : List (Fin D)) (p : ((Fin D → Bool) → Bool) → ℝ) :
    run (ks.map cubeLayer) (diagonalState p) =
      diagonalState (pushLaw (fun w i ↦ if i ∈ ks then false else w i) p) := by
  induction ks generalizing p with
  | nil =>
    simp only [List.not_mem_nil, ite_false]
    exact (congrArg diagonalState (pushLaw_id p)).symm
  | cons k ks ih =>
    change run (ks.map cubeLayer) ((cubeLayer k).action (diagonalState p)) = _
    rw [cubeLayer, copyLayer_action, ih, pushLaw_pushLaw]
    congr 2
    funext w i
    by_cases hi : i = k
    · simp [hi]
    · simp [hi]

/-- **The logarithm is attained.** On `2 ^ D` spins a circuit of depth `D` with blocks of at most
two spins prepares the mixture of the two fully polarized states from a product state. One uniform
bit is copied along the `D` directions of the cube `Fin D → Bool`. For this target the lower bound
`logb_le_depth` with `q = 1` and `δ = 0` is `log₄ (2 ^ D / 8) = (D - 3) / 2`, so the logarithm is
sharp up to a factor of two and a constant. -/
theorem exists_circuit_catLaw (D : ℕ) :
    ∃ (ρ : (Fin D → Bool) → Matrix Bool Bool ℂ) (Ls : List (WireLayer (Fin D → Bool) Bool)),
      (∀ w, IsDensityOperator (ρ w)) ∧ (∀ L ∈ Ls, L.BlockSizeLE 2) ∧ Ls.length = D ∧
        run Ls (tensor ρ) = diagonalState catLaw := by
  refine ⟨fun _ ↦ (1 / 2 : ℂ) • 1, (List.finRange D).map cubeLayer, fun _ ↦ half_density, ?_,
    by simp, ?_⟩
  · intro L hL
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hL
    exact cubeLayer_blockSizeLE k
  · rw [tensor_half, run_cubeLayers]
    simp only [List.mem_finRange, ite_true]
    rw [pushLaw_const (fun _ ↦ false) isLaw_uniform fun _ ↦ rfl]

end Copy

end SKEFTHawking.QuantumNetwork.ShallowCircuitOrder
