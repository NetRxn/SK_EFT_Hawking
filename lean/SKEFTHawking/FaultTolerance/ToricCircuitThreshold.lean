/-
The toric code under circuit noise: a threshold above `3 × 10⁻⁴` per location.

Setting. `T` rounds of check measurement on the `L × L` torus, `L ≥ 2`, with one bare
ancilla per check. The code block starts without error and the rounds are followed by a
perfect one. Each round measures all vertex checks and then all face checks, in eight
layers of CNOTs, and every check turns around its site: right, up, left, down for a
vertex and bottom, right, top, left for a face (`starTurn`, `faceTurn`). Every circuit
location fails with local stochastic noise at rate `p` (`LocationNoise`). The two error
types are decoded separately by a smallest set of elementary faults, the decoder of
`CircuitNoiseThreshold`.

Results.

* `toric_measure_location_failure_le`: below `p₀ = 1/3256 > 3.07 × 10⁻⁴` a wrong
  outcome has probability at most a constant times `(3T + 1) L² (p/p₀)^(L/2)`. If qubits
  do not fail while they wait for the preparation and reading of ancillas,
  `p₀ = 1/2904 > 3.44 × 10⁻⁴`.
* `exists_forall_toric_location_failure_le`: below `p₀` the failure probability tends to
  zero with `L` for any number of rounds up to `β^L` with `β (p/p₀)^(1/2) < 1`.

Compared with `CircuitNoiseThreshold`. That module gives `1.35 × 10⁻⁹` for eight layers
in any order, as a rate per elementary fault, and covers all codes of bounded degree.
Here the rate is per location, and the result is for the toric code with this order. The
gain comes from merging faults that change the same bits and from counting closed paths
instead of connected sets. The exponent improves from `⌈L/2⌉/2` to `L/2`, because every
class moves an error by at most one step along each axis (`xSchedule_distance`,
`zSchedule_distance`).

Compared with the literature. Dennis, Kitaev, Landahl and Preskill
(arXiv:quant-ph/0110143, section 7) count paths for a circuit that measures
both check types in the same four layers, with independent faults and to leading order
in their rates. Unless preparation and reading errors dominate, they find it sufficient
that `3 p_CNOT + 2 p_s < 3.5 × 10⁻⁴` for the rates of CNOT and storage errors, which is
`7 × 10⁻⁵` at equal rates and `1.7 × 10⁻⁴` for storage errors alone.

`p₀` is a lower bound on the threshold, not an estimate of it. Not covered: a faulty
start or last round, other gate orders, codes with boundary, matching with weights from
the fault rates, efficient decoding.
-/

import SKEFTHawking.FaultTolerance.CircuitLocations

namespace SKEFTHawking.FaultTolerance.ToricCode

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

variable {L : ℕ}

/-! ### The schedule -/

/-- Layers of the CNOTs of the vertex checks: right, up, left, down. -/
def starTurn (s : Site L) (e : Edge L) : Fin 8 :=
  match e with
  | (a, false) => if a = s then 0 else 2
  | (a, true) => if a = s then 1 else 3

/-- Layers of the CNOTs of the face checks: bottom, right, top, left. -/
def faceTurn (s : Site L) (e : Edge L) : Fin 8 :=
  match e with
  | (a, false) => if a = s then 4 else 6
  | (a, true) => if a = s then 7 else 5

theorem starTurn_lt_faceTurn (s s' : Site L) (e : Edge L) : starTurn s e < faceTurn s' e := by
  obtain ⟨a, b⟩ := e
  cases b <;> simp only [starTurn, faceTurn] <;> split <;> split <;> decide

theorem starMatrix_false {s a : Site L} (h : starMatrix s (a, false) ≠ 0) (hne : a ≠ s) :
    a = (s.1 - 1, s.2) := by
  by_contra hcon; simp_all [starMatrix]

theorem starMatrix_true {s a : Site L} (h : starMatrix s (a, true) ≠ 0) (hne : a ≠ s) :
    a = (s.1, s.2 - 1) := by
  by_contra hcon; simp_all [starMatrix]

theorem faceMatrix_false {s a : Site L} (h : faceMatrix s (a, false) ≠ 0) (hne : a ≠ s) :
    s = (a.1, a.2 - 1) := by
  by_contra hcon; simp_all [faceMatrix, eq_comm]

theorem faceMatrix_true {s a : Site L} (h : faceMatrix s (a, true) ≠ 0) (hne : a ≠ s) :
    s = (a.1 - 1, a.2) := by
  by_contra hcon; simp_all [faceMatrix, eq_comm]

theorem starTurn_edge {s : Site L} {e e' : Edge L} (h : starMatrix s e ≠ 0)
    (h' : starMatrix s e' ≠ 0) (hl : starTurn s e = starTurn s e') : e = e' := by
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  cases b <;> cases b' <;> simp only [starTurn] at hl <;> split at hl <;> split at hl <;>
    first
    | exact absurd hl (by decide)
    | (subst_vars; rfl)
    | rw [starMatrix_false h (by assumption), starMatrix_false h' (by assumption)]
    | rw [starMatrix_true h (by assumption), starMatrix_true h' (by assumption)]

theorem starTurn_site {s s' : Site L} {e : Edge L} (h : starMatrix s e ≠ 0)
    (h' : starMatrix s' e ≠ 0) (hl : starTurn s e = starTurn s' e) : s = s' := by
  obtain ⟨a, b⟩ := e
  cases b <;> simp only [starTurn] at hl <;> split at hl <;> split at hl <;>
    first
    | exact absurd hl (by decide)
    | (subst_vars; rfl)
    | (have h1 := (starMatrix_false h (by assumption)).symm.trans
        (starMatrix_false h' (by assumption))
       simpa [Prod.ext_iff] using h1)
    | (have h1 := (starMatrix_true h (by assumption)).symm.trans
        (starMatrix_true h' (by assumption))
       simpa [Prod.ext_iff] using h1)

theorem faceTurn_edge {s : Site L} {e e' : Edge L} (h : faceMatrix s e ≠ 0)
    (h' : faceMatrix s e' ≠ 0) (hl : faceTurn s e = faceTurn s e') : e = e' := by
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  cases b <;> cases b' <;> simp only [faceTurn] at hl <;> split at hl <;> split at hl <;>
    first
    | exact absurd hl (by decide)
    | (subst_vars; rfl)
    | (have h1 := (faceMatrix_false h (by assumption)).symm.trans
        (faceMatrix_false h' (by assumption))
       simpa [Prod.ext_iff] using h1)
    | (have h1 := (faceMatrix_true h (by assumption)).symm.trans
        (faceMatrix_true h' (by assumption))
       simpa [Prod.ext_iff] using h1)

theorem faceTurn_site {s s' : Site L} {e : Edge L} (h : faceMatrix s e ≠ 0)
    (h' : faceMatrix s' e ≠ 0) (hl : faceTurn s e = faceTurn s' e) : s = s' := by
  obtain ⟨a, b⟩ := e
  cases b <;> simp only [faceTurn] at hl <;> split at hl <;> split at hl <;>
    first
    | exact absurd hl (by decide)
    | (subst_vars; rfl)
    | rw [faceMatrix_false h (by assumption), faceMatrix_false h' (by assumption)]
    | rw [faceMatrix_true h (by assumption), faceMatrix_true h' (by assumption)]

variable [NeZero L]

/-- The round as `X` errors see it. -/
abbrev turnRound (L : ℕ) [NeZero L] : RoundCircuit (Edge L) (Site L) (Site L) 8 :=
  (code L).xRound starTurn faceTurn

/-- All vertex checks and then all face checks, each turning around its site, is a
valid schedule. -/
theorem valid_turnRound : (turnRound L).Valid where
  controlAncilla _ _ _ h h' hl := starTurn_edge h h' hl
  targetAncilla _ _ _ h h' hl := faceTurn_edge h h' hl
  qubitControl _ _ _ h h' hl := starTurn_site h h' hl
  qubitTarget _ _ _ h h' hl := faceTurn_site h h' hl
  qubitBoth _ _ _ _ _ := (starTurn_lt_faceTurn _ _ _).ne
  crossing r r' := by
    refine (sum_congr rfl fun i _ => ite_eq_left (starTurn_lt_faceTurn r r' i)).trans ?_
    exact Matrix.mul_apply.symm.trans (congrFun (congrFun (code L).orthogonal r) r')

theorem valid_turnRound_swap : (turnRound L).swap.Valid where
  controlAncilla _ _ _ h h' hl := faceTurn_edge h h' hl
  targetAncilla _ _ _ h h' hl := starTurn_edge h h' hl
  qubitControl _ _ _ h h' hl := faceTurn_site h h' hl
  qubitTarget _ _ _ h h' hl := starTurn_site h h' hl
  qubitBoth _ _ _ _ _ := (starTurn_lt_faceTurn _ _ _).ne'
  crossing r r' := sum_eq_zero fun i _ =>
    ite_eq_right (not_lt.2 (starTurn_lt_faceTurn r' r i).le)

omit [NeZero L] in
private theorem ne_sub_one [Fact (1 < L)] (x : ZMod L) : x ≠ x - 1 := fun h =>
  one_ne_zero (sub_eq_self.1 h.symm)

private theorem card_eq_le_one {α β : Type*} [Fintype α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (y : β) : (univ.filter fun x => f x = y).card ≤ 1 :=
  card_le_one.2 fun _ ha _ hb => hf ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)

private theorem card_edge_le_two {β : Type*} [DecidableEq β] {f : Edge L → β}
    (h : ∀ b, Function.Injective fun a => f (a, b)) (y : β) :
    (univ.filter fun e => f e = y).card ≤ 2 := by
  classical
  rw [card_filter, Fintype.sum_prod_type_right, Fintype.sum_bool, ← card_filter, ← card_filter]
  exact Nat.add_le_add (card_eq_le_one (h true) y) (card_eq_le_one (h false) y)

/-- The schedule as `X` errors see it: the detecting checks are the faces. -/
def xSchedule [Fact (1 < L)] : (turnRound L).GraphSchedule where
  valid := valid_turnRound
  fst e := match e with
    | (a, false) => a
    | (a, true) => (a.1 - 1, a.2)
  snd e := match e with
    | (a, false) => (a.1, a.2 - 1)
    | (a, true) => a
  step e := if e.2 then 5 else 4
  H_eq r e := by
    obtain ⟨a, b⟩ := e
    change faceMatrix r _ = _
    cases b <;> simp only [faceMatrix, eq_comm]
    exact add_comm _ _
  layer_fst e := by
    obtain ⟨a, b⟩ := e
    change (faceTurn _ _).val = _
    cases b <;> simp [faceTurn, Prod.ext_iff, ne_sub_one]
  layer_snd e := by
    obtain ⟨a, b⟩ := e
    change (faceTurn _ _).val = _
    cases b <;> simp [faceTurn, Prod.ext_iff, ne_sub_one]
  start := 0
  qubit s := ![(s, false), (s, true), ((s.1 - 1, s.2), false), ((s.1, s.2 - 1), true)]
  S_eq s e := by
    obtain ⟨a, b⟩ := e
    change starMatrix s _ = _
    rw [Fin.sum_univ_four]
    cases b <;> simp [starMatrix, eq_comm]
  layer_qubit s j := by
    change (starTurn _ _).val = _
    fin_cases j <;> simp [starTurn, Prod.ext_iff]
  orthogonal r s := by
    refine (sum_congr rfl fun i _ => mul_comm _ _).trans ?_
    exact Matrix.mul_apply.symm.trans (congrFun (congrFun (code L).orthogonal s) r)
  before := true
  order s r e := by simp only [ite_true]; exact starTurn_lt_faceTurn s r e
  hookFst s := (s.1 - 1, s.2)
  hookSnd s := (s.1, s.2 - 1)
  hook_eq r s := by
    change faceMatrix r ((s.1 - 1, s.2), false) + faceMatrix r ((s.1, s.2 - 1), true) = _
    simp only [faceMatrix, eq_comm (a := r)]
    linear_combination CharTwo.add_self_eq_zero
      (if ((s.1 - 1, s.2 - 1) : Site L) = r then (1 : ZMod 2) else 0)
  partner e := match e with
    | (a, false) => (a, (a, true))
    | (a, true) => ((a.1, a.2 + 1), ((a.1 - 1, a.2 + 1), false))
  partner_first s := rfl
  partner_last s := by simp
  card_fst_le r := card_edge_le_two (by
    rintro (_ | _) a a' h <;> simpa [Prod.ext_iff] using h) r
  card_snd_le r := card_edge_le_two (by
    rintro (_ | _) a a' h <;> simpa [Prod.ext_iff] using h) r
  card_hookFst_le r := card_eq_le_one (fun a a' h => by simpa [Prod.ext_iff] using h) r
  card_hookSnd_le r := card_eq_le_one (fun a a' h => by simpa [Prod.ext_iff] using h) r

/-- The schedule as `Z` errors see it: the detecting checks are the vertices. -/
def zSchedule [Fact (1 < L)] : (turnRound L).swap.GraphSchedule where
  valid := valid_turnRound_swap
  fst e := e.1
  snd e := match e with
    | (a, false) => (a.1 + 1, a.2)
    | (a, true) => (a.1, a.2 + 1)
  step e := if e.2 then 1 else 0
  H_eq r e := by
    obtain ⟨a, b⟩ := e
    change starMatrix r _ = _
    cases b <;> simp [starMatrix, Prod.ext_iff, eq_sub_iff_add_eq]
  layer_fst e := by
    obtain ⟨a, b⟩ := e
    change (starTurn _ _).val = _
    cases b <;> simp [starTurn]
  layer_snd e := by
    obtain ⟨a, b⟩ := e
    change (starTurn _ _).val = _
    cases b <;> simp [starTurn, Prod.ext_iff]
  start := 4
  qubit s := ![(s, false), ((s.1 + 1, s.2), true), ((s.1, s.2 + 1), false), (s, true)]
  S_eq s e := by
    obtain ⟨a, b⟩ := e
    change faceMatrix s _ = _
    rw [Fin.sum_univ_four]
    cases b <;> simp [faceMatrix, Prod.ext_iff, eq_sub_iff_add_eq, add_comm]
  layer_qubit s j := by
    change (faceTurn _ _).val = _
    fin_cases j <;> simp [faceTurn, Prod.ext_iff]
  orthogonal r s := Matrix.mul_apply.symm.trans (congrFun (congrFun (code L).orthogonal r) s)
  before := false
  order s r e := by
    simp only [Bool.false_eq_true, ite_false]; exact starTurn_lt_faceTurn r s e
  hookFst s := s
  hookSnd s := (s.1 + 1, s.2 + 1)
  hook_eq r s := by
    change starMatrix r ((s.1, s.2 + 1), false) + starMatrix r (s, true) = _
    simp only [starMatrix, Prod.ext_iff, eq_sub_iff_add_eq]
    linear_combination CharTwo.add_self_eq_zero
      (if s.1 = r.1 ∧ s.2 + 1 = r.2 then (1 : ZMod 2) else 0)
  partner e := match e with
    | (a, false) => (a, ((a.1 + 1, a.2), true))
    | (a, true) => (a, ((a.1, a.2 + 1), false))
  partner_first s := rfl
  partner_last s := rfl
  card_fst_le r := card_edge_le_two (fun _ a a' h => h) r
  card_snd_le r := card_edge_le_two (by
    rintro (_ | _) a a' h <;> simpa [Prod.ext_iff] using h) r
  card_hookFst_le r := card_eq_le_one (fun a a' h => h) r
  card_hookSnd_le r := card_eq_le_one (fun a a' h => by simpa [Prod.ext_iff] using h) r

/-! ### Matching distance -/

omit [NeZero L] in
/-- If the qubits of one direction that a class touches lie on one line of a family,
fewer than `L` classes miss a line of it. -/
private theorem exists_free_line [NeZero L] {η : Type*} [Fintype η] {rep : η → Edge L → ZMod 2}
    {x : η → ZMod 2} (hx : (binSupp x).card < L) (b : Bool) (π : Site L → ZMod L) (κ : η → ZMod L)
    (hκ : ∀ e a, rep e (a, b) ≠ 0 → π a = κ e) :
    ∃ t, ∀ a, π a = t → Fintype.linearCombination (ZMod 2) rep x (a, b) = 0 := by
  classical
  have h1 : ((binSupp x).image κ).card < (univ : Finset (ZMod L)).card := by
    rw [card_univ, ZMod.card]; exact card_image_le.trans_lt hx
  obtain ⟨t, -, ht⟩ := exists_mem_notMem_of_card_lt_card h1
  refine ⟨t, fun a ha => ?_⟩
  rw [Fintype.linearCombination_apply, Finset.sum_apply]
  refine sum_eq_zero fun e _ => ?_
  by_contra hne
  exact ht (mem_image.2 ⟨e, mem_binSupp.2 (left_ne_zero_of_mul hne),
    (hκ e a (right_ne_zero_of_mul hne)).symm.trans ha⟩)

/-- Without syndrome at the faces, an error that misses a column of vertical edges
and a row of horizontal ones is a product of vertex checks. -/
theorem mem_rowSpace_star_of_lines {c : Edge L → ZMod 2} (hc : faceMatrix *ᵥ c = 0)
    {x₀ y₀ : ZMod L} (hx : ∀ a : Site L, a.1 = x₀ → c (a, true) = 0)
    (hy : ∀ a : Site L, a.2 = y₀ → c (a, false) = 0) :
    c ∈ CSSCode.rowSpace (starMatrix (L := L)) := by
  refine mem_rowSpace_dual (mem_rowSpace_of_winding_zero (x₀ := -x₀) (y₀ := -y₀) ?_ ?_ ?_)
  · funext s; rw [starMatrix_mulVec_dual]; exact congrFun hc _
  · exact sum_eq_zero fun y _ => hx _ (by simp)
  · exact sum_eq_zero fun x _ => hy _ (by simp)

/-- Fewer than `L` classes of `X`-type faults without syndrome leave a product of
vertex checks. -/
theorem xSchedule_distance [Fact (1 < L)] {T : ℕ}
    (x : RoundCircuit.FaultClass (Edge L) (Site L) (Site L) T → ZMod 2)
    (hx : incidence (xSchedule (L := L)).src xSchedule.tgt *ᵥ x = 0)
    (hW : xSchedule.repLin x ∉ CSSCode.rowSpace (turnRound L).S) : L ≤ (binSupp x).card := by
  by_contra hlt
  push Not at hlt
  let κ : (Site L → ZMod L) → RoundCircuit.FaultClass (Edge L) (Site L) (Site L) T → ZMod L :=
    fun π e => match e with
      | .inl _ => 0
      | .inr (.inl (_, i)) => π i.1
      | .inr (.inr (.inl (_, i))) => π i.1
      | .inr (.inr (.inr (_, s))) => π s
  have hκ : ∀ (b : Bool) (π : Site L → ZMod L),
      (∀ s : Site L, π (if b then (s.1, s.2 - 1) else (s.1 - 1, s.2)) = π s) →
      ∀ e a, xSchedule.rep e (a, b) ≠ 0 → π a = κ π e := by
    intro b π hπ e a h
    rcases e with e | ⟨t, i⟩ | ⟨u, i⟩ | ⟨u, s⟩
    · exact absurd rfl h
    · by_contra hne
      exact h (Pi.single_eq_of_ne (fun h' => hne (by rw [← h'])) _)
    · by_contra hne
      exact h (Pi.single_eq_of_ne (fun h' => hne (by rw [← h'])) _)
    · have h' : (Pi.single (((s.1 - 1, s.2), false) : Edge L) 1 +
          Pi.single (((s.1, s.2 - 1), true) : Edge L) 1 : Edge L → ZMod 2) (a, b) ≠ 0 := h
      change π a = π s
      rw [← hπ s]
      by_contra hne
      refine h' ?_
      cases b
      · rw [Pi.add_apply, Pi.single_eq_of_ne, Pi.single_eq_of_ne, add_zero]
        · simp
        · intro h2; exact hne (by simpa using congrArg π (congrArg Prod.fst h2))
      · rw [Pi.add_apply, Pi.single_eq_of_ne, Pi.single_eq_of_ne, add_zero]
        · intro h2; exact hne (by simpa using congrArg π (congrArg Prod.fst h2))
        · simp
  obtain ⟨x₀, h1⟩ := exists_free_line hlt true Prod.fst (κ Prod.fst) (hκ _ _ fun s => rfl)
  obtain ⟨y₀, h2⟩ := exists_free_line hlt false Prod.snd (κ Prod.snd) (hκ _ _ fun s => rfl)
  exact hW (mem_rowSpace_star_of_lines (xSchedule.H_mulVec_repLin_eq_zero hx) h1 h2)

/-- Fewer than `L` classes of `Z`-type faults without syndrome leave a product of
face checks. -/
theorem zSchedule_distance [Fact (1 < L)] {T : ℕ}
    (x : RoundCircuit.FaultClass (Edge L) (Site L) (Site L) T → ZMod 2)
    (hx : incidence (zSchedule (L := L)).src zSchedule.tgt *ᵥ x = 0)
    (hW : zSchedule.repLin x ∉ CSSCode.rowSpace (turnRound L).swap.S) :
    L ≤ (binSupp x).card := by
  by_contra hlt
  push Not at hlt
  let κ : (Site L → ZMod L) → RoundCircuit.FaultClass (Edge L) (Site L) (Site L) T → ZMod L :=
    fun π e => match e with
      | .inl _ => 0
      | .inr (.inl (_, i)) => π i.1
      | .inr (.inr (.inl (_, i))) => π i.1
      | .inr (.inr (.inr (_, s))) => π s
  have hκ : ∀ (b : Bool) (π : Site L → ZMod L),
      (∀ s : Site L, π (if b then s else (s.1, s.2 + 1)) = π s) →
      ∀ e a, zSchedule.rep e (a, b) ≠ 0 → π a = κ π e := by
    intro b π hπ e a h
    rcases e with e | ⟨t, i⟩ | ⟨u, i⟩ | ⟨u, s⟩
    · exact absurd rfl h
    · by_contra hne
      exact h (Pi.single_eq_of_ne (fun h' => hne (by rw [← h'])) _)
    · by_contra hne
      exact h (Pi.single_eq_of_ne (fun h' => hne (by rw [← h'])) _)
    · have h' : (Pi.single (((s.1, s.2 + 1), false) : Edge L) 1 +
          Pi.single ((s, true) : Edge L) 1 : Edge L → ZMod 2) (a, b) ≠ 0 := h
      change π a = π s
      rw [← hπ s]
      by_contra hne
      refine h' ?_
      cases b
      · rw [Pi.add_apply, Pi.single_eq_of_ne, Pi.single_eq_of_ne, add_zero]
        · simp
        · intro h2; exact hne (by simpa using congrArg π (congrArg Prod.fst h2))
      · rw [Pi.add_apply, Pi.single_eq_of_ne, Pi.single_eq_of_ne, add_zero]
        · intro h2; exact hne (by simpa using congrArg π (congrArg Prod.fst h2))
        · simp
  obtain ⟨x₀, h1⟩ := exists_free_line hlt false Prod.fst (κ Prod.fst) (hκ _ _ fun s => rfl)
  obtain ⟨y₀, h2⟩ := exists_free_line hlt true Prod.snd (κ Prod.snd) (hκ _ _ fun s => rfl)
  exact hW (mem_rowSpace_of_winding_zero (zSchedule.H_mulVec_repLin_eq_zero hx)
    (sum_eq_zero fun y _ => h1 (x₀, y) rfl) (sum_eq_zero fun x _ => h2 (x, y₀) rfl))

/-! ### Threshold -/

/-- **Toric code under circuit noise.** `T` rounds on the `L × L` torus, `L ≥ 2`, with
one ancilla per check and the schedule `starTurn`, `faceTurn`, then a perfect round.
The code block starts without error.
The circuit locations fail with local stochastic noise at rate `p < p₀`, where
`p₀ = 1/3256` if qubits can also fail while they wait for the preparation and reading
of ancillas (`b = true`), and `p₀ = 1/2904` if not. Then minimum-fault decoding of the
two error types gives a wrong outcome with probability at most
`4 (3T + 1) L² (S + 110)/(22 S) (p/p₀)^(L/2) / (1 - (p/p₀)^(1/2))`, `S = 74` or `66`. -/
theorem toric_measure_location_failure_le (L : ℕ) [NeZero L] (hL : 2 ≤ L) {T : ℕ} {b : Bool}
    {DX : (Fin (T + 1) → Site L → ZMod 2) →
      Fin T × ((code L).xRound (starTurn (L := L)) faceTurn).Fault → ZMod 2}
    (hDX : ((code L).xRound starTurn faceTurn).IsMinFaultDecoder DX)
    {DZ : (Fin (T + 1) → Site L → ZMod 2) →
      Fin T × ((code L).zRound (starTurn (L := L)) faceTurn).Fault → ZMod 2}
    (hDZ : ((code L).zRound starTurn faceTurn).IsMinFaultDecoder DZ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0}
    (N : (turnRound L).LocationNoise T μ p b)
    (hp : (p : ℝ) < matchingThreshold 11 (RoundCircuit.GraphSchedule.loadBound b))
    {fX : Ω → Fin T × ((code L).xRound (starTurn (L := L)) faceTurn).Fault → ZMod 2}
    (hfX : N.CausesX fX)
    {fZ : Ω → Fin T × ((code L).zRound (starTurn (L := L)) faceTurn).Fault → ZMod 2}
    (hfZ : N.CausesZ fZ) :
    μ {ω | (code L).CircuitFailure DX DZ (fX ω) (fZ ω)} ≤
      ENNReal.ofReal (4 * (3 * T + 1) * (L : ℝ) ^ 2 *
        ((RoundCircuit.GraphSchedule.loadBound b + 110) /
          (22 * RoundCircuit.GraphSchedule.loadBound b)) *
        (√(p / matchingThreshold 11 (RoundCircuit.GraphSchedule.loadBound b)) ^ L /
          (1 - √(p / matchingThreshold 11 (RoundCircuit.GraphSchedule.loadBound b))))) := by
  have : Fact (1 < L) := ⟨hL⟩
  have h1 := (xSchedule (L := L)).measure_circuit_failure_le b (xSchedule_distance (T := T)) hDX
    N.localStoch hp N.kindX_mem N.no_wait hfX
  have h2 := (zSchedule (L := L)).measure_circuit_failure_swap_le (zSchedule_distance (T := T)) hDZ
    N hp hfZ
  have hp0 : 0 < matchingThreshold 11 (RoundCircuit.GraphSchedule.loadBound b) :=
    matchingThreshold_pos (by norm_num) (by cases b <;> decide)
  have hx1 : √((p : ℝ) / matchingThreshold 11 (RoundCircuit.GraphSchedule.loadBound b)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hp0]; exact hp
  have he : (Fintype.card (Edge L) : ℝ) = 2 * (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast; ring
  have hs : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast; ring
  generalize (RoundCircuit.GraphSchedule.loadBound b) = S at *
  have hq0 : 0 ≤ √((p : ℝ) / matchingThreshold 11 S) ^ L /
      (1 - √((p : ℝ) / matchingThreshold 11 S)) := div_nonneg (by positivity) (by linarith)
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hq0) (mul_nonneg (by positivity) hq0)]
  congr 1
  push_cast
  rw [he, hs]; ring

/-- `p₀ = 1/3256` if the qubits' waits for preparation and reading count as locations. -/
theorem matchingThreshold_wait :
    matchingThreshold 11 (RoundCircuit.GraphSchedule.loadBound true) = 1 / 3256 := by
  norm_num [matchingThreshold, RoundCircuit.GraphSchedule.loadBound]

/-- `p₀ = 1/2904` if they do not. -/
theorem matchingThreshold_no_wait :
    matchingThreshold 11 (RoundCircuit.GraphSchedule.loadBound false) = 1 / 2904 := by
  norm_num [matchingThreshold, RoundCircuit.GraphSchedule.loadBound]

/-- `3.07 × 10⁻⁴ < 1/3256` and `3.44 × 10⁻⁴ < 1/2904`. -/
theorem location_threshold_bounds :
    3.07e-4 < matchingThreshold 11 (RoundCircuit.GraphSchedule.loadBound true) ∧
      3.44e-4 < matchingThreshold 11 (RoundCircuit.GraphSchedule.loadBound false) := by
  rw [matchingThreshold_wait, matchingThreshold_no_wait]; norm_num

/-- **Exponentially long storage under circuit noise.** Let `p < p₀`, with `p₀ = 1/3256`
if qubits can fail while they wait for the preparation and reading of ancillas and
`1/2904` if not, and let `β ≥ 1` satisfy `β (p/p₀)^(1/2) < 1`. For each `ε > 0` every
sufficiently large torus survives any number `T ≤ β^L` of rounds with failure
probability at most `ε`, for all local stochastic noise at rate `p` on the locations of
the circuit and all minimum-fault decoders. -/
theorem exists_forall_toric_location_failure_le {b : Bool} {p : ℝ≥0}
    (hp : (p : ℝ) < matchingThreshold 11 (RoundCircuit.GraphSchedule.loadBound b)) {β : ℝ}
    (hβ : 1 ≤ β)
    (hβp : β * √((p : ℝ) / matchingThreshold 11 (RoundCircuit.GraphSchedule.loadBound b)) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℕ, (T : ℝ) ≤ β ^ L →
      ∀ {DX : (Fin (T + 1) → Site L → ZMod 2) →
          Fin T × ((code L).xRound (starTurn (L := L)) faceTurn).Fault → ZMod 2}
        {DZ : (Fin (T + 1) → Site L → ZMod 2) →
          Fin T × ((code L).zRound (starTurn (L := L)) faceTurn).Fault → ZMod 2},
        ((code L).xRound starTurn faceTurn).IsMinFaultDecoder DX →
        ((code L).zRound starTurn faceTurn).IsMinFaultDecoder DZ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        (N : (turnRound L).LocationNoise T μ p b)
        {fX : Ω → Fin T × ((code L).xRound (starTurn (L := L)) faceTurn).Fault → ZMod 2}
        {fZ : Ω → Fin T × ((code L).zRound (starTurn (L := L)) faceTurn).Fault → ZMod 2},
        N.CausesX fX → N.CausesZ fZ →
        μ {ω | (code L).CircuitFailure DX DZ (fX ω) (fZ ω)} ≤ ENNReal.ofReal ε := by
  have hp0 : 0 < matchingThreshold 11 (RoundCircuit.GraphSchedule.loadBound b) :=
    matchingThreshold_pos (by norm_num) (by cases b <;> decide)
  set x := √((p : ℝ) / matchingThreshold 11 (RoundCircuit.GraphSchedule.loadBound b)) with hx
  set c : ℝ := (RoundCircuit.GraphSchedule.loadBound b + 110) /
    (22 * RoundCircuit.GraphSchedule.loadBound b) with hc
  have hc0 : 0 ≤ c := by positivity
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x < 1 := by
    rw [hx, Real.sqrt_lt' one_pos, one_pow, div_lt_one hp0]; exact hp
  have hlim : Filter.Tendsto
      (fun L : ℕ => 16 * c / (1 - x) * ((L : ℝ) ^ 2 * (β * x) ^ L)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2
      (mul_nonneg (by linarith) hx0) hβp).const_mul (16 * c / (1 - x))
  obtain ⟨L₀, hL₀⟩ := (hlim.eventually_le_const hε).exists_forall_of_atTop
  refine ⟨max L₀ 2, fun L _ hL T hT DX DZ hDX hDZ Ω _ μ N fX fZ hfX hfZ =>
    (toric_measure_location_failure_le L ((le_max_right _ _).trans hL) hDX hDZ N hp hfX hfZ).trans
      (ENNReal.ofReal_le_ofReal (le_trans ?_ (hL₀ L ((le_max_left _ _).trans hL))))⟩
  rw [← hx, ← hc, mul_pow]
  have h1 : 1 ≤ β ^ L := one_le_pow₀ hβ
  have h2 : 3 * (T : ℝ) + 1 ≤ 4 * β ^ L := by linarith
  have h3 : 0 < 1 - x := by linarith
  calc 4 * (3 * (T : ℝ) + 1) * (L : ℝ) ^ 2 * c * (x ^ L / (1 - x))
      ≤ 4 * (4 * β ^ L) * (L : ℝ) ^ 2 * c * (x ^ L / (1 - x)) := by gcongr
    _ = _ := by ring

end SKEFTHawking.FaultTolerance.ToricCode
