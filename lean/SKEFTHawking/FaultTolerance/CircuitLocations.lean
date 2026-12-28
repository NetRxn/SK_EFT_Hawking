/-
Circuit locations, the faults they cause, and a threshold per location.

`Location` lists the places in a round where something can go wrong. A round has ten
steps: all ancillas are prepared, eight layers of CNOTs run, all ancillas are read. In
each step every wire takes part in one operation or waits, and each of these is a
location. `LocationNoise` is local stochastic noise at rate `p` on the locations of
`T` rounds. A failed location suffers any Pauli error on its wires; its `X` part and
its `Z` part may depend on each other and on everything else.

For a `GraphSchedule`, `causes` lists the locations that can cause each class of
faults and `mem_causes` shows that the list is complete. It has at most 10 entries for
a wrong bit, 10 for a qubit error between rounds, 3 for one inside a round and 2 for a
fault in the middle of a check. A bit is an end of at most 2, 4, 4 and 2 classes of
these kinds, 12 classes with 76 locations in all.

`measure_circuit_failure_le`: with `k = 11` and `S = 76 - 2` in
`measure_matchingFailure_le` the threshold for one error type is `1/(4·11·74) = 1/3256`
per location. If qubits do not fail while they wait for the preparation and reading of
the ancillas, a qubit error between rounds has 8 locations and the threshold is
`1/(4·11·66) = 1/2904`.

The noise model needs no independence (`localStoch_of_iIndepSet` covers independent
failures). The code block starts without error and the last round is perfect; a fault at
either end of the history would change one bit instead of two. Not covered: leakage, and
errors that spread outside the wires of a location.
-/

import SKEFTHawking.FaultTolerance.CircuitFaultClasses

namespace SKEFTHawking.FaultTolerance

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

namespace RoundCircuit

variable {ι σ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype ρ] [DecidableEq ρ] {D T : ℕ} (C : RoundCircuit ι σ ρ D)

/-! ### Locations -/

/-- A CNOT of layer `j` acts on the wire. -/
def Busy (j : Fin D) : Wire ι σ ρ → Prop
  | .inl i => (∃ s, C.S s i ≠ 0 ∧ C.τS s i = j) ∨ ∃ r, C.H r i ≠ 0 ∧ C.τH r i = j
  | .inr (.inl s) => ∃ i, C.S s i ≠ 0 ∧ C.τS s i = j
  | .inr (.inr r) => ∃ i, C.H r i ≠ 0 ∧ C.τH r i = j

/-- The places in a round where something can go wrong. A round has `D + 2` steps:
all ancillas are prepared, `D` layers of CNOTs run, all ancillas are read. In each
step every wire takes part in one operation or waits. -/
inductive Location
  /-- Preparation of an ancilla. -/
  | prepare (a : σ ⊕ ρ)
  /-- Reading an ancilla. -/
  | read (a : σ ⊕ ρ)
  /-- A CNOT between a control ancilla and a qubit. -/
  | cnotS (s : σ) (i : ι) (h : C.S s i ≠ 0)
  /-- A CNOT between a qubit and a target ancilla. -/
  | cnotH (r : ρ) (i : ι) (h : C.H r i ≠ 0)
  /-- A wire that waits during a layer. -/
  | idle (j : Fin D) (y : Wire ι σ ρ) (h : ¬C.Busy j y)
  /-- A qubit that waits while the ancillas are prepared. -/
  | waitPrepare (i : ι)
  /-- A qubit that waits while the ancillas are read. -/
  | waitRead (i : ι)

/-- The elementary faults that a failure at a location can cause: any flip of the
wires it acts on, just after it, or just before it when an ancilla is read. -/
def Location.faults : C.Location → Set C.Fault
  | .prepare a => {.inl (0, .inr a)}
  | .read a => {.inl (Fin.last D, .inr a)}
  | .cnotS s i h => {.inl ((C.τS s i).succ, .inl i), .inl ((C.τS s i).succ, .inr (.inl s)),
      .inr (.inl ⟨(s, i), h⟩)}
  | .cnotH r i h => {.inl ((C.τH r i).succ, .inl i), .inl ((C.τH r i).succ, .inr (.inr r)),
      .inr (.inr ⟨(r, i), h⟩)}
  | .idle j y _ => {.inl (j.succ, y)}
  | .waitPrepare i => {.inl (0, .inl i)}
  | .waitRead i => {.inl (Fin.last D, .inl i)}

/-- The location is a qubit waiting for the preparation or reading of ancillas. -/
def Location.IsWait : C.Location → Prop
  | .waitPrepare _ => True
  | .waitRead _ => True
  | _ => False

/-- The location acts on the wire `y` in layer `j`. -/
def Location.ActsOn : C.Location → Fin D → Wire ι σ ρ → Prop
  | .cnotS s i _, j, y => C.τS s i = j ∧ (y = .inl i ∨ y = .inr (.inl s))
  | .cnotH r i _, j, y => C.τH r i = j ∧ (y = .inl i ∨ y = .inr (.inr r))
  | .idle j' y' _, j, y => j' = j ∧ y' = y
  | _, _, _ => False

omit [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
/-- In a layer of a valid schedule one location acts on each wire. -/
theorem Location.ActsOn.unique {C : RoundCircuit ι σ ρ D} (hV : C.Valid) {l l' : C.Location}
    {j : Fin D} {y : Wire ι σ ρ} (h : l.ActsOn C j y) (h' : l'.ActsOn C j y) : l = l' := by
  rcases l with a | a | ⟨s, i, hs⟩ | ⟨r, i, hr⟩ | ⟨k, z, hz⟩ | i | i <;>
    (try exact h.elim) <;>
    rcases l' with a' | a' | ⟨s', i', hs'⟩ | ⟨r', i', hr'⟩ | ⟨k', z', hz'⟩ | i' | i' <;>
    (try exact h'.elim) <;> obtain ⟨h1, h2⟩ := h <;> obtain ⟨h1', h2'⟩ := h'
  · rcases h2 with rfl | rfl
    · rcases h2' with h | h
      · obtain rfl := Sum.inl_injective h
        obtain rfl := hV.qubitControl i s s' hs hs' (h1.trans h1'.symm); rfl
      · cases h
    · rcases h2' with h | h
      · cases h
      · obtain rfl := Sum.inl_injective (Sum.inr_injective h)
        obtain rfl := hV.controlAncilla s i i' hs hs' (h1.trans h1'.symm); rfl
  · rcases h2 with rfl | rfl
    · rcases h2' with h | h
      · obtain rfl := Sum.inl_injective h
        exact absurd (h1.trans h1'.symm) (hV.qubitBoth i s r' hs hr')
      · cases h
    · rcases h2' with h | h <;> cases h
  · subst h1' h2'
    rcases h2 with rfl | rfl
    · exact absurd (Or.inl ⟨s, hs, h1⟩) hz'
    · exact absurd ⟨i, hs, h1⟩ hz'
  · rcases h2 with rfl | rfl
    · rcases h2' with h | h
      · obtain rfl := Sum.inl_injective h
        exact absurd (h1'.trans h1.symm) (hV.qubitBoth i s' r hs' hr)
      · cases h
    · rcases h2' with h | h <;> cases h
  · rcases h2 with rfl | rfl
    · rcases h2' with h | h
      · obtain rfl := Sum.inl_injective h
        obtain rfl := hV.qubitTarget i r r' hr hr' (h1.trans h1'.symm); rfl
      · cases h
    · rcases h2' with h | h
      · cases h
      · obtain rfl := Sum.inr_injective (Sum.inr_injective h)
        obtain rfl := hV.targetAncilla r i i' hr hr' (h1.trans h1'.symm); rfl
  · subst h1' h2'
    rcases h2 with rfl | rfl
    · exact absurd (Or.inr ⟨r, hr, h1⟩) hz'
    · exact absurd ⟨i, hr, h1⟩ hz'
  · subst h1 h2
    rcases h2' with rfl | rfl
    · exact absurd (Or.inl ⟨s', hs', h1'⟩) hz
    · exact absurd ⟨i', hs', h1'⟩ hz
  · subst h1 h2
    rcases h2' with rfl | rfl
    · exact absurd (Or.inr ⟨r', hr', h1'⟩) hz
    · exact absurd ⟨i', hr', h1'⟩ hz
  · subst h1 h2 h1' h2'; rfl

/-- The location at which the wire waits, or its ancilla is prepared, before the
first layer. -/
def firstOn : Wire ι σ ρ → C.Location
  | .inl i => .waitPrepare i
  | .inr a => .prepare a

/-- The location at which the wire waits, or its ancilla is read, after the last
layer. -/
def lastOn : Wire ι σ ρ → C.Location
  | .inl i => .waitRead i
  | .inr a => .read a

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
/-- Where a failure that amounts to a flip of the wire `y` before layer `k` can sit:
before the first layer, after the last one, in the layer before `k`, or in layer `k`
if it is a joint flip after a CNOT. -/
theorem Location.cases_of_mem_faults {l : C.Location} {x : C.Fault} (hx : x ∈ l.faults C) :
    ((C.toFlip x).1 = 0 ∧ l = C.firstOn (C.toFlip x).2) ∨
      ((C.toFlip x).1 = Fin.last D ∧ l = C.lastOn (C.toFlip x).2) ∨
      ∃ j : Fin D, l.ActsOn C j (C.toFlip x).2 ∧ ((C.toFlip x).1 = j.succ ∨
        (C.toFlip x).1 = j.castSucc ∧ C.Busy j (C.toFlip x).2) := by
  rcases l with a | a | ⟨s, i, hs⟩ | ⟨r, i, hr⟩ | ⟨k, z, hz⟩ | i | i
  · obtain rfl := Set.mem_singleton_iff.1 hx; exact Or.inl ⟨rfl, rfl⟩
  · obtain rfl := Set.mem_singleton_iff.1 hx; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · right; right
    rcases hx with rfl | rfl | hx
    · exact ⟨_, ⟨rfl, Or.inl rfl⟩, Or.inl rfl⟩
    · exact ⟨_, ⟨rfl, Or.inr rfl⟩, Or.inl rfl⟩
    · obtain rfl := Set.mem_singleton_iff.1 hx
      exact ⟨C.τS s i, ⟨rfl, Or.inr rfl⟩, Or.inr ⟨rfl, i, hs, rfl⟩⟩
  · right; right
    rcases hx with rfl | rfl | hx
    · exact ⟨_, ⟨rfl, Or.inl rfl⟩, Or.inl rfl⟩
    · exact ⟨_, ⟨rfl, Or.inr rfl⟩, Or.inl rfl⟩
    · obtain rfl := Set.mem_singleton_iff.1 hx
      exact ⟨C.τH r i, ⟨rfl, Or.inl rfl⟩, Or.inr ⟨rfl, Or.inr ⟨r, hr, rfl⟩⟩⟩
  · obtain rfl := Set.mem_singleton_iff.1 hx
    exact Or.inr (Or.inr ⟨k, ⟨rfl, rfl⟩, Or.inl rfl⟩)
  · obtain rfl := Set.mem_singleton_iff.1 hx; exact Or.inl ⟨rfl, rfl⟩
  · obtain rfl := Set.mem_singleton_iff.1 hx; exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- The same round seen by the other error type: control and target ancillas change
places. -/
def swap : RoundCircuit ι ρ σ D := ⟨C.H, C.S, C.τH, C.τS⟩

/-- The same location seen by the other error type. -/
def Location.swap : C.Location → C.swap.Location
  | .prepare a => .prepare a.swap
  | .read a => .read a.swap
  | .cnotS s i h => .cnotH s i h
  | .cnotH r i h => .cnotS r i h
  | .idle j (.inl i) h => .idle j (.inl i) fun h' => h (Or.symm h')
  | .idle j (.inr (.inl s)) h => .idle j (.inr (.inr s)) h
  | .idle j (.inr (.inr r)) h => .idle j (.inr (.inl r)) h
  | .waitPrepare i => .waitPrepare i
  | .waitRead i => .waitRead i

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
theorem Location.swap_swap (l : C.Location) : Location.swap C.swap (l.swap C) = l := by
  rcases l with (a | a) | (a | a) | _ | _ | ⟨j, i | s | r, h⟩ | i | i <;> rfl

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
theorem Location.isWait_swap (l : C.Location) : (l.swap C).IsWait C.swap ↔ l.IsWait C := by
  rcases l with (a | a) | (a | a) | _ | _ | ⟨j, i | s | r, h⟩ | i | i <;> exact Iff.rfl

open Classical in
/-- The location that acts on the wire `y` in layer `j`, as a set. -/
noncomputable def locs (j : Fin D) (y : Wire ι σ ρ) : Finset C.Location :=
  if h : ∃ l : C.Location, l.ActsOn C j y then {h.choose} else ∅

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
theorem card_locs_le (j : Fin D) (y : Wire ι σ ρ) : (C.locs j y).card ≤ 1 := by
  unfold locs; split <;> simp

omit [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
theorem mem_locs {C : RoundCircuit ι σ ρ D} (hV : C.Valid) {l : C.Location} {j : Fin D}
    {y : Wire ι σ ρ} (h : l.ActsOn C j y) : l ∈ C.locs j y := by
  have h1 : ∃ l : C.Location, l.ActsOn C j y := ⟨l, h⟩
  rw [locs, dite_eq_left h1, mem_singleton]
  exact h.unique hV h1.choose_spec

namespace GraphSchedule

variable {C : RoundCircuit ι σ ρ 8} (G : C.GraphSchedule)

open Classical in
/-- The locations that act on the wire `y` in a layer of `J`. -/
noncomputable def layerLocs (C : RoundCircuit ι σ ρ 8) (J : Finset (Fin 8)) (y : Wire ι σ ρ) :
    Finset C.Location := J.biUnion fun j => C.locs j y

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
theorem card_layerLocs_le (J : Finset (Fin 8)) (y : Wire ι σ ρ) :
    (layerLocs C J y).card ≤ J.card := by
  classical
  exact (card_biUnion_le_card_mul _ _ 1 fun j _ => C.card_locs_le j y).trans_eq (mul_one _)

open Classical in
/-- The CNOT next to the one where the qubit comes first or last in a check. -/
noncomputable def partnerLoc (i : ι) : Finset C.Location :=
  if h : C.S (G.partner i).1 (G.partner i).2 ≠ 0 then {.cnotS _ _ h} else ∅

open Classical in
/-- The waiting qubits, if they count. -/
noncomputable def waitLoc (b : Bool) (l : C.Location) : Finset C.Location := if b then {l} else ∅

open Classical in
/-- The locations that can cause a class; `b` says whether waiting for preparation
and reading counts. -/
noncomputable def causes (b : Bool) : FaultClass ι σ ρ T → Finset (Fin T × C.Location)
  | .inl (u, r) => ({C.firstOn (.inr (.inr r)), C.lastOn (.inr (.inr r))} ∪
      layerLocs C univ (.inr (.inr r))).image (u, ·)
  | .inr (.inl (t, i)) =>
    ((univ.filter fun u : Fin T => u.castSucc = t).biUnion fun u =>
      (waitLoc b (.waitPrepare i) ∪
        layerLocs C (univ.filter fun j => j.val ≤ G.step i) (.inl i)).image (u, ·)) ∪
    ((univ.filter fun u : Fin T => u.succ = t).biUnion fun u =>
      (waitLoc b (.waitRead i) ∪
        layerLocs C (univ.filter fun j => G.step i + 2 ≤ j.val) (.inl i)).image (u, ·)) ∪
    ((univ.filter fun u : Fin T => G.seen u = t).biUnion fun u => (G.partnerLoc i).image (u, ·))
  | .inr (.inr (.inl (u, i))) => (layerLocs C
      (univ.filter fun j => G.step i ≤ j.val ∧ j.val ≤ G.step i + 2) (.inl i)).image (u, ·)
  | .inr (.inr (.inr (u, s))) => (layerLocs C
      (univ.filter fun j => G.start + 1 ≤ j.val ∧ j.val ≤ G.start + 2)
        (.inr (.inl s))).image (u, ·)

/-- A bound on the number of locations that can cause a class: 10 for a wrong bit, 10
for a qubit error between rounds (8 without the waits), 3 for one inside a round, 2 for
a fault in the middle of a check. -/
def multiplicity (b : Bool) : FaultClass ι σ ρ T → ℕ := kindWeight 10 (if b then 10 else 8) 3 2

private theorem card_early_late {n : ℕ} (hn : n + 2 < 8) :
    (univ.filter fun j : Fin 8 => j.val ≤ n).card +
      (univ.filter fun j : Fin 8 => n + 2 ≤ j.val).card = 7 := by
  have : n < 6 := by omega
  interval_cases n <;> decide

private theorem card_between {n : ℕ} (hn : n + 2 < 8) :
    (univ.filter fun j : Fin 8 => n ≤ j.val ∧ j.val ≤ n + 2).card = 3 := by
  have : n < 6 := by omega
  interval_cases n <;> decide

private theorem card_middle {n : ℕ} (hn : n + 3 < 8) :
    (univ.filter fun j : Fin 8 => n + 1 ≤ j.val ∧ j.val ≤ n + 2).card = 2 := by
  have : n < 5 := by omega
  interval_cases n <;> decide

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
private theorem card_rounds_le {f : Fin T → Fin (T + 1)} (hf : Function.Injective f)
    [DecidableEq C.Location] (t : Fin (T + 1)) (A : Finset C.Location) :
    ((univ.filter fun u => f u = t).biUnion fun u => A.image (u, ·)).card ≤ A.card := by
  refine (card_biUnion_le_card_mul _ _ A.card fun u _ => card_image_le).trans ?_
  have : (univ.filter fun u => f u = t).card ≤ 1 := card_le_one.2 fun a ha b hb =>
    hf ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  exact (Nat.mul_le_mul_right _ this).trans_eq (one_mul _)

omit [DecidableEq σ] [Fintype ρ] in
theorem card_causes_le (b : Bool) (e : FaultClass ι σ ρ T) :
    (G.causes b e).card ≤ multiplicity b e := by
  classical
  have hw : ∀ l : C.Location, (waitLoc b l).card ≤ if b then 1 else 0 := fun l => by
    cases b <;> simp [waitLoc]
  rcases e with ⟨u, r⟩ | ⟨t, i⟩ | ⟨u, i⟩ | ⟨u, s⟩
  · refine card_image_le.trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add card_le_two (card_layerLocs_le _ _)
  · have h1 := card_early_late (G.step_lt i)
    have h2 : (G.partnerLoc i).card ≤ 1 := by unfold partnerLoc; split <;> simp
    refine (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      (card_rounds_le (Fin.castSucc_injective _) t _) (card_rounds_le (Fin.succ_injective _) t _)))
      (card_rounds_le G.seen_injective t _)).trans ?_)
    refine (Nat.add_le_add (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (hw _) (card_layerLocs_le _ _)))
      ((card_union_le _ _).trans (Nat.add_le_add (hw _) (card_layerLocs_le _ _)))) h2).trans ?_
    simp only [multiplicity, kindWeight]
    split <;> omega
  · exact card_image_le.trans ((card_layerLocs_le _ _).trans (card_between (G.step_lt i)).le)
  · exact card_image_le.trans ((card_layerLocs_le _ _).trans (card_middle (G.start_lt s)).le)

include G in
omit [DecidableEq σ] [Fintype ρ] in
private theorem mem_layerLocs {l : C.Location} {j : Fin 8} {y : Wire ι σ ρ} (h : l.ActsOn C j y)
    {J : Finset (Fin 8)} (hj : j ∈ J) : l ∈ layerLocs C J y := by
  classical
  exact mem_biUnion.2 ⟨j, hj, mem_locs G.valid h⟩

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
private theorem mem_waitLoc {b : Bool} {l : C.Location} (hb : b = false → ¬l.IsWait C)
    (hl : l.IsWait C) : l ∈ waitLoc b l := by
  cases b
  · exact absurd hl (hb rfl)
  · simp [waitLoc]

omit [DecidableEq σ] [Fintype ρ] in
/-- The control ancilla of a check meets its qubits in order. -/
private theorem eq_cnotS {l : C.Location} {j : Fin 8} {s : σ} (h : l.ActsOn C j (.inr (.inl s)))
    {m : Fin 4} (hj : j.val = G.start + m.val) :
    ∃ hS : C.S s (G.qubit s m) ≠ 0, l = .cnotS s (G.qubit s m) hS := by
  have hS : C.S s (G.qubit s m) ≠ 0 := by
    rw [G.S_eq, sum_eq_single m (fun m' _ h => ite_eq_right fun h' =>
      h (G.qubit_injective s h')) (by simp)]
    simp
  refine ⟨hS, h.unique G.valid ⟨Fin.ext ?_, Or.inr rfl⟩⟩
  rw [G.layer_qubit, hj]

omit [DecidableEq σ] [Fintype ρ] in
/-- **Only the listed locations cause a class.** -/
theorem mem_causes {b : Bool} {u : Fin T} {l : C.Location} {x : C.Fault} (hx : x ∈ l.faults C)
    (hb : b = false → ¬l.IsWait C) {e : FaultClass ι σ ρ T} (he : G.faultClass (u, x) = some e) :
    (u, l) ∈ G.causes b e := by
  classical
  have hcases := Location.cases_of_mem_faults C hx
  rw [faultClass] at he
  generalize C.toFlip x = z at hcases he
  obtain ⟨k, y⟩ := z
  simp only at hcases he
  rcases y with i | s | r
  · -- a flipped qubit
    have hstep := G.step_lt i
    rcases le_or_gt k.val (G.step i) with h1 | h1
    · rw [G.flipClass_early h1] at he
      obtain rfl := Option.some.inj he
      refine mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨u, by simp, ?_⟩))
      refine mem_image_of_mem _ (mem_union.2 ?_)
      rcases hcases with ⟨-, rfl⟩ | ⟨rfl, -⟩ | ⟨j, hj, hk⟩
      · exact Or.inl (mem_waitLoc hb trivial)
      · simp at h1; omega
      · refine Or.inr (G.mem_layerLocs hj ?_)
        rcases hk with rfl | ⟨rfl, -⟩ <;> simp at h1 ⊢ <;> omega
    rcases le_or_gt k.val (G.step i + 2) with h2 | h2
    · rw [G.flipClass_between h1 h2] at he
      obtain rfl := Option.some.inj he
      refine mem_image_of_mem _ ?_
      rcases hcases with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨j, hj, hk⟩
      · simp at h1
      · simp at h2; omega
      · refine G.mem_layerLocs hj ?_
        rcases hk with rfl | ⟨rfl, -⟩ <;> simp at h1 h2 ⊢ <;> omega
    · rw [G.flipClass_late h2] at he
      obtain rfl := Option.some.inj he
      refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨u, by simp, ?_⟩))
      refine mem_image_of_mem _ (mem_union.2 ?_)
      rcases hcases with ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨j, hj, hk⟩
      · simp at h2
      · exact Or.inl (mem_waitLoc hb trivial)
      · refine Or.inr (G.mem_layerLocs hj ?_)
        rcases hk with rfl | ⟨rfl, -⟩ <;> simp at h2 ⊢ <;> omega
  · -- a flipped control ancilla
    have hstart := G.start_lt s
    have h0 : (0 : Fin 4).val = 0 := rfl
    have h1' : (1 : Fin 4).val = 1 := rfl
    have h2' : (2 : Fin 4).val = 2 := rfl
    have h3' : (3 : Fin 4).val = 3 := rfl
    -- the CNOT with the qubit itself acts on it in the right part of the round
    have hself : ∀ (m : Fin 4) (hS : C.S s (G.qubit s m) ≠ 0),
        (u, Location.cnotS s (G.qubit s m) hS) ∈
          G.causes b (.inr (.inl (G.seen u, G.qubit s m)) : FaultClass ι σ ρ T) := by
      intro m hS
      have hact : Location.ActsOn C (.cnotS s (G.qubit s m) hS) (C.τS s (G.qubit s m))
        (.inl (G.qubit s m)) := ⟨rfl, Or.inl rfl⟩
      refine mem_union_left _ (mem_union.2 ?_)
      cases hbef : G.before
      · right
        refine mem_biUnion.2 ⟨u, by simp [seen, hbef], mem_image_of_mem _ (mem_union_right _
          (G.mem_layerLocs hact ?_))⟩
        have h := G.order s (G.snd (G.qubit s m)) (G.qubit s m)
        rw [hbef] at h
        have h' : (C.τH (G.snd (G.qubit s m)) (G.qubit s m)).val <
          (C.τS s (G.qubit s m)).val := by simpa using h
        rw [G.layer_snd] at h'
        simp only [mem_filter, mem_univ, true_and]; omega
      · left
        refine mem_biUnion.2 ⟨u, by simp [seen, hbef], mem_image_of_mem _ (mem_union_right _
          (G.mem_layerLocs hact ?_))⟩
        have h := G.order s (G.fst (G.qubit s m)) (G.qubit s m)
        rw [hbef] at h
        have h' : (C.τS s (G.qubit s m)).val <
          (C.τH (G.fst (G.qubit s m)) (G.qubit s m)).val := by simpa using h
        rw [G.layer_fst] at h'
        simp only [mem_filter, mem_univ, true_and]; omega
    -- the neighbouring CNOT is the partner
    have hpartner : ∀ (i i' : ι) (hS : C.S s i' ≠ 0), G.partner i = (s, i') →
        (u, Location.cnotS s i' hS) ∈
          G.causes b (.inr (.inl (G.seen u, i)) : FaultClass ι σ ρ T) := by
      intro i i' hS hp
      refine mem_union_right _ (mem_biUnion.2 ⟨u, by simp, mem_image_of_mem _ ?_⟩)
      have hS' : C.S (G.partner i).1 (G.partner i).2 ≠ 0 := by rw [hp]; exact hS
      rw [partnerLoc, dite_eq_left hS', mem_singleton]
      congr 1 <;> rw [hp]
    simp only [flipClass] at he
    by_cases h1 : k.val = G.start + 1
    · rw [ite_eq_left h1] at he
      obtain rfl := Option.some.inj he
      rcases hcases with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨j, hj, hk⟩
      · simp at h1
      · simp at h1; omega
      rcases hk with rfl | ⟨rfl, -⟩
      · obtain ⟨hS, rfl⟩ := G.eq_cnotS hj (m := 0) (by simp at h1 ⊢; omega)
        exact hself 0 hS
      · obtain ⟨hS, rfl⟩ := G.eq_cnotS hj (m := 1) (by simp at h1 ⊢; omega)
        exact hpartner _ _ hS (G.partner_first s)
    rw [ite_eq_right h1] at he
    by_cases h2 : k.val = G.start + 2
    · rw [ite_eq_left h2] at he
      obtain rfl := Option.some.inj he
      refine mem_image_of_mem _ ?_
      rcases hcases with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨j, hj, hk⟩
      · simp at h2
      · simp at h2; omega
      · refine G.mem_layerLocs hj ?_
        rcases hk with rfl | ⟨rfl, -⟩ <;> simp at h2 ⊢ <;> omega
    rw [ite_eq_right h2] at he
    by_cases h3 : k.val = G.start + 3
    · rw [ite_eq_left h3] at he
      obtain rfl := Option.some.inj he
      rcases hcases with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨j, hj, hk⟩
      · simp at h3
      · simp at h3; omega
      rcases hk with rfl | ⟨rfl, -⟩
      · obtain ⟨hS, rfl⟩ := G.eq_cnotS hj (m := 2) (by simp at h3 ⊢; omega)
        exact hpartner _ _ hS (G.partner_last s)
      · obtain ⟨hS, rfl⟩ := G.eq_cnotS hj (m := 3) (by simp at h3 ⊢; omega)
        exact hself 3 hS
    · rw [ite_eq_right h3] at he; cases he
  · -- a flipped target ancilla
    obtain rfl := Option.some.inj he
    refine mem_image_of_mem _ ?_
    rcases hcases with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨j, hj, -⟩
    · simp
    · simp
    · exact mem_union_right _ (G.mem_layerLocs hj (mem_univ j))

/-! ### Threshold for one error type -/

/-- What `matchingThreshold 11` needs: next to a class at one end the others there
have multiplicities that sum to at most this. -/
def loadBound (b : Bool) : ℕ := if b then 74 else 66

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Threshold under circuit noise, one error type.** The locations of `T`
rounds fail with local stochastic noise at rate `p`. A failed location `l` causes
the elementary fault `kind ω l`, one of those that `Location.faults` allows, or
none, and every fault in `f ω` comes from a failed location. If `b` is false the
qubits do not fail while they wait for the preparation and reading of ancillas.
Every zero-syndrome set of classes that leaves a nontrivial operator has at least
`d` elements. Then for `p < p₀ = 1/(44 S)`, `S = 74` or `66`, the correction of a
minimum-fault decoder leaves a nontrivial operator with probability at most
`N (S + 110)/(22 S) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`, where `N` is the number of
classes. -/
theorem measure_circuit_failure_le (b : Bool) {d : ℕ}
    (hd : ∀ x : FaultClass ι σ ρ T → ZMod 2, incidence G.src G.tgt *ᵥ x = 0 →
      G.repLin x ∉ CSSCode.rowSpace C.S → d ≤ (binSupp x).card)
    {Dec : (Fin (T + 1) → ρ → ZMod 2) → Fin T × C.Fault → ZMod 2} (hDec : C.IsMinFaultDecoder Dec)
    {μ : Measure Ω} {fail : Fin T × C.Location → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < matchingThreshold 11 (loadBound b))
    {kind : Ω → Fin T × C.Location → Option C.Fault}
    (hkind : ∀ ω l x, kind ω l = some x → x ∈ l.2.faults C)
    (hb : b = false → ∀ ω u l, ω ∈ fail (u, l) → ¬l.IsWait C)
    {f : Ω → Fin T × C.Fault → ZMod 2}
    (hf : ∀ ω u x, f ω (u, x) ≠ 0 → ∃ l, ω ∈ fail (u, l) ∧ kind ω (u, l) = some x) :
    μ {ω | C.qubitError (f ω) (Fin.last T) +
        C.qubitError (Dec (C.measured (f ω))) (Fin.last T) ∉ CSSCode.rowSpace C.S} ≤
      ENNReal.ofReal ((T * (Fintype.card ρ + Fintype.card ι + Fintype.card σ) +
          (T + 1) * Fintype.card ι : ℕ) * ((loadBound b + 110) / (22 * loadBound b)) *
        (√(p / matchingThreshold 11 (loadBound b)) ^ d /
          (1 - √(p / matchingThreshold 11 (loadBound b))))) := by
  classical
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · -- without rounds there is no error
    have h : ∀ ω, C.qubitError (f ω) (Fin.last 0) +
        C.qubitError (Dec (C.measured (f ω))) (Fin.last 0) ∈ CSSCode.rowSpace C.S := fun ω => by
      change (0 : ι → ZMod 2) + 0 ∈ CSSCode.rowSpace C.S
      rw [add_zero]; exact Submodule.zero_mem _
    have hE : {ω | C.qubitError (f ω) (Fin.last 0) +
        C.qubitError (Dec (C.measured (f ω))) (Fin.last 0) ∉ CSSCode.rowSpace C.S} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun ω hω => (Set.mem_ofPred_eq ▸ hω : _ ∉ _) (h ω)
    rw [hE, measure_empty]; exact zero_le
  have hS1 : 1 ≤ loadBound b := by cases b <;> decide
  have hnoise := hloc.weighted_of_classes
    (fun ω l => (kind ω l).bind fun x => G.faultClass (l.1, x)) (g := G.causes b) (by
      rintro ω ⟨u, l⟩ e hl he
      obtain ⟨x, hx, he⟩ := Option.bind_eq_some_iff.1 he
      exact G.mem_causes (hkind ω _ x hx) (fun h => hb h ω u l hl) he)
  have hnoise' : WeightedLocalStoch μ _
      fun e => (multiplicity b e : ℝ≥0∞) * p := fun R => (hnoise R).trans
    (prod_le_prod fun e _ => by
      have := G.card_causes_le b e
      gcongr)
  have hmain := measure_matchingFailure_le (s := G.src) (t := G.tgt)
    (W := (CSSCode.rowSpace C.S).comap G.repLin) (d := d) (k := 11) (S := loadBound b) (M := 10)
    (m := multiplicity b) (by norm_num) hS1 (fun e => by
      rcases e with e | e | e | e <;> cases b <;> simp [multiplicity, kindWeight])
    (fun e x hx => by
      have h := G.sum_otherEdges_le 1 1 1 1 1 (by rintro (e | e | e | e) <;> exact le_rfl) hx
      have h1 : ∀ e : FaultClass ι σ ρ T, kindWeight 1 1 1 1 e = 1 := by
        rintro (e | e | e | e) <;> rfl
      simp only [h1, sum_const, smul_eq_mul, mul_one] at h
      omega)
    (fun e x hx => by
      have h := G.sum_otherEdges_le 10 (if b then 10 else 8) 3 2 2 (by
        rintro (e | e | e | e) <;> cases b <;> simp [kindWeight]) hx
      change ∑ e' ∈ _, kindWeight _ _ _ _ e' ≤ _
      cases b <;> simp only [loadBound] at h ⊢ <;> norm_num at h ⊢ <;> omega)
    hd hnoise' hp (e := fun ω => G.classes (f ω))
    (c := fun ω => G.classes (Dec (C.measured (f ω)))) (fun ω e he => by
      have he' := he
      rw [classes_apply, Finset.sum_apply] at he'
      obtain ⟨⟨u, x⟩, -, hy⟩ := exists_ne_zero_of_sum_ne_zero he'
      obtain ⟨l, hl, hlx⟩ := hf ω u x (left_ne_zero_of_mul hy)
      refine ⟨(u, l), hl, ?_⟩
      have h1 := right_ne_zero_of_mul hy
      simp only [hlx, Option.bind_some]
      cases h2 : G.faultClass (u, x) with
      | none => rw [h2] at h1; exact absurd rfl h1
      | some e' =>
        rw [h2] at h1
        by_cases h3 : e = e'
        · rw [h3]
        · exact absurd (Pi.single_eq_of_ne h3 _) h1)
    (fun ω => (G.classes_decoder hT hDec _).1) fun ω => (G.classes_decoder hT hDec _).2
  have hcard : Fintype.card (FaultClass ι σ ρ T) =
      T * (Fintype.card ρ + Fintype.card ι + Fintype.card σ) + (T + 1) * Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  rw [hcard] at hmain
  refine (measure_mono fun ω hω => ?_).trans (hmain.trans_eq ?_)
  · intro hmem
    refine hω ?_
    rw [Submodule.mem_comap, map_add] at hmem
    have h1 := Submodule.add_mem _ (Submodule.add_mem _ (G.qubitError_add_mem (f ω))
      (G.qubitError_add_mem (Dec (C.measured (f ω))))) hmem
    convert h1 using 1
    funext i
    simp only [Pi.add_apply]
    linear_combination (-1 : ZMod 2) * CharTwo.add_self_eq_zero (G.repLin (G.classes (f ω)) i) -
      CharTwo.add_self_eq_zero (G.repLin (G.classes (Dec (C.measured (f ω)))) i)
  · congr 3
    push_cast; ring

end GraphSchedule
/-! ### Noise on locations, both error types -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Circuit noise.** The locations of `T` rounds fail with local stochastic noise
at rate `p`. A failed location suffers any Pauli error on the wires it acts on: its
`X` part is the elementary fault `kindX`, its `Z` part the elementary fault `kindZ`,
and either part may be absent. The two parts may depend on each other and on
everything else. If `b` is false, qubits do not fail while they wait for the
preparation and reading of ancillas. -/
structure LocationNoise (T : ℕ) (μ : Measure Ω) (p : ℝ≥0∞) (b : Bool) where
  /-- The event that a location fails. -/
  fail : Fin T × C.Location → Set Ω
  /-- The `X` part of the error at a failed location. -/
  kindX : Ω → Fin T × C.Location → Option C.Fault
  /-- The `Z` part of the error at a failed location. -/
  kindZ : Ω → Fin T × C.Location → Option C.swap.Fault
  localStoch : LocalStoch μ fail p
  kindX_mem : ∀ ω l x, kindX ω l = some x → x ∈ l.2.faults C
  kindZ_mem : ∀ ω l x, kindZ ω l = some x → x ∈ (l.2.swap C).faults C.swap
  no_wait : b = false → ∀ ω u l, ω ∈ fail (u, l) → ¬l.IsWait C

namespace LocationNoise

variable {C} {μ : Measure Ω} {p : ℝ≥0∞} {b : Bool}

/-- Every `X`-type fault in `f` comes from a failed location. -/
def CausesX (N : C.LocationNoise T μ p b) (f : Ω → Fin T × C.Fault → ZMod 2) : Prop :=
  ∀ ω u x, f ω (u, x) ≠ 0 → ∃ l, ω ∈ N.fail (u, l) ∧ N.kindX ω (u, l) = some x

/-- Every `Z`-type fault in `f` comes from a failed location. -/
def CausesZ (N : C.LocationNoise T μ p b) (f : Ω → Fin T × C.swap.Fault → ZMod 2) : Prop :=
  ∀ ω u x, f ω (u, x) ≠ 0 → ∃ l, ω ∈ N.fail (u, l) ∧ N.kindZ ω (u, l) = some x

end LocationNoise

namespace GraphSchedule

variable {C : RoundCircuit ι σ ρ 8}

/-- `measure_circuit_failure_le` for the `Z` part of the noise. -/
theorem measure_circuit_failure_swap_le (G : C.swap.GraphSchedule) {b : Bool} {d : ℕ}
    (hd : ∀ x : FaultClass ι ρ σ T → ZMod 2, incidence G.src G.tgt *ᵥ x = 0 →
      G.repLin x ∉ CSSCode.rowSpace C.H → d ≤ (binSupp x).card)
    {Dec : (Fin (T + 1) → σ → ZMod 2) → Fin T × C.swap.Fault → ZMod 2}
    (hDec : C.swap.IsMinFaultDecoder Dec)
    {μ : Measure Ω} {p : ℝ≥0} (N : C.LocationNoise T μ p b)
    (hp : (p : ℝ) < matchingThreshold 11 (loadBound b))
    {f : Ω → Fin T × C.swap.Fault → ZMod 2} (hf : N.CausesZ f) :
    μ {ω | C.swap.qubitError (f ω) (Fin.last T) +
        C.swap.qubitError (Dec (C.swap.measured (f ω))) (Fin.last T) ∉ CSSCode.rowSpace C.H} ≤
      ENNReal.ofReal ((T * (Fintype.card σ + Fintype.card ι + Fintype.card ρ) +
          (T + 1) * Fintype.card ι : ℕ) * ((loadBound b + 110) / (22 * loadBound b)) *
        (√(p / matchingThreshold 11 (loadBound b)) ^ d /
          (1 - √(p / matchingThreshold 11 (loadBound b))))) := by
  let g : Fin T × C.swap.Location → Fin T × C.Location := fun l => (l.1, l.2.swap C.swap)
  have hg : Function.Injective g := by
    rintro ⟨u, l⟩ ⟨u', l'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    rw [← l.swap_swap C.swap, ← l'.swap_swap C.swap, h]
  refine G.measure_circuit_failure_le b hd hDec (N.localStoch.comp_injective hg) hp
    (kind := fun ω l => N.kindZ ω (g l)) (fun ω l x hx => ?_) (fun hb ω u l hl hw => ?_)
    fun ω u x hx => ?_
  · have h := N.kindZ_mem ω (g l) x hx
    rwa [show (g l).2.swap C = l.2 from l.2.swap_swap C.swap] at h
  · exact N.no_wait hb ω u _ hl ((l.isWait_swap C.swap).2 hw)
  · obtain ⟨l, hl, hk⟩ := hf ω u x hx
    have h : g (u, l.swap C) = (u, l) := Prod.ext rfl (l.swap_swap C)
    exact ⟨l.swap C, by rw [Function.comp_apply, h]; exact hl, by rw [h]; exact hk⟩

end GraphSchedule

end RoundCircuit
end SKEFTHawking.FaultTolerance
