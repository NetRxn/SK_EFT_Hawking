import Init

/-!
# Exact fault distance for a finite circuit event inventory

Each event is one allowed unit-cost fault, including a joint Pauli alternative at a
single location. Its signature records the detector and observable flips relative to
the ideal circuit. This module takes the inventory as input. A circuit adapter must
supply the location identities, allowed Pauli alternatives, and their propagated masks.

A witness is a list of event records whose source and signature must both match the
inventory. The lower-bound checker enumerates bounded sublists and enforces location
exclusivity. It is intended for small calibration cases.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

/-- An instruction occurrence and its target group within an expanded schedule. -/
structure Location where
  instruction : Nat
  targetGroup : Nat
  deriving DecidableEq

/-- The alternative index distinguishes Pauli faults of the same location. -/
structure Source where
  location : Location
  alternative : Nat
  deriving DecidableEq

/-- A set bit represents a flipped detector or logical observable. -/
structure Signature where
  detectors : Nat
  observables : Nat
  deriving DecidableEq

/-- The index of a bit is shared across all events of a given inventory. -/
def Signature.xor (a b : Signature) : Signature :=
  ⟨a.detectors ^^^ b.detectors, a.observables ^^^ b.observables⟩

private theorem Signature.xor_swap (a b c : Signature) :
    a.xor (b.xor c) = b.xor (a.xor c) := by
  have swap (x y z : Nat) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
    rw [← Nat.xor_assoc, Nat.xor_comm x y, Nat.xor_assoc]
  simp only [Signature.xor, swap]

structure Event where
  source : Source
  signature : Signature
  deriving DecidableEq

/-- Source keys are unique even when two events have the same signature. -/
structure Contract where
  events : List Event
  uniqueSources : (events.map Event.source).Nodup

def Admissible (contract : Contract) (witness : List Event) : Prop :=
  (∀ event ∈ witness, event ∈ contract.events) ∧
    (witness.map (fun event => event.source.location)).Nodup

instance (contract : Contract) (witness : List Event) :
    Decidable (Admissible contract witness) := by
  unfold Admissible
  infer_instance

def parity : List Event → Signature
  | [] => ⟨0, 0⟩
  | event :: rest => event.signature.xor (parity rest)

theorem parity_perm {a b : List Event} (h : a.Perm b) : parity a = parity b := by
  induction h with
  | nil => rfl
  | cons event _ ih => simp only [parity, ih]
  | swap a b rest => exact Signature.xor_swap b.signature a.signature (parity rest)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- An admitted event pattern with no detector flips and at least one observable flip. -/
def LogicalFault (contract : Contract) (witness : List Event) : Prop :=
  Admissible contract witness ∧
    (parity witness).detectors = 0 ∧ (parity witness).observables ≠ 0

instance (contract : Contract) (witness : List Event) :
    Decidable (LogicalFault contract witness) := by
  unfold LogicalFault
  infer_instance

/-- Replay uses full event records and accepts the events in any order. -/
def replay (contract : Contract) (witness : List Event) : Bool :=
  decide (LogicalFault contract witness)

private theorem nodup_of_map_nodup {α β : Type} (key : α → β) {xs : List α}
    (h : (xs.map key).Nodup) : xs.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at h
  exact h.imp (fun hne heq => hne (congrArg key heq))

/-- Every admitted receipt can be put into inventory order without changing its events. -/
theorem Admissible.perm_sublist {contract : Contract} {witness : List Event}
    (h : Admissible contract witness) :
    ∃ ordered, ordered.Sublist contract.events ∧ witness.Perm ordered := by
  let ordered := contract.events.filter (fun event => decide (event ∈ witness))
  have hs : ordered.Sublist contract.events := List.filter_sublist
  have hw : witness.Nodup := nodup_of_map_nodup _ h.2
  have ho : ordered.Nodup :=
    (nodup_of_map_nodup _ contract.uniqueSources).sublist hs
  refine ⟨ordered, hs, List.perm_iff_count.mpr fun event => ?_⟩
  have hm : event ∈ witness ↔ event ∈ ordered := by
    simp only [ordered, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun he => ⟨h.1 event he, he⟩, And.right⟩
  simp only [List.Nodup.count hw, List.Nodup.count ho, hm]

/-- Enumerate each inventory sublist up to the given number of events. -/
def boundedSelections : List Event → Nat → List (List Event)
  | _, 0 => [[]]
  | [], _ + 1 => [[]]
  | event :: rest, bound + 1 =>
      boundedSelections rest (bound + 1) ++
        (boundedSelections rest bound).map (event :: ·)

theorem mem_boundedSelections_iff (inventory : List Event) (bound : Nat) (witness : List Event) :
    witness ∈ boundedSelections inventory bound ↔
      witness.Sublist inventory ∧ witness.length ≤ bound := by
  induction inventory generalizing bound witness with
  | nil =>
    cases bound <;> simp [boundedSelections, List.sublist_nil] <;> intro rfl <;> simp
  | cons event rest ih =>
    cases bound with
    | zero =>
      simp [boundedSelections, List.length_eq_zero_iff]
      intro rfl
      exact List.nil_sublist _
    | succ bound =>
      simp only [boundedSelections, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
      constructor
      · rintro (⟨hsub, hlen⟩ | ⟨tail, ⟨hsub, hlen⟩, rfl⟩)
        · exact ⟨Or.inl hsub, hlen⟩
        · exact ⟨Or.inr ⟨tail, rfl, hsub⟩, Nat.succ_le_succ hlen⟩
      · rintro ⟨hskip | ⟨tail, rfl, htail⟩, hlen⟩
        · exact Or.inl ⟨hskip, hlen⟩
        · exact Or.inr ⟨tail, ⟨htail, Nat.le_of_succ_le_succ hlen⟩, rfl⟩

/-- Check all selections of cost at most the specified bound. -/
def excludesThrough (contract : Contract) (bound : Nat) : Bool :=
  (boundedSelections contract.events bound).all (fun witness => !replay contract witness)

theorem excludesThrough_iff (contract : Contract) (bound : Nat) :
    excludesThrough contract bound = true ↔
      ∀ witness, witness.length ≤ bound → ¬ LogicalFault contract witness := by
  simp only [excludesThrough, List.all_eq_true, replay, Bool.not_eq_true',
    decide_eq_false_iff_not, mem_boundedSelections_iff]
  constructor
  · intro hexcludes witness hlen hlogical
    obtain ⟨ordered, hsub, hperm⟩ := hlogical.1.perm_sublist
    have hcompat := (hperm.map (fun event => event.source.location)).nodup_iff.mp hlogical.1.2
    have hordered : LogicalFault contract ordered := by
      refine ⟨⟨fun _ he => hsub.subset he, hcompat⟩, ?_⟩
      rw [← parity_perm hperm]
      exact hlogical.2
    exact hexcludes ordered ⟨hsub, hperm.length_eq ▸ hlen⟩ hordered
  · intro hexcludes witness hw
    exact hexcludes witness hw.2

/-- Exact minimum cost, with both an attaining fault and a universal lower bound. -/
def ExactDistance (contract : Contract) (distance : Nat) : Prop :=
  (∃ witness, LogicalFault contract witness ∧ witness.length = distance) ∧
    ∀ witness, LogicalFault contract witness → distance ≤ witness.length

def checkDistance (contract : Contract) (distance : Nat) (witness : List Event) : Bool :=
  decide (witness.length = distance) && replay contract witness &&
    excludesThrough contract (distance - 1)

theorem checkDistance_sound {contract : Contract} {distance : Nat} {witness : List Event}
    (h : checkDistance contract distance witness = true) : ExactDistance contract distance := by
  simp only [checkDistance, Bool.and_eq_true, decide_eq_true_eq, replay] at h
  obtain ⟨⟨hlen, hlogical⟩, hexcludes⟩ := h
  refine ⟨⟨witness, hlogical, hlen⟩, fun other hother => Nat.le_of_not_gt fun hlt => ?_⟩
  exact (excludesThrough_iff contract (distance - 1)).mp hexcludes other
    (Nat.le_sub_one_of_lt hlt) hother

theorem checkDistance_complete {contract : Contract} {distance : Nat}
    (h : ExactDistance contract distance) :
    ∃ witness, checkDistance contract distance witness = true := by
  obtain ⟨⟨witness, hlogical, hlen⟩, hlower⟩ := h
  have hd : 0 < distance := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hw := List.length_eq_zero_iff.mp (hlen.trans hz)
    subst witness
    exact hlogical.2.2 rfl
  refine ⟨witness, ?_⟩
  simp only [checkDistance, Bool.and_eq_true, decide_eq_true_eq, replay]
  refine ⟨⟨hlen, hlogical⟩, (excludesThrough_iff contract (distance - 1)).mpr ?_⟩
  intro other hcost hother
  exact (Nat.not_lt_of_ge (hlower other hother))
    (Nat.lt_of_le_of_lt hcost (Nat.sub_lt hd (by decide)))

namespace Calibration

-- QEDist's circuit_three_fault_chain.json, blob 5b80c3a9232e16e87d3fd6634cd3003c331b14f5.
private def first : Event := ⟨⟨⟨0, 0⟩, 0⟩, ⟨1, 1⟩⟩
private def second : Event := ⟨⟨⟨1, 0⟩, 0⟩, ⟨3, 0⟩⟩
private def third : Event := ⟨⟨⟨2, 0⟩, 0⟩, ⟨2, 0⟩⟩

def chain : Contract := ⟨[first, second, third], by decide⟩

theorem chain_exact_three : ExactDistance chain 3 :=
  checkDistance_sound (witness := [third, second, first]) (by decide)

private def joint : Event := ⟨⟨⟨3, 0⟩, 0⟩, first.signature.xor second.signature⟩

def chainWithJoint : Contract := ⟨chain.events ++ [joint], by decide⟩

theorem chain_with_joint_exact_two : ExactDistance chainWithJoint 2 :=
  checkDistance_sound (witness := [joint, third]) (by decide)

private def duplicate : Event := ⟨⟨⟨0, 1⟩, 0⟩, first.signature⟩
private def chainWithDuplicate : Contract := ⟨chain.events ++ [duplicate], by decide⟩

theorem equal_signatures_at_distinct_locations :
    first.signature = duplicate.signature ∧ first.source ≠ duplicate.source ∧
      Admissible chainWithDuplicate [first, duplicate] ∧ parity [first, duplicate] = ⟨0, 0⟩ := by
  decide

private def alternative : Event := ⟨⟨first.source.location, 1⟩, ⟨1, 0⟩⟩
private def chainWithAlternative : Contract := ⟨chain.events ++ [alternative], by decide⟩

theorem incompatible_alternatives_rejected :
    parity [first, alternative] = ⟨0, 1⟩ ∧
      replay chainWithAlternative [first, alternative] = false := by
  decide

theorem forged_source_rejected :
    replay chain [{first with source := duplicate.source}, second, third] = false := by
  decide

theorem forged_signatures_rejected :
    let witness := [{first with signature := ⟨0, 1⟩}, {second with signature := ⟨2, 0⟩}, third]
    parity witness = ⟨0, 1⟩ ∧ replay chain witness = false := by
  decide

end Calibration

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
