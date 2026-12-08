import SKEFTHawking.FaultTolerance.CircuitFaultDistance

/-!
# Atomic fault sources in an expanded circuit schedule

Source indices count every instruction in forward order after repeat expansion, including
instructions that contribute no faults. Within an instruction, the group index follows
the written targets, with each consecutive ordered pair forming one two-qubit location.

The normalized schedule takes positive noise channels and readout-noise admission as
input. Record references are positive lookback distances in measurement order. Detector
and observable masks come from a supplied signature function on the resulting occurrences.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

inductive Basis
  | x
  | z
  deriving DecidableEq

inductive Pauli
  | identity
  | x
  | z
  | y
  deriving DecidableEq

structure QubitPair where
  first : Nat
  second : Nat
  distinct : first ≠ second
  deriving DecidableEq

inductive ExpandedInstruction
  | reset (basis : Basis) (targets : List Nat)
  | cx (targets : List QubitPair)
  | measure (basis : Basis) (readoutNoise : Bool) (targets : List Nat)
  | xError (targets : List Nat)
  | zError (targets : List Nat)
  | depolarizeOne (targets : List Nat)
  | depolarizeTwo (targets : List QubitPair)
  | tick
  | detector (lookbacks : List Nat)
  | observableInclude (index : Nat) (lookbacks : List Nat)

/-- Effects are attached to ordered targets. A readout fault flips that target's recorded bit. -/
inductive AtomicEffect
  | pauli (qubit : Nat) (error : Pauli)
  | pauliPair (qubits : QubitPair) (first second : Pauli)
  | readoutFlip (basis : Basis) (qubit : Nat)
  deriving DecidableEq

inductive TargetGroup
  | xError (target : Nat)
  | zError (target : Nat)
  | depolarizeOne (target : Nat)
  | depolarizeTwo (targets : QubitPair)
  | noisyReadout (basis : Basis) (target : Nat)

def ExpandedInstruction.faultGroups : ExpandedInstruction → List TargetGroup
  | .xError targets => targets.map .xError
  | .zError targets => targets.map .zError
  | .depolarizeOne targets => targets.map .depolarizeOne
  | .depolarizeTwo targets => targets.map .depolarizeTwo
  | .measure basis true targets => targets.map (.noisyReadout basis)
  | _ => []

/-- Pauli digits are I=0, X=1, Z=2, Y=3. A two-qubit label is four times the
first digit plus the second digit, excluding the all-identity label. A readout flip
has its own singleton label 0. -/
def TargetGroup.labels : TargetGroup → List Nat
  | .xError _ => [1]
  | .zError _ => [2]
  | .depolarizeOne _ => [1, 2, 3]
  | .depolarizeTwo _ => List.range' 1 15
  | .noisyReadout _ _ => [0]

private def pauliDigit : Nat → Pauli
  | 0 => .identity
  | 1 => .x
  | 2 => .z
  | _ => .y

/-- The effect of a label from the group's alphabet. -/
def TargetGroup.effect (group : TargetGroup) (label : Nat) : AtomicEffect :=
  match group with
  | .xError target => .pauli target .x
  | .zError target => .pauli target .z
  | .depolarizeOne target => .pauli target (pauliDigit label)
  | .depolarizeTwo targets => .pauliPair targets (pauliDigit (label / 4)) (pauliDigit (label % 4))
  | .noisyReadout basis target => .readoutFlip basis target

structure SourceOccurrence where
  source : Source
  effect : AtomicEffect
  deriving DecidableEq

private def occurrencesAtGroup (instructionIndex : Nat) (entry : TargetGroup × Nat) :
    List SourceOccurrence :=
  entry.1.labels.map fun label => ⟨⟨⟨instructionIndex, entry.2⟩, label⟩, entry.1.effect label⟩

private def occurrencesAtInstruction (entry : ExpandedInstruction × Nat) :
    List SourceOccurrence :=
  entry.1.faultGroups.zipIdx.flatMap (occurrencesAtGroup entry.2)

/-- The ordered source inventory, retaining every target group and allowed alternative. -/
def sourceOccurrences (schedule : List ExpandedInstruction) : List SourceOccurrence :=
  schedule.zipIdx.flatMap occurrencesAtInstruction

private theorem mem_zipIdx_zero_iff {α : Type} {x : α} {index : Nat} {xs : List α} :
    (x, index) ∈ xs.zipIdx ↔ xs[index]? = some x := by
  constructor
  · intro h
    obtain ⟨_, hi, hx⟩ := List.mem_zipIdx h
    simp only [Nat.zero_add, Nat.sub_zero] at hi hx
    exact List.getElem?_eq_some_iff.mpr ⟨hi, hx.symm⟩
  · intro h
    have hm : xs.zipIdx[index]? = some (x, index) := by simp [List.getElem?_zipIdx, h]
    obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hm
    exact List.mem_of_getElem he

/-- A source resolves to an in-range instruction and ordered group, an allowed alternative
label, and the effect assigned to that label. -/
theorem mem_sourceOccurrences_iff {schedule : List ExpandedInstruction} {fault : SourceOccurrence} :
    fault ∈ sourceOccurrences schedule ↔
      ∃ instruction group,
        schedule[fault.source.location.instruction]? = some instruction ∧
          instruction.faultGroups[fault.source.location.targetGroup]? = some group ∧
          fault.source.alternative ∈ group.labels ∧
          fault.effect = group.effect fault.source.alternative := by
  constructor
  · intro h
    obtain ⟨⟨instruction, i⟩, hi, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨group, j⟩, hj, hgroup⟩ := List.mem_flatMap.mp hm
    obtain ⟨label, hl, rfl⟩ := List.mem_map.mp hgroup
    exact ⟨instruction, group, mem_zipIdx_zero_iff.mp hi, mem_zipIdx_zero_iff.mp hj, hl, rfl⟩
  · rintro ⟨instruction, group, hi, hj, hl, he⟩
    refine List.mem_flatMap.mpr ⟨(instruction, _), mem_zipIdx_zero_iff.mpr hi, ?_⟩
    refine List.mem_flatMap.mpr ⟨(group, _), mem_zipIdx_zero_iff.mpr hj, ?_⟩
    refine List.mem_map.mpr ⟨fault.source.alternative, hl, ?_⟩
    cases fault with
    | mk source effect =>
      change effect = group.effect source.alternative at he
      rw [he]

private theorem labels_nodup (group : TargetGroup) : group.labels.Nodup := by
  cases group <;> simp [TargetGroup.labels, List.nodup_range']

private theorem zipIdx_pairwise {α : Type} (xs : List α) :
    xs.zipIdx.Pairwise (fun a b => a.2 ≠ b.2) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa only [List.getElem_zipIdx, Nat.zero_add] using Nat.ne_of_lt hij

private theorem group_sources_unique (instructionIndex : Nat) (entry : TargetGroup × Nat) :
    ((occurrencesAtGroup instructionIndex entry).map SourceOccurrence.source).Nodup := by
  simp only [occurrencesAtGroup, List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp (labels_nodup entry.1)).imp
    (fun h he => h (congrArg Source.alternative he))

private theorem group_source_location {instructionIndex : Nat} {entry : TargetGroup × Nat}
    {source : Source}
    (h : source ∈ (occurrencesAtGroup instructionIndex entry).map SourceOccurrence.source) :
    source.location = ⟨instructionIndex, entry.2⟩ := by
  obtain ⟨fault, hfault, rfl⟩ := List.mem_map.mp h
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hfault
  rfl

private theorem instruction_sources_unique (entry : ExpandedInstruction × Nat) :
    ((occurrencesAtInstruction entry).map SourceOccurrence.source).Nodup := by
  simp only [occurrencesAtInstruction, List.map_flatMap,
    List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  refine ⟨fun group _ => List.nodup_iff_pairwise_ne.mp (group_sources_unique entry.2 group),
    (zipIdx_pairwise _).imp ?_⟩
  intro a b hab x hx y hy hsame
  apply hab
  simpa only [group_source_location hx, group_source_location hy] using
    congrArg (fun source : Source => source.location.targetGroup) hsame

private theorem source_instruction {entry : ExpandedInstruction × Nat} {source : Source}
    (h : source ∈ (occurrencesAtInstruction entry).map SourceOccurrence.source) :
    source.location.instruction = entry.2 := by
  simp only [occurrencesAtInstruction, List.map_flatMap, List.mem_flatMap] at h
  obtain ⟨_, _, hm⟩ := h
  rw [group_source_location hm]

/-- Every enumerated alternative has a unique source key, regardless of its effect or signature. -/
theorem sourceOccurrences_unique (schedule : List ExpandedInstruction) :
    ((sourceOccurrences schedule).map SourceOccurrence.source).Nodup := by
  simp only [sourceOccurrences, List.map_flatMap, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  refine ⟨fun instruction _ => List.nodup_iff_pairwise_ne.mp (instruction_sources_unique instruction),
    (zipIdx_pairwise _).imp ?_⟩
  intro a b hab x hx y hy hsame
  apply hab
  simpa only [source_instruction hx, source_instruction hy] using
    congrArg (fun source : Source => source.location.instruction) hsame

structure SourceRow where
  occurrence : SourceOccurrence
  signature : Signature
  deriving DecidableEq

def SourceRow.event (row : SourceRow) : Event :=
  ⟨row.occurrence.source, row.signature⟩

/-- Bind the ordered effects to the supplied detector and observable signature function. -/
def sourceInventory (schedule : List ExpandedInstruction) (signature : SourceOccurrence → Signature) :
    List SourceRow :=
  (sourceOccurrences schedule).map fun occurrence => ⟨occurrence, signature occurrence⟩

/-- The distance checker uses the source keys of the expanded circuit inventory. -/
def sourceContract (schedule : List ExpandedInstruction) (signature : SourceOccurrence → Signature) :
    Contract where
  events := (sourceInventory schedule signature).map SourceRow.event
  uniqueSources := by
    simpa only [sourceInventory, List.map_map, Function.comp_def, SourceRow.event] using
      sourceOccurrences_unique schedule

theorem mem_sourceContract_iff {schedule : List ExpandedInstruction}
    {signature : SourceOccurrence → Signature} {event : Event} :
    event ∈ (sourceContract schedule signature).events ↔
      ∃ occurrence ∈ sourceOccurrences schedule,
        (⟨occurrence.source, signature occurrence⟩ : Event) = event := by
  simp only [sourceContract, sourceInventory, List.map_map, Function.comp_def, SourceRow.event,
    List.mem_map]

/-- An external receipt must match every source key, ordered effect, and signature. -/
def checkSourceInventory (schedule : List ExpandedInstruction)
    (signature : SourceOccurrence → Signature) (receipt : List SourceRow) : Bool :=
  decide (receipt = sourceInventory schedule signature)

theorem checkSourceInventory_iff {schedule : List ExpandedInstruction}
    {signature : SourceOccurrence → Signature} {receipt : List SourceRow} :
    checkSourceInventory schedule signature receipt = true ↔
      receipt = sourceInventory schedule signature := by
  simp only [checkSourceInventory, decide_eq_true_eq]

/-- Alternatives of one target group are mutually exclusive even if their effects differ. -/
theorem same_location_refused (contract : Contract) {a b : Event}
    (hsame : a.source.location = b.source.location) : ¬ Admissible contract [a, b] := by
  intro h
  simpa [hsame] using h.2

namespace Calibration

private def zeroSignature (_ : SourceOccurrence) : Signature := ⟨0, 0⟩

private def row (instruction group alternative : Nat) (effect : AtomicEffect) : SourceRow :=
  ⟨⟨⟨⟨instruction, group⟩, alternative⟩, effect⟩, ⟨0, 0⟩⟩

theorem single_qubit_alphabets_exact :
    checkSourceInventory [.xError [7, 2], .tick, .zError [5], .depolarizeOne [6]] zeroSignature
      [row 0 0 1 (.pauli 7 .x), row 0 1 1 (.pauli 2 .x), row 2 0 2 (.pauli 5 .z),
        row 3 0 1 (.pauli 6 .x), row 3 0 2 (.pauli 6 .z), row 3 0 3 (.pauli 6 .y)] = true := by
  decide

private def pairA : QubitPair := ⟨9, 4, by decide⟩
private def pairB : QubitPair := ⟨2, 1, by decide⟩

private def jointSchedule : List ExpandedInstruction := [.tick, .depolarizeTwo [pairA, pairB]]

private def jointA : SourceRow := row 1 0 6 (.pauliPair pairA .x .z)
private def otherA : SourceRow := row 1 0 9 (.pauliPair pairA .z .x)
private def jointB : SourceRow := row 1 1 6 (.pauliPair pairB .x .z)

theorem joint_alternatives_exclusive :
    let contract := sourceContract jointSchedule zeroSignature
    (sourceOccurrences jointSchedule).length = 30 ∧
      jointA ∈ sourceInventory jointSchedule zeroSignature ∧
      otherA ∈ sourceInventory jointSchedule zeroSignature ∧
      jointB ∈ sourceInventory jointSchedule zeroSignature ∧
      ¬ Admissible contract [jointA.event, otherA.event] ∧
      Admissible contract [jointA.event, jointB.event] := by
  decide

private def readoutSchedule : List ExpandedInstruction :=
  [.measure .x false [6], .measure .z true [7, 2], .measure .x true [8]]

private def readoutReceipt : List SourceRow :=
  [row 1 0 0 (.readoutFlip .z 7), row 1 1 0 (.readoutFlip .z 2), row 2 0 0 (.readoutFlip .x 8)]

theorem readout_inventory_requires_every_source :
    checkSourceInventory readoutSchedule zeroSignature readoutReceipt = true ∧
      checkSourceInventory readoutSchedule zeroSignature readoutReceipt.tail = false ∧
      checkSourceInventory readoutSchedule zeroSignature
        (readoutReceipt.set 0 (row 0 0 0 (.readoutFlip .z 7))) = false ∧
      checkSourceInventory readoutSchedule zeroSignature
        (readoutReceipt.set 0 {row 1 0 0 (.readoutFlip .z 7) with signature := ⟨0, 1⟩}) = false := by
  decide

theorem wrong_joint_payload_rejected :
    let receipt := sourceInventory jointSchedule zeroSignature
    checkSourceInventory jointSchedule zeroSignature
      (receipt.set 5 (row 1 0 6 (.pauliPair pairA .z .x))) = false ∧
      checkSourceInventory jointSchedule zeroSignature
        (receipt.set 5 (row 1 0 6 (.pauli 9 .x))) = false := by
  decide

end Calibration

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
