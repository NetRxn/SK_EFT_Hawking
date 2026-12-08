import SKEFTHawking.FaultTolerance.CircuitFaultSourceOccurrences

/-!
# Forward propagation of one normalized circuit fault

The Pauli frame carries X and Z masks relative to the ideal circuit. Measurements
append relative record flips in target order. Detector instructions consume the
next detector index, and observable includes XOR into their named observable.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

private def maskedBit (value : Bool) (index : Nat) : Nat :=
  if value then 1 <<< index else 0

structure PauliFrame where
  x : Nat
  z : Nat
  deriving DecidableEq

private def PauliFrame.inject (frame : PauliFrame) (target : Nat) : Pauli → PauliFrame
  | .identity => frame
  | .x => {frame with x := frame.x ^^^ (1 <<< target)}
  | .z => {frame with z := frame.z ^^^ (1 <<< target)}
  | .y => ⟨frame.x ^^^ (1 <<< target), frame.z ^^^ (1 <<< target)⟩

private def PauliFrame.reset (frame : PauliFrame) (target : Nat) : PauliFrame :=
  ⟨frame.x ^^^ maskedBit (frame.x.testBit target) target,
    frame.z ^^^ maskedBit (frame.z.testBit target) target⟩

private def PauliFrame.cx (frame : PauliFrame) (pair : QubitPair) : PauliFrame :=
  ⟨frame.x ^^^ maskedBit (frame.x.testBit pair.first) pair.second,
    frame.z ^^^ maskedBit (frame.z.testBit pair.second) pair.first⟩

private def PauliFrame.measureFlip (frame : PauliFrame) (basis : Basis) (qubit : Nat) : Bool :=
  match basis with
  | .z => frame.x.testBit qubit
  | .x => frame.z.testBit qubit

private def PauliFrame.injectEffect (frame : PauliFrame) (effect : AtomicEffect) : PauliFrame :=
  match effect with
  | .pauli target error => frame.inject target error
  | .pauliPair pair first second => (frame.inject pair.first first).inject pair.second second
  | .readoutFlip _ _ => frame

structure ForwardState where
  frame : PauliFrame := ⟨0, 0⟩
  newestFirst : List Bool := []
  detectorCount : Nat := 0
  signature : Signature := ⟨0, 0⟩
  deriving DecidableEq

/-- Measurement flips relative to the ideal circuit, in chronological record order. -/
def ForwardState.measurementFlips (state : ForwardState) : List Bool :=
  state.newestFirst.reverse

/-- Read positive lookbacks from a newest-first record and XOR the referenced flips. -/
def lookbackParity (record : List Bool) : List Nat → Option Bool
  | [] => some false
  | 0 :: _ => none
  | (offset + 1) :: rest => do
    let bit ← record[offset]?
    let remaining ← lookbackParity record rest
    pure (bit ^^ remaining)

/-- A parity receipt resolves each one-based reference to its actual record entry. -/
inductive LookbackParity (record : List Bool) : List Nat → Bool → Prop
  | nil : LookbackParity record [] false
  | cons {offset : Nat} {bit remaining : Bool} {rest : List Nat}
      (entry : record[offset]? = some bit) (tail : LookbackParity record rest remaining) :
      LookbackParity record ((offset + 1) :: rest) (bit ^^ remaining)

theorem lookbackParity_eq_some_iff {record : List Bool} {lookbacks : List Nat} {bit : Bool} :
    lookbackParity record lookbacks = some bit ↔ LookbackParity record lookbacks bit := by
  constructor
  · induction lookbacks generalizing bit with
    | nil =>
      intro h
      have he := Option.some.inj h
      subst bit
      exact .nil
    | cons offset rest ih =>
      cases offset with
      | zero => simp [lookbackParity]
      | succ offset =>
        intro h
        change (record[offset]?.bind fun head =>
          (lookbackParity record rest).bind fun tail => some (head ^^ tail)) = some bit at h
        obtain ⟨head, hhead, htail⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨tail, hrest, hbit⟩ := Option.bind_eq_some_iff.mp htail
        have he := Option.some.inj hbit
        subst bit
        exact .cons hhead (ih hrest)
  · intro h
    induction h with
    | nil => rfl
    | cons hentry _ ih => simp [lookbackParity, hentry, ih]

theorem lookbackParity_has_value_iff {record : List Bool} {lookbacks : List Nat} :
    (lookbackParity record lookbacks).isSome = true ↔
      ∀ index ∈ lookbacks, 0 < index ∧ index ≤ record.length := by
  simp only [Option.isSome_iff_exists, lookbackParity_eq_some_iff]
  constructor
  · rintro ⟨_, h⟩
    induction h with
    | nil => simp
    | @cons offset _ _ _ hentry _ ih =>
      intro index hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hentry
        exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt hlt⟩
      · exact ih index hmem
  · intro valid
    induction lookbacks with
    | nil => exact ⟨false, .nil⟩
    | cons index rest ih =>
      have hindex := valid index (by simp)
      obtain ⟨remaining, hrest⟩ := ih (fun index h => valid index (List.mem_cons_of_mem _ h))
      cases index with
      | zero => exact False.elim (Nat.lt_irrefl _ hindex.1)
      | succ offset =>
        have hlt := Nat.succ_le_iff.mp hindex.2
        exact ⟨_, .cons (List.getElem?_eq_getElem hlt) hrest⟩

/-- Validate the full addressed occurrence without enumerating unrelated sources. -/
def matchesSourceOccurrence (schedule : List ExpandedInstruction) (fault : SourceOccurrence) : Bool :=
  match schedule[fault.source.location.instruction]? with
  | none => false
  | some instruction =>
    match instruction.faultGroups[fault.source.location.targetGroup]? with
    | none => false
    | some group => decide (fault.source.alternative ∈ group.labels ∧
        fault.effect = group.effect fault.source.alternative)

theorem matchesSourceOccurrence_iff {schedule : List ExpandedInstruction} {fault : SourceOccurrence} :
    matchesSourceOccurrence schedule fault = true ↔ fault ∈ sourceOccurrences schedule := by
  rw [mem_sourceOccurrences_iff]
  unfold matchesSourceOccurrence
  cases hInst : schedule[fault.source.location.instruction]? with
  | none => simp
  | some instruction =>
    cases hGroup : instruction.faultGroups[fault.source.location.targetGroup]? with
    | none => simp [hGroup]
    | some group => simp [hGroup]

private def measurementRecord (state : ForwardState) (basis : Basis) (targets : List Nat)
    (fault : Option SourceOccurrence) : List Bool :=
  targets.zipIdx.foldl (fun record (qubit, groupIndex) =>
    let readout := match fault with
      | none => false
      | some occurrence => decide (occurrence.source.location.targetGroup = groupIndex ∧
          occurrence.effect = .readoutFlip basis qubit)
    (state.frame.measureFlip basis qubit ^^ readout) :: record) state.newestFirst

private def forwardStep (state : ForwardState) (instruction : ExpandedInstruction)
    (fault : Option SourceOccurrence) : Option ForwardState :=
  match instruction with
  | .tick => some state
  | .reset _ targets => some {state with frame := targets.foldl PauliFrame.reset state.frame}
  | .cx pairs => some {state with frame := pairs.foldl PauliFrame.cx state.frame}
  | .measure basis _ targets =>
    some {state with newestFirst := measurementRecord state basis targets fault}
  | .xError _ | .zError _ | .depolarizeOne _ | .depolarizeTwo _ =>
    match fault with
    | none => some state
    | some occurrence => some {state with frame := state.frame.injectEffect occurrence.effect}
  | .detector lookbacks => do
    let bit ← lookbackParity state.newestFirst lookbacks
    let next := state.signature.detectors ^^^ maskedBit bit state.detectorCount
    pure {state with
      detectorCount := state.detectorCount + 1
      signature := {state.signature with detectors := next}}
  | .observableInclude index lookbacks => do
    let bit ← lookbackParity state.newestFirst lookbacks
    let next := state.signature.observables ^^^ maskedBit bit index
    pure {state with signature := {state.signature with observables := next}}

/-- Run one admitted fault on the expanded schedule. Failure indicates a source mismatch
or an invalid measurement-record reference. -/
def runSingleFault (schedule : List ExpandedInstruction) (fault : SourceOccurrence) :
    Option ForwardState :=
  if matchesSourceOccurrence schedule fault then
    schedule.zipIdx.foldlM (fun state (instruction, index) =>
      forwardStep state instruction
        (if index = fault.source.location.instruction then some fault else none)) {}
  else none

def forwardSignature (schedule : List ExpandedInstruction) (fault : SourceOccurrence) :
    Option Signature :=
  (runSingleFault schedule fault).map ForwardState.signature

theorem runSingleFault_source {schedule : List ExpandedInstruction} {fault : SourceOccurrence}
    {state : ForwardState} (h : runSingleFault schedule fault = some state) :
    fault ∈ sourceOccurrences schedule := by
  unfold runSingleFault at h
  split at h
  · exact matchesSourceOccurrence_iff.mp (by assumption)
  · contradiction

namespace Calibration

private def pair01 : QubitPair := ⟨0, 1, by decide⟩
private def pair12 : QubitPair := ⟨1, 2, by decide⟩

private def jointFault : SourceOccurrence :=
  ⟨⟨⟨0, 0⟩, 6⟩, .pauliPair pair01 .x .z⟩

private def cxSchedule (pairOrder : List QubitPair) : List ExpandedInstruction :=
  [.depolarizeTwo [pair01], .cx pairOrder, .measure .z false [0, 1, 2],
    .measure .x false [0, 1, 2], .detector [6, 5], .detector [3], .detector [4],
    .observableInclude 0 [6, 1]]

private def recordAndSignature (state : ForwardState) : List Bool × Signature :=
  (state.measurementFlips, state.signature)

theorem joint_pauli_respects_cx_order :
    (runSingleFault (cxSchedule [pair01, pair12]) jointFault).map recordAndSignature =
      some ([true, true, true, true, true, false], ⟨6, 1⟩) ∧
    (runSingleFault (cxSchedule [pair12, pair01]) jointFault).map recordAndSignature =
      some ([true, true, false, true, true, false], ⟨2, 1⟩) := by
  decide

private def readoutFault : SourceOccurrence :=
  ⟨⟨⟨1, 1⟩, 0⟩, .readoutFlip .x 4⟩

private def noisyMeasure : ExpandedInstruction := .measure .x true [4, 4]

private def readoutForwardSchedule : List ExpandedInstruction :=
  [.tick, noisyMeasure, .measure .x false [4], .detector [3], .detector [2], .detector [1],
    .observableInclude 0 [2], .observableInclude 0 [2], .observableInclude 1 [2]]

theorem readout_targets_one_record_and_includes_xor :
    (runSingleFault readoutForwardSchedule readoutFault).map recordAndSignature =
      some ([false, true, false], ⟨2, 2⟩) := by
  decide

private def xFault : SourceOccurrence := ⟨⟨⟨0, 0⟩, 1⟩, .pauli 7 .x⟩
private def yFault : SourceOccurrence := ⟨⟨⟨0, 0⟩, 3⟩, .pauli 7 .y⟩

private def resetSchedule (basis : Basis) : List ExpandedInstruction :=
  [.depolarizeOne [7], .measure .z false [7], .measure .x false [7], .reset basis [7],
    .measure .z false [7], .measure .x false [7]]

theorem resets_clear_frame_and_basis_selects_component :
    (runSingleFault (resetSchedule .x) xFault).map ForwardState.measurementFlips =
      some [true, false, false, false] ∧
    (runSingleFault (resetSchedule .z) yFault).map ForwardState.measurementFlips =
      some [true, true, false, false] := by
  decide

theorem invalid_record_references_refused :
    forwardSignature [.tick, noisyMeasure, .detector [0]] readoutFault = none ∧
    forwardSignature [.tick, noisyMeasure, .observableInclude 0 [3]] readoutFault = none := by
  decide

theorem unmatched_occurrences_refused :
    forwardSignature [.tick, .measure .x false [4, 4]] readoutFault = none ∧
    forwardSignature [.tick, noisyMeasure] {readoutFault with effect := .readoutFlip .x 9} =
      none := by
  decide

end Calibration

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
