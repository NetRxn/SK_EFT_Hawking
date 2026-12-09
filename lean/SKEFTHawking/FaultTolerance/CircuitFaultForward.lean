import Mathlib.Data.Prod.Lex
import Std.Data.TreeMap.Lemmas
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

/-!
## Bit-parallel source replay

Each bit column represents one fault occurrence in source enumeration order.
The packed replay propagates all columns together through the same normalized instructions.
-/

private structure PackedPauliFrame where
  xAt : Nat → Nat
  zAt : Nat → Nat

private def packedXorAt (qubits : Nat → Nat) (target bits : Nat) : Nat → Nat :=
  fun qubit => if qubit = target then qubits qubit ^^^ bits else qubits qubit

private def packedReset (packed : PackedPauliFrame) (target : Nat) : PackedPauliFrame :=
  ⟨packedXorAt packed.xAt target (packed.xAt target),
    packedXorAt packed.zAt target (packed.zAt target)⟩

private def packedCx (packed : PackedPauliFrame) (pair : QubitPair) : PackedPauliFrame :=
  ⟨packedXorAt packed.xAt pair.second (packed.xAt pair.first),
    packedXorAt packed.zAt pair.first (packed.zAt pair.second)⟩

private def PackedPauliFrame.represents (packed : PackedPauliFrame) (event : Nat)
    (frame : PauliFrame) : Prop :=
  ∀ qubit, (packed.xAt qubit).testBit event = frame.x.testBit qubit ∧
    (packed.zAt qubit).testBit event = frame.z.testBit qubit

private theorem maskedBit_testBit (b : Bool) (target qubit : Nat) :
    (maskedBit b target).testBit qubit = if qubit = target then b else false := by
  cases b with
  | false => simp [maskedBit]
  | true =>
    by_cases h : qubit = target
    · subst qubit
      simp [maskedBit, Nat.testBit_shiftLeft]
    · by_cases hle : target ≤ qubit
      · have hbit : Nat.testBit 1 (qubit - target) = false := by
          cases he : Nat.testBit 1 (qubit - target)
          · rfl
          · have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp he
            omega
        simp [maskedBit, Nat.testBit_shiftLeft, h, hle, hbit]
      · simp [maskedBit, Nat.testBit_shiftLeft, h, hle]

private theorem packedXorAt_commutes_testBit {events : Nat → Nat} {frame : Nat} {mask : Nat}
    {event : Nat} (h : ∀ q, (events q).testBit event = frame.testBit q) (target q : Nat) :
    (packedXorAt events target mask q).testBit event =
      (frame ^^^ maskedBit (mask.testBit event) target).testBit q := by
  rw [Nat.testBit_xor, maskedBit_testBit]
  by_cases he : q = target
  · simp [packedXorAt, he, h]
  · simp [packedXorAt, he, h]

/-- Decoding a packed reset agrees with propagation of each represented fault column. -/
private theorem packedReset_represents {packed : PackedPauliFrame} {event : Nat}
    {frame : PauliFrame} (h : packed.represents event frame) (target : Nat) :
    (packedReset packed target).represents event (frame.reset target) := by
  intro q
  constructor
  · simpa only [packedReset, PauliFrame.reset, (h target).1] using
      packedXorAt_commutes_testBit (fun j => (h j).1) target q (mask := packed.xAt target)
  · simpa only [packedReset, PauliFrame.reset, (h target).2] using
      packedXorAt_commutes_testBit (fun j => (h j).2) target q (mask := packed.zAt target)

/-- Decoding a packed controlled-X agrees with propagation of every represented event. -/
private theorem packedCx_represents {packed : PackedPauliFrame} {event : Nat}
    {frame : PauliFrame} (h : packed.represents event frame) (pair : QubitPair) :
    (packedCx packed pair).represents event (frame.cx pair) := by
  intro q
  constructor
  · simpa only [packedCx, PauliFrame.cx, (h pair.first).1] using
      packedXorAt_commutes_testBit (fun j => (h j).1) pair.second q (mask := packed.xAt pair.first)
  · simpa only [packedCx, PauliFrame.cx, (h pair.second).2] using
      packedXorAt_commutes_testBit (fun j => (h j).2) pair.first q (mask := packed.zAt pair.second)

private def packedLookbackParity (record : List Nat) : List Nat → Option Nat
  | [] => some 0
  | 0 :: _ => none
  | (offset+1) :: rest => do
    let bits ← record[offset]?
    let remaining ← packedLookbackParity record rest
    pure (bits ^^^ remaining)

/-- The batched lookback calculation preserves failures and every event's parity. -/
theorem packedLookbackParity_testBit (record : List Nat) (lookbacks : List Nat) (event : Nat) :
    (packedLookbackParity record lookbacks).map (fun mask => mask.testBit event) =
      lookbackParity (record.map (fun mask => mask.testBit event)) lookbacks := by
  induction lookbacks with
  | nil => simp [packedLookbackParity, lookbackParity]
  | cons offset rest ih =>
    cases offset with
    | zero => rfl
    | succ offset =>
      simp only [packedLookbackParity, lookbackParity, List.getElem?_map]
      rw [← ih]
      cases packedLookbackParity record rest <;> cases record[offset]? <;>
        simp [Nat.testBit_xor]

private theorem packedResetFold_represents {packed : PackedPauliFrame} {event : Nat}
    {frame : PauliFrame} (h : packed.represents event frame) (targets : List Nat) :
    (targets.foldl packedReset packed).represents event (targets.foldl PauliFrame.reset frame) := by
  induction targets generalizing packed frame with
  | nil => exact h
  | cons target tail ih => exact ih (packedReset_represents h target)

private theorem packedCxFold_represents {packed : PackedPauliFrame} {event : Nat}
    {frame : PauliFrame} (h : packed.represents event frame) (pairs : List QubitPair) :
    (pairs.foldl packedCx packed).represents event (pairs.foldl PauliFrame.cx frame) := by
  induction pairs generalizing packed frame with
  | nil => exact h
  | cons pair tail ih => exact ih (packedCx_represents h pair)

private def packedMeasureFlip (packed : PackedPauliFrame) (basis : Basis) (qubit : Nat) : Nat :=
  match basis with
  | .z => packed.xAt qubit
  | .x => packed.zAt qubit

private def eventReadoutBit (fault : Option SourceOccurrence) (basis : Basis)
    (qubit group : Nat) : Bool :=
  match fault with
  | none => false
  | some occurrence => decide (occurrence.source.location.targetGroup = group ∧
      occurrence.effect = .readoutFlip basis qubit)

private def packedMeasurementFold (packed : PackedPauliFrame) (basis : Basis)
    (readout : Nat → Nat → Nat) (targets : List (Nat × Nat)) (record : List Nat) : List Nat :=
  targets.foldl (fun r (qubit, group) =>
    (packedMeasureFlip packed basis qubit ^^^ readout qubit group) :: r) record

private theorem packedMeasurementFold_testBit {packed : PackedPauliFrame} {event : Nat}
    {frame : PauliFrame} (hframe : packed.represents event frame) (basis : Basis)
    (fault : Option SourceOccurrence) (readout : Nat → Nat → Nat)
    (hreadout : ∀ q g, (readout q g).testBit event = eventReadoutBit fault basis q g)
    (targets : List (Nat × Nat)) (record : List Nat) :
    (packedMeasurementFold packed basis readout targets record).map
      (fun bits => bits.testBit event) =
      targets.foldl (fun r (qubit, group) =>
        (frame.measureFlip basis qubit ^^ eventReadoutBit fault basis qubit group) :: r)
        (record.map (fun bits => bits.testBit event)) := by
  induction targets generalizing record with
  | nil => rfl
  | cons target rest ih =>
    rcases target with ⟨qubit, group⟩
    have hmeasure : (packedMeasureFlip packed basis qubit).testBit event =
        frame.measureFlip basis qubit := by
      cases basis
      · exact (hframe qubit).2
      · exact (hframe qubit).1
    simp only [packedMeasurementFold, List.foldl_cons] at ih ⊢
    rw [ih, List.map_cons, Nat.testBit_xor, hmeasure, hreadout]

/-- The decoded packed measurement append is the shipped measurement-record operation. -/
private theorem packedMeasurementRecord_refines {packed : PackedPauliFrame} {event : Nat}
    {state : ForwardState} (hframe : packed.represents event state.frame) (basis : Basis)
    (fault : Option SourceOccurrence) (readout : Nat → Nat → Nat)
    (hreadout : ∀ q g, (readout q g).testBit event = eventReadoutBit fault basis q g)
    (targets : List Nat) (record : List Nat)
    (hrecord : record.map (fun bits => bits.testBit event) = state.newestFirst) :
    (packedMeasurementFold packed basis readout targets.zipIdx record).map
      (fun bits => bits.testBit event) = measurementRecord state basis targets fault := by
  rw [packedMeasurementFold_testBit hframe basis fault readout hreadout, hrecord]
  rfl

private def pauliXBit : Pauli → Bool
  | .x | .y => true
  | .identity | .z => false

private def pauliZBit : Pauli → Bool
  | .z | .y => true
  | .identity | .x => false

private theorem inject_testBit (frame : PauliFrame) (pauli : Pauli) (target qubit : Nat) :
    (frame.inject target pauli).x.testBit qubit =
        (frame.x.testBit qubit ^^ (if qubit = target then pauliXBit pauli else false)) ∧
      (frame.inject target pauli).z.testBit qubit =
        (frame.z.testBit qubit ^^ (if qubit = target then pauliZBit pauli else false)) := by
  have h : (1 <<< target).testBit qubit = if qubit = target then true else false :=
    maskedBit_testBit true target qubit
  cases pauli <;> by_cases heq : qubit = target <;>
    simp [PauliFrame.inject, pauliXBit, pauliZBit, Nat.testBit_xor, h, heq]

private def effectBit (component : Pauli → Bool) (qubit : Nat) : AtomicEffect → Bool
  | .pauli target error => if qubit = target then component error else false
  | .pauliPair pair first second =>
      (if qubit = pair.first then component first else false) ^^
      (if qubit = pair.second then component second else false)
  | .readoutFlip _ _ => false

private theorem injectEffect_testBit (frame : PauliFrame) (effect : AtomicEffect) (qubit : Nat) :
    (frame.injectEffect effect).x.testBit qubit =
        (frame.x.testBit qubit ^^ effectBit pauliXBit qubit effect) ∧
      (frame.injectEffect effect).z.testBit qubit =
        (frame.z.testBit qubit ^^ effectBit pauliZBit qubit effect) := by
  cases effect with
  | pauli target error => exact inject_testBit frame error target qubit
  | pauliPair pair first second =>
    have hfirst := inject_testBit frame first pair.first qubit
    have hsecond := inject_testBit (frame.inject pair.first first) second pair.second qubit
    constructor
    · rw [PauliFrame.injectEffect, hsecond.1, hfirst.1, Bool.xor_assoc]
      rfl
    · rw [PauliFrame.injectEffect, hsecond.2, hfirst.2, Bool.xor_assoc]
      rfl
  | readoutFlip basis target => simp [PauliFrame.injectEffect, effectBit]

private def packedInject (packed : PackedPauliFrame) (xToggle zToggle : Nat → Nat) : PackedPauliFrame :=
  ⟨fun q => packed.xAt q ^^^ xToggle q, fun q => packed.zAt q ^^^ zToggle q⟩

/-- Packed Pauli injection agrees on each fault column, including joint X/Z errors. -/
private theorem packedInject_represents {packed : PackedPauliFrame} {event : Nat}
    {frame : PauliFrame} (hframe : packed.represents event frame) (effect : AtomicEffect)
    (xToggle zToggle : Nat → Nat)
    (hx : ∀ q, (xToggle q).testBit event = effectBit pauliXBit q effect)
    (hz : ∀ q, (zToggle q).testBit event = effectBit pauliZBit q effect) :
    (packedInject packed xToggle zToggle).represents event (frame.injectEffect effect) := by
  intro q
  obtain ⟨hxq, hzq⟩ := injectEffect_testBit frame effect q
  simp only [packedInject, Nat.testBit_xor, (hframe q).1, (hframe q).2, hx, hz]
  exact ⟨hxq.symm, hzq.symm⟩

private def actualFaultEffect (fault : Option SourceOccurrence) : AtomicEffect :=
  (fault.map SourceOccurrence.effect).getD (.pauli 0 .identity)

private structure PackedEventMasks where
  xToggle : Nat → Nat
  zToggle : Nat → Nat
  readout : Basis → Nat → Nat → Nat

private def PackedEventMasks.represents (masks : PackedEventMasks) (event : Nat)
    (fault : Option SourceOccurrence) : Prop :=
  (∀ q, (masks.xToggle q).testBit event = effectBit pauliXBit q (actualFaultEffect fault)) ∧
  (∀ q, (masks.zToggle q).testBit event = effectBit pauliZBit q (actualFaultEffect fault)) ∧
  ∀ basis q group, (masks.readout basis q group).testBit event = eventReadoutBit fault basis q group

private structure PackedForwardState where
  frame : PackedPauliFrame
  newestFirst : List Nat
  detectorCount : Nat
  detectorsAt : Nat → Nat
  observablesAt : Nat → Nat

private def PackedForwardState.represents (packed : PackedForwardState) (event : Nat)
    (state : ForwardState) : Prop :=
  packed.frame.represents event state.frame ∧
  packed.newestFirst.map (fun bits => bits.testBit event) = state.newestFirst ∧
  packed.detectorCount = state.detectorCount ∧
  (∀ k, (packed.detectorsAt k).testBit event = state.signature.detectors.testBit k) ∧
  ∀ k, (packed.observablesAt k).testBit event = state.signature.observables.testBit k

private def packedForwardStep (packed : PackedForwardState) (instruction : ExpandedInstruction)
    (masks : PackedEventMasks) : Option PackedForwardState :=
  match instruction with
  | .tick => some packed
  | .reset _ targets => some {packed with frame := targets.foldl packedReset packed.frame}
  | .cx pairs => some {packed with frame := pairs.foldl packedCx packed.frame}
  | .measure basis _ targets =>
    let history := packedMeasurementFold packed.frame basis (masks.readout basis)
      targets.zipIdx packed.newestFirst
    some {packed with newestFirst := history}
  | .xError _ | .zError _ | .depolarizeOne _ | .depolarizeTwo _ =>
    some {packed with frame := packedInject packed.frame masks.xToggle masks.zToggle}
  | .detector lookbacks => do
    let bits ← packedLookbackParity packed.newestFirst lookbacks
    pure {packed with
      detectorCount := packed.detectorCount + 1
      detectorsAt := packedXorAt packed.detectorsAt packed.detectorCount bits}
  | .observableInclude index lookbacks => do
    let bits ← packedLookbackParity packed.newestFirst lookbacks
    pure {packed with observablesAt := packedXorAt packed.observablesAt index bits}

private def correspondingSteps (event : Nat) : Option PackedForwardState → Option ForwardState → Prop
  | none, none => True
  | some packed, some state => packed.represents event state
  | _, _ => False

private theorem packedNoise_refines {packed : PackedPauliFrame} {event : Nat}
    {frame : PauliFrame} {masks : PackedEventMasks} {fault : Option SourceOccurrence}
    (hp : packed.represents event frame) (hm : masks.represents event fault) :
    (packedInject packed masks.xToggle masks.zToggle).represents event
      (match fault with | none => frame | some occurrence => frame.injectEffect occurrence.effect) := by
  have h := packedInject_represents hp (actualFaultEffect fault) masks.xToggle masks.zToggle hm.1 hm.2.1
  cases fault <;> exact h

/-- Each packed step agrees with the original single-fault forward step for every event. -/
private theorem packedForwardStep_refines {packed : PackedForwardState} {state : ForwardState}
    {event : Nat} {masks : PackedEventMasks} {fault : Option SourceOccurrence}
    (hp : packed.represents event state) (hm : masks.represents event fault)
    (instruction : ExpandedInstruction) :
    correspondingSteps event (packedForwardStep packed instruction masks)
      (forwardStep state instruction fault) := by
  obtain ⟨hframe, hrec, hcount, hdetectors, hobservables⟩ := hp
  cases instruction with
  | tick => exact ⟨hframe, hrec, hcount, hdetectors, hobservables⟩
  | reset _ targets =>
    exact ⟨packedResetFold_represents hframe targets, hrec, hcount, hdetectors, hobservables⟩
  | cx pairs =>
    exact ⟨packedCxFold_represents hframe pairs, hrec, hcount, hdetectors, hobservables⟩
  | measure basis _ targets =>
    exact ⟨hframe, packedMeasurementRecord_refines hframe basis fault (masks.readout basis)
      (hm.2.2 basis) targets packed.newestFirst hrec, hcount, hdetectors, hobservables⟩
  | xError _ | zError _ | depolarizeOne _ | depolarizeTwo _ =>
    have hn := packedNoise_refines hframe hm
    cases fault <;> exact ⟨hn, hrec, hcount, hdetectors, hobservables⟩
  | detector lookbacks =>
    have hpar := packedLookbackParity_testBit packed.newestFirst lookbacks event
    rw [hrec] at hpar
    cases hpacked : packedLookbackParity packed.newestFirst lookbacks with
    | none => simp [packedForwardStep, forwardStep, hpacked, ← hpar, correspondingSteps]
    | some bits =>
      simp only [hpacked, Option.map_some] at hpar
      simp only [packedForwardStep, forwardStep, hpacked, ← hpar, Option.pure_def, correspondingSteps, PackedForwardState.represents]
      refine ⟨hframe, hrec, by rw [hcount], ?_, hobservables⟩
      rw [← hcount]
      exact fun k => packedXorAt_commutes_testBit (mask := bits) hdetectors packed.detectorCount k
  | observableInclude index lookbacks =>
    have hpar := packedLookbackParity_testBit packed.newestFirst lookbacks event
    rw [hrec] at hpar
    cases hpacked : packedLookbackParity packed.newestFirst lookbacks with
    | none => simp [packedForwardStep, forwardStep, hpacked, ← hpar, correspondingSteps]
    | some bits =>
      simp only [hpacked, Option.map_some] at hpar
      simp only [packedForwardStep, forwardStep, hpacked, ← hpar, Option.pure_def, correspondingSteps, PackedForwardState.represents]
      exact ⟨hframe, hrec, hcount, hdetectors, fun k =>
        packedXorAt_commutes_testBit (mask := bits) hobservables index k⟩

private def packedInitialState : PackedForwardState :=
  ⟨⟨fun _ => 0, fun _ => 0⟩, [], 0, fun _ => 0, fun _ => 0⟩

private theorem packedInitialState_represents (event : Nat) :
    packedInitialState.represents event ({} : ForwardState) := by
  refine ⟨fun q => ?_, rfl, rfl, fun k => ?_, fun k => ?_⟩ <;>
    simp [packedInitialState]

private def packedIndexedFold (schedule : List (ExpandedInstruction × Nat))
    (masksAt : Nat → PackedEventMasks) (packed : PackedForwardState) : Option PackedForwardState :=
  schedule.foldlM (fun state (instruction, index) =>
    packedForwardStep state instruction (masksAt index)) packed

private def singleIndexedFold (schedule : List (ExpandedInstruction × Nat))
    (faultAt : Nat → Option SourceOccurrence) (state : ForwardState) : Option ForwardState :=
  schedule.foldlM (fun accum (instruction, index) =>
    forwardStep accum instruction (faultAt index)) state

private def selectedFault (fault : SourceOccurrence) (index : Nat) : Option SourceOccurrence :=
  if index = fault.source.location.instruction then some fault else none

/-- Composing packed steps preserves the original replay, including invalid lookback failure. -/
private theorem packedIndexedFold_refines {event : Nat}
    (schedule : List (ExpandedInstruction × Nat)) (masksAt : Nat → PackedEventMasks)
    (faultAt : Nat → Option SourceOccurrence)
    (hm : ∀ i, (masksAt i).represents event (faultAt i))
    {packed : PackedForwardState} {state : ForwardState} (hp : packed.represents event state) :
    correspondingSteps event (packedIndexedFold schedule masksAt packed)
      (singleIndexedFold schedule faultAt state) := by
  induction schedule generalizing packed state with
  | nil => exact hp
  | cons step rest ih =>
    obtain ⟨instruction, index⟩ := step
    have hone := packedForwardStep_refines hp (hm index) instruction
    cases hpacked : packedForwardStep packed instruction (masksAt index) <;>
      cases hsingle : forwardStep state instruction (faultAt index) <;>
      rw [hpacked, hsingle] at hone
    · simp [packedIndexedFold, singleIndexedFold, hpacked, hsingle, correspondingSteps]
    · exact False.elim hone
    · exact False.elim hone
    · simpa [packedIndexedFold, singleIndexedFold, hpacked, hsingle] using ih hone

private theorem packedReplay_refines {event : Nat} (schedule : List ExpandedInstruction)
    (masksAt : Nat → PackedEventMasks) (fault : SourceOccurrence)
    (admitted : matchesSourceOccurrence schedule fault = true)
    (hm : ∀ i, (masksAt i).represents event (selectedFault fault i)) :
    correspondingSteps event (packedIndexedFold schedule.zipIdx masksAt packedInitialState)
      (runSingleFault schedule fault) := by
  rw [runSingleFault, if_pos admitted]
  exact packedIndexedFold_refines schedule.zipIdx masksAt (selectedFault fault) hm
    (packedInitialState_represents event)

local instance {α β : Type*} [Ord α] [Ord β] : Ord (α × β) := lexOrd

set_option backward.isDefEq.respectTransparency false in
local instance {α β : Type*} [Ord α] [Ord β] [Std.TransOrd α] [Std.TransOrd β] :
    Std.TransOrd (α × β) :=
  inferInstanceAs (Std.TransCmp (compareLex _ _))

private theorem maskKey_compare_eq {α β : Type*} [Ord α] [Ord β]
    [Std.LawfulEqCmp (compare : α → α → Ordering)]
    [Std.LawfulEqCmp (compare : β → β → Ordering)]
    (a b : α × β) : compare a b = .eq ↔ a = b := by
  cases a
  cases b
  simp [compare, compareLex, compareOn, Ordering.then_eq_eq,
    Std.LawfulEqCmp.compare_eq_iff_eq]

local instance {α β : Type*} [Ord α] [Ord β]
    [Std.LawfulEqCmp (compare : α → α → Ordering)]
    [Std.LawfulEqCmp (compare : β → β → Ordering)] :
    Std.LawfulEqCmp (compare : α × β → α × β → Ordering) where
  eq_of_compare h := (maskKey_compare_eq _ _).mp h

private abbrev MaskCoordinate := Nat × Nat × Nat
private abbrev MaskTable := Std.TreeMap (Nat × MaskCoordinate) Nat

private def xCoordinate (q : Nat) : MaskCoordinate := (0, q, 0)
private def zCoordinate (q : Nat) : MaskCoordinate := (1, q, 0)

private def readoutCoordinate (basis : Basis) (q group : Nat) : MaskCoordinate :=
  match basis with
  | .x => (2, q, group)
  | .z => (3, q, group)

private def toggleMaskColumn (table : MaskTable) (instruction : Nat)
    (coord : MaskCoordinate) (event : Nat) (toggle : Bool) : MaskTable :=
  if toggle then
    let key := (instruction, coord)
    table.insert key (table.getD key 0 ^^^ maskedBit true event)
  else table

private theorem toggleMaskColumn_testBit
    (table : MaskTable) (instruction : Nat) (coord : MaskCoordinate)
    (index : Nat) (query : MaskCoordinate) (event column : Nat) (toggle : Bool) :
    ((toggleMaskColumn table instruction coord event toggle).getD (index, query) 0).testBit column =
      ((table.getD (index, query) 0).testBit column ^^
        (if index = instruction ∧ query = coord ∧ column = event then toggle else false)) := by
  cases toggle with
  | false => simp [toggleMaskColumn]
  | true =>
    rw [toggleMaskColumn]
    simp only [if_true, Std.TreeMap.getD_insert, maskKey_compare_eq, Prod.mk.injEq]
    by_cases hi : index = instruction <;> by_cases hq : query = coord <;>
      by_cases hcol : column = event <;>
        simp_all [eq_comm, Nat.testBit_xor, maskedBit_testBit]

private def addPauliColumns (table : MaskTable) (instruction event q : Nat)
    (pauli : Pauli) : MaskTable :=
  let withX := toggleMaskColumn table instruction (xCoordinate q) event (pauliXBit pauli)
  toggleMaskColumn withX instruction (zCoordinate q) event (pauliZBit pauli)

private def addOccurrenceColumn (table : MaskTable) (event : Nat) (fault : SourceOccurrence) :
    MaskTable :=
  let location := fault.source.location
  match fault.effect with
  | .pauli target error => addPauliColumns table location.instruction event target error
  | .pauliPair pair first second =>
      let afterFirst := addPauliColumns table location.instruction event pair.first first
      addPauliColumns afterFirst location.instruction event pair.second second
  | .readoutFlip basis target =>
      toggleMaskColumn table location.instruction
        (readoutCoordinate basis target location.targetGroup) event true

private def occurrenceColumnBit (fault : SourceOccurrence) (index : Nat)
    (coord : MaskCoordinate) : Bool :=
  if index ≠ fault.source.location.instruction then false
  else match coord with
  | (0, q, 0) => effectBit pauliXBit q fault.effect
  | (1, q, 0) => effectBit pauliZBit q fault.effect
  | (2, q, group) => eventReadoutBit (some fault) .x q group
  | (3, q, group) => eventReadoutBit (some fault) .z q group
  | _ => false

private def maskColumnValue (fault : SourceOccurrence) (index : Nat)
    (coord : MaskCoordinate) (event column : Nat) : Bool :=
  if column = event then occurrenceColumnBit fault index coord else false

private theorem addOccurrenceColumn_testBit (table : MaskTable) (event column : Nat)
    (fault : SourceOccurrence) (index : Nat) (query : MaskCoordinate) :
    ((addOccurrenceColumn table event fault).getD (index, query) 0).testBit column =
      ((table.getD (index, query) 0).testBit column ^^ maskColumnValue fault index query event column) := by
  obtain ⟨tag, q, group⟩ := query
  obtain ⟨source, effect⟩ := fault
  have tagCases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ ∃ rest, tag = rest + 4 := by
    by_cases h : 4 ≤ tag
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨tag - 4, by omega⟩)))
    · omega
  rcases tagCases with rfl | rfl | rfl | rfl | ⟨rest, rfl⟩
  all_goals
    by_cases hi : index = source.location.instruction <;>
      by_cases he : column = event <;> cases group <;>
      rcases effect with ⟨target, pauli⟩ | ⟨pair, first, second⟩ | ⟨basis, target⟩
    all_goals try cases basis
    all_goals
      simp [addOccurrenceColumn, addPauliColumns, toggleMaskColumn_testBit, xCoordinate,
        zCoordinate, readoutCoordinate, maskColumnValue, occurrenceColumnBit, effectBit,
        eventReadoutBit, Bool.and_comm, hi, he, eq_comm]

private def addSourceColumns : List SourceOccurrence → Nat → MaskTable → MaskTable
  | [], _, table => table
  | fault :: rest, start, table =>
    addSourceColumns rest (start + 1) (addOccurrenceColumn table start fault)

private def sourceColumnBit (faults : List SourceOccurrence) (start column index : Nat)
    (coord : MaskCoordinate) : Bool :=
  if start ≤ column then
    (faults[column - start]?.map (fun fault => occurrenceColumnBit fault index coord)).getD false
  else false

private theorem addSourceColumns_testBit (faults : List SourceOccurrence) (start column index : Nat)
    (coord : MaskCoordinate) (table : MaskTable) :
    ((addSourceColumns faults start table).getD (index, coord) 0).testBit column =
      ((table.getD (index, coord) 0).testBit column ^^ sourceColumnBit faults start column index coord) := by
  induction faults generalizing start table with
  | nil => simp [addSourceColumns, sourceColumnBit]
  | cons fault rest ih =>
    simp only [addSourceColumns, ih, addOccurrenceColumn_testBit, maskColumnValue, Bool.xor_assoc]
    by_cases hbefore : column < start
    · have hcurrent : ¬start ≤ column := by omega
      have htail : ¬start + 1 ≤ column := by omega
      have hne : column ≠ start := by omega
      simp [sourceColumnBit, hcurrent, htail, hne]
    · by_cases hsame : column = start
      · subst column
        have htail : ¬start + 1 ≤ start := by omega
        simp [sourceColumnBit, htail]
      · have hcurrent : start ≤ column := by omega
        have htail : start + 1 ≤ column := by omega
        have hindex : column - start = (column - (start + 1)) + 1 := by omega
        simp [sourceColumnBit, hcurrent, htail, hindex, hsame]

private def masksAtInstruction (table : MaskTable) (index : Nat) : PackedEventMasks :=
  ⟨fun q => table.getD (index, xCoordinate q) 0,
    fun q => table.getD (index, zCoordinate q) 0,
    fun basis q group => table.getD (index, readoutCoordinate basis q group) 0⟩

private theorem sourceMasks_refine {faults : List SourceOccurrence}
    {event : Nat} {fault : SourceOccurrence} (hfault : faults[event]? = some fault) (index : Nat) :
    (masksAtInstruction (addSourceColumns faults 0 ∅) index).represents event
      (selectedFault fault index) := by
  have hcolumn (coord : MaskCoordinate) :
      ((addSourceColumns faults 0 ∅).getD (index, coord) 0).testBit event =
        occurrenceColumnBit fault index coord := by
    rw [addSourceColumns_testBit]
    simp [sourceColumnBit, hfault]
  have hx (q : Nat) := hcolumn (xCoordinate q)
  have hz (q : Nat) := hcolumn (zCoordinate q)
  have hr (basis : Basis) (q group : Nat) := hcolumn (readoutCoordinate basis q group)
  unfold PackedEventMasks.represents masksAtInstruction
  dsimp
  by_cases hi : index = fault.source.location.instruction
  · refine ⟨fun q => ?_, fun q => ?_, fun basis q group => ?_⟩
    · simpa [selectedFault, actualFaultEffect, hi, occurrenceColumnBit, xCoordinate] using hx q
    · simpa [selectedFault, actualFaultEffect, hi, occurrenceColumnBit, zCoordinate] using hz q
    · cases basis with
      | x => simpa [selectedFault, hi, occurrenceColumnBit, readoutCoordinate] using hr .x q group
      | z => simpa [selectedFault, hi, occurrenceColumnBit, readoutCoordinate] using hr .z q group
  · refine ⟨fun q => ?_, fun q => ?_, fun basis q group => ?_⟩
    · simpa [selectedFault, actualFaultEffect, hi, occurrenceColumnBit, effectBit, pauliXBit] using hx q
    · simpa [selectedFault, actualFaultEffect, hi, occurrenceColumnBit, effectBit, pauliZBit] using hz q
    · simpa [selectedFault, hi, occurrenceColumnBit, eventReadoutBit] using hr basis q group

private def packedReplay (schedule : List ExpandedInstruction) : Option PackedForwardState :=
  let table := addSourceColumns (sourceOccurrences schedule) 0 ∅
  packedIndexedFold schedule.zipIdx (masksAtInstruction table) packedInitialState

/-- The masks built from the complete original occurrence list decode to the same step
and schedule semantics for every addressed fault. -/
private theorem packedReplay_source_refines {schedule : List ExpandedInstruction}
    {event : Nat} {fault : SourceOccurrence}
    (hfault : (sourceOccurrences schedule)[event]? = some fault) :
    correspondingSteps event (packedReplay schedule) (runSingleFault schedule fault) := by
  have hmem : fault ∈ sourceOccurrences schedule :=
    List.mem_of_getElem (List.getElem?_eq_some_iff.mp hfault).choose_spec
  exact packedReplay_refines schedule _ fault (matchesSourceOccurrence_iff.mpr hmem)
    (sourceMasks_refine hfault)

private def extractColumn (columns : Array Nat) (event : Nat) : Nat :=
  columns.foldr (fun bits result => (result <<< 1) + (bits.testBit event).toNat) 0

private theorem listColumn_testBit (columns : List Nat) (event index : Nat) :
    (columns.foldr (fun bits result => (result <<< 1) + (bits.testBit event).toNat) 0).testBit index =
      (columns[index]?.map (fun bits => bits.testBit event)).getD false := by
  induction columns generalizing index with
  | nil => simp
  | cons bits tail ih =>
    let bit := bits.testBit event
    let rest := tail.foldr (fun bits result => (result <<< 1) + (bits.testBit event).toNat) 0
    have hbound : bit.toNat < 2 ^ 1 := by cases bit <;> decide
    have hbit : bit.toNat.testBit 0 = bit := by cases bit <;> decide
    have h := Nat.testBit_two_pow_mul_add rest hbound index
    have hshift : rest <<< 1 = 2 ^ 1 * rest := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm]
    change ((rest <<< 1) + bit.toNat).testBit index = _
    rw [hshift, h]
    cases index with
    | zero => simpa using hbit
    | succ index => simpa using ih index

private theorem extractColumn_of_width_testBit (width : Nat) (mask : Nat → Nat)
    (event index : Nat) :
    (extractColumn ((List.range width).toArray.map mask) event).testBit index =
      if index < width then (mask index).testBit event else false := by
  rw [extractColumn, ← Array.foldr_toList, listColumn_testBit]
  by_cases h : index < width <;> simp [h]

private def observableAddress : ExpandedInstruction → Option Nat
  | .observableInclude index _ => some index
  | _ => none

private def observableIndices (schedule : List ExpandedInstruction) : List Nat :=
  schedule.filterMap observableAddress

private def observableAddressCovered (indices : List Nat) : ExpandedInstruction → Prop
  | .observableInclude index _ => index ∈ indices
  | _ => True

private theorem scheduleObservableIndices_cover {schedule : List ExpandedInstruction}
    {instruction : ExpandedInstruction} (h : instruction ∈ schedule) :
    observableAddressCovered (observableIndices schedule) instruction := by
  cases instruction <;> simp [observableAddressCovered]
  exact List.mem_filterMap.mpr ⟨_, h, rfl⟩

private def inSignatureWidth (state : ForwardState) (indices : List Nat) : Prop :=
  (∀ k, state.detectorCount ≤ k → state.signature.detectors.testBit k = false) ∧
  ∀ k, k ∉ indices → state.signature.observables.testBit k = false

private theorem forwardStep_preserves_width {state next : ForwardState}
    {instruction : ExpandedInstruction} {fault : Option SourceOccurrence} {indices : List Nat}
    (hstate : inSignatureWidth state indices)
    (hindex : observableAddressCovered indices instruction)
    (hstep : forwardStep state instruction fault = some next) : inSignatureWidth next indices := by
  cases instruction with
  | tick | reset _ _ | cx _ | measure _ _ _ =>
    simp only [forwardStep, Option.some.injEq] at hstep
    subst next
    exact hstate
  | xError _ | zError _ | depolarizeOne _ | depolarizeTwo _ =>
    cases fault <;> simp only [forwardStep, Option.some.injEq] at hstep <;>
      (subst next; exact hstate)
  | detector lookbacks =>
    cases hpar : lookbackParity state.newestFirst lookbacks with
    | none => simp [forwardStep, hpar] at hstep
    | some bit =>
      simp [forwardStep, hpar] at hstep
      subst next
      refine ⟨fun k hk => ?_, hstate.2⟩
      change state.detectorCount + 1 ≤ k at hk
      have hne : k ≠ state.detectorCount := by omega
      simp [Nat.testBit_xor, maskedBit_testBit, hne, hstate.1 k (by omega)]
  | observableInclude index lookbacks =>
    cases hpar : lookbackParity state.newestFirst lookbacks with
    | none => simp [forwardStep, hpar] at hstep
    | some bit =>
      simp [forwardStep, hpar] at hstep
      subst next
      change index ∈ indices at hindex
      refine ⟨hstate.1, fun k hk => ?_⟩
      have hne : k ≠ index := fun he => hk (he ▸ hindex)
      simp [Nat.testBit_xor, maskedBit_testBit, hne, hstate.2 k hk]

private theorem singleIndexedFold_preserves_width {indices : List Nat}
    (schedule : List (ExpandedInstruction × Nat)) (faultAt : Nat → Option SourceOccurrence)
    (hwidth : ∀ entry ∈ schedule, observableAddressCovered indices entry.1)
    {state next : ForwardState} (hstate : inSignatureWidth state indices)
    (hfold : singleIndexedFold schedule faultAt state = some next) :
    inSignatureWidth next indices := by
  induction schedule generalizing state with
  | nil =>
    simp [singleIndexedFold] at hfold
    subst next
    exact hstate
  | cons entry rest ih =>
    obtain ⟨instruction, index⟩ := entry
    cases hstep : forwardStep state instruction (faultAt index) with
    | none => simp [singleIndexedFold, hstep] at hfold
    | some nextState =>
      have hentry := hwidth (instruction, index) (by simp)
      have hnext := forwardStep_preserves_width hstate hentry hstep
      exact ih (fun pair hp => hwidth pair (List.mem_cons_of_mem _ hp)) hnext
        (by simpa [singleIndexedFold, hstep] using hfold)

private theorem runSingleFault_preserves_width {schedule : List ExpandedInstruction}
    {fault : SourceOccurrence} {state : ForwardState} {indices : List Nat}
    (hw : ∀ instruction ∈ schedule, observableAddressCovered indices instruction)
    (hstate : runSingleFault schedule fault = some state) :
    inSignatureWidth state indices := by
  unfold runSingleFault at hstate
  split at hstate
  · exact singleIndexedFold_preserves_width schedule.zipIdx (selectedFault fault)
      (fun entry hm => hw entry.1 (by
        have ⟨_, hi, he⟩ := List.mem_zipIdx hm
        exact List.mem_of_getElem he.symm))
      ⟨fun k _ => by simp, fun k _ => by simp⟩ hstate
  · simp at hstate

private def extractSparseColumn (columns : List (Nat × Nat)) (event : Nat) : Nat :=
  columns.foldr (fun (index, bits) result =>
    result ||| maskedBit (bits.testBit event) index) 0

private theorem sparseColumn_testBit (indices : List Nat) (mask : Nat → Nat) (event index : Nat) :
    (extractSparseColumn (indices.map (fun i => (i, mask i))) event).testBit index =
      if index ∈ indices then (mask index).testBit event else false := by
  induction indices with
  | nil => simp [extractSparseColumn]
  | cons head tail ih =>
    simp only [extractSparseColumn, List.map_cons, List.foldr_cons, Nat.testBit_or, maskedBit_testBit]
    change ((extractSparseColumn (tail.map fun i => (i, mask i)) event).testBit index ||
      (if index = head then (mask head).testBit event else false)) = _
    rw [ih]
    by_cases he : index = head
    · subst head
      by_cases hm : index ∈ tail <;> simp [hm]
    · simp [List.mem_cons, he]

/-- Compute every source occurrence's signature in source enumeration order with one packed
forward replay. Observable addresses are read directly from the normalized program. -/
def packedSourceSignatures (schedule : List ExpandedInstruction) : Option (List Signature) := do
  let state ← packedReplay schedule
  let detectors := (List.range state.detectorCount).toArray.map state.detectorsAt
  let observables := (observableIndices schedule).map fun i => (i, state.observablesAt i)
  pure ((List.range (sourceOccurrences schedule).length).map fun event =>
    ⟨extractColumn detectors event, extractSparseColumn observables event⟩)

private theorem decodePackedSignature_eq {packed : PackedForwardState} {state : ForwardState}
    {event : Nat} {indices : List Nat} (hpacked : packed.represents event state)
    (hwidth : inSignatureWidth state indices) :
    (⟨extractColumn ((List.range packed.detectorCount).toArray.map packed.detectorsAt) event,
      extractSparseColumn (indices.map (fun i => (i, packed.observablesAt i))) event⟩ : Signature) =
      state.signature := by
  obtain ⟨_, _, hcount, hdetectors, hobservables⟩ := hpacked
  have hd : extractColumn ((List.range packed.detectorCount).toArray.map packed.detectorsAt) event =
      state.signature.detectors := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [extractColumn_of_width_testBit, hcount]
    by_cases hk : k < state.detectorCount
    · simpa [hk] using hdetectors k
    · simp [hk, hwidth.1 k (Nat.le_of_not_gt hk)]
  have ho : extractSparseColumn (indices.map (fun i => (i, packed.observablesAt i))) event =
      state.signature.observables := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [sparseColumn_testBit]
    by_cases hk : k ∈ indices
    · simpa [hk] using hobservables k
    · simp [hk, hwidth.2 k hk]
  rw [hd, ho]

/-- Each address in the batched signature output agrees with replay of that exact
source occurrence, preserving source order and replay failure. -/
theorem packedSourceSignatures_getElem?_eq_forwardSignature {schedule : List ExpandedInstruction}
    {event : Nat} {fault : SourceOccurrence}
    (hfault : (sourceOccurrences schedule)[event]? = some fault) :
    (packedSourceSignatures schedule).bind (fun signatures => signatures[event]?) =
      forwardSignature schedule fault := by
  have hpoint := packedReplay_source_refines hfault
  cases hpack : packedReplay schedule <;> cases hsingle : runSingleFault schedule fault <;>
    rw [hpack, hsingle] at hpoint
  · simp [packedSourceSignatures, forwardSignature, hpack, hsingle]
  · exact False.elim hpoint
  · exact False.elim hpoint
  · have hbound := runSingleFault_preserves_width
      (fun _ hin => scheduleObservableIndices_cover hin) hsingle
    have hsignature := decodePackedSignature_eq hpoint hbound
    have hevent := (List.getElem?_eq_some_iff.mp hfault).choose
    have hre := List.getElem?_range hevent
    simpa [packedSourceSignatures, forwardSignature, hpack, hsingle, hre] using hsignature

def packedSourceInventory (schedule : List ExpandedInstruction) : Option (List SourceRow) :=
  (packedSourceSignatures schedule).map (List.zipWith SourceRow.mk (sourceOccurrences schedule))

theorem packedSourceInventory_getElem?_eq_forwardSignature {schedule : List ExpandedInstruction}
    {event : Nat} {fault : SourceOccurrence}
    (hfault : (sourceOccurrences schedule)[event]? = some fault) :
    (packedSourceInventory schedule).bind (fun rows => rows[event]?) =
      (forwardSignature schedule fault).map (SourceRow.mk fault) := by
  have h := packedSourceSignatures_getElem?_eq_forwardSignature hfault
  cases hs : packedSourceSignatures schedule with
  | none =>
    simp [hs] at h
    simp [packedSourceInventory, hs, ← h]
  | some signatures =>
    simp [hs] at h
    rw [← h]
    simp [packedSourceInventory, hs, List.getElem?_zipWith', hfault]

theorem mem_packedSourceInventory_iff {schedule : List ExpandedInstruction} {rows : List SourceRow}
    {row : SourceRow} (hrows : packedSourceInventory schedule = some rows) :
    row ∈ rows ↔ row.occurrence ∈ sourceOccurrences schedule ∧
      forwardSignature schedule row.occurrence = some row.signature := by
  constructor
  · intro hrow
    obtain ⟨event, hevent⟩ := List.getElem?_of_mem hrow
    cases hsource : (sourceOccurrences schedule)[event]? with
    | none =>
      cases hs : packedSourceSignatures schedule with
      | none => simp [packedSourceInventory, hs] at hrows
      | some signatures =>
        have hr : List.zipWith SourceRow.mk (sourceOccurrences schedule) signatures = rows := by
          simpa [packedSourceInventory, hs] using hrows
        rw [← hr, List.getElem?_zipWith, hsource] at hevent
        simp at hevent
    | some fault =>
      have h := packedSourceInventory_getElem?_eq_forwardSignature hsource
      simp [hrows, hevent] at h
      cases hsig : forwardSignature schedule fault with
      | none => simp [hsig] at h
      | some sig =>
        simp [hsig] at h
        subst row
        exact ⟨List.mem_of_getElem (List.getElem?_eq_some_iff.mp hsource).choose_spec, hsig⟩
  · rintro ⟨hmem, hsig⟩
    obtain ⟨event, hevent⟩ := List.getElem?_of_mem hmem
    have h := packedSourceInventory_getElem?_eq_forwardSignature hevent
    simp [hrows, hsig] at h
    cases row
    exact List.mem_of_getElem (List.getElem?_eq_some_iff.mp h).choose_spec

namespace Calibration

/-- Joint faults use the original source order and preserve CX ordering. -/
theorem packed_joint_fault_control :
    ((packedSourceInventory (cxSchedule [pair01, pair12])).bind fun rows => rows[5]?) =
      some ⟨jointFault, ⟨6, 1⟩⟩ ∧
    ((packedSourceInventory (cxSchedule [pair12, pair01])).bind fun rows => rows[5]?) =
      some ⟨jointFault, ⟨2, 1⟩⟩ := by
  decide +kernel

/-- Repeated readout targets remain distinct, and repeated observable includes cancel. -/
theorem packed_readout_control :
    ((packedSourceInventory readoutForwardSchedule).bind fun rows => rows[1]?) =
      some ⟨readoutFault, ⟨2, 2⟩⟩ := by
  decide +kernel

/-- The source replay refuses both zero and out-of-range measurement lookbacks. -/
theorem packed_invalid_record_control :
    packedSourceInventory [.tick, noisyMeasure, .detector [0]] = none ∧
    packedSourceInventory [.tick, noisyMeasure, .observableInclude 1000 [3]] = none := by
  decide

end Calibration

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
