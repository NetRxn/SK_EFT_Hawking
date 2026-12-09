import SKEFTHawking.FaultTolerance.CircuitFaultForward

/-!
# Raw text normalization for the circuit-distance Stim subset

Each nonblank line has one instruction or repeat delimiter. A `#` starts a line
comment. The accepted instructions are R, RX, CX, M, MX, TICK, DETECTOR,
OBSERVABLE_INCLUDE, X_ERROR, Z_ERROR, DEPOLARIZE1 and DEPOLARIZE2. Noise
channels require the literal `(0.001)`, and M/MX accept it for noisy readout
or take no argument for noiseless readout. DETECTOR may attach a nonempty,
comma-separated list of unsigned decimal coordinates in parentheses. Each
coordinate has at most 63 digits, the Stim 1.16 numeric token limit. Whitespace
may surround the coordinates and must separate the closing parenthesis from
the targets. The normalized detector retains its ordered record lookbacks.
Qubit indices are unsigned decimal integers from 0 through 16,777,215, the
24-bit target limit. Record targets have the form `rec[-n]` with a positive
decimal n beginning with a nonzero digit, at most 16,777,215 and within the
previously recorded measurements. The frozen observable subset admits unsigned
decimal indices 0 through 9. REPEAT accepts counts from 1 to 1000 and expands
its balanced block in place.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

inductive StimSubsetProblem
  | unsupportedInstruction (head : String)
  | invalidArgument (head : String)
  | missingTargets
  | extraTargets (head : String)
  | invalidQubit (token : String)
  | qubitExceedsTargetEncoding (qubit : Nat)
  | incompletePair
  | repeatedPairTarget (qubit : Nat)
  | invalidLookback (token : String)
  | lookbackExceedsTargetEncoding (lookback : Nat)
  | outOfRangeLookback (lookback recordCount : Nat)
  | observableOutsideSubset (index : Nat)
  | invalidRepeat
  | unexpectedClose
  | unclosedRepeat
  deriving DecidableEq, Repr

structure StimSubsetError where
  line : Nat
  problem : StimSubsetProblem
  deriving DecidableEq, Repr

private def decimal (digits : List Char) : Option Nat :=
  if digits.isEmpty then none else
    digits.foldlM (fun n digit =>
      if digit.isDigit then some (n * 10 + (digit.toNat - '0'.toNat)) else none) 0

private def enclosedDigits (opening : String) (closing : Char) (token : List Char) :
    Option (List Char) :=
  let start := opening.toList
  if !start.isPrefixOf token then none else
    match (token.drop start.length).reverse with
    | last :: digits => if last == closing then some digits.reverse else none
    | [] => none

private def parseNonemptyTargets {α : Type} (parse : List Char → Except StimSubsetProblem α)
    (tokens : List (List Char)) : Except StimSubsetProblem (List α) :=
  if tokens.isEmpty then .error .missingTargets else tokens.mapM parse

private def maxEncodedTarget : Nat := 16777215

private def parseQubits : List (List Char) → Except StimSubsetProblem (List Nat) :=
  parseNonemptyTargets fun token =>
    match decimal token with
    | some n => if n ≤ maxEncodedTarget then .ok n else .error (.qubitExceedsTargetEncoding n)
    | none => .error (.invalidQubit (String.ofList token))

private def parsePairs : List Nat → Except StimSubsetProblem (List QubitPair)
  | [] => .ok []
  | [_] => .error .incompletePair
  | first :: second :: rest =>
    if h : first ≠ second then do
      let pairs ← parsePairs rest
      pure (⟨first, second, h⟩ :: pairs)
    else .error (.repeatedPairTarget first)

private def parseLookbacks : List (List Char) → Except StimSubsetProblem (List Nat) :=
  parseNonemptyTargets fun token =>
    let number := (enclosedDigits "rec[-" ']' token).bind fun digits =>
      if digits.head? == some '0' then none else decimal digits
    match number with
    | some (n + 1) =>
      if n + 1 ≤ maxEncodedTarget then .ok (n + 1)
      else .error (.lookbackExceedsTargetEncoding (n + 1))
    | _ => .error (.invalidLookback (String.ofList token))

private def parseInstruction (head : List Char) (targets : List (List Char)) :
    Except StimSubsetProblem ExpandedInstruction := do
  let name := String.ofList head
  match name with
  | "R" => pure (.reset .z (← parseQubits targets))
  | "RX" => pure (.reset .x (← parseQubits targets))
  | "CX" => pure (.cx (← parsePairs (← parseQubits targets)))
  | "M" => pure (.measure .z false (← parseQubits targets))
  | "MX" => pure (.measure .x false (← parseQubits targets))
  | "M(0.001)" => pure (.measure .z true (← parseQubits targets))
  | "MX(0.001)" => pure (.measure .x true (← parseQubits targets))
  | "X_ERROR(0.001)" => pure (.xError (← parseQubits targets))
  | "Z_ERROR(0.001)" => pure (.zError (← parseQubits targets))
  | "DEPOLARIZE1(0.001)" => pure (.depolarizeOne (← parseQubits targets))
  | "DEPOLARIZE2(0.001)" => pure (.depolarizeTwo (← parsePairs (← parseQubits targets)))
  | "TICK" => if targets.isEmpty then pure .tick else .error (.extraTargets name)
  | "DETECTOR" => pure (.detector (← parseLookbacks targets))
  | _ =>
    let base := String.ofList (head.takeWhile (· != '('))
    if base == "OBSERVABLE_INCLUDE" then
      match (enclosedDigits "OBSERVABLE_INCLUDE(" ')' head).bind decimal with
      | some index =>
        if index ≤ 9 then pure (.observableInclude index (← parseLookbacks targets))
        else .error (.observableOutsideSubset index)
      | none => .error (.invalidArgument name)
    else if ["M", "MX", "X_ERROR", "Z_ERROR", "DEPOLARIZE1", "DEPOLARIZE2"].contains base then
      .error (.invalidArgument name)
    else .error (.unsupportedInstruction name)

private inductive LineCommand
  | instruction (value : ExpandedInstruction)
  | openRepeat (count : Nat)
  | closeRepeat

private def lineTokens (line : List Char) : List (List Char) :=
  ((line.takeWhile (· != '#')).splitOnP Char.isWhitespace).filter (fun token => !token.isEmpty)

private def validDetectorCoordinate (coordinate : List Char) : Bool :=
  let digits := ((coordinate.dropWhile Char.isWhitespace).reverse.dropWhile
    Char.isWhitespace).reverse
  !digits.isEmpty && decide (digits.length ≤ 63) && digits.all Char.isDigit

private def parseAnnotatedDetector (tail : List Char) :
    Except StimSubsetProblem ExpandedInstruction := do
  let coordinates := tail.takeWhile (· != ')')
  match tail.drop coordinates.length with
  | ')' :: targets =>
    if (coordinates.splitOn ',').all validDetectorCoordinate &&
        targets.head?.any Char.isWhitespace then
      pure (.detector (← parseLookbacks (lineTokens targets)))
    else .error (.invalidArgument "DETECTOR")
  | _ => .error (.invalidArgument "DETECTOR")

/-- In an annotation with a closing delimiter, only the trailing fields reach
the record-target parser. -/
private theorem parseAnnotatedDetector_retains_targets {coordinates targets : List Char}
    (hclose : ')' ∉ coordinates)
    (hcoords : (coordinates.splitOn ',').all validDetectorCoordinate = true)
    (hspace : targets.head?.any Char.isWhitespace = true) :
    parseAnnotatedDetector (coordinates ++ ')' :: targets) =
      (parseLookbacks (lineTokens targets)).map ExpandedInstruction.detector := by
  have htake : ((coordinates ++ ')' :: targets).takeWhile (· != ')')) = coordinates := by
    clear hcoords
    induction coordinates with
    | nil => simp
    | cons digit rest ih =>
      have hnot : digit ≠ ')' := by
        intro h
        exact hclose (by simp [h])
      have hrest : ')' ∉ rest := fun h => hclose (List.mem_cons_of_mem _ h)
      rw [List.cons_append, List.takeWhile_cons_of_pos (p := fun c : Char => c != ')')
        (a := digit) (bne_iff_ne.mpr hnot), ih hrest]
  simp [parseAnnotatedDetector, htake, hcoords, hspace]
  cases parseLookbacks (lineTokens targets) <;> rfl

private def parseLine (line : List Char) : Except StimSubsetProblem (Option LineCommand) := do
  let body := line.dropWhile Char.isWhitespace
  let annotationHead := "DETECTOR(".toList
  if annotationHead.isPrefixOf body then
    return some (.instruction (← parseAnnotatedDetector (body.drop annotationHead.length)))
  match lineTokens line with
  | [] => pure none
  | head :: targets =>
    match String.ofList head with
    | "REPEAT" =>
      match targets with
      | [count, ['{']] =>
        match decimal count with
        | some (n + 1) =>
          if n < 1000 then pure (some (.openRepeat (n + 1))) else .error .invalidRepeat
        | _ => .error .invalidRepeat
      | _ => .error .invalidRepeat
    | "}" =>
      if targets.isEmpty then pure (some .closeRepeat) else .error (.extraTargets "}")
    | _ => pure (some (.instruction (← parseInstruction head targets)))

private structure Block where
  openedAt : Nat
  repeatCount : Nat
  reversed : List (Nat × ExpandedInstruction)

private structure BlockStack where
  current : Block
  parents : List Block

private def addLine (stack : BlockStack) (line : List Char) (number : Nat) :
    Except StimSubsetError BlockStack := do
  let command ← (parseLine line).mapError (fun problem => ⟨number, problem⟩)
  match command with
  | none => pure stack
  | some (.instruction instruction) =>
    pure {stack with current := {stack.current with
      reversed := (number, instruction) :: stack.current.reversed}}
  | some (.openRepeat count) =>
    pure ⟨⟨number, count, []⟩, stack.current :: stack.parents⟩
  | some .closeRepeat =>
    match stack.parents with
    | [] => .error ⟨number, .unexpectedClose⟩
    | parent :: rest =>
      let repeated := (List.replicate stack.current.repeatCount stack.current.reversed).flatten
      pure ⟨{parent with reversed := repeated ++ parent.reversed}, rest⟩

private def countRecords (recordCount : Nat) (located : Nat × ExpandedInstruction) :
    Except StimSubsetError Nat :=
  match located.2 with
  | .measure _ _ targets => .ok (recordCount + targets.length)
  | .detector lookbacks | .observableInclude _ lookbacks =>
    match lookbacks.find? (fun n => n > recordCount) with
    | some n => .error ⟨located.1, .outOfRangeLookback n recordCount⟩
    | none => .ok recordCount
  | _ => .ok recordCount

/-- Normalize the supported raw text, preserving expanded instruction and target order. -/
def parseStimSubset (text : String) : Except StimSubsetError (List ExpandedInstruction) := do
  let lines := text.toList.splitOn '\n'
  let stack ← (lines.zipIdx 1).foldlM (fun s (line, number) => addLine s line number)
    ⟨⟨0, 1, []⟩, []⟩
  match stack.parents with
  | [] =>
    let expanded := stack.current.reversed.reverse
    let _ ← expanded.foldlM countRecords 0
    pure (expanded.map Prod.snd)
  | _ :: _ => .error ⟨stack.current.openedAt, .unclosedRepeat⟩

/-- A text-normalization error reports its source line. After normalization, the None result
represents a refused occurrence or reference in the forward model. -/
def stimSubsetSignature (text : String) (fault : SourceOccurrence) :
    Except StimSubsetError (Option Signature) :=
  (parseStimSubset text).map (fun schedule => forwardSignature schedule fault)

theorem stimSubsetSignature_source {text : String} {fault : SourceOccurrence}
    {signature : Signature} (h : stimSubsetSignature text fault = .ok (some signature)) :
    ∃ schedule, parseStimSubset text = .ok schedule ∧ fault ∈ sourceOccurrences schedule := by
  unfold stimSubsetSignature at h
  cases hp : parseStimSubset text with
  | error err =>
    rw [hp] at h
    change Except.error err = Except.ok (some signature) at h
    contradiction
  | ok schedule =>
    refine ⟨schedule, rfl, ?_⟩
    rw [hp] at h
    change Except.ok (forwardSignature schedule fault) = Except.ok (some signature) at h
    have hs := Except.ok.inj h
    unfold forwardSignature at hs
    cases hr : runSingleFault schedule fault with
    | none =>
      rw [hr] at hs
      contradiction
    | some state => exact runSingleFault_source hr

namespace Calibration

deriving instance DecidableEq for ExpandedInstruction

private instance {α : Type} [DecidableEq α] : DecidableEq (Except StimSubsetError α)
  | .error a, .error b => decidable_of_iff (a = b) (by simp)
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error _, .ok _ => isFalse (by intro h; contradiction)
  | .ok _, .error _ => isFalse (by intro h; contradiction)

private def pair94 : QubitPair := ⟨9, 4, by decide⟩
private def pair78 : QubitPair := ⟨7, 8, by decide⟩

private def sampleStim : String := r#"# Ordered two-qubit noise and readout
R 9 4
REPEAT 2 {
  DEPOLARIZE2(0.001) 9 4 7 8
  CX 9 4
  MX(0.001) 4 9
  DETECTOR rec[-2] rec[-1]
  REPEAT 1 {
    TICK
  }
}
M 4 # noiseless readout
OBSERVABLE_INCLUDE(3) rec[-4] rec[-1]
"#

private def sampleBlock : List ExpandedInstruction :=
  [.depolarizeTwo [pair94, pair78], .cx [pair94], .measure .x true [4, 9],
    .detector [2, 1], .tick]

theorem raw_repeat_and_target_order :
    parseStimSubset sampleStim = .ok
      ([.reset .z [9, 4]] ++ sampleBlock ++ sampleBlock ++
        [.measure .z false [4], .observableInclude 3 [4, 1]]) := by
  decide +kernel

private def sampleJointFault : SourceOccurrence :=
  ⟨⟨⟨1, 0⟩, 6⟩, .pauliPair pair94 .x .z⟩

private def sampleIdealReadoutFault : SourceOccurrence :=
  ⟨⟨⟨11, 0⟩, 0⟩, .readoutFlip .z 4⟩

theorem raw_sample_joint_signature :
    stimSubsetSignature sampleStim sampleJointFault = .ok (some ⟨2, 8⟩) ∧
      stimSubsetSignature sampleStim sampleIdealReadoutFault = .ok none := by
  decide +kernel

theorem raw_malformed_gates_refused :
    stimSubsetSignature "CX 0 1 2" sampleJointFault = .error ⟨1, .incompletePair⟩ ∧
    stimSubsetSignature "DEPOLARIZE2(0.001) 7 7" sampleJointFault =
      .error ⟨1, .repeatedPairTarget 7⟩ ∧
    stimSubsetSignature "M(0.01) 0" sampleJointFault =
      .error ⟨1, .invalidArgument "M(0.01)"⟩ ∧
    stimSubsetSignature "H 4" sampleJointFault = .error ⟨1, .unsupportedInstruction "H"⟩ := by
  decide +kernel

theorem raw_malformed_repeats_refused :
    stimSubsetSignature "REPEAT 2 {\nTICK" sampleJointFault = .error ⟨1, .unclosedRepeat⟩ ∧
    stimSubsetSignature "REPEAT 0 {\n}" sampleJointFault = .error ⟨1, .invalidRepeat⟩ ∧
    stimSubsetSignature "# Comment\n}" sampleJointFault = .error ⟨2, .unexpectedClose⟩ := by
  decide +kernel

theorem raw_malformed_lookbacks_refused :
    stimSubsetSignature "M 4\nDETECTOR rec[-0]" sampleJointFault =
      .error ⟨2, .invalidLookback "rec[-0]"⟩ ∧
    stimSubsetSignature "M 4\nDETECTOR rec[-01]" sampleJointFault =
      .error ⟨2, .invalidLookback "rec[-01]"⟩ ∧
    stimSubsetSignature "REPEAT 2 {\nDETECTOR rec[-1]\nM 4\n}" sampleJointFault =
      .error ⟨2, .outOfRangeLookback 1 0⟩ := by
  decide +kernel

theorem raw_numeric_boundaries_admitted :
    parseStimSubset "M 16777215\nOBSERVABLE_INCLUDE(0) rec[-1]\nOBSERVABLE_INCLUDE(9) rec[-1]" =
      .ok [.measure .z false [16777215], .observableInclude 0 [1], .observableInclude 9 [1]] ∧
    parseStimSubset "M 16777215\nDETECTOR rec[-16777215]" =
      .error ⟨2, .outOfRangeLookback 16777215 1⟩ := by
  decide +kernel

theorem raw_numeric_overflows_refused :
    parseStimSubset "M 16777216" = .error ⟨1, .qubitExceedsTargetEncoding 16777216⟩ ∧
    parseStimSubset "DETECTOR rec[-16777216]" =
      .error ⟨1, .lookbackExceedsTargetEncoding 16777216⟩ ∧
    parseStimSubset "M 0\nOBSERVABLE_INCLUDE(10) rec[-1]" =
      .error ⟨2, .observableOutsideSubset 10⟩ ∧
    parseStimSubset "M 0\nOBSERVABLE_INCLUDE(9007199254740993) rec[-1]" =
      .error ⟨2, .observableOutsideSubset 9007199254740993⟩ := by
  decide +kernel

theorem raw_detector_annotations_preserve_lookbacks :
    parseStimSubset "M 0 1\n \tDETECTOR(0, 0, 0, 3) rec[-2] rec[-1] # coordinates" =
      parseStimSubset "M 0 1\nDETECTOR rec[-2] rec[-1]" ∧
    parseStimSubset "M 0 1\nDETECTOR(0,0,0,3)\trec[-2] rec[-1]" =
      .ok [.measure .z false [0, 1], .detector [2, 1]] ∧
    parseStimSubset "M 0 1\nDETECTOR( 4 \t, 2 , 1, 0 ) rec[-2] rec[-1]" =
      .ok [.measure .z false [0, 1], .detector [2, 1]] := by
  decide +kernel

theorem raw_malformed_detector_annotations_refused :
    parseStimSubset "M 0\nDETECTOR(-1,2) rec[-1]" = .error ⟨2, .invalidArgument "DETECTOR"⟩ ∧
    parseStimSubset "M 0\nDETECTOR(0,1 rec[-1]" = .error ⟨2, .invalidArgument "DETECTOR"⟩ ∧
    parseStimSubset "M 0\nDETECTOR(0,1)rec[-1]" = .error ⟨2, .invalidArgument "DETECTOR"⟩ ∧
    parseStimSubset "M 0\nDETECTOR() rec[-1]" = .error ⟨2, .invalidArgument "DETECTOR"⟩ ∧
    parseStimSubset "M 0\nDETECTOR( , ) rec[-1]" = .error ⟨2, .invalidArgument "DETECTOR"⟩ ∧
    parseStimSubset "M 0\nDETECTOR(0,) rec[-1]" = .error ⟨2, .invalidArgument "DETECTOR"⟩ ∧
    parseStimSubset "M 0\nDETECTOR(0.1,2) rec[-1]" = .error ⟨2, .invalidArgument "DETECTOR"⟩ ∧
    parseStimSubset "M 0\nDETECTOR(0 1,2) rec[-1]" = .error ⟨2, .invalidArgument "DETECTOR"⟩ := by
  decide +kernel

theorem raw_annotated_detector_still_checks_record_targets :
    parseStimSubset "M 0\nDETECTOR(0,0) rec[-2]" = .error ⟨2, .outOfRangeLookback 2 1⟩ ∧
    parseStimSubset "M 0\nDETECTOR(0,0) rec[-01]" = .error ⟨2, .invalidLookback "rec[-01]"⟩ ∧
    parseStimSubset "M 0\nDETECTOR(0,0) # missing target" = .error ⟨2, .missingTargets⟩ ∧
    parseStimSubset "M( 0.001) 0" = .error ⟨1, .invalidArgument "M("⟩ ∧
    parseStimSubset "DEPOLARIZE2(0.01) 0 1" =
      .error ⟨1, .invalidArgument "DEPOLARIZE2(0.01)"⟩ := by
  decide +kernel

theorem raw_detector_coordinate_digit_boundary :
    parseStimSubset ("M 0\nDETECTOR( " ++ String.ofList (List.replicate 63 '0') ++ " ) rec[-1]") =
      .ok [.measure .z false [0], .detector [1]] ∧
    parseStimSubset ("M 0\nDETECTOR(" ++ String.ofList (List.replicate 64 '0') ++ ") rec[-1]") =
      .error ⟨2, .invalidArgument "DETECTOR"⟩ := by
  decide +kernel

end Calibration

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
