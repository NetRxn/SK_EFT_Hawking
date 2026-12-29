import SKEFTHawking.FaultTolerance.CircuitFaultSpatialMatching

/-!
# Source and spatial coordinates for matching rows

The lane formulas express the detector layout of `scripts/research/spatial_matching.py`.
The five rounds begin at lanes 0, 9, 19, 29 and 39. After the two four-channel
groups in each round come the ordinary lanes, including final readout in the last round.

The two maps are inverse on bit indices. Relabeling commutes with generating matching
rows and preserves and reflects agreement. These identities hold independently of the
circuit inventory and leave the agreement check itself to a separate certificate.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial

/-- First lane of the measurement round containing lane n. -/
def roundStart (n : Nat) : Nat :=
  if n < 9 then 0 else min 39 (9 + 10 * ((n - 9) / 10))

/-- Source detector read at a spatial bit. The first eight lanes of each round
are two interleaved groups of four. Higher detector bits stay fixed. -/
def sourceBit (j : Nat) : Nat :=
  if j < 750 then
    let n := j / 15
    let t := j % 15
    let r := roundStart n
    let a := n - r
    let pos := 3 * (t % 5) + t % 3
    if a < 8 then 15 * r + a / 4 * 60 + 4 * pos + a % 4 else 15 * n + pos
  else j

/-- Spatial destination of a source bit. The Chinese remainder formula recovers
the site from its two residues modulo five and three. -/
def spatialBit (i : Nat) : Nat :=
  if i < 750 then
    let r := roundStart (i / 15)
    let b := i - 15 * r
    let p := if b < 120 then b % 60 / 4 else b % 15
    let t := (6 * (p / 3) + 10 * (p % 3)) % 15
    let n := r + (if b < 120 then b / 60 * 4 + b % 4 else b / 15)
    15 * n + t
  else i

/-- Both directions permute the 750 detector positions. -/
theorem layout_check : ∀ i ∈ List.range 750, sourceBit i < 750 ∧ spatialBit i < 750 ∧
    sourceBit (spatialBit i) = i ∧ spatialBit (sourceBit i) = i := by
  decide +kernel

/-- Spatial placement followed by reading the source recovers every bit index. -/
theorem sourceBit_spatialBit (i : Nat) : sourceBit (spatialBit i) = i := by
  by_cases h : i < 750
  · exact (layout_check i (List.mem_range.mpr h)).2.2.1
  · simp [sourceBit, spatialBit, h]

/-- Placing the indicated source recovers the requested spatial index. -/
theorem spatialBit_sourceBit (j : Nat) : spatialBit (sourceBit j) = j := by
  by_cases h : j < 750
  · exact (layout_check j (List.mem_range.mpr h)).2.2.2
  · simp [sourceBit, spatialBit, h]

private def low (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => low d n ||| (if d.testBit (sourceBit n) then 1 <<< n else 0)

private theorem testBit_low (d n i : Nat) :
    (low d n).testBit i = (decide (i < n) && d.testBit (sourceBit i)) := by
  induction n with
  | zero => simp [low]
  | succ n ih =>
    by_cases h : n = i
    · subst i
      cases hb : d.testBit (sourceBit n) <;> simp [low, ih, hb, Nat.one_shiftLeft]
    · have hi : i < n + 1 ↔ i < n := by omega
      cases hb : d.testBit (sourceBit n) <;> simp [low, ih, hb, Nat.one_shiftLeft, hi, h]

/-- Relabel the 750 source detector bits in spatial order, retaining all higher bits. -/
def relabel (d : Nat) : Nat := low d 750 ||| ((d >>> 750) <<< 750)

/-- Relabeling reads precisely one source bit at each spatial position. -/
theorem testBit_relabel (d i : Nat) : (relabel d).testBit i = d.testBit (sourceBit i) := by
  rw [relabel, Nat.testBit_or, testBit_low, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < 750
  · simp [hi, Nat.not_le_of_lt hi]
  · have h : i ≥ 750 := Nat.le_of_not_lt hi
    simp [sourceBit, hi, h, Nat.add_sub_of_le h]

/-- Equality in spatial order implies equality in source order, without width hypotheses. -/
theorem relabel_injective : Function.Injective relabel := by
  intro x y h
  apply Nat.eq_of_testBit_eq
  intro i
  have he := congrArg (fun d : Nat ↦ d.testBit (spatialBit i)) h
  simpa only [testBit_relabel, sourceBit_spatialBit] using he

/-- The neutral detector mask is fixed. -/
theorem relabel_zero : relabel 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [testBit_relabel]

/-- Detector XOR commutes with the change of coordinates. -/
theorem relabel_xor (x y : Nat) : relabel (x ^^^ y) = relabel x ^^^ relabel y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_relabel, Nat.testBit_xor]

/-- Detector intersection commutes with the change of coordinates. -/
theorem relabel_and (x y : Nat) : relabel (x &&& y) = relabel x &&& relabel y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_relabel, Nat.testBit_and]

/-- Relabel detectors without changing the logical label. -/
def relabelSignature (a : Signature) : Signature := ⟨relabel a.detectors, a.observables⟩

/-- Relabel an event without changing its source key. -/
def relabelEvent (a : Event) : Event := ⟨a.source, relabelSignature a.signature⟩

/-- Preserve event order and the unique source keys of the original contract. -/
def relabelContract (c : Contract) : Contract where
  events := c.events.map relabelEvent
  uniqueSources := by
    simpa only [List.map_map, Function.comp_def, relabelEvent] using c.uniqueSources

private theorem relabel_eq_zero {x : Nat} : relabel x = 0 ↔ x = 0 :=
  ⟨fun h ↦ relabel_injective (h.trans relabel_zero.symm), fun h ↦ h.symm ▸ relabel_zero⟩

/-- The overlap filter selects precisely the same ordered pairs after relabeling. -/
theorem overlaps_relabel (a b : Event) :
    overlaps (relabelEvent a) (relabelEvent b) = overlaps a b := by
  simp [overlaps, relabelEvent, relabelSignature, ← relabel_and, relabel_eq_zero]

private theorem relabelSignature_xor (a b : Signature) :
    (relabelSignature a).xor (relabelSignature b) = relabelSignature (a.xor b) := by
  simp only [relabelSignature, Signature.xor, relabel_xor]

/-- Relabeling commutes with generating the complete ordered list of matching rows. -/
theorem matchingPairRows_relabel (c : Contract) :
    matchingPairRows id (relabelContract c) = (matchingPairRows id c).map relabelSignature := by
  simp only [matchingPairRows, relabelContract, List.map_append, List.map_flatMap,
    List.flatMap_map, List.filter_map, List.map_map, Function.comp_def, overlaps_relabel]
  simp only [relabelEvent, relabelSignature_xor]
  rfl

/-- Matching agreement in spatial order is equivalent to agreement on the original
contract. This includes the zero-detector test and all logical labels. -/
theorem matchingPairRows_agreement_relabel_iff (c : Contract) :
    SignatureAgreement (matchingPairRows id (relabelContract c)) ↔
      SignatureAgreement (matchingPairRows id c) := by
  rw [matchingPairRows_relabel]
  simp only [SignatureAgreement, List.forall_mem_map, relabelSignature, relabel_eq_zero,
    relabel_injective.eq_iff]

end SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial
