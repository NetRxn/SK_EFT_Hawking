import SKEFTHawking.FaultTolerance.CircuitFaultStimSubset
import SKEFTHawking.FaultTolerance.CircuitFaultSpatialBitmap

/-!
# Ordered source admission for spatial matching

The positional witness from `scripts/research/spatial_source.py --emit` supplies a pool
index for every occurrence, including repeats and neutral rows. The checker reads the
original signatures in order and relabels only detectors. Its soundness uses the packed
forward replay, independently of the algorithm that produced the witness.

This does not verify a particular circuit's witness, the compact elementary columns,
or the separate bitmap lookup checks.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial

/-- Little-endian 14-bit pool index at offset `k` in a positional block. -/
def sourceSlot (bits k : Nat) : Nat := (bits >>> (14 * k)) &&& 16383

/-- Logical decoding for the order theorem. The count preserves trailing zero indices. -/
def sourceSlots (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n, bits) ↦ (List.range n).map (sourceSlot bits)

/-- Check one independently addressable block against unmodified source rows.
Reject unused high bits, slots outside the witness format and absent array entries. -/
def checkSourceChunk (pool rows : Array Signature) (start : Nat) (chunk : Nat × Nat) : Bool :=
  decide (0 < chunk.1 ∧ chunk.1 ≤ 512 ∧ chunk.2 >>> (14 * chunk.1) = 0) &&
    (List.range chunk.1).all fun k ↦
      match rows[start + k]? with
      | none => false
      | some row =>
        let j := sourceSlot chunk.2 k
        decide (j < 14731 ∧ pool[j]? = some (relabelSignature row))

/-- Check contiguous blocks, consuming exactly the remaining source rows. -/
def checkSourceFrom (pool rows : Array Signature) (start : Nat) : List (Nat × Nat) → Bool
  | [] => start == rows.size
  | chunk :: rest =>
    checkSourceChunk pool rows start chunk && checkSourceFrom pool rows (start + chunk.1) rest

variable {pool rows : List Signature} {chunks : List (Nat × Nat)} {start : Nat}

/-- A successful check covers the entire suffix. At each source position the
corresponding decoded slot retrieves that exact relabeled signature. -/
theorem checkSourceFrom_spec
    (h : checkSourceFrom pool.toArray rows.toArray start chunks = true) :
    start + (sourceSlots chunks).length = rows.length ∧
    ∀ (i : Nat) (row : Signature), rows[start + i]? = some row →
      ∃ j < 14731, (sourceSlots chunks)[i]? = some j ∧ pool[j]? = some (relabelSignature row) := by
  induction chunks generalizing start with
  | nil =>
    simp [checkSourceFrom] at h
    refine ⟨by simpa [sourceSlots] using h, ?_⟩
    intro i row hr
    have hi := (List.getElem?_eq_some_iff.mp hr).choose
    omega
  | cons chunk rest ih =>
    rw [checkSourceFrom, Bool.and_eq_true] at h
    obtain ⟨hlen, hget⟩ := ih h.2
    have hslots : sourceSlots (chunk :: rest) =
        (List.range chunk.1).map (sourceSlot chunk.2) ++ sourceSlots rest := by
      simp [sourceSlots]
    rw [hslots]
    refine ⟨by simp only [List.length_append, List.length_map, List.length_range]; omega, ?_⟩
    intro i row hr
    by_cases hi : i < chunk.1
    · have hc := h.1
      rw [checkSourceChunk, Bool.and_eq_true] at hc
      have hk := List.all_eq_true.mp hc.2 i (List.mem_range.mpr hi)
      simp [hr] at hk
      refine ⟨_, hk.1, ?_, hk.2⟩
      rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, List.getElem?_range hi]
      rfl
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi),
        List.length_map, List.length_range]
      apply hget
      rwa [show start + chunk.1 + (i - chunk.1) = start + i by omega]

variable {schedule : List ExpandedInstruction}

private theorem packed_length (h : packedSourceSignatures schedule = some rows) :
    rows.length = (sourceOccurrences schedule).length := by
  unfold packedSourceSignatures at h
  change Option.bind _ _ = some rows at h
  obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp h
  injection hs with he
  rw [← he]
  simp

/-- The slot at an occurrence's original position certifies successful single-fault
replay and carries the same observable label in spatial coordinates. -/
theorem sourceSlot_forward {fault : SourceOccurrence} {i : Nat}
    (packed : packedSourceSignatures schedule = some rows)
    (checked : checkSourceFrom pool.toArray rows.toArray 0 chunks = true)
    (atFault : (sourceOccurrences schedule)[i]? = some fault) :
    ∃ row, forwardSignature schedule fault = some row ∧
      ∃ j < 14731, (sourceSlots chunks)[i]? = some j ∧ pool[j]? = some (relabelSignature row) := by
  have hi : i < rows.length := by
    rw [packed_length packed]
    exact (List.getElem?_eq_some_iff.mp atFault).choose
  have hr := List.getElem?_eq_getElem hi
  have hf := packedSourceSignatures_getElem?_eq_forwardSignature atFault
  refine ⟨rows[i], ?_, (checkSourceFrom_spec checked).2 i _ (by simp [hi])⟩
  simpa [packed, hr] using hf.symm

/-- Every enumerated fault has an actual forward signature admitted to the pool. -/
theorem source_forward_mem (packed : packedSourceSignatures schedule = some rows)
    (checked : checkSourceFrom pool.toArray rows.toArray 0 chunks = true)
    {fault : SourceOccurrence} (hf : fault ∈ sourceOccurrences schedule) :
    ∃ row, forwardSignature schedule fault = some row ∧ relabelSignature row ∈ pool := by
  obtain ⟨_, hi⟩ := List.getElem?_of_mem hf
  obtain ⟨row, hrow, _, _, _, hj⟩ := sourceSlot_forward packed checked hi
  exact ⟨row, hrow, List.mem_of_getElem? hj⟩

/-- Raw text parsing and single-fault replay both succeed for each source occurrence. -/
theorem source_stim_mem {text : String} (parsed : parseStimSubset text = .ok schedule)
    (packed : packedSourceSignatures schedule = some rows)
    (checked : checkSourceFrom pool.toArray rows.toArray 0 chunks = true)
    {fault : SourceOccurrence} (hf : fault ∈ sourceOccurrences schedule) :
    ∃ row, stimSubsetSignature text fault = .ok (some row) ∧ relabelSignature row ∈ pool := by
  obtain ⟨row, hrow, hm⟩ := source_forward_mem packed checked hf
  refine ⟨row, ?_, hm⟩
  rw [stimSubsetSignature, parsed]
  exact congrArg Except.ok hrow

/-- Event inclusion for the bitmap agreement theorems. The neutral default in the
total signature function is unreachable on the enumerated source occurrences. -/
theorem sourceContract_spatial_subset (packed : packedSourceSignatures schedule = some rows)
    (checked : checkSourceFrom pool.toArray rows.toArray 0 chunks = true) :
    (relabelContract (sourceContract schedule fun fault ↦
      (forwardSignature schedule fault).getD ⟨0, 0⟩)).events.map Event.signature ⊆ pool := by
  intro row hr
  obtain ⟨event, he, rfl⟩ := List.mem_map.mp hr
  obtain ⟨original, ho, rfl⟩ := List.mem_map.mp he
  obtain ⟨fault, hf, rfl⟩ := mem_sourceContract_iff.mp ho
  obtain ⟨sig, hs, hm⟩ := source_forward_mem packed checked hf
  simpa only [relabelEvent, hs, Option.getD_some] using hm

private def sampleSchedule : List ExpandedInstruction :=
  [.xError [0, 1], .measure .z false [0, 1], .detector [1], .detector [2],
   .observableInclude 0 [1], .xError [0, 1]]

private def sampleText : String :=
  "X_ERROR(0.001) 0 1\nM 0 1\nDETECTOR rec[-1]\nDETECTOR rec[-2]\n" ++
  "OBSERVABLE_INCLUDE(0) rec[-1]\nX_ERROR(0.001) 0 1"

private def sampleRows : List Signature := [⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩]

private def samplePool : List Signature := [⟨0, 0⟩, ⟨1, 1⟩, ⟨32768, 0⟩]

/-- Both faults after the measurement are neutral. The first detector mask moves
from source bit one to spatial bit fifteen. -/
theorem source_positive_control :
    parseStimSubset sampleText = .ok sampleSchedule ∧
    packedSourceSignatures sampleSchedule = some sampleRows ∧
    sourceSlots [(2, 16386), (2, 0)] = [2, 1, 0, 0] ∧
    checkSourceFrom samplePool.toArray sampleRows.toArray 0 [(2, 16386), (2, 0)] = true := by
  decide +kernel

/-- Reject swapping the first two positions, changing a signed label, using an
absent pool slot, setting a high bit, and shortening or extending the neutral tail. -/
theorem source_negative_control :
    let check := checkSourceFrom samplePool.toArray sampleRows.toArray 0
    check [(2, 32769), (2, 0)] = false ∧
    checkSourceFrom #[⟨0, 0⟩, ⟨1, 0⟩, ⟨32768, 0⟩] sampleRows.toArray 0
      [(2, 16386), (2, 0)] = false ∧
    check [(2, 16387), (2, 0)] = false ∧
    check [(2, 16386), (2, 2 ^ 28)] = false ∧
    check [(2, 16386), (1, 0)] = false ∧
    check [(2, 16386), (3, 0)] = false ∧
    check [(2, 16386), (0, 0), (2, 0)] = false ∧
    checkSourceChunk samplePool.toArray sampleRows.toArray 4 (1, 0) = false := by
  decide +kernel

end SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial
