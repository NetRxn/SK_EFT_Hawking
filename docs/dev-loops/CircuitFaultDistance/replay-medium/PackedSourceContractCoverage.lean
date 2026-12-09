import SKEFTHawking.FaultTolerance.CircuitFaultStimSubset

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

theorem packedSourceSignatures_length {schedule : List ExpandedInstruction} {rows : List Signature}
    (h : packedSourceSignatures schedule = some rows) :
    rows.length = (sourceOccurrences schedule).length := by
  unfold packedSourceSignatures at h
  change Option.bind _ _ = some rows at h
  obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp h
  injection hs with he
  rw [← he]
  simp

theorem packedSourceInventory_length {schedule : List ExpandedInstruction} {rows : List SourceRow}
    (h : packedSourceInventory schedule = some rows) :
    rows.length = (sourceOccurrences schedule).length := by
  unfold packedSourceInventory at h
  generalize hsignatures : packedSourceSignatures schedule = recorded at h
  cases recorded with
  | none => simp at h
  | some signatures =>
    simp at h
    subst rows
    simp [packedSourceSignatures_length hsignatures]

/-- Every original source occurrence has a successfully replayed row in
an admitted packed inventory. -/
theorem exists_packedSourceInventory_row {schedule : List ExpandedInstruction}
    {rows : List SourceRow} (h : packedSourceInventory schedule = some rows)
    {fault : SourceOccurrence} (hf : fault ∈ sourceOccurrences schedule) :
    ∃ sig, (⟨fault, sig⟩ : SourceRow) ∈ rows ∧ forwardSignature schedule fault = some sig := by
  obtain ⟨index, hi⟩ := List.getElem?_of_mem hf
  have hbound : index < rows.length :=
    (packedSourceInventory_length h).symm ▸ (List.getElem?_eq_some_iff.mp hi).choose
  have hrow := packedSourceInventory_getElem?_eq_forwardSignature hi
  rw [h, Option.bind_some, List.getElem?_eq_getElem hbound] at hrow
  cases hs : forwardSignature schedule fault with
  | none => simp [hs] at hrow
  | some sig =>
    simp [hs] at hrow
    exact ⟨sig, hrow ▸ List.getElem_mem hbound, rfl⟩

/-- A pool covering the replayed rows covers the original circuit contract. -/
theorem sourceContract_signatures_subset_of_packed {schedule : List ExpandedInstruction}
    {rows : List SourceRow} (h : packedSourceInventory schedule = some rows)
    {pool : List Signature} (hpool : rows.map SourceRow.signature ⊆ pool) :
    (sourceContract schedule (fun fault => (forwardSignature schedule fault).getD ⟨0, 0⟩)).events.map
      Event.signature ⊆ pool := by
  intro sig hsig
  obtain ⟨event, he, rfl⟩ := List.mem_map.mp hsig
  obtain ⟨fault, hf, rfl⟩ := mem_sourceContract_iff.mp he
  obtain ⟨sig, hrow, hsig⟩ := exists_packedSourceInventory_row h hf
  simpa only [hsig, Option.getD_some] using hpool (List.mem_map_of_mem hrow)

#print axioms packedSourceSignatures_length
#print axioms exists_packedSourceInventory_row
#print axioms sourceContract_signatures_subset_of_packed

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
