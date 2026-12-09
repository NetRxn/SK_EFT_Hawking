namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

/-- A batch of original source alternatives, retaining the original addresses. -/
def sourceOccurrenceChunk (schedule : List ExpandedInstruction) (start count : Nat) :
    List SourceOccurrence :=
  ((sourceOccurrences schedule).drop start).take count

private def packedReplayChunk (schedule : List ExpandedInstruction) (start count : Nat) :
    Option PackedForwardState :=
  let table := addSourceColumns (sourceOccurrenceChunk schedule start count) 0 ∅
  packedIndexedFold schedule.zipIdx (masksAtInstruction table) packedInitialState

/-- Replay one independently checkable source batch through the complete schedule. -/
def packedSourceSignatureChunk (schedule : List ExpandedInstruction) (start count : Nat) :
    Option (List Signature) := do
  let state ← packedReplayChunk schedule start count
  let detectors := (List.range state.detectorCount).toArray.map state.detectorsAt
  let observables := (observableIndices schedule).map fun i => (i, state.observablesAt i)
  pure ((List.range (sourceOccurrenceChunk schedule start count).length).map fun event =>
    ⟨extractColumn detectors event, extractSparseColumn observables event⟩)

theorem packedSourceSignatureChunk_getElem?_eq_forwardSignature
    {schedule : List ExpandedInstruction} {start count event : Nat} {fault : SourceOccurrence}
    (hfault : (sourceOccurrenceChunk schedule start count)[event]? = some fault) :
    (packedSourceSignatureChunk schedule start count).bind (fun signatures => signatures[event]?) =
      forwardSignature schedule fault := by
  have hmem := List.mem_of_getElem (List.getElem?_eq_some_iff.mp hfault).choose_spec
  have hsource : fault ∈ sourceOccurrences schedule :=
    List.drop_subset _ _ (List.take_subset _ _ hmem)
  have hpoint : correspondingSteps event (packedReplayChunk schedule start count)
      (runSingleFault schedule fault) :=
    packedReplay_refines schedule _ fault (matchesSourceOccurrence_iff.mpr hsource)
      (sourceMasks_refine hfault)
  cases hpack : packedReplayChunk schedule start count <;>
    cases hsingle : runSingleFault schedule fault <;> rw [hpack, hsingle] at hpoint
  · simp [packedSourceSignatureChunk, forwardSignature, hpack, hsingle]
  · exact False.elim hpoint
  · exact False.elim hpoint
  · have hbound := runSingleFault_preserves_width
      (fun _ hin => scheduleObservableIndices_cover hin) hsingle
    have hsignature := decodePackedSignature_eq hpoint hbound
    have hevent := (List.getElem?_eq_some_iff.mp hfault).choose
    have hre := List.getElem?_range hevent
    simpa [packedSourceSignatureChunk, forwardSignature, hpack, hsingle, hre] using hsignature

#print axioms packedSourceSignatureChunk_getElem?_eq_forwardSignature

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
