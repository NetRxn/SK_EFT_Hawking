import SKEFTHawking.FaultTolerance.CircuitFaultDistanceShort
import SKEFTHawking.FaultTolerance.CircuitFaultStarCertificate

/-!
# Exact matching and star certificates for fault cost four

A projected receipt covers the singleton and intersecting-pair signatures of the
source inventory. Projection may introduce collisions. A receipt passes only when
all rows with the same projected detector mask agree on the observable mask.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

private def projectSignature (project : Nat → Nat) (s : Signature) : Signature :=
  ⟨project s.detectors, s.observables⟩

/-- The pair inventory includes all ordered intersecting event pairs. A certificate
may safely impose agreement on these relaxed rows. -/
def matchingPairRows (project : Nat → Nat) (contract : Contract) : List Signature :=
  (contract.events.map fun a => projectSignature project a.signature) ++
    (contract.events.flatMap fun a =>
      (contract.events.filter (overlaps a)).map fun b =>
        projectSignature project (a.signature.xor b.signature))

private theorem projected_singleton_mem {contract : Contract} {project : Nat → Nat}
    {a : Event} (ha : a ∈ contract.events) :
    projectSignature project (parity [a]) ∈ matchingPairRows project contract := by
  apply List.mem_append.mpr
  left
  exact List.mem_map.mpr ⟨a, ha, by simp [parity, Signature.xor]⟩

private theorem projected_pair_mem {contract : Contract} {project : Nat → Nat}
    {a b : Event} (ha : a ∈ contract.events) (hb : b ∈ contract.events)
    (hover : overlaps a b = true) :
    projectSignature project (parity [a,b]) ∈ matchingPairRows project contract := by
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, hover⟩, ?_⟩⟩
  simp [parity, Signature.xor]

private theorem xor_zero_means_eq {x y : Nat} (h : x ^^^ y = 0) : x = y := by
  calc
    x = (x ^^^ y) ^^^ y := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    _ = y := by rw [h, Nat.zero_xor]

private theorem no_logical_if_pair_rows_agree {contract : Contract} {project : Nat → Nat}
    (h : SignatureAgreement (matchingPairRows project contract))
    {witness left right : List Event} (hp : witness.Perm (left ++ right))
    (hl : projectSignature project (parity left) ∈ matchingPairRows project contract)
    (hr : projectSignature project (parity right) ∈ matchingPairRows project contract) :
    ¬ LogicalFault contract witness := by
  intro hlogic
  have hsplit := (parity_perm hp).trans (parity_append left right)
  have hd := hlogic.2.1
  rw [hsplit] at hd
  have heq : (parity left).detectors = (parity right).detectors := xor_zero_means_eq hd
  have hobs := h.2 _ hl _ hr (congrArg project heq)
  apply hlogic.2.2
  rw [hsplit]
  change (parity left).observables ^^^ (parity right).observables = 0
  change (parity left).observables = (parity right).observables at hobs
  rw [hobs, Nat.xor_self]

/-- Two overlapping pairs with the same full detector parity cannot have different
logical parity when the projected rows agree. No injectivity assumption on the projection is needed. -/
theorem no_logical_matching_four {contract : Contract} {project : Nat → Nat}
    (h : SignatureAgreement (matchingPairRows project contract))
    {a b c d : Event} (hm : (FourVertexGraph.ofEvents a b c d).hasMatching = true) :
    ¬ LogicalFault contract [a,b,c,d] := by
  intro hf
  have ha := hf.1.1 a (by simp)
  have hb := hf.1.1 b (by simp)
  have hc := hf.1.1 c (by simp)
  have hd := hf.1.1 d (by simp)
  simp only [FourVertexGraph.ofEvents, FourVertexGraph.hasMatching, Bool.or_eq_true,
    Bool.and_eq_true] at hm
  rcases hm with (⟨hab, hcd⟩ | ⟨hac, hbd⟩) | ⟨had, hbc⟩
  · exact no_logical_if_pair_rows_agree h (left := [a,b]) (right := [c,d])
      List.Perm.rfl (projected_pair_mem ha hb hab) (projected_pair_mem hc hd hcd) hf
  · exact no_logical_if_pair_rows_agree h (left := [a,c]) (right := [b,d])
      ((List.perm_middle (l₁ := [b])).cons a) (projected_pair_mem ha hc hac)
      (projected_pair_mem hb hd hbd) hf
  · exact no_logical_if_pair_rows_agree h (left := [a,d]) (right := [b,c])
      ((List.perm_middle (l₁ := [b,c])).cons a) (projected_pair_mem ha hd had)
      (projected_pair_mem hb hc hbc) hf

private theorem no_logical_overlapping_three {contract : Contract} {project : Nat → Nat}
    (h : SignatureAgreement (matchingPairRows project contract))
    {a b c : Event} (hm : overlaps a b = true ∨ overlaps a c = true ∨ overlaps b c = true) :
    ¬ LogicalFault contract [a,b,c] := by
  intro hf
  have ha := hf.1.1 a (by simp)
  have hb := hf.1.1 b (by simp)
  have hc := hf.1.1 c (by simp)
  rcases hm with hab | hac | hbc
  · exact no_logical_if_pair_rows_agree h (left := [a,b]) (right := [c])
      List.Perm.rfl (projected_pair_mem ha hb hab) (projected_singleton_mem hc) hf
  · exact no_logical_if_pair_rows_agree h (left := [a,c]) (right := [b])
      ((List.perm_middle (l₁ := [b])).cons a) (projected_pair_mem ha hc hac)
      (projected_singleton_mem hb) hf
  · exact no_logical_if_pair_rows_agree h (left := [a]) (right := [b,c])
      List.Perm.rfl (projected_singleton_mem ha) (projected_pair_mem hb hc hbc) hf

/-- Once the contract excludes shorter faults, an undetected logical triple
must contain an intersecting pair. The pair grouping then excludes it. -/
theorem excludesThrough_three_of_pair_agreement {contract : Contract} {project : Nat → Nat}
    (hshort : excludesThrough contract 2 = true)
    (h : SignatureAgreement (matchingPairRows project contract)) :
    excludesThrough contract 3 = true := by
  rw [excludesThrough_iff] at hshort ⊢
  intro w hw hf
  by_cases hs : w.length ≤ 2
  · exact hshort w hs hf
  have hlen : w.length = 3 := by omega
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c : Event, w = [a,b,c] := by
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ := w <;> simp_all
  by_cases hab : overlaps a b = true
  · exact no_logical_overlapping_three h (Or.inl hab) hf
  by_cases hac : overlaps a c = true
  · exact no_logical_overlapping_three h (Or.inr (Or.inl hac)) hf
  by_cases hbc : overlaps b c = true
  · exact no_logical_overlapping_three h (Or.inr (Or.inr hbc)) hf
  have hab0 : a.signature.detectors &&& b.signature.detectors = 0 := by
    simpa [overlaps] using hab
  have hac0 : a.signature.detectors &&& c.signature.detectors = 0 := by
    simpa [overlaps] using hac
  have hdisjoint : detectorSupport [a] &&& detectorSupport [b,c] = 0 := by
    simp [detectorSupport, Nat.and_or_distrib_left, hab0, hac0]
  rcases cheaper_of_disjoint_partition (left := [a]) (right := [b,c]) hf
      List.Perm.rfl (by simp) (by simp) hdisjoint with hleft | hright
  · exact hshort [a] (by simp) hleft.1
  · exact hshort [b,c] (by simp) hright.1

private def sortedMatchingPairRows (project : Nat → Nat) (contract : Contract) : List Signature :=
  (matchingPairRows project contract).mergeSort fun a b => decide (a.detectors ≤ b.detectors)

/-- Check every projected singleton/overlap row is present and the sorted groups agree. -/
def checkMatchingPairRows (project : Nat → Nat) (contract : Contract)
    (receipt : List Signature) : Bool :=
  decide (receipt = sortedMatchingPairRows project contract) && checkSortedSignatures receipt

theorem matchingPairRows_agreement_of_check {contract : Contract} {project : Nat → Nat}
    {receipt : List Signature} (h : checkMatchingPairRows project contract receipt = true) :
    SignatureAgreement (matchingPairRows project contract) := by
  simp only [checkMatchingPairRows, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, hc⟩ := h
  have ha := agreement_of_checkSortedSignatures hc
  have hp : (sortedMatchingPairRows project contract).Perm (matchingPairRows project contract) :=
    List.mergeSort_perm _ _
  exact ⟨fun a ha' => ha.1 a (hp.mem_iff.mpr ha'),
    fun a ha' b hb' => ha.2 a (hp.mem_iff.mpr ha') b (hp.mem_iff.mpr hb')⟩

theorem checkMatchingPairRows_excludesThree {contract : Contract} {project : Nat → Nat}
    {receipt : List Signature}
    (hshort : excludesThrough contract 2 = true)
    (h : checkMatchingPairRows project contract receipt = true) :
    excludesThrough contract 3 = true :=
  excludesThrough_three_of_pair_agreement hshort (matchingPairRows_agreement_of_check h)

/-- Matching and star receipts together exclude every admitted logical fault of cost at most four
once all faults of cost at most two have been excluded. -/
theorem checkMatchingPairRows_and_star_excludeFour {contract : Contract}
    {project : Nat → Nat} {receipt : List Signature}
    (hshort : excludesThrough contract 2 = true)
    (hpair : checkMatchingPairRows project contract receipt = true)
    (hstar : checkStarSignatures (contract.events.map Event.signature) = true) :
    excludesThrough contract 4 = true := by
  have hagree := matchingPairRows_agreement_of_check hpair
  exact excludesThrough_four_of_matching_and_star_check
    (excludesThrough_three_of_pair_agreement hshort hagree)
    (fun _ _ _ _ => no_logical_matching_four hagree) hstar

namespace Calibration

private def matchingTestEvent (position detectorMask observableMask : Nat) : Event :=
  ⟨⟨⟨position, 0⟩, 0⟩, ⟨detectorMask, observableMask⟩⟩

private def matchingReceiptContract : Contract :=
  ⟨[matchingTestEvent 0 1 1, matchingTestEvent 1 3 0], by decide⟩

private def completeMatchingReceipt : List Signature :=
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨3, 0⟩]

private theorem matching_receipt_exact :
    sortedMatchingPairRows id matchingReceiptContract = completeMatchingReceipt := by
  simp [sortedMatchingPairRows, matchingPairRows, matchingReceiptContract, matchingTestEvent,
    projectSignature, overlaps, Signature.xor, completeMatchingReceipt, List.mergeSort]

theorem matching_check_rejects_missing_row :
    checkMatchingPairRows id matchingReceiptContract completeMatchingReceipt = true ∧
      checkSortedSignatures completeMatchingReceipt.tail = true ∧
      checkMatchingPairRows id matchingReceiptContract completeMatchingReceipt.tail = false := by
  simp only [checkMatchingPairRows, matching_receipt_exact]
  decide

private def projectionCollisionContract : Contract :=
  ⟨[matchingTestEvent 0 1 1], by decide⟩

private def projectionCollisionReceipt : List Signature := [⟨1, 1⟩, ⟨1, 0⟩]

theorem matching_check_rejects_mixed_projection :
    sortedMatchingPairRows (fun _ => 1) projectionCollisionContract = projectionCollisionReceipt ∧
      checkMatchingPairRows (fun _ => 1) projectionCollisionContract projectionCollisionReceipt =
        false := by
  have heq : sortedMatchingPairRows (fun _ => 1) projectionCollisionContract =
      projectionCollisionReceipt := by
    simp [sortedMatchingPairRows, matchingPairRows, projectionCollisionContract, matchingTestEvent,
      projectSignature, overlaps, Signature.xor, projectionCollisionReceipt, List.mergeSort]
  refine ⟨heq, ?_⟩
  simp only [checkMatchingPairRows, heq]
  decide

end Calibration

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
