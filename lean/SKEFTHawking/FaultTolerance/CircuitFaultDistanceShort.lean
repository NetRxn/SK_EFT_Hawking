import SKEFTHawking.FaultTolerance.CircuitFaultDistance

/-!
# A grouped-signature check for exclusion through cost two

The grouping projects the event inventory to signatures and keeps every copy, including
identical signatures from different locations. Checking a grouping suffices for the
location-constrained contract because the projected check covers every admitted event.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

/-- Zero detector masks have zero observable mask, and a detector mask fixes the observable mask. -/
def SignatureAgreement (signatures : List Signature) : Prop :=
  (∀ s ∈ signatures, s.detectors = 0 → s.observables = 0) ∧
    ∀ a ∈ signatures, ∀ b ∈ signatures, a.detectors = b.detectors → a.observables = b.observables

private theorem eq_of_nat_xor_zero {x y : Nat} (h : x ^^^ y = 0) : x = y := by
  calc
    x = (x ^^^ y) ^^^ y := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    _ = y := by rw [h, Nat.zero_xor]

/-- Agreement excludes every admitted zero-, one-, or two-event logical fault. -/
theorem excludesThrough_two_of_agreement {contract : Contract}
    (h : SignatureAgreement (contract.events.map Event.signature)) :
    excludesThrough contract 2 = true := by
  apply (excludesThrough_iff contract 2).mpr
  intro witness hlength hfault
  have hmem (event : Event) (he : event ∈ witness) :
      event.signature ∈ contract.events.map Event.signature :=
    List.mem_map.mpr ⟨event, hfault.1.1 event he, rfl⟩
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ := witness
  · exact hfault.2.2 rfl
  · have hzero := hfault.2.1
    simp only [parity, Signature.xor, Nat.xor_zero] at hzero
    have hobs := h.1 a.signature (hmem a (by simp)) hzero
    exact hfault.2.2 (by simpa only [parity, Signature.xor, Nat.xor_zero] using hobs)
  · have hzero := hfault.2.1
    simp only [parity, Signature.xor, Nat.xor_zero] at hzero
    have hobs := h.2 a.signature (hmem a (by simp)) b.signature (hmem b (by simp))
      (eq_of_nat_xor_zero hzero)
    apply hfault.2.2
    simp only [parity, Signature.xor, Nat.xor_zero, hobs, Nat.xor_self]
  · simp only [List.length_cons] at hlength
    omega

private def InOrder (a b : Signature) : Prop :=
  a.detectors ≤ b.detectors ∧ (a.detectors = b.detectors → a.observables = b.observables)

private instance (a b : Signature) : Decidable (InOrder a b) := by
  unfold InOrder
  infer_instance

private theorem inOrder_trans {a b c : Signature} (hab : InOrder a b) (hbc : InOrder b c) :
    InOrder a c := by
  refine ⟨Nat.le_trans hab.1 hbc.1, fun hac => ?_⟩
  have hba : b.detectors ≤ a.detectors := hac ▸ hbc.1
  have hab' := Nat.le_antisymm hab.1 hba
  exact (hab.2 hab').trans (hbc.2 (hab'.symm.trans hac))

private def checkAdjacent (previous : Signature) : List Signature → Bool
  | [] => true
  | next :: rest => decide (InOrder previous next) && checkAdjacent next rest

/-- A linear scan of a receipt checks detector order, consecutive agreement and zero masks. -/
def checkSortedSignatures (signatures : List Signature) : Bool :=
  signatures.all (fun s => decide (s.detectors = 0 → s.observables = 0)) &&
    match signatures with
    | [] => true
    | first :: rest => checkAdjacent first rest

private theorem pairwise_of_checkAdjacent {first : Signature} {rest : List Signature}
    (h : checkAdjacent first rest = true) : (first :: rest).Pairwise InOrder := by
  induction rest generalizing first with
  | nil => simp
  | cons next rest ih =>
    simp only [checkAdjacent, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := ih h.2
    refine List.pairwise_cons.mpr ⟨?_, hp⟩
    intro other hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact h.1
    · exact inOrder_trans h.1 ((List.pairwise_cons.mp hp).1 other hmem)

private theorem agrees_of_pairwise {signatures : List Signature}
    (h : signatures.Pairwise InOrder) {a b : Signature}
    (ha : a ∈ signatures) (hb : b ∈ signatures) (hd : a.detectors = b.detectors) :
    a.observables = b.observables := by
  induction h with
  | nil => simp at ha
  | cons hhead htail ih =>
    rcases List.mem_cons.mp ha with hea | hamem
    · subst a
      rcases List.mem_cons.mp hb with heb | hbmem
      · subst b
        rfl
      · exact (hhead _ hbmem).2 hd
    · rcases List.mem_cons.mp hb with heb | hbmem
      · subst b
        exact ((hhead _ hamem).2 hd.symm).symm
      · exact ih hamem hbmem

theorem agreement_of_checkSortedSignatures {signatures : List Signature}
    (h : checkSortedSignatures signatures = true) : SignatureAgreement signatures := by
  simp only [checkSortedSignatures, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun a ha b hb hd => ?_⟩
  cases signatures with
  | nil => simp at ha
  | cons first rest => exact agrees_of_pairwise (pairwise_of_checkAdjacent h.2) ha hb hd

-- Both recursions use explicit fuel so the checker can reduce on concrete masks in the kernel.
-- The public entry point supplies the inventory length. The zero-fuel cases preserve all rows.
private def mergeDetectorGroups : Nat → List Signature → List Signature → List Signature
  | 0, left, right => left ++ right
  | _ + 1, [], right => right
  | _ + 1, left, [] => left
  | fuel + 1, a :: left, b :: right =>
    if a.detectors ≤ b.detectors then a :: mergeDetectorGroups fuel left (b :: right)
    else b :: mergeDetectorGroups fuel (a :: left) right

private theorem mergeDetectorGroups_perm (fuel : Nat) (left right : List Signature) :
    (mergeDetectorGroups fuel left right).Perm (left ++ right) := by
  induction fuel generalizing left right with
  | zero => exact List.Perm.rfl
  | succ fuel ih =>
    cases left with
    | nil => exact List.Perm.rfl
    | cons a left =>
      cases right with
      | nil => simp [mergeDetectorGroups]
      | cons b right =>
        by_cases hab : a.detectors ≤ b.detectors
        · simpa only [mergeDetectorGroups, if_pos hab, List.cons_append] using
            (ih left (b :: right)).cons a
        · simpa only [mergeDetectorGroups, if_neg hab] using
            ((ih (a :: left) right).cons b).trans (List.perm_middle (l₁ := a :: left)).symm

private def sortDetectorGroups : Nat → List Signature → List Signature
  | 0, signatures => signatures
  | _ + 1, [] => []
  | _ + 1, [s] => [s]
  | fuel + 1, a :: b :: rest =>
    let signatures := a :: b :: rest
    let size := signatures.length
    let half := size / 2
    mergeDetectorGroups size (sortDetectorGroups fuel (signatures.take half))
      (sortDetectorGroups fuel (signatures.drop half))

private theorem sortDetectorGroups_perm (fuel : Nat) (signatures : List Signature) :
    (sortDetectorGroups fuel signatures).Perm signatures := by
  induction fuel generalizing signatures with
  | zero => exact List.Perm.rfl
  | succ fuel ih =>
    obtain _ | ⟨a, _ | ⟨b, rest⟩⟩ := signatures
    · exact List.Perm.rfl
    · exact List.Perm.rfl
    · let signatures := a :: b :: rest
      let size := signatures.length
      let half := size / 2
      let left := signatures.take half
      let right := signatures.drop half
      change (mergeDetectorGroups size (sortDetectorGroups fuel left)
        (sortDetectorGroups fuel right)).Perm signatures
      exact (mergeDetectorGroups_perm _ _ _).trans
        (((ih left).append (ih right)).trans
          (List.take_append_drop half signatures ▸ List.Perm.rfl))

/-- Stably merge the inventory's signatures in detector-mask order. -/
def groupedSignatures (contract : Contract) : List Signature :=
  let signatures := contract.events.map Event.signature
  sortDetectorGroups signatures.length signatures

theorem groupedSignatures_perm (contract : Contract) :
    (groupedSignatures contract).Perm (contract.events.map Event.signature) :=
  sortDetectorGroups_perm _ _

/-- Check a receipt against the grouped projection of the entire event inventory. -/
def checkGrouping (contract : Contract) (receipt : List Signature) : Bool :=
  decide (receipt = groupedSignatures contract) && checkSortedSignatures receipt

/-- The canonical grouping can also be checked directly, without a separate receipt. -/
theorem grouped_scan_sound {contract : Contract}
    (h : checkSortedSignatures (groupedSignatures contract) = true) :
    excludesThrough contract 2 = true := by
  have hagrees := agreement_of_checkSortedSignatures h
  have hperm := groupedSignatures_perm contract
  apply excludesThrough_two_of_agreement
  exact ⟨fun s hs => hagrees.1 s (hperm.mem_iff.mpr hs),
    fun a ha b hb => hagrees.2 a (hperm.mem_iff.mpr ha) b (hperm.mem_iff.mpr hb)⟩

theorem checkGrouping_sound {contract : Contract} {receipt : List Signature}
    (h : checkGrouping contract receipt = true) : excludesThrough contract 2 = true := by
  simp only [checkGrouping, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, hcheck⟩ := h
  exact grouped_scan_sound hcheck

namespace Calibration

private def eventWithMasks (location detectors observables : Nat) : Event :=
  ⟨⟨⟨location, 0⟩, 0⟩, ⟨detectors, observables⟩⟩

private def agreeingContract : Contract :=
  ⟨[eventWithMasks 0 3 1, eventWithMasks 1 1 0, eventWithMasks 2 3 1,
    eventWithMasks 3 0 0], by decide⟩

private def agreeingReceipt : List Signature := [⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 1⟩, ⟨3, 1⟩]

theorem duplicate_signatures_grouped :
    Admissible agreeingContract [eventWithMasks 0 3 1, eventWithMasks 2 3 1] ∧
      checkGrouping agreeingContract agreeingReceipt = true ∧
      excludesThrough agreeingContract 2 = true :=
  ⟨by decide, by decide, checkGrouping_sound (receipt := agreeingReceipt) (by decide)⟩

private def conflictingContract : Contract :=
  ⟨[eventWithMasks 0 3 1, eventWithMasks 1 3 0], by decide⟩

theorem detector_agreement_violation_rejected :
    checkGrouping conflictingContract [⟨3, 1⟩, ⟨3, 0⟩] = false ∧
      replay conflictingContract conflictingContract.events = true := by
  decide

theorem forged_grouping_rejected :
    let omitted : List Signature := [⟨3, 1⟩]
    checkSortedSignatures omitted = true ∧ checkGrouping conflictingContract omitted = false := by
  decide

private def zeroDetectorContract : Contract := ⟨[eventWithMasks 0 0 1], by decide⟩

theorem zero_detector_logical_rejected :
    checkGrouping zeroDetectorContract [⟨0, 1⟩] = false ∧
      replay zeroDetectorContract zeroDetectorContract.events = true := by
  decide

end Calibration

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
