import SKEFTHawking.FaultTolerance.CircuitFaultDistanceShort

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

def SignaturesInRange (lo hi : Nat) (rows : List Signature) : Prop :=
  ∀ row ∈ rows, lo ≤ row.detectors ∧ row.detectors < hi

def RangedSignatureAgreement (lo hi : Nat) (rows : List Signature) : Prop :=
  SignatureAgreement rows ∧ SignaturesInRange lo hi rows

def checkSignatureRange (lo hi : Nat) (rows : List Signature) : Bool :=
  checkSortedSignatures rows &&
    rows.all (fun row => decide (lo ≤ row.detectors ∧ row.detectors < hi))

theorem rangedAgreement_of_checkSignatureRange {lo hi : Nat} {rows : List Signature}
    (h : checkSignatureRange lo hi rows = true) : RangedSignatureAgreement lo hi rows := by
  simp only [checkSignatureRange, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨agreement_of_checkSortedSignatures h.1, h.2⟩

theorem rangedAgreement_append {lo mid hi : Nat} {left right : List Signature}
    (hlo : lo ≤ mid) (hhi : mid ≤ hi)
    (hl : RangedSignatureAgreement lo mid left) (hr : RangedSignatureAgreement mid hi right) :
    RangedSignatureAgreement lo hi (left ++ right) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact hl.1.1 s h
    · exact hr.1.1 s h
  · intro a ha b hb hab
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · exact hl.1.2 a ha b hb hab
    · exact (Nat.not_lt_of_ge (hr.2 b hb).1 (hab ▸ (hl.2 a ha).2)).elim
    · exact (Nat.not_lt_of_ge (hr.2 a ha).1 (hab.symm ▸ (hl.2 b hb).2)).elim
    · exact hr.1.2 a ha b hb hab
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact ⟨(hl.2 s h).1, Nat.lt_of_lt_of_le (hl.2 s h).2 hhi⟩
    · exact ⟨Nat.le_trans hlo (hr.2 s h).1, (hr.2 s h).2⟩

example : checkSignatureRange 0 1 [⟨1, 0⟩] = false := by decide +kernel

#print axioms rangedAgreement_of_checkSignatureRange
#print axioms rangedAgreement_append

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
