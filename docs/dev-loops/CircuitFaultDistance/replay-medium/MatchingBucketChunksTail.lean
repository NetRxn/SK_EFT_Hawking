namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

private def checkBucketPrefix (lookup : Nat → Option Nat) (bit : Nat) :
    Nat → List IndexedMatchingSignature → Bool
  | 0, _ | _ + 1, [] => true
  | count + 1, a :: rest =>
    rest.all (fun b =>
      if commonBucket a b = bit then checkIndexedMatchingRow lookup (a.projected.xor b.projected)
      else true) &&
      checkBucketPrefix lookup bit count rest

private theorem checkBucketPairs_eq_prefix_and_tail (lookup : Nat → Option Nat) (bit count : Nat)
    (rows : List IndexedMatchingSignature) :
    checkBucketPairs lookup bit rows =
      (checkBucketPrefix lookup bit count rows && checkBucketPairs lookup bit (rows.drop count)) := by
  induction count generalizing rows with
  | zero => simp [checkBucketPrefix]
  | succ count ih =>
    cases rows with
    | nil => simp [checkBucketPrefix, checkBucketPairs]
    | cons head rest =>
      simp only [checkBucketPrefix, checkBucketPairs, List.drop_succ_cons, Bool.and_assoc]
      rw [← ih]

/-- Restrict the first endpoint of each unordered pair to a window in the filtered
bucket. Check its second endpoint against the entire following suffix. -/
def checkIndexedMatchingBucketChunk (lookup : Nat → Option Nat)
    (pool : List IndexedMatchingSignature) (bit start count : Nat) : Bool :=
  checkBucketPrefix lookup bit count ((pool.filter fun a => a.fullDetectors.testBit bit).drop start)

def checkIndexedMatchingBucketTail (lookup : Nat → Option Nat)
    (pool : List IndexedMatchingSignature) (bit start : Nat) : Bool :=
  checkBucketPairs lookup bit ((pool.filter fun a => a.fullDetectors.testBit bit).drop start)

theorem matchingBucketTail_of_chunk_and_tail {lookup : Nat → Option Nat}
    {pool : List IndexedMatchingSignature} {bit start count : Nat}
    (here : checkIndexedMatchingBucketChunk lookup pool bit start count = true)
    (rest : checkIndexedMatchingBucketTail lookup pool bit (start + count) = true) :
    checkIndexedMatchingBucketTail lookup pool bit start = true := by
  unfold checkIndexedMatchingBucketTail at rest ⊢
  rw [checkBucketPairs_eq_prefix_and_tail _ _ count, List.drop_drop]
  rw [← checkIndexedMatchingBucketChunk, here]
  simpa only [Bool.true_and] using rest

theorem matchingBucketTail_empty {lookup : Nat → Option Nat}
    {pool : List IndexedMatchingSignature} {bit bound : Nat}
    (hbound : (pool.filter fun a => a.fullDetectors.testBit bit).length ≤ bound) :
    checkIndexedMatchingBucketTail lookup pool bit bound = true := by
  rw [checkIndexedMatchingBucketTail, List.drop_eq_nil_of_le hbound]
  rfl

theorem checkIndexedMatchingBucket_of_tail {lookup : Nat → Option Nat}
    {pool : List IndexedMatchingSignature} {bit : Nat}
    (h : checkIndexedMatchingBucketTail lookup pool bit 0 = true) :
    checkIndexedMatchingBucket lookup pool bit = true := h

#print axioms matchingBucketTail_of_chunk_and_tail
#print axioms matchingBucketTail_empty
#print axioms checkIndexedMatchingBucket_of_tail

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
