import SKEFTHawking.FaultTolerance.CircuitFaultMatchingCertificate

/-!
# Indexed matching-pair coverage for circuit fault certificates

The highest common detector bit assigns each overlapping pair of distinct
signatures to one bucket. A projected pair uses the XOR of its precomputed
detector keys. Every shard checks the same lookup, so a collision between
shards with different observables causes rejection.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

/-- An XOR projection with one coefficient per listed detector bit. -/
def xorDetectorProjection (coefficients : List (Nat × Nat)) (mask : Nat) : Nat :=
  coefficients.foldr
    (fun (bit, coefficient) result => if mask.testBit bit then coefficient ^^^ result else result)
    0

theorem xorDetectorProjection_xor (coefficients : List (Nat × Nat)) (a b : Nat) :
    xorDetectorProjection coefficients (a ^^^ b) =
      xorDetectorProjection coefficients a ^^^ xorDetectorProjection coefficients b := by
  induction coefficients with
  | nil => simp [xorDetectorProjection]
  | cons head tail ih =>
    obtain ⟨bit, coefficient⟩ := head
    simp only [xorDetectorProjection, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_xor, ih]
    cases ha : a.testBit bit <;> cases hb : b.testBit bit <;> simp only [Bool.false_xor,
      Bool.true_xor, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false]
    · rw [← Nat.xor_assoc, Nat.xor_comm coefficient _, Nat.xor_assoc]
    · rw [Nat.xor_assoc]
    · rw [Nat.xor_assoc, ← Nat.xor_assoc _ coefficient, Nat.xor_comm _ coefficient,
        Nat.xor_assoc coefficient, ← Nat.xor_assoc coefficient coefficient, Nat.xor_self,
        Nat.zero_xor]

/-- A precomputed projected signature together with its unprojected detector mask. -/
structure IndexedMatchingSignature where
  fullDetectors : Nat
  projected : Signature

private def projectedRow (project : Nat → Nat) (row : Signature) : Signature :=
  ⟨project row.detectors, row.observables⟩

private def indexedRow (project : Nat → Nat) (row : Signature) : IndexedMatchingSignature :=
  ⟨row.detectors, projectedRow project row⟩

/-- Precompute the detector keys once per supplied signature. Equal event
signatures can use a single representative in the input pool. -/
def indexedMatchingPool (project : Nat → Nat) (pool : List Signature) :
    List IndexedMatchingSignature :=
  pool.map (indexedRow project)

private def commonBucket (a b : IndexedMatchingSignature) : Nat :=
  (a.fullDetectors &&& b.fullDetectors).log2

/-- An exact receipt lookup must give the claimed observable mask. Zero
projected detector masks must remain logically neutral. -/
def checkIndexedMatchingRow (lookup : Nat → Option Nat) (row : Signature) : Bool :=
  (lookup row.detectors == some row.observables) &&
    decide (row.detectors = 0 → row.observables = 0)

private def checkBucketPairs (lookup : Nat → Option Nat) (bit : Nat) :
    List IndexedMatchingSignature → Bool
  | [] => true
  | a :: rest =>
    rest.all (fun b =>
      if commonBucket a b = bit then checkIndexedMatchingRow lookup (a.projected.xor b.projected)
      else true) &&
      checkBucketPairs lookup bit rest

/-- Check unordered pairs owned by this bit directly against the receipt,
without materializing the pair list. -/
def checkIndexedMatchingBucket (lookup : Nat → Option Nat) (pool : List IndexedMatchingSignature)
    (bit : Nat) : Bool :=
  checkBucketPairs lookup bit (pool.filter fun a => a.fullDetectors.testBit bit)

/-- Check the detector width and singleton receipt; the neutral row accounts
for the XOR of two identical signatures. -/
def checkIndexedMatchingSingletons (width : Nat) (lookup : Nat → Option Nat)
    (pool : List IndexedMatchingSignature) : Bool :=
  checkIndexedMatchingRow lookup ⟨0, 0⟩ &&
    pool.all (fun row =>
      decide (row.fullDetectors < 2 ^ width) && checkIndexedMatchingRow lookup row.projected)

/-- Check any subset of detector buckets against the same lookup used for
the singleton and other bucket checks. -/
def checkIndexedMatchingShard (lookup : Nat → Option Nat) (pool : List IndexedMatchingSignature)
    (bits : List Nat) : Bool :=
  bits.all (checkIndexedMatchingBucket lookup pool)

private theorem projectedXor_comm (a b : IndexedMatchingSignature) :
    a.projected.xor b.projected = b.projected.xor a.projected := by
  simp only [Signature.xor, Nat.xor_comm]

private theorem check_of_bucketPair {lookup : Nat → Option Nat}
    {a b : IndexedMatchingSignature} {bit : Nat} {pool : List IndexedMatchingSignature}
    (ha : a ∈ pool) (hb : b ∈ pool) (hne : a ≠ b) (hbit : commonBucket a b = bit)
    (hcheck : checkBucketPairs lookup bit pool = true) :
    checkIndexedMatchingRow lookup (a.projected.xor b.projected) = true := by
  induction pool with
  | nil => simp at ha
  | cons first rest ih =>
    have ⟨hfirst, hrest⟩ := (Bool.and_eq_true _ _).mp hcheck
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hb with rfl | hbt
      · exact (hne rfl).elim
      · simpa only [if_pos hbit] using (List.all_eq_true.mp hfirst) b hbt
    · rcases List.mem_cons.mp hb with rfl | hbt
      · have hswap : commonBucket b a = bit := by
          simpa only [commonBucket, Nat.and_comm] using hbit
        rw [projectedXor_comm a b]
        simpa only [if_pos hswap] using (List.all_eq_true.mp hfirst) a hat
      · exact ih hat hbt hrest

private theorem indexedRow_injective (project : Nat → Nat) :
    Function.Injective (indexedRow project) := by
  intro a b h
  have hd := congrArg IndexedMatchingSignature.fullDetectors h
  have ho := congrArg (fun r => r.projected.observables) h
  cases a
  cases b
  congr

private theorem projectedRow_pair {project : Nat → Nat}
    (hproject : ∀ a b, project (a ^^^ b) = project a ^^^ project b) (a b : Signature) :
    projectedRow project (a.xor b) = (indexedRow project a).projected.xor
      (indexedRow project b).projected := by
  simp only [projectedRow, indexedRow, Signature.xor, hproject]

private theorem receipt_of_indexedPair {width : Nat} {project : Nat → Nat}
    {lookup : Nat → Option Nat} {pool : List Signature} {shards : List (List Nat)}
    (hproject : ∀ a b, project (a ^^^ b) = project a ^^^ project b)
    (hsingle : checkIndexedMatchingSingletons width lookup (indexedMatchingPool project pool) =
      true)
    (hcover : List.range width ⊆ shards.flatten)
    (hchecks : ∀ bits ∈ shards,
      checkIndexedMatchingShard lookup (indexedMatchingPool project pool) bits = true)
    {a b : Signature} (ha : a ∈ pool) (hb : b ∈ pool)
    (hcommon : a.detectors &&& b.detectors ≠ 0) :
    checkIndexedMatchingRow lookup (projectedRow project (a.xor b)) = true := by
  have hsingle' := (Bool.and_eq_true _ _).mp hsingle
  by_cases heq : a = b
  · subst b
    have hzero := hproject 0 0
    simp only [Nat.xor_self] at hzero
    simpa only [projectedRow, Signature.xor, Nat.xor_self, hzero] using hsingle'.1
  let bit := (a.detectors &&& b.detectors).log2
  have hprojectA : indexedRow project a ∈ indexedMatchingPool project pool :=
    List.mem_map_of_mem ha
  have hprojectB : indexedRow project b ∈ indexedMatchingPool project pool :=
    List.mem_map_of_mem hb
  have habit : a.detectors.testBit bit = true ∧ b.detectors.testBit bit = true := by
    have hbit := Nat.testBit_log2 hcommon
    rw [Nat.testBit_and, Bool.and_eq_true] at hbit
    exact hbit
  have hwidthA := (Bool.and_eq_true _ _).mp
    ((List.all_eq_true.mp hsingle'.2) _ hprojectA)
  have hamask : a.detectors < 2 ^ width := of_decide_eq_true hwidthA.1
  have hwidth : bit < width := (Nat.log2_lt hcommon).mpr (Nat.lt_of_le_of_lt Nat.and_le_left hamask)
  obtain ⟨bits, hbits, hbit⟩ := List.mem_flatten.mp (hcover (List.mem_range.mpr hwidth))
  have hbucket := (List.all_eq_true.mp (hchecks bits hbits)) bit hbit
  rw [projectedRow_pair hproject]
  exact check_of_bucketPair (List.mem_filter.mpr ⟨hprojectA, habit.1⟩)
    (List.mem_filter.mpr ⟨hprojectB, habit.2⟩)
    (fun h => heq (indexedRow_injective project h)) rfl hbucket

/-- The original event list is covered by the signature pool. Each common
detector bit must occur in a checked shard, even if several fault locations
share a signature. No injectivity hypothesis is needed for the projection. -/
theorem matchingPairRows_agreement_of_indexedShards {contract : Contract}
    {width : Nat} {project : Nat → Nat} {lookup : Nat → Option Nat}
    {pool : List Signature} {shards : List (List Nat)}
    (hpool : contract.events.map Event.signature ⊆ pool)
    (hproject : ∀ a b, project (a ^^^ b) = project a ^^^ project b)
    (hsingle : checkIndexedMatchingSingletons width lookup (indexedMatchingPool project pool) =
      true)
    (hcover : List.range width ⊆ shards.flatten)
    (hchecks : ∀ bits ∈ shards,
      checkIndexedMatchingShard lookup (indexedMatchingPool project pool) bits = true) :
    SignatureAgreement (matchingPairRows project contract) := by
  have hrow (row : Signature) (hr : row ∈ matchingPairRows project contract) :
      checkIndexedMatchingRow lookup row = true := by
    unfold matchingPairRows at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      have hin : indexedRow project a.signature ∈ indexedMatchingPool project pool :=
        List.mem_map_of_mem (hpool (List.mem_map_of_mem ha))
      exact ((Bool.and_eq_true _ _).mp
        ((List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hsingle).2) _ hin)).2
    · obtain ⟨a, ha, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hb, hcommon⟩ := List.mem_filter.mp hb
      exact receipt_of_indexedPair hproject hsingle hcover hchecks
        (hpool (List.mem_map_of_mem ha)) (hpool (List.mem_map_of_mem hb))
        (of_decide_eq_true hcommon)
  simp only [checkIndexedMatchingRow, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hrow
  exact ⟨fun row h => (hrow row h).2, fun a ha b hb heq =>
    Option.some.inj ((hrow a ha).1.symm.trans (heq ▸ (hrow b hb).1))⟩

/-- Combine checked matching buckets with the existing cost-two and star
certificates to exclude faults of cost at most four. -/
theorem excludesThrough_four_of_indexedMatchingShards {contract : Contract}
    {width : Nat} {project : Nat → Nat} {lookup : Nat → Option Nat}
    {pool : List Signature} {shards : List (List Nat)}
    (hpool : contract.events.map Event.signature ⊆ pool)
    (hproject : ∀ a b, project (a ^^^ b) = project a ^^^ project b)
    (hsingle : checkIndexedMatchingSingletons width lookup (indexedMatchingPool project pool) =
      true)
    (hcover : List.range width ⊆ shards.flatten)
    (hchecks : ∀ bits ∈ shards,
      checkIndexedMatchingShard lookup (indexedMatchingPool project pool) bits = true)
    (hshort : excludesThrough contract 2 = true)
    (hstar : checkStarSignatures (contract.events.map Event.signature) = true) :
    excludesThrough contract 4 = true := by
  have hagree := matchingPairRows_agreement_of_indexedShards hpool hproject hsingle hcover hchecks
  exact excludesThrough_four_of_matching_and_star_check
    (excludesThrough_three_of_pair_agreement hshort hagree)
    (fun _ _ _ _ => no_logical_matching_four hagree) hstar

namespace Calibration

private def benignPool : List Signature := [⟨1, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩]

private def benignLookup (key : Nat) : Option Nat :=
  if key ≤ 6 then some 0 else none

theorem indexedMatching_checks_distinct_shards :
    checkIndexedMatchingSingletons 3 benignLookup (indexedMatchingPool id benignPool) = true ∧
    checkIndexedMatchingShard benignLookup (indexedMatchingPool id benignPool) [0, 1] = true ∧
    checkIndexedMatchingShard benignLookup (indexedMatchingPool id benignPool) [2] = true := by
  decide +kernel

theorem indexedMatching_rejects_missing_pair_key :
    let lookup := fun key => if key = 2 then none else benignLookup key
    checkIndexedMatchingSingletons 3 lookup (indexedMatchingPool id benignPool) = true ∧
    checkIndexedMatchingShard lookup (indexedMatchingPool id benignPool) [0] = false := by
  decide +kernel

theorem indexedMatching_rejects_undersized_width :
    checkIndexedMatchingSingletons 2 benignLookup (indexedMatchingPool id benignPool) = false := by
  decide +kernel

private def conflictingPool : List Signature := [⟨1, 1⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩]

private def leftShardLookup (key : Nat) : Option Nat :=
  if key = 1 ∨ key = 2 then some 1 else benignLookup key

theorem indexedMatching_rejects_cross_shard_conflict :
    checkIndexedMatchingSingletons 3 leftShardLookup
      (indexedMatchingPool id conflictingPool) = true ∧
    checkIndexedMatchingShard leftShardLookup (indexedMatchingPool id conflictingPool) [0] =
      true ∧
    checkIndexedMatchingShard leftShardLookup (indexedMatchingPool id conflictingPool) [2] =
      false := by
  decide +kernel

theorem indexedMatching_checks_pairs_only_at_highest_common_bit :
    let lookup : Nat → Option Nat := fun _ => none
    let pair := indexedMatchingPool id [⟨3, 1⟩, ⟨7, 0⟩]
    checkIndexedMatchingBucket lookup pair 0 = true ∧
    checkIndexedMatchingBucket lookup pair 1 = false ∧
    checkIndexedMatchingBucket lookup (indexedMatchingPool id [⟨1, 1⟩, ⟨2, 0⟩]) 0 = true := by
  decide +kernel

private def matchingEvent (position : Nat) (row : Signature) : Event :=
  ⟨⟨⟨position, 0⟩, 0⟩, row⟩

private def duplicateContract : Contract :=
  ⟨[matchingEvent 0 ⟨1, 0⟩, matchingEvent 1 ⟨1, 0⟩, matchingEvent 2 ⟨3, 0⟩,
    matchingEvent 3 ⟨4, 0⟩, matchingEvent 4 ⟨6, 0⟩], by decide⟩

theorem indexedMatching_covers_duplicate_event_signatures :
    excludesThrough duplicateContract 4 = true := by
  apply excludesThrough_four_of_indexedMatchingShards (width := 3) (project := id)
    (lookup := benignLookup) (pool := benignPool) (shards := [[0, 1], [2]])
  · change (⟨1, 0⟩ :: benignPool) ⊆ benignPool
    intro row hrow
    rcases List.mem_cons.mp hrow with rfl | hrow
    · simp [benignPool]
    · exact hrow
  · intro a b
    rfl
  · exact indexedMatching_checks_distinct_shards.1
  · intro bit hbit
    have hlt := List.mem_range.mp hbit
    have hcases : bit = 0 ∨ bit = 1 ∨ bit = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  · intro bits hbits
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbits
    rcases hbits with rfl | rfl
    · exact indexedMatching_checks_distinct_shards.2.1
    · exact indexedMatching_checks_distinct_shards.2.2
  · decide +kernel
  · decide +kernel

theorem indexedMatching_rejects_projected_collision :
    let project := xorDetectorProjection [(0, 1), (1, 1)]
    let pool := indexedMatchingPool project [⟨1, 0⟩, ⟨2, 1⟩]
    checkIndexedMatchingSingletons 2 benignLookup pool = false := by
  decide +kernel

end Calibration

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
