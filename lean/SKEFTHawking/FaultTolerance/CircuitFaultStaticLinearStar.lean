import SKEFTHawking.FaultTolerance.CircuitFaultIndexedMatching

/-!
# Explicit detector supports for linear star certificates

The sparse anchor index groups signatures by a verified detector bit. Each hub
carries its exact support and its own linear observable rule. Checking those data
directly avoids recomputing supports or constructing a table during replay.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

private theorem xorDetectorProjection_zero (coefficients : List (Nat × Nat)) :
    xorDetectorProjection coefficients 0 = 0 := by
  induction coefficients with
  | nil => rfl
  | cons row rest ih => rcases row with ⟨i, c⟩; simpa [xorDetectorProjection] using ih

private def eligibleStarLeaf (hub leaf : Signature) : Bool :=
  decide (leaf.detectors ≠ 0 ∧ leaf.detectors &&& hub.detectors = leaf.detectors)

/-- A hub signature, its detector-to-observable coefficients, and its detector support. -/
abbrev HubRow := Signature × List (Nat × Nat) × List Nat

inductive StaticStarIndex
  | leaf (members : List HubRow)
  | branch (even odd : StaticStarIndex)

private def StaticStarIndex.rows : StaticStarIndex → List HubRow
  | .leaf members => members
  | .branch even odd => even.rows ++ odd.rows

private def bucketRows : StaticStarIndex → Nat → List HubRow
  | .leaf members, i => if i = 0 then members else []
  | .branch even odd, i =>
    if i % 2 = 0 then bucketRows even (i / 2) else bucketRows odd (i / 2)

def indexedStarPool (buckets : StaticStarIndex) : List Signature :=
  buckets.rows.map Prod.fst

private def verifyAnchorPaths : StaticStarIndex → (Nat → Nat) → Bool
  | .leaf members, path => members.all fun row =>
    decide (row.1.detectors = 0 ∨ row.1.detectors.testBit (path 0) = true)
  | .branch even odd, path =>
    verifyAnchorPaths even (fun i => path (2 * i)) &&
    verifyAnchorPaths odd (fun i => path (2 * i + 1))

def checkStaticStarAnchors (buckets : StaticStarIndex) : Bool :=
  verifyAnchorPaths buckets id

private theorem verifiedAnchorPath {buckets : StaticStarIndex} {row : HubRow}
    {path : Nat → Nat} {i : Nat} (hv : verifyAnchorPaths buckets path = true)
    (hm : row ∈ bucketRows buckets i) :
    row.1.detectors = 0 ∨ row.1.detectors.testBit (path i) = true := by
  induction buckets generalizing path i with
  | leaf members =>
    by_cases hi : i = 0
    · subst i
      exact of_decide_eq_true (List.all_eq_true.mp hv row (by simpa [bucketRows] using hm))
    · simp [bucketRows, hi] at hm
  | branch even odd iheven ihodd =>
    have ⟨hven, hvod⟩ := Bool.and_eq_true_iff.mp hv
    by_cases he : i % 2 = 0
    · have e : 2 * (i / 2) = i := by omega
      have h := iheven (path := fun j => path (2 * j)) (i := i / 2) hven
        (by simpa [bucketRows, he] using hm)
      change row.1.detectors = 0 ∨ row.1.detectors.testBit (path (2 * (i / 2))) = true at h
      rw [e] at h
      exact h
    · have e : 2 * (i / 2) + 1 = i := by omega
      have h := ihodd (path := fun j => path (2 * j + 1)) (i := i / 2) hvod
        (by simpa [bucketRows, he] using hm)
      change row.1.detectors = 0 ∨ row.1.detectors.testBit (path (2 * (i / 2) + 1)) = true at h
      rw [e] at h
      exact h

private def maskFromBits (bits : List Nat) : Nat :=
  bits.foldr (fun bit rest => (1 <<< bit) ||| rest) 0

private theorem mem_maskFromBits (bits : List Nat) (index : Nat) :
    index ∈ bits ↔ (maskFromBits bits).testBit index = true := by
  induction bits with
  | nil => simp [maskFromBits]
  | cons bit tail ih =>
    simp only [maskFromBits, Nat.shiftLeft_eq, Nat.one_mul] at ih
    simp only [maskFromBits, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
    exact or_congr eq_comm ih

private def staticLeafRows (buckets : StaticStarIndex) (hub : Signature) (bits : List Nat) :
    List HubRow :=
  (bits.flatMap (bucketRows buckets)).filter (fun row => eligibleStarLeaf hub row.1)

def checkStaticLinearStarShard (buckets : StaticStarIndex) (hubs : List HubRow) : Bool :=
  hubs.all fun (hub, coeffs, bits) =>
    let project := xorDetectorProjection coeffs
    decide (maskFromBits bits = hub.detectors) &&
      (decide (project hub.detectors = hub.observables) &&
        (staticLeafRows buckets hub bits).all fun (leaf, _, _) =>
          decide (project leaf.detectors = leaf.observables))

def checkStaticLinearStars (buckets : StaticStarIndex) : Bool :=
  checkStaticStarAnchors buckets &&
    checkStaticLinearStarShard buckets buckets.rows

private theorem sourceRow_mem_bucket {buckets : StaticStarIndex} {row : HubRow}
    (hm : row ∈ buckets.rows) : ∃ i, row ∈ bucketRows buckets i := by
  induction buckets with
  | leaf members => exact ⟨0, by simpa [bucketRows, StaticStarIndex.rows] using hm⟩
  | branch even odd iheven ihodd =>
    rw [StaticStarIndex.rows, List.mem_append] at hm
    rcases hm with hleft | hright
    · obtain ⟨i, h⟩ := iheven hleft
      exact ⟨2 * i, by simpa [bucketRows, Nat.mul_comm 2 i] using h⟩
    · obtain ⟨i, h⟩ := ihodd hright
      have hmod : (2 * i + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * i + 1) / 2 = i := by omega
      exact ⟨2 * i + 1, by simpa [bucketRows, hmod, hdiv] using h⟩

private theorem staticLeaves_cover {buckets : StaticStarIndex} {hub leaf : Signature}
    {bits : List Nat} (hmask : maskFromBits bits = hub.detectors)
    (hanchors : checkStaticStarAnchors buckets = true)
    (hm : leaf ∈ indexedStarPool buckets) (hnz : leaf.detectors ≠ 0)
    (hsub : leaf.detectors &&& hub.detectors = leaf.detectors) :
    ∃ entry, (leaf, entry) ∈ staticLeafRows buckets hub bits := by
  change leaf ∈ (buckets.rows).map Prod.fst at hm
  obtain ⟨⟨entry, coeffs⟩, hrow, heq⟩ := List.mem_map.mp hm
  obtain ⟨i, hb⟩ := sourceRow_mem_bucket (buckets := buckets) hrow
  subst leaf
  have hbit : entry.detectors.testBit i = true :=
    (verifiedAnchorPath (path := id) hanchors hb).resolve_left hnz
  have hh := congrArg (fun n => n.testBit i) hsub
  simp only [Nat.testBit_and, hbit, Bool.true_and] at hh
  refine ⟨coeffs, List.mem_filter.mpr ⟨?_, by simp [eligibleStarLeaf, hnz, hsub]⟩⟩
  exact List.mem_flatMap.mpr ⟨i, (mem_maskFromBits bits i).mpr (hmask.symm ▸ hh), hb⟩

theorem checkStarSignatures_of_staticLinearShards {buckets : StaticStarIndex}
    {shards : List (List HubRow)} (hanchors : checkStaticStarAnchors buckets = true)
    (hcover : buckets.rows ⊆ shards.flatten)
    (hchecks : ∀ hubs ∈ shards, checkStaticLinearStarShard buckets hubs = true) :
    checkStarSignatures (indexedStarPool buckets) = true := by
  rw [checkStarSignatures_iff]
  intro hub hhub a ha b hb c hc hstar
  change hub ∈ (buckets.rows).map Prod.fst at hhub
  obtain ⟨⟨entry, coeffs, bits⟩, hrow, rfl⟩ := List.mem_map.mp hhub
  obtain ⟨hubs, known, incl⟩ := List.mem_flatten.mp (hcover hrow)
  have hchecked := List.all_eq_true.mp (hchecks hubs known) (entry, coeffs, bits) incl
  obtain ⟨hmask, hprojection⟩ := Bool.and_eq_true_iff.mp hchecked
  obtain ⟨hhubMap, hleafMap⟩ := Bool.and_eq_true_iff.mp hprojection
  have hv := of_decide_eq_true hmask
  obtain ⟨ac, ah⟩ := staticLeaves_cover hv hanchors ha hstar.firstNonzero hstar.firstSubset
  obtain ⟨bc, bh⟩ := staticLeaves_cover hv hanchors hb hstar.secondNonzero hstar.secondSubset
  obtain ⟨cc, ch⟩ := staticLeaves_cover hv hanchors hc hstar.thirdNonzero hstar.disjoint_union.1
  have hA := of_decide_eq_true (List.all_eq_true.mp hleafMap (a, ac) ah)
  have hB := of_decide_eq_true (List.all_eq_true.mp hleafMap (b, bc) bh)
  have hC := of_decide_eq_true (List.all_eq_true.mp hleafMap (c, cc) ch)
  have hzero := congrArg (xorDetectorProjection coeffs) hstar.zero_detector_xor
  simpa only [xorDetectorProjection_xor, xorDetectorProjection_zero, of_decide_eq_true hhubMap, hA, hB, hC]
    using hzero

theorem checkStarSignatures_of_staticLinear {buckets : StaticStarIndex}
    (h : checkStaticLinearStars buckets = true) :
    checkStarSignatures (indexedStarPool buckets) = true := by
  obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
  exact checkStarSignatures_of_staticLinearShards (shards := [buckets.rows]) ha
    (fun _ hin => by simpa using hin) (by simpa using hc)

def explicitStarBucketBound : StaticStarIndex → Nat
  | .leaf _ => 1
  | .branch even odd => 2 * max (explicitStarBucketBound even) (explicitStarBucketBound odd)

private theorem occurs_in_bounded_bucket {index : StaticStarIndex} {hub : HubRow}
    (h : hub ∈ index.rows) :
    ∃ i < explicitStarBucketBound index, hub ∈ bucketRows index i := by
  induction index with
  | leaf rows =>
    exact ⟨0, by simp [explicitStarBucketBound], by simpa [StaticStarIndex.rows, bucketRows] using h⟩
  | branch even odd iheven ihodd =>
    rw [StaticStarIndex.rows, List.mem_append] at h
    rcases h with hleft | hright
    · obtain ⟨i, hi, hm⟩ := iheven hleft
      have hmax := Nat.le_max_left (explicitStarBucketBound even) (explicitStarBucketBound odd)
      refine ⟨2 * i, by simp only [explicitStarBucketBound]; omega, ?_⟩
      simpa [bucketRows, Nat.mul_comm 2 i] using hm
    · obtain ⟨i, hi, hm⟩ := ihodd hright
      have hmax := Nat.le_max_right (explicitStarBucketBound even) (explicitStarBucketBound odd)
      have hodd : (2 * i + 1) % 2 ≠ 0 := by omega
      have hhalf : (2 * i + 1) / 2 = i := by omega
      refine ⟨2 * i + 1, by simp only [explicitStarBucketBound]; omega, ?_⟩
      simpa [bucketRows, hodd, hhalf] using hm

def explicitStarHubChunk (index : StaticStarIndex) (size block : Nat) : List HubRow :=
  (List.range size).flatMap (fun offset => bucketRows index (size * block + offset))

def explicitStarHubChunks (index : StaticStarIndex) (size count : Nat) : List (List HubRow) :=
  (List.range count).map (explicitStarHubChunk index size)

theorem explicitStarHubChunks_cover (index : StaticStarIndex) {size count : Nat}
    (hs : 0 < size) (hbound : explicitStarBucketBound index ≤ count * size) :
    index.rows ⊆ (explicitStarHubChunks index size count).flatten := by
  intro hub h
  obtain ⟨i, hi, hb⟩ := occurs_in_bounded_bucket h
  have hquotient : i / size < count := (Nat.div_lt_iff_lt_mul hs).mpr (Nat.lt_of_lt_of_le hi hbound)
  have hrem : i % size < size := Nat.mod_lt _ hs
  have hidx : size * (i / size) + (i % size) = i := by
    rw [Nat.add_comm, Nat.mod_add_div]
  apply List.mem_flatten.mpr
  refine ⟨explicitStarHubChunk index size (i / size),
    List.mem_map_of_mem (List.mem_range.mpr hquotient), ?_⟩
  exact List.mem_flatMap.mpr ⟨i % size, List.mem_range.mpr hrem, by rwa [hidx]⟩

theorem checkStarSignatures_of_explicitStarChunks {index : StaticStarIndex} {size count : Nat}
    (hs : 0 < size) (hbound : explicitStarBucketBound index ≤ count * size)
    (hanchors : checkStaticStarAnchors index = true)
    (hchecks : ∀ block < count,
      checkStaticLinearStarShard index (explicitStarHubChunk index size block) = true) :
    checkStarSignatures (indexedStarPool index) = true := by
  apply checkStarSignatures_of_staticLinearShards
    (shards := explicitStarHubChunks index size count) hanchors
  · exact explicitStarHubChunks_cover index hs hbound
  · intro hubs hm
    obtain ⟨block, hblock, rfl⟩ := List.mem_map.mp hm
    exact hchecks block (List.mem_range.mp hblock)

namespace Calibration

private def testCoefficients : List (Nat × Nat) := [(0, 2), (1, 4), (2, 1)]

private def referenceIndex : StaticStarIndex :=
  .branch
    (.branch (.leaf [(⟨1, 2⟩, testCoefficients, [0]), (⟨7, 7⟩, testCoefficients, [0, 1, 2])])
      (.leaf [(⟨4, 1⟩, testCoefficients, [2])]))
    (.branch (.leaf [(⟨2, 4⟩, testCoefficients, [1])]) (.leaf []))

theorem static_linear_star_accepts_exact_support :
    checkStaticLinearStars referenceIndex = true := by
  decide +kernel

theorem static_linear_star_refuses_incomplete_support :
    checkStaticLinearStarShard referenceIndex [(⟨7, 7⟩, testCoefficients, [0, 1])] = false := by
  decide +kernel

end Calibration

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
