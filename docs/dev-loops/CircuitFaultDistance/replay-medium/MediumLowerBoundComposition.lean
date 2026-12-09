import SKEFTHawking.FaultTolerance.CircuitFaultIndexedMatching
import SKEFTHawking.FaultTolerance.CircuitFaultStaticLinearStar

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

/-- Duplicates and receipt order do not affect checked agreement. -/
theorem SignatureAgreement.of_subset {a b : List Signature} (h : SignatureAgreement b)
    (hab : a ⊆ b) : SignatureAgreement a :=
  ⟨fun s hs => h.1 s (hab hs), fun s hs t ht => h.2 s (hab hs) t (hab ht)⟩

/-- Every possible star in a contracted event list is also a star candidate
in any covering signature pool. -/
theorem checkStarSignatures_of_subset {a b : List Signature}
    (hab : a ⊆ b) (h : checkStarSignatures b = true) :
    checkStarSignatures a = true := by
  apply (checkStarSignatures_iff a).mpr
  intro hub hh x hx y hy z hz hp
  exact (checkStarSignatures_iff b).mp h hub (hab hh) x (hab hx) y (hab hy) z (hab hz) hp

/-- Independent certificate layouts can be joined through explicit coverage
of every contracted source signature. -/
theorem excludesThrough_four_of_covered_pools {contract : Contract}
    {shortPool matchingPool : List Signature}
    {index : StaticStarIndex} {size count width : Nat} {project : Nat → Nat}
    {lookup : Nat → Option Nat} {shards : List (List Nat)}
    (hshortPool : contract.events.map Event.signature ⊆ shortPool)
    (hmatchingPool : contract.events.map Event.signature ⊆ matchingPool)
    (hstarPool : contract.events.map Event.signature ⊆ indexedStarPool index)
    (hshort : SignatureAgreement shortPool)
    (hproject : ∀ a b, project (a ^^^ b) = project a ^^^ project b)
    (hsingle : checkIndexedMatchingSingletons width lookup (indexedMatchingPool project matchingPool) =
      true)
    (hcover : List.range width ⊆ shards.flatten)
    (hshards : ∀ bits ∈ shards,
      checkIndexedMatchingShard lookup (indexedMatchingPool project matchingPool) bits = true)
    (hchunkSize : 0 < size) (hchunkBound : explicitStarBucketBound index ≤ count * size)
    (hanchors : checkStaticStarAnchors index = true)
    (hchunks : ∀ block < count,
      checkStaticLinearStarShard index (explicitStarHubChunk index size block) = true) :
    excludesThrough contract 4 = true := by
  refine excludesThrough_four_of_indexedMatchingShards hmatchingPool hproject hsingle hcover hshards
    (excludesThrough_two_of_agreement (hshort.of_subset hshortPool)) ?_
  exact checkStarSignatures_of_subset hstarPool
    (checkStarSignatures_of_explicitStarChunks hchunkSize hchunkBound hanchors hchunks)

#print axioms SignatureAgreement.of_subset
#print axioms checkStarSignatures_of_subset
#print axioms excludesThrough_four_of_covered_pools

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
