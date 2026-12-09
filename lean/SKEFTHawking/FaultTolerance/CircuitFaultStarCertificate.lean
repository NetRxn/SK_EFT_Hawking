import SKEFTHawking.FaultTolerance.CircuitFaultDistanceWeightFour
import Std.Data.TreeMap.Lemmas

/-!
# Exact star cases at cost four

The three leaves of an undetected detector-overlap star partition the hub mask.
Two disjoint subset leaves fix the third by XOR. The check groups observable
masks by their full detector masks and covers every such remainder in the input.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

/-- The detector mask left after accounting for the first two leaves. -/
def starRemainder (hub first second : Nat) : Nat :=
  hub ^^^ (first ^^^ second)

/-- Two nonempty disjoint subsets of the hub determine the third nonempty leaf. -/
structure StarMaskPartition (hub first second third : Nat) : Prop where
  firstNonzero : first ≠ 0
  secondNonzero : second ≠ 0
  thirdNonzero : third ≠ 0
  firstSubset : first &&& hub = first
  secondSubset : second &&& hub = second
  disjoint : first &&& second = 0
  remainder : third = starRemainder hub first second

private theorem star_bit_of_zero_parity : ∀ hub a b c : Bool,
    (a && b) = false → (a && c) = false → (b && c) = false →
    (hub ^^ (a ^^ (b ^^ c))) = false →
      (a && hub) = a ∧ (b && hub) = b ∧ c = (hub ^^ (a ^^ b)) := by
  intro hub a b c
  cases hub <;> cases a <;> cases b <;> cases c <;> decide

private theorem star_bit_partition : ∀ hub a b c : Bool,
    (a && hub) = a → (b && hub) = b → (a && b) = false →
    c = (hub ^^ (a ^^ b)) →
      (c && hub) = c ∧ (a && c) = false ∧ (b && c) = false ∧
        hub = (a || (b || c)) := by
  decide

/-- Under zero detector parity, the disjoint nonzero leaves yield the exact complement. -/
theorem starMaskPartition_of_zero_parity {hub a b c : Nat}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a &&& b = 0) (hac : a &&& c = 0) (hbc : b &&& c = 0)
    (hzero : hub ^^^ (a ^^^ (b ^^^ c)) = 0) : StarMaskPartition hub a b c := by
  have bit (i : Nat) {x y : Nat} (h : x = y) : x.testBit i = y.testBit i :=
    congrArg (fun v : Nat => v.testBit i) h
  have atBit (i : Nat) := star_bit_of_zero_parity
    (hub.testBit i) (a.testBit i) (b.testBit i) (c.testBit i)
    (by simpa only [Nat.testBit_and, Nat.zero_testBit] using bit i hab)
    (by simpa only [Nat.testBit_and, Nat.zero_testBit] using bit i hac)
    (by simpa only [Nat.testBit_and, Nat.zero_testBit] using bit i hbc)
    (by simpa only [Nat.testBit_xor, Nat.zero_testBit] using bit i hzero)
  refine ⟨ha, hb, hc, Nat.eq_of_testBit_eq fun i => ?_,
    Nat.eq_of_testBit_eq fun i => ?_, hab, Nat.eq_of_testBit_eq fun i => ?_⟩
  · simpa only [Nat.testBit_and] using (atBit i).1
  · simpa only [Nat.testBit_and] using (atBit i).2.1
  · simpa only [starRemainder, Nat.testBit_xor] using (atBit i).2.2

theorem StarMaskPartition.zero_detector_xor {hub a b c : Nat} (h : StarMaskPartition hub a b c) :
    hub ^^^ (a ^^^ (b ^^^ c)) = 0 := by
  rw [← Nat.xor_assoc a b c, ← Nat.xor_assoc hub (a ^^^ b) c]
  change starRemainder hub a b ^^^ c = 0
  rw [h.remainder, Nat.xor_self]

/-- The complement is a subset and completes a pairwise disjoint union of the hub. -/
theorem StarMaskPartition.disjoint_union {hub a b c : Nat} (h : StarMaskPartition hub a b c) :
    c &&& hub = c ∧ a &&& c = 0 ∧ b &&& c = 0 ∧ hub = a ||| (b ||| c) := by
  have bit (i : Nat) {x y : Nat} (h : x = y) : x.testBit i = y.testBit i :=
    congrArg (fun v : Nat => v.testBit i) h
  have atBit (i : Nat) := star_bit_partition
    (hub.testBit i) (a.testBit i) (b.testBit i) (c.testBit i)
    (by simpa only [Nat.testBit_and] using bit i h.firstSubset)
    (by simpa only [Nat.testBit_and] using bit i h.secondSubset)
    (by simpa only [Nat.testBit_and, Nat.zero_testBit] using bit i h.disjoint)
    (by simpa only [starRemainder, Nat.testBit_xor] using bit i h.remainder)
  refine ⟨Nat.eq_of_testBit_eq fun i => ?_, Nat.eq_of_testBit_eq fun i => ?_,
    Nat.eq_of_testBit_eq fun i => ?_, Nat.eq_of_testBit_eq fun i => ?_⟩
  · simpa only [Nat.testBit_and] using (atBit i).1
  · simpa only [Nat.testBit_and, Nat.zero_testBit] using (atBit i).2.1
  · simpa only [Nat.testBit_and, Nat.zero_testBit] using (atBit i).2.2.1
  · simpa only [Nat.testBit_or] using (atBit i).2.2.2

/-- A nonempty exact partition has the three hub edges and no leaf-to-leaf edge. -/
theorem StarMaskPartition.isStar {hub a b c : Event}
    (h : StarMaskPartition hub.signature.detectors a.signature.detectors
      b.signature.detectors c.signature.detectors) :
    (FourVertexGraph.ofEvents hub a b c).isStar = true := by
  obtain ⟨hc, hac, hbc, _⟩ := h.disjoint_union
  have adjacent {center leaf : Nat} (hsub : leaf &&& center = leaf) (hnz : leaf ≠ 0) :
      center &&& leaf ≠ 0 := by
    rwa [Nat.and_comm, hsub]
  have hha := adjacent h.firstSubset h.firstNonzero
  have hhb := adjacent h.secondSubset h.secondNonzero
  have hhc := adjacent hc h.thirdNonzero
  simp [FourVertexGraph.ofEvents, FourVertexGraph.isStar, overlaps, hha, hhb, hhc, h.disjoint,
    hac, hbc]

private def CenteredStar (hub a b c : Event) : Prop :=
  overlaps hub a = true ∧ overlaps hub b = true ∧ overlaps hub c = true ∧
    overlaps a b = false ∧ overlaps a c = false ∧ overlaps b c = false

private theorem overlap_symm (a b : Event) : overlaps a b = overlaps b a := by
  unfold overlaps
  rw [Nat.and_comm]

private theorem choose_star_center {a b c d : Event}
    (h : (FourVertexGraph.ofEvents a b c d).isStar = true) :
    ∃ hub x y z, [a, b, c, d].Perm [hub, x, y, z] ∧ CenteredStar hub x y z := by
  simp only [FourVertexGraph.ofEvents, FourVertexGraph.isStar, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', and_assoc] at h
  rcases h with ((ha | hb) | hc) | hd
  · exact ⟨a, b, c, d, List.Perm.rfl, ha⟩
  · exact ⟨b, a, c, d, List.perm_middle (l₁ := [a]), by
      simpa only [CenteredStar, overlap_symm b a] using hb⟩
  · exact ⟨c, a, b, d, List.perm_middle (l₁ := [a, b]), by
      simpa only [CenteredStar, overlap_symm c a, overlap_symm c b] using hc⟩
  · exact ⟨d, a, b, c, List.perm_middle (l₁ := [a, b, c]), by
      simpa only [CenteredStar, overlap_symm d a, overlap_symm d b, overlap_symm d c] using hd⟩

/-- A zero-detector star receipt in any order can be reordered into a hub and three leaves. -/
theorem starMaskPartition_of_isStar {a b c d : Event}
    (hstar : (FourVertexGraph.ofEvents a b c d).isStar = true)
    (hzero : (parity [a, b, c, d]).detectors = 0) :
    ∃ hub x y z, [a, b, c, d].Perm [hub, x, y, z] ∧
      StarMaskPartition hub.signature.detectors x.signature.detectors
        y.signature.detectors z.signature.detectors := by
  obtain ⟨hub, x, y, z, hperm, hcenter⟩ := choose_star_center hstar
  rw [parity_perm hperm] at hzero
  simp only [parity, Signature.xor, Nat.xor_zero] at hzero
  simp only [CenteredStar, overlaps, decide_eq_true_eq, decide_eq_false_iff_not, Decidable.not_not] at hcenter
  obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := hcenter
  have nonzero {h q : Nat} (hover : h &&& q ≠ 0) : q ≠ 0 :=
    fun hq => hover (by rw [hq, Nat.and_zero])
  exact ⟨hub, x, y, z, hperm,
    starMaskPartition_of_zero_parity (nonzero hx) (nonzero hy) (nonzero hz) hxy hxz hyz hzero⟩

private def groupedObservables (signatures : List Signature) : Std.TreeMap Nat (List Nat) :=
  signatures.reverse.foldl (fun groups signature =>
    groups.insert signature.detectors (signature.observables :: groups.getD signature.detectors [])) ∅

private theorem groupedObservables_cons (signature : Signature) (rest : List Signature) :
    groupedObservables (signature :: rest) =
      (groupedObservables rest).insert signature.detectors
        (signature.observables :: (groupedObservables rest).getD signature.detectors []) := by
  simp only [groupedObservables, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem mem_groupedObservables_iff {signatures : List Signature} {mask observable : Nat} :
    observable ∈ (groupedObservables signatures).getD mask [] ↔
      ∃ signature ∈ signatures, signature.detectors = mask ∧ signature.observables = observable := by
  induction signatures with
  | nil => simp [groupedObservables, Std.TreeMap.getD_emptyc]
  | cons signature rest ih =>
    simp only [groupedObservables_cons, Std.TreeMap.getD_insert, Nat.compare_eq_eq]
    by_cases hs : signature.detectors = mask
    · simp [hs, ih, eq_comm (a := observable) (b := signature.observables)]
    · simp [hs, ih]

private def eligibleStarLeaf (hub leaf : Signature) : Bool :=
  decide (leaf.detectors ≠ 0 ∧ leaf.detectors &&& hub.detectors = leaf.detectors)

private def checkStarLeafPair (groups : Std.TreeMap Nat (List Nat)) (hub first second : Signature) :
    Bool :=
  if first.detectors &&& second.detectors = 0 then
    let thirdMask := starRemainder hub.detectors first.detectors second.detectors
    if thirdMask = 0 then true else
      (groups.getD thirdMask []).all fun thirdObs =>
        decide (hub.observables ^^^ (first.observables ^^^ (second.observables ^^^ thirdObs)) = 0)
  else true

/-- Inspect every hub, each ordered pair of eligible leaves, and the exact remainder group.
Sources and location restrictions are relaxed in this signature-level check. -/
def checkStarSignatures (signatures : List Signature) : Bool :=
  let groups := groupedObservables signatures
  signatures.all fun hub =>
    let leaves := signatures.filter (eligibleStarLeaf hub)
    leaves.all fun first => leaves.all (checkStarLeafPair groups hub first)

theorem checkStarSignatures_iff (signatures : List Signature) :
    checkStarSignatures signatures = true ↔
      ∀ hub ∈ signatures, ∀ a ∈ signatures, ∀ b ∈ signatures, ∀ c ∈ signatures,
        StarMaskPartition hub.detectors a.detectors b.detectors c.detectors →
          hub.observables ^^^ (a.observables ^^^ (b.observables ^^^ c.observables)) = 0 := by
  simp only [checkStarSignatures, List.all_eq_true, List.mem_filter,
    eligibleStarLeaf, decide_eq_true_eq]
  constructor
  · intro h hub hhub a ha b hb c hc hstar
    have hpair := h hub hhub a ⟨ha, hstar.firstNonzero, hstar.firstSubset⟩
      b ⟨hb, hstar.secondNonzero, hstar.secondSubset⟩
    simp only [checkStarLeafPair, if_pos hstar.disjoint, ← hstar.remainder,
      if_neg hstar.thirdNonzero, List.all_eq_true, decide_eq_true_eq] at hpair
    exact hpair c.observables (mem_groupedObservables_iff.mpr ⟨c, hc, rfl, rfl⟩)
  · intro h hub hhub a ha b hb
    unfold checkStarLeafPair
    split
    · rename_i hab
      dsimp only
      split
      · rfl
      · rename_i hnonzero
        rw [List.all_eq_true]
        intro observables hmem
        obtain ⟨c, hc, hmask, hobs⟩ := mem_groupedObservables_iff.mp hmem
        apply decide_eq_true
        rw [← hobs]
        exact h hub hhub a ha.1 b hb.1 c hc
          ⟨ha.2.1, hb.2.1, by simpa only [hmask] using hnonzero, ha.2.2, hb.2.2, hab, hmask⟩
    · rfl

/-- An accepted signature check excludes every admitted logical fault in the star branch. -/
theorem checkStarBranch_sound {contract : Contract} {a b c d : Event}
    (hcheck : checkStarSignatures (contract.events.map Event.signature) = true)
    (hstar : (FourVertexGraph.ofEvents a b c d).isStar = true) :
    ¬ LogicalFault contract [a, b, c, d] := by
  intro hfault
  obtain ⟨hub, x, y, z, hperm, hpart⟩ := starMaskPartition_of_isStar hstar hfault.2.1
  have hmem (event : Event) (hm : event ∈ [hub, x, y, z]) :
      event.signature ∈ contract.events.map Event.signature :=
    List.mem_map.mpr ⟨event, hfault.1.1 event (hperm.mem_iff.mpr hm), rfl⟩
  have hzero := (checkStarSignatures_iff _).mp hcheck hub.signature (hmem hub (by simp))
    x.signature (hmem x (by simp)) y.signature (hmem y (by simp)) z.signature (hmem z (by simp)) hpart
  apply hfault.2.2
  rw [parity_perm hperm]
  simpa only [parity, Signature.xor, Nat.xor_zero] using hzero

/-- Compose the star check with a matching-branch proof and a checked exclusion through three. -/
theorem excludesThrough_four_of_matching_and_star_check {contract : Contract}
    (hthree : excludesThrough contract 3 = true)
    (hmatching : ∀ a b c d, (FourVertexGraph.ofEvents a b c d).hasMatching = true →
      ¬ LogicalFault contract [a, b, c, d])
    (hstar : checkStarSignatures (contract.events.map Event.signature) = true) :
    excludesThrough contract 4 = true := by
  apply (excludesThrough_four_iff hthree).mpr
  intro a b c d hgraph
  rw [Bool.or_eq_true] at hgraph
  rcases hgraph with hm | hs
  · exact hmatching a b c d hm
  · exact checkStarBranch_sound hstar hs

private def groupedAnchors (anchor : Signature → Nat) (signatures : List Signature) :
    Std.TreeMap Nat (List Signature) :=
  signatures.reverse.foldl (fun groups signature =>
    let key := anchor signature
    groups.insert key (signature :: groups.getD key [])) ∅

private theorem groupedAnchors_cons (anchor : Signature → Nat) (signature : Signature)
    (rest : List Signature) : groupedAnchors anchor (signature :: rest) =
      (groupedAnchors anchor rest).insert (anchor signature)
        (signature :: (groupedAnchors anchor rest).getD (anchor signature) []) := by
  simp only [groupedAnchors, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem mem_groupedAnchors_iff {anchor : Signature → Nat}
    {signatures : List Signature} {bit : Nat} {leaf : Signature} :
    leaf ∈ (groupedAnchors anchor signatures).getD bit [] ↔
      leaf ∈ signatures ∧ anchor leaf = bit := by
  induction signatures with
  | nil => simp [groupedAnchors, Std.TreeMap.getD_emptyc]
  | cons signature rest ih =>
    simp only [groupedAnchors_cons, Std.TreeMap.getD_insert, Nat.compare_eq_eq]
    by_cases h : anchor signature = bit
    · rw [if_pos h, h, List.mem_cons, ih, List.mem_cons, or_and_right]
      have hs : (leaf = signature ∧ anchor leaf = bit) ↔ leaf = signature :=
        ⟨And.left, fun heq => ⟨heq, (congrArg anchor heq).trans h⟩⟩
      rw [hs]
    · simp only [if_neg h, ih, List.mem_cons, or_and_right]
      simp [show ¬ (leaf = signature ∧ anchor leaf = bit) from fun ⟨rfl, ha⟩ => h ha]

private def anchoredLeafPool (width : Nat) (groups : Std.TreeMap Nat (List Signature))
    (hub : Signature) : List Signature :=
  (List.range width).flatMap fun bit =>
    if hub.detectors.testBit bit then groups.getD bit [] else []

private theorem mem_anchoredLeafPool_of_subset {width : Nat} {anchor : Signature → Nat}
    {signatures : List Signature} {hub leaf : Signature}
    (hm : leaf ∈ signatures) (hw : anchor leaf < width)
    (hbit : leaf.detectors.testBit (anchor leaf) = true)
    (hs : leaf.detectors &&& hub.detectors = leaf.detectors) :
    leaf ∈ anchoredLeafPool width (groupedAnchors anchor signatures) hub := by
  have hh := congrArg (fun n => n.testBit (anchor leaf)) hs
  simp only [Nat.testBit_and, hbit, Bool.true_and] at hh
  exact List.mem_flatMap.mpr
    ⟨anchor leaf, List.mem_range.mpr hw, by
      simp only [if_pos hh, mem_groupedAnchors_iff, hm, and_self]⟩

/-- A leaf with nonzero detector mask must contain its given anchor bit. A hub
only visits leaf buckets for bits present in its own mask. -/
def checkAnchoredStarSignatures (width : Nat) (anchor : Signature → Nat)
    (signatures : List Signature) : Bool :=
  (signatures.all fun leaf => decide (leaf.detectors = 0 ∨
    anchor leaf < width ∧ leaf.detectors.testBit (anchor leaf) = true)) &&
  let byAnchor := groupedAnchors anchor signatures
  let byMask := groupedObservables signatures
  signatures.all fun hub =>
    let leaves := (anchoredLeafPool width byAnchor hub).filter (eligibleStarLeaf hub)
    leaves.all fun first => leaves.all (checkStarLeafPair byMask hub first)

theorem checkStarSignatures_of_anchored {width : Nat} {anchor : Signature → Nat}
    {signatures : List Signature}
    (h : checkAnchoredStarSignatures width anchor signatures = true) :
    checkStarSignatures signatures = true := by
  rw [checkStarSignatures_iff]
  simp only [checkAnchoredStarSignatures, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_filter, eligibleStarLeaf] at h
  obtain ⟨hanchors, hchecks⟩ := h
  intro hub hhub a ha b hb c hc hstar
  have eligible (leaf : Signature) (hm : leaf ∈ signatures) (hnz : leaf.detectors ≠ 0)
      (hsub : leaf.detectors &&& hub.detectors = leaf.detectors) :
      leaf ∈ anchoredLeafPool width (groupedAnchors anchor signatures) hub ∧
        leaf.detectors ≠ 0 ∧ leaf.detectors &&& hub.detectors = leaf.detectors := by
    obtain ⟨hw, hbit⟩ := (hanchors leaf hm).resolve_left hnz
    exact ⟨mem_anchoredLeafPool_of_subset hm hw hbit hsub, hnz, hsub⟩
  have hpair := hchecks hub hhub a (eligible a ha hstar.firstNonzero hstar.firstSubset)
    b (eligible b hb hstar.secondNonzero hstar.secondSubset)
  simp only [checkStarLeafPair, if_pos hstar.disjoint, ← hstar.remainder,
    if_neg hstar.thirdNonzero, List.all_eq_true, decide_eq_true_eq] at hpair
  exact hpair c.observables (mem_groupedObservables_iff.mpr ⟨c, hc, rfl, rfl⟩)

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

private theorem xorDetectorProjection_zero (coefficients : List (Nat × Nat)) :
    xorDetectorProjection coefficients 0 = 0 := by
  simpa only [Nat.xor_self] using xorDetectorProjection_xor coefficients 0 0

private def setBitsDescending (mask : Nat) : List Nat :=
  if h : mask = 0 then [] else
    let high := mask.log2
    high :: setBitsDescending (mask % 2 ^ high)
termination_by mask
decreasing_by
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    ((Nat.le_log2 (by assumption)).mp (Nat.le_refl _))

private theorem mem_setBitsDescending (mask index : Nat) :
    index ∈ setBitsDescending mask ↔ mask.testBit index = true := by
  rw [setBitsDescending]
  split
  · rename_i h
    simp [h]
  · rename_i h
    have ht := mem_setBitsDescending (mask % 2 ^ mask.log2) index
    simp only [List.mem_cons, ht, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    rcases Nat.lt_trichotomy index mask.log2 with hlt | heq | hgt
    · simp [hlt, Nat.ne_of_lt hlt]
    · subst index
      simp [Nat.testBit_log2 h]
    · have hbit := Nat.testBit_lt_two_pow ((Nat.log2_lt h).mp hgt)
      simp [hbit, Nat.ne_of_gt hgt]
termination_by mask
decreasing_by
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    ((Nat.le_log2 (by assumption)).mp (Nat.le_refl _))

private def sparseAnchoredLeafPool (width : Nat) (groups : Std.TreeMap Nat (List Signature))
    (hub : Signature) : List Signature :=
  (setBitsDescending hub.detectors).flatMap fun bit =>
    if bit < width then groups.getD bit [] else []

private theorem mem_sparseAnchoredLeafPool_of_subset {width : Nat} {anchor : Signature → Nat}
    {signatures : List Signature} {hub leaf : Signature}
    (hm : leaf ∈ signatures) (hw : anchor leaf < width)
    (hbit : leaf.detectors.testBit (anchor leaf) = true)
    (hs : leaf.detectors &&& hub.detectors = leaf.detectors) :
    leaf ∈ sparseAnchoredLeafPool width (groupedAnchors anchor signatures) hub := by
  have hh := congrArg (fun n => n.testBit (anchor leaf)) hs
  simp only [Nat.testBit_and, hbit, Bool.true_and] at hh
  exact List.mem_flatMap.mpr
    ⟨anchor leaf, (mem_setBitsDescending _ _).mpr hh, by
      simp only [if_pos hw, mem_groupedAnchors_iff, hm, and_self]⟩

/-- Verify the anchor ID of each nonzero detector mask in the signature pool. -/
def checkLinearStarAnchors (width : Nat) (anchor : Signature → Nat)
    (signatures : List Signature) : Bool :=
  signatures.all fun leaf => decide (leaf.detectors = 0 ∨
    anchor leaf < width ∧ leaf.detectors.testBit (anchor leaf) = true)

/-- Check each nominated hub against every eligible leaf in the original signature pool. -/
def checkLinearAnchoredStarShard (width : Nat) (anchor : Signature → Nat)
    (coefficients : Nat → List (Nat × Nat)) (signatures hubs : List Signature) : Bool :=
  let groups := groupedAnchors anchor signatures
  hubs.all fun hub =>
    let project := xorDetectorProjection (coefficients hub.detectors)
    decide (project hub.detectors = hub.observables) &&
    ((sparseAnchoredLeafPool width groups hub).filter (eligibleStarLeaf hub)).all fun leaf =>
      decide (project leaf.detectors = leaf.observables)

/-- A hub-specific linear rule checks each hub and its eligible leaves. -/
def checkLinearAnchoredStars (width : Nat) (anchor : Signature → Nat)
    (coefficients : Nat → List (Nat × Nat)) (signatures : List Signature) : Bool :=
  checkLinearStarAnchors width anchor signatures &&
    checkLinearAnchoredStarShard width anchor coefficients signatures signatures

theorem checkStarSignatures_of_linearStarShards {width : Nat} {anchor : Signature → Nat}
    {coefficients : Nat → List (Nat × Nat)} {signatures : List Signature}
    {shards : List (List Signature)}
    (hanchors : checkLinearStarAnchors width anchor signatures = true)
    (hcover : signatures ⊆ shards.flatten)
    (hchecks : ∀ hubs ∈ shards,
      checkLinearAnchoredStarShard width anchor coefficients signatures hubs = true) :
    checkStarSignatures signatures = true := by
  rw [checkStarSignatures_iff]
  simp only [checkLinearStarAnchors, List.all_eq_true, decide_eq_true_eq] at hanchors
  intro hub hhub a ha b hb c hc hstar
  obtain ⟨hubs, hknown, hhere⟩ := List.mem_flatten.mp (hcover hhub)
  have hcheck := hchecks hubs hknown
  simp only [checkLinearAnchoredStarShard, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_filter, eligibleStarLeaf] at hcheck
  have covers (leaf : Signature) (hm : leaf ∈ signatures) (hnz : leaf.detectors ≠ 0)
      (hsub : leaf.detectors &&& hub.detectors = leaf.detectors) :
      leaf ∈ sparseAnchoredLeafPool width (groupedAnchors anchor signatures) hub ∧
        leaf.detectors ≠ 0 ∧ leaf.detectors &&& hub.detectors = leaf.detectors := by
    obtain ⟨hw, hbit⟩ := (hanchors leaf hm).resolve_left hnz
    exact ⟨mem_sparseAnchoredLeafPool_of_subset hm hw hbit hsub, hnz, hsub⟩
  obtain ⟨hhubMap, hleafMap⟩ := hcheck hub hhere
  have hA := hleafMap a (covers a ha hstar.firstNonzero hstar.firstSubset)
  have hB := hleafMap b (covers b hb hstar.secondNonzero hstar.secondSubset)
  have hC := hleafMap c (covers c hc hstar.thirdNonzero hstar.disjoint_union.1)
  have hzero := congrArg (xorDetectorProjection (coefficients hub.detectors)) hstar.zero_detector_xor
  simpa only [xorDetectorProjection_xor, xorDetectorProjection_zero, hhubMap, hA, hB, hC] using hzero

theorem checkStarSignatures_of_linearAnchored {width : Nat} {anchor : Signature → Nat}
    {coefficients : Nat → List (Nat × Nat)} {signatures : List Signature}
    (h : checkLinearAnchoredStars width anchor coefficients signatures = true) :
    checkStarSignatures signatures = true := by
  obtain ⟨ha, hs⟩ := Bool.and_eq_true_iff.mp h
  exact checkStarSignatures_of_linearStarShards (shards := [signatures]) ha
    (fun _ hin => by simpa using hin) (by simpa using hs)

namespace Calibration

private def starTestEvent (position detectors observables : Nat) : Event :=
  ⟨⟨⟨position, 0⟩, 0⟩, ⟨detectors, observables⟩⟩

private def starHub := starTestEvent 0 7 7
private def starFirst := starTestEvent 1 1 2
private def starSecond := starTestEvent 2 2 4
private def starThird := starTestEvent 3 4 1
private def starChangedThird := starTestEvent 4 4 0
private def starNeutral := starTestEvent 5 0 0

theorem star_check_accepts_benign :
    let events := [starFirst, starSecond, starThird, starHub]
    (FourVertexGraph.ofEvents starFirst starSecond starThird starHub).isStar = true ∧
      parity events = ⟨0, 0⟩ ∧
      checkStarSignatures ((starNeutral :: events).map Event.signature) = true := by
  decide +kernel

private def logicalStarContract : Contract :=
  ⟨[starFirst, starSecond, starChangedThird, starHub], by decide⟩

theorem star_check_rejects_logical :
    (FourVertexGraph.ofEvents starFirst starSecond starChangedThird starHub).isStar = true ∧
      checkStarSignatures (logicalStarContract.events.map Event.signature) = false ∧
      ExactDistance logicalStarContract 4 :=
  ⟨by decide, by decide +kernel,
    checkDistance_sound (witness := logicalStarContract.events) (by decide)⟩

theorem star_check_rejects_conflicting_alias :
    checkStarSignatures
      ([starFirst, starSecond, starThird, starChangedThird, starHub].map Event.signature) = false := by
  decide +kernel

private def calibrationAnchor (signature : Signature) : Nat :=
  if signature.detectors.testBit 0 then 0
  else if signature.detectors.testBit 1 then 1
  else if signature.detectors.testBit 2 then 2
  else 3

theorem anchored_star_checks_anchor_coverage :
    let signatures := [starNeutral, starFirst, starSecond, starThird, starHub].map Event.signature
    checkAnchoredStarSignatures 3 calibrationAnchor signatures = true ∧
      checkAnchoredStarSignatures 3 (fun _ => 0) signatures = false ∧
      checkAnchoredStarSignatures 2 calibrationAnchor signatures = false := by
  decide +kernel

theorem anchored_star_rejects_logical :
    checkAnchoredStarSignatures 3 calibrationAnchor
      (logicalStarContract.events.map Event.signature) = false := by
  decide +kernel

private def linearStarControlCoefficients (_ : Nat) : List (Nat × Nat) := [(0, 2), (1, 4), (2, 1)]

private def benignLinearStarControl : List Signature :=
  [starNeutral, starFirst, starSecond, starThird, starHub].map Event.signature

theorem linear_anchored_star_accepts_benign :
    checkLinearAnchoredStars 3 calibrationAnchor linearStarControlCoefficients
      benignLinearStarControl = true := by
  decide +kernel

theorem linear_anchored_star_refuses_changed_leaf :
    checkLinearAnchoredStars 3 calibrationAnchor linearStarControlCoefficients
      ([starNeutral, starFirst, starSecond, starChangedThird, starHub].map Event.signature) =
        false := by
  decide +kernel

theorem linear_anchored_star_refuses_uncovered_anchor :
    checkLinearAnchoredStars 3 (fun _ => 3) linearStarControlCoefficients
      benignLinearStarControl = false := by
  decide +kernel

theorem linear_anchored_star_refuses_missing_hub_certificate :
    checkLinearAnchoredStars 3 calibrationAnchor
      (fun hub => if hub = 7 then [] else linearStarControlCoefficients hub)
      benignLinearStarControl = false := by
  decide +kernel

end Calibration

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
