import SKEFTHawking.FaultTolerance.CircuitFaultSpatialSource

/-!
# Detector paths for the star branch of four-fault exclusion

A path moves two endpoints by a common XOR. Full-pool matching makes each
move preserve their signed sum. Thus a terminal singleton or intersecting pair
can be compared to the hub and the remaining leaf. No assignment of observables
to detector-only intermediates is trusted. Matching restricted to source events
would not suffice when the pool contains additional signatures.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial

/-- Reached either an overlapping pair or a singleton sum. Every move and both
of its resulting endpoints must exist in the detector inventory. -/
def checkPath (p : List Nat) (x y : Nat) : List Nat → Bool
  | [] => decide (x &&& y ≠ 0 ∨ x ^^^ y ∈ p)
  | d :: ds => decide (d ∈ p ∧ x ^^^ d ∈ p ∧ y ^^^ d ∈ p) &&
      checkPath p (x ^^^ d) (y ^^^ d) ds

/-- One of the three leaf pairs must admit a path. Only detector masks occur here. -/
def StarPaths (p : List Nat) : Prop :=
  ∀ h ∈ p, ∀ a ∈ p, ∀ b ∈ p, ∀ c ∈ p, StarMaskPartition h a b c →
    ∃ ds, checkPath p b c ds = true ∨ checkPath p a c ds = true ∨ checkPath p a b ds = true

private theorem single_row {c : Contract} {a : Signature} (ha : a ∈ c.events.map Event.signature) :
    a ∈ matchingPairRows id c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, hx, rfl⟩))

private theorem pair_row {c : Contract} {a b : Signature}
    (ha : a ∈ c.events.map Event.signature) (hb : b ∈ c.events.map Event.signature)
    (hov : a.detectors &&& b.detectors ≠ 0) : a.xor b ∈ matchingPairRows id c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr
    ⟨y, List.mem_filter.mpr ⟨hy, decide_eq_true hov⟩, rfl⟩⟩))

private theorem cancel_move (x y d : Nat) : (x ^^^ d) ^^^ (y ^^^ d) = x ^^^ y := by
  rw [Nat.xor_comm y d, ← Nat.xor_assoc, Nat.xor_assoc x d d, Nat.xor_self, Nat.xor_zero]

private theorem move_signed (a b d : Signature) : (a.xor d).xor (b.xor d) = a.xor b := by
  simp only [Signature.xor, cancel_move]

private theorem same_row {r : List Signature} (H : SignatureAgreement r)
    {x y : Signature} (hx : x ∈ r) (hy : y ∈ r) (hd : x.detectors = y.detectors) : x = y := by
  have ho := H.2 x hx y hy hd
  cases x
  cases y
  simp only [Signature.mk.injEq]
  exact ⟨hd, ho⟩

variable {c : Contract} {pool : List Signature}

/-- The signed triangle relation holds even when the summands are disjoint.
In that case compare the sum paired with the first input against the second. -/
theorem triangle_mem (eq : c.events.map Event.signature = pool)
    (H : SignatureAgreement (matchingPairRows id c)) {a b : Signature}
    (ha : a ∈ pool) (hb : b ∈ pool)
    (hsum : a.detectors ^^^ b.detectors ∈ pool.map Signature.detectors) : a.xor b ∈ pool := by
  subst pool
  obtain ⟨s, hs, hd⟩ := List.mem_map.mp hsum
  by_cases hz : a.detectors = 0
  · have ho := H.1 _ (single_row ha) hz
    simpa [Signature.xor, hz, ho] using hb
  by_cases hov : a.detectors &&& b.detectors ≠ 0
  · rw [same_row H (pair_row ha hb hov) (single_row hs) hd.symm]
    exact hs
  have hdj := Classical.not_not.mp hov
  have hsa : s.detectors &&& a.detectors ≠ 0 := by
    rwa [hd, Nat.and_xor_distrib_right, Nat.and_self, Nat.and_comm b.detectors,
      hdj, Nat.xor_zero]
  have he : (s.xor a).detectors = b.detectors := by
    simp only [Signature.xor, hd, Nat.xor_comm a.detectors b.detectors, Nat.xor_assoc,
      Nat.xor_self, Nat.xor_zero]
  have h := same_row H (pair_row hs ha hsa) (single_row hb) he
  rw [← h]
  suffices a.xor (s.xor a) = s by rwa [this]
  have cancel (x y : Nat) : x ^^^ (y ^^^ x) = y := by
    rw [Nat.xor_comm, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  simp only [Signature.xor, cancel]

/-- The path carries both labels even when neither endpoint is a source event. -/
theorem path_mem (eq : c.events.map Event.signature = pool)
    (H : SignatureAgreement (matchingPairRows id c)) {a b : Signature}
    (ha : a ∈ pool) (hb : b ∈ pool) {ds : List Nat}
    (h : checkPath (pool.map Signature.detectors) a.detectors b.detectors ds = true) :
    a.xor b ∈ matchingPairRows id c := by
  subst pool
  induction ds generalizing a b with
  | nil =>
    rw [checkPath, decide_eq_true_eq] at h
    exact h.elim (pair_row ha hb) fun hs ↦ single_row (triangle_mem rfl H ha hb hs)
  | cons d ds ih =>
    rw [checkPath, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, hx, hy⟩, hnext⟩ := h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
    rw [← move_signed a b s]
    exact ih (triangle_mem rfl H ha hs hx) (triangle_mem rfl H hb hs hy) hnext

private theorem star_pair {h a b d : Signature} {ds : List Nat}
    (eq : c.events.map Event.signature = pool)
    (H : SignatureAgreement (matchingPairRows id c))
    (hh : h ∈ pool) (ha : a ∈ pool) (hb : b ∈ pool) (hd : d ∈ pool)
    (hov : a.detectors &&& h.detectors ≠ 0)
    (hz : h.detectors ^^^ (a.detectors ^^^ (b.detectors ^^^ d.detectors)) = 0)
    (hp : checkPath (pool.map Signature.detectors) b.detectors d.detectors ds = true) :
    h.observables ^^^ (a.observables ^^^ (b.observables ^^^ d.observables)) = 0 := by
  subst pool
  rw [← Nat.xor_assoc] at hz ⊢
  have hdet : (h.xor a).detectors = (b.xor d).detectors := by
    change h.detectors ^^^ a.detectors = b.detectors ^^^ d.detectors
    generalize h.detectors ^^^ a.detectors = x at hz ⊢
    generalize b.detectors ^^^ d.detectors = y at hz ⊢
    rw [← Nat.xor_zero x, ← Nat.xor_self y, ← Nat.xor_assoc, hz, Nat.zero_xor]
  have heq := H.2 _ (pair_row hh ha (by rwa [Nat.and_comm])) _ (path_mem rfl H hb hd hp) hdet
  change (h.xor a).observables ^^^ (b.xor d).observables = 0
  rw [heq, Nat.xor_self]

private theorem swap (x y z : Nat) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← Nat.xor_assoc, Nat.xor_comm x y, Nat.xor_assoc]

/-- Paths discharge the signed star test on the entire auxiliary inventory. -/
theorem star_of_paths (eq : c.events.map Event.signature = pool)
    (H : SignatureAgreement (matchingPairRows id c))
    (paths : StarPaths (pool.map Signature.detectors)) : checkStarSignatures pool = true := by
  rw [checkStarSignatures_iff]
  intro h hh a ha b hb d hd hs
  obtain ⟨ds, hp | hp | hp⟩ := paths _ (List.mem_map_of_mem hh) _ (List.mem_map_of_mem ha)
    _ (List.mem_map_of_mem hb) _ (List.mem_map_of_mem hd) hs
  · exact star_pair eq H hh ha hb hd (by rw [hs.firstSubset]; exact hs.firstNonzero)
      hs.zero_detector_xor hp
  · rw [swap a.observables b.observables]
    exact star_pair eq H hh hb ha hd (by rw [hs.secondSubset]; exact hs.secondNonzero)
      (by rw [swap b.detectors a.detectors]; exact hs.zero_detector_xor) hp
  · rw [Nat.xor_comm b.observables d.observables, swap a.observables d.observables]
    exact star_pair eq H hh hd ha hb (by rw [hs.disjoint_union.1]; exact hs.thirdNonzero)
      (by rw [swap d.detectors a.detectors, Nat.xor_comm d.detectors b.detectors]
          exact hs.zero_detector_xor) hp

-- Give every pool occurrence a fresh synthetic location. This is only an
-- inventory for matching comparisons, never the contract used to replay a fault.
private theorem realize (p : List Signature) (n : Nat) :
    ∃ c : Contract, c.events.map Event.signature = p ∧
      ∀ a ∈ c.events, n ≤ a.source.location.instruction := by
  induction p generalizing n with
  | nil => exact ⟨⟨[], by simp⟩, rfl, by simp⟩
  | cons a p ih =>
    obtain ⟨c, hc, hmin⟩ := ih (n + 1)
    let e : Event := ⟨⟨⟨n, 0⟩, 0⟩, a⟩
    have hfresh : e.source ∉ c.events.map Event.source := by
      intro he
      obtain ⟨b, hb, h⟩ := List.mem_map.mp he
      have hle := hmin b hb
      rw [h] at hle
      exact Nat.not_succ_le_self n hle
    refine ⟨⟨e :: c.events, List.nodup_cons.mpr ⟨hfresh, c.uniqueSources⟩⟩, ?_, ?_⟩
    · exact congrArg (a :: ·) hc
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.le_refl n
      · exact Nat.le_trans (Nat.le_succ n) (hmin b hb)

private theorem sub_stars (events : (relabelContract c).events.map Event.signature ⊆ pool)
    (stars : checkStarSignatures pool = true) :
    checkStarSignatures (c.events.map Event.signature) = true := by
  have mem (x : Signature) (hx : x ∈ c.events.map Event.signature) : relabelSignature x ∈ pool := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact events (List.mem_map.mpr ⟨relabelEvent e, List.mem_map_of_mem he, rfl⟩)
  have nz {d : Nat} (h : d ≠ 0) : relabel d ≠ 0 :=
    fun he ↦ h (relabel_injective (he.trans relabel_zero.symm))
  rw [checkStarSignatures_iff] at stars ⊢
  intro h hh a ha b hb d hd hp
  refine stars _ (mem h hh) _ (mem a ha) _ (mem b hb) (relabelSignature d) (mem d hd) ?_
  refine ⟨nz hp.firstNonzero, nz hp.secondNonzero, nz hp.thirdNonzero, ?_, ?_, ?_, ?_⟩
  · simp only [relabelSignature, ← relabel_and, hp.firstSubset]
  · simp only [relabelSignature, ← relabel_and, hp.secondSubset]
  · simp only [relabelSignature, ← relabel_and, hp.disjoint, relabel_zero]
  · simp only [relabelSignature, hp.remainder, starRemainder, relabel_xor]

/-- One matching check on the full orbit pool supplies the source matching
premise and every auxiliary comparison along the detector paths. -/
theorem excludes_four_of_paths {g l : Nat → Nat} {raw : List Signature}
    {anchor : Nat → Bool} {lookup : Nat → Option Nat}
    (T : Transport (orbitPool g l raw) (signedStep g l) rotate)
    (events : (relabelContract c).events.map Event.signature ⊆ orbitPool g l raw)
    (checks : BitmapChecks (raw.map (normalizeSeed g)) (signedStep g l) anchor lookup)
    (paths : StarPaths ((orbitPool g l raw).map Signature.detectors)) :
    excludesThrough c 4 = true := by
  have H := matchingPairRows_agreement_of_bitmap T events checks
  have short := excludesThrough_two_of_agreement (contract := c)
    ⟨fun _ ha ↦ H.1 _ (single_row ha), fun _ ha _ hb ↦ H.2 _ (single_row ha) _ (single_row hb)⟩
  obtain ⟨aux, heq, _⟩ := realize (orbitPool g l raw) 0
  have full := matchingPairRows_agreement_in_pool (c := aux) T (by simp [heq]) checks
  exact excludesThrough_four_of_matching_and_star_check
    (excludesThrough_three_of_pair_agreement short H)
    (fun _ _ _ _ ↦ no_logical_matching_four H)
    (sub_stars events (star_of_paths heq full paths))

/-- Conditional distance assembly for the original source locations. The upper
bound uses an actual replay in that contract, including its compatibility test. -/
theorem source_distance_five_of_paths {g l : Nat → Nat} {raw rows : List Signature}
    {anchor : Nat → Bool} {lookup : Nat → Option Nat} {schedule : List ExpandedInstruction}
    {chunks : List (Nat × Nat)} {w : List Event}
    (T : Transport (orbitPool g l raw) (signedStep g l) rotate)
    (packed : packedSourceSignatures schedule = some rows)
    (admitRows : checkSourceFrom (orbitPool g l raw).toArray rows.toArray 0 chunks = true)
    (checks : BitmapChecks (raw.map (normalizeSeed g)) (signedStep g l) anchor lookup)
    (paths : StarPaths ((orbitPool g l raw).map Signature.detectors))
    (len : w.length = 5)
    (upper : replay (sourceContract schedule fun fault ↦
      (forwardSignature schedule fault).getD ⟨0, 0⟩) w = true) :
    ExactDistance (sourceContract schedule fun fault ↦
      (forwardSignature schedule fault).getD ⟨0, 0⟩) 5 := by
  apply checkDistance_sound (witness := w)
  have low := excludes_four_of_paths T (sourceContract_spatial_subset packed admitRows) checks paths
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨decide_eq_true len, upper⟩, low⟩

/-- A genuinely two-move detector path. Neither a direct sum nor a single move
works. Deleting the last move, its shift or one of its endpoints is detected. -/
theorem two_move_control :
    let p := [0, 1, 2, 3, 4, 6, 8, 11, 12]
    checkPath p 1 6 [2, 8] = true ∧ checkPath p 1 6 [] = false ∧
    p.any (fun d ↦ checkPath p 1 6 [d]) = false ∧
    checkPath (p.erase 8) 1 6 [2, 8] = false ∧
    checkPath (p.erase 11) 1 6 [2, 8] = false := by
  decide +kernel

end SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial
