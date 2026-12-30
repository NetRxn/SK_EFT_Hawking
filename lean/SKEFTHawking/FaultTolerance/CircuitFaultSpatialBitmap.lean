import SKEFTHawking.FaultTolerance.CircuitFaultSpatialGauge
import SKEFTHawking.FaultTolerance.CircuitFaultSpatialLayout

/-!
# Implicit spatial matching representatives for #249

A detector incidence column packs seed indices into a natural number. Each row of the
overlap bitmap uses only columns at the inverse shifts of the occupied detector bits.
An upper triangular cut removes reversed pairs, keeping offsets 1 through 7 on the
diagonal. Equal indices at equal offsets cancel. Repeated seeds and short orbits can
give redundant checks without affecting coverage.

For each basis one shared detector anchor and one shared lookup must pass the neutral,
singleton and bitmap checks. The lookup may project detector masks after anchor selection.
The #823 sample below exercises signed ties on a restricted table. Applying the theorem
to the full circuits requires event admission and all the remaining lookup checks.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial

/-- Read one signed seed. The checks and the incidence columns use in-range indices. -/
def seedAt (seeds : List Signature) (i : Nat) : Signature :=
  seeds[i]?.getD ⟨0, 0⟩

private def unionBits (indices : List Nat) (bits : Nat → Nat) : Nat :=
  indices.foldr (fun i acc ↦ bits i ||| acc) 0

private theorem unionBits_iff (indices : List Nat) (bits : Nat → Nat) (j : Nat) :
    (unionBits indices bits).testBit j = true ↔ ∃ i ∈ indices, (bits i).testBit j = true := by
  induction indices with
  | nil => simp [unionBits]
  | cons i is ih =>
    change (bits i ||| unionBits is bits).testBit j = true ↔ _
    simp [ih]

/-- Transpose the seed detector masks, retaining each position even for duplicates. -/
def incidence (seeds : List Signature) (b : Nat) : Nat :=
  unionBits ((List.range seeds.length).filter fun j ↦ (seedAt seeds j).detectors.testBit b)
    (fun j ↦ 1 <<< j)

/-- Exact bit membership for an incidence column. -/
theorem incidence_iff (seeds : List Signature) (b j : Nat) :
    (incidence seeds b).testBit j = true ↔
      j < seeds.length ∧ (seedAt seeds j).detectors.testBit b = true := by
  simp [incidence, unionBits_iff, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- Inverse shift within a 15-bit lane. -/
def back (b : Nat) : Nat := if b % 15 = 0 then b + 14 else b - 1

private theorem back_check : ∀ b ∈ List.range 750,
    back b < 750 ∧ firstMask.testBit b = decide (b % 15 = 0) := by
  decide +kernel

private theorem mask_bit (b : Nat) : detectorMask.testBit b = decide (b < 750) := by
  unfold detectorMask
  exact Nat.testBit_two_pow_sub_one 750 b

private theorem rotate_bit (d b : Nat) (hb : b < 750) :
    (rotate d).testBit b = d.testBit (back b) := by
  have hf := (back_check b (List.mem_range.mpr hb)).2
  by_cases h : b % 15 = 0
  · simp [rotate, hf, h, back, mask_bit, hb, Nat.add_comm]
  · have hb' : 1 ≤ b := by omega
    simp [rotate, hf, h, back, mask_bit, hb, hb']

private theorem repeat_rotate_bit (d s b : Nat) (hb : b < 750) :
    (Nat.repeat rotate s d).testBit b = d.testBit (Nat.repeat back s b) := by
  have comm (n i : Nat) : Nat.repeat back n (back i) = back (Nat.repeat back n i) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg back ih
  induction s generalizing b with
  | zero => rfl
  | succ s ih =>
    change (rotate _).testBit b = d.testBit (back _)
    rw [rotate_bit _ _ hb, ih _ (back_check b (List.mem_range.mpr hb)).1, comm]

private theorem rotate_disjoint {x y : Nat} (h : x &&& y = 0) : rotate x &&& rotate y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 750
  · rw [Nat.testBit_and, rotate_bit _ _ hb, rotate_bit _ _ hb, ← Nat.testBit_and, h]
    simp
  · have hmask : firstMask &&& detectorMask = firstMask := by decide +kernel
    have hf := congrArg (fun d : Nat ↦ d.testBit b) hmask
    simp [mask_bit, hb] at hf
    simp [rotate, hf, mask_bit, hb]

private theorem overlap_iff {x : Nat} (hx : x &&& detectorMask = x) (y : Nat) :
    x &&& y ≠ 0 ↔ ∃ b < 750, x.testBit b = true ∧ y.testBit b = true := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hb : b < 750
    · cases hxb : x.testBit b <;> cases hyb : y.testBit b
      all_goals first | rfl | exact (hn ⟨b, hb, hxb, hyb⟩).elim
    · have := congrArg (fun d : Nat ↦ d.testBit b) hx
      simp [mask_bit, hb] at this
      simp [this]
  · rintro ⟨b, _, hx', hy⟩ h
    have := congrArg (fun d : Nat ↦ d.testBit b) h
    simp [hx', hy] at this

private def cutoff (i s : Nat) : Nat := if 1 ≤ s ∧ s ≤ 7 then i else i + 1

private theorem cutoff_iff (i s j : Nat) :
    j ≥ cutoff i s ↔ i < j ∨ i = j ∧ 1 ≤ s ∧ s ≤ 7 := by
  unfold cutoff
  split <;> omega

/-- Partner bitmap for seed index i and relative shift s of the second endpoint.
Use `incidence seeds` for columns, or substitute a verified precomputed table. -/
def partnerBitmap (columns : Nat → Nat) (d i s : Nat) : Nat :=
  let occupied := (List.range 750).filter d.testBit
  let partners := unionBits occupied fun b ↦ columns (Nat.repeat back s b)
  (partners >>> cutoff i s) <<< cutoff i s

/-- The bit cut and inverse-shifted incidence OR select exactly the allowed overlapping
partners of a width-limited left detector. The relative rotation on the right is forward. -/
theorem partnerBitmap_iff (seeds : List Signature) {d : Nat}
    (hd : d &&& detectorMask = d) (i s j : Nat) :
    (partnerBitmap (incidence seeds) d i s).testBit j = true ↔
      j < seeds.length ∧ (i < j ∨ i = j ∧ 1 ≤ s ∧ s ≤ 7) ∧
      d &&& Nat.repeat rotate s (seedAt seeds j).detectors ≠ 0 := by
  rw [overlap_iff hd]
  unfold partnerBitmap
  dsimp only
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : j ≥ cutoff i s
  · simp only [Nat.add_sub_of_le h, unionBits_iff, List.mem_filter, List.mem_range, incidence_iff]
    constructor
    · rintro ⟨hc, b, ⟨hb, hx⟩, hj, hy⟩
      exact ⟨hj, (cutoff_iff _ _ _).mp hc, b, hb, hx, (repeat_rotate_bit _ _ _ hb).trans hy⟩
    · rintro ⟨hj, _, b, hb, hx, hy⟩
      exact ⟨h, b, ⟨hb, hx⟩, hj, (repeat_rotate_bit _ _ _ hb).symm.trans hy⟩
  · simp only [← cutoff_iff, h, false_and, and_false]

variable {pool seeds : List Signature} {step : Signature → Signature}

/-- Representatives selected by the bitmap. The neutral representative covers both the
zero event and cancellation of the same seed with itself at a common offset. -/
inductive BitmapRep (seeds : List Signature) (step : Signature → Signature) :
    List Signature → Prop where
  | neutral : BitmapRep seeds step []
  | single (i : Nat) (hi : i < seeds.length) : BitmapRep seeds step [seedAt seeds i]
  | pair (i s j : Nat) (hi : i < seeds.length) (hs : s < 15)
      (hit : (partnerBitmap (incidence seeds) (seedAt seeds i).detectors i s).testBit j = true) :
      BitmapRep seeds step [seedAt seeds i, Nat.repeat step s (seedAt seeds j)]

private theorem seedAt_mem {i : Nat} (hi : i < seeds.length) : seedAt seeds i ∈ seeds := by
  simp [seedAt, List.getElem?_eq_getElem hi]

private theorem repeat_mem (T : Transport pool step rotate) {a : Signature}
    (ha : a ∈ pool) (n : Nat) : Nat.repeat step n a ∈ pool := by
  induction n with
  | zero => exact ha
  | succ n ih => exact T.closed _ ih

private theorem repeat_detector (T : Transport pool step rotate) {a : Signature}
    (ha : a ∈ pool) (n : Nat) :
    (Nat.repeat step n a).detectors = Nat.repeat rotate n a.detectors := by
  induction n with
  | zero => rfl
  | succ n ih => exact (T.detectors _ (repeat_mem T ha n)).trans (congrArg rotate ih)

private theorem repeat_disjoint {x y : Nat} (h : x &&& y = 0) (n : Nat) :
    Nat.repeat rotate n x &&& Nat.repeat rotate n y = 0 := by
  induction n with
  | zero => exact h
  | succ n ih => exact rotate_disjoint ih

private theorem repeat_relative {a : Signature} (hp : Nat.repeat step 15 a = a)
    {t u : Nat} (ht : t < 15) (hu : u < 15) :
    Nat.repeat step t (Nat.repeat step ((u + 15 - t) % 15) a) = Nat.repeat step u a := by
  have add (m n : Nat) :
      Nat.repeat step n (Nat.repeat step m a) = Nat.repeat step (m + n) a := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg step ih
  rw [add]
  by_cases h : t ≤ u
  · rw [show (u + 15 - t) % 15 + t = u by omega]
  · rw [show (u + 15 - t) % 15 + t = 15 + u by omega, ← add, hp]

/-- A checked representative only uses elements of the transport pool. -/
private theorem rep_subset (T : Transport pool step rotate) (hseed : seeds ⊆ pool)
    (width : ∀ a ∈ seeds, a.detectors &&& detectorMask = a.detectors)
    {xs : List Signature} (hx : BitmapRep seeds step xs) : xs ⊆ pool := by
  cases hx with
  | neutral => simp
  | single i hi => simpa using hseed (seedAt_mem hi)
  | pair i s j hi hs hit =>
    have hj := ((partnerBitmap_iff seeds (width _ (seedAt_mem hi)) i s j).mp hit).1
    exact List.cons_subset.mpr ⟨hseed (seedAt_mem hi),
      by simpa using repeat_mem T (hseed (seedAt_mem hj)) s⟩

private def Covered (seeds : List Signature) (step : Signature → Signature) (row : Signature) :=
  ∃ xs, BitmapRep seeds step xs ∧ ∃ t < 15, signedSum (translate step t xs) = row

private theorem oriented (T : Transport pool step rotate) (hseed : seeds ⊆ pool)
    (width : ∀ a ∈ seeds, a.detectors &&& detectorMask = a.detectors)
    {i j t u : Nat} (hi : i < seeds.length) (hj : j < seeds.length) (ht : t < 15) (hu : u < 15)
    (order : i < j ∨ i = j ∧ 1 ≤ (u + 15 - t) % 15 ∧ (u + 15 - t) % 15 ≤ 7)
    (hov : (Nat.repeat step t (seedAt seeds i)).detectors &&&
      (Nat.repeat step u (seedAt seeds j)).detectors ≠ 0) :
    Covered seeds step ((Nat.repeat step t (seedAt seeds i)).xor
      (Nat.repeat step u (seedAt seeds j))) := by
  let s := (u + 15 - t) % 15
  have ha := hseed (seedAt_mem hi)
  have hb := hseed (seedAt_mem hj)
  have rel := repeat_relative (T.period _ hb) ht hu
  refine ⟨_, .pair i s j hi (Nat.mod_lt _ (by decide)) ?_, t, ht, ?_⟩
  · apply (partnerBitmap_iff seeds (width _ (seedAt_mem hi)) i s j).mpr
    refine ⟨hj, order, fun disj ↦ hov ?_⟩
    rw [← rel, repeat_detector T ha, repeat_detector T (repeat_mem T hb _), repeat_detector T hb]
    exact repeat_disjoint disj t
  · simp only [translate, List.map_cons, List.map_nil, signedSum, List.foldr_cons,
      List.foldr_nil, s, rel, Signature.xor, Nat.xor_zero]

private theorem pair_covered (T : Transport pool step rotate) (hseed : seeds ⊆ pool)
    (width : ∀ a ∈ seeds, a.detectors &&& detectorMask = a.detectors)
    {i j t u : Nat} (hi : i < seeds.length) (hj : j < seeds.length) (ht : t < 15) (hu : u < 15)
    (hov : (Nat.repeat step t (seedAt seeds i)).detectors &&&
      (Nat.repeat step u (seedAt seeds j)).detectors ≠ 0) :
    Covered seeds step ((Nat.repeat step t (seedAt seeds i)).xor
      (Nat.repeat step u (seedAt seeds j))) := by
  by_cases same : i = j ∧ t = u
  · obtain ⟨rfl, rfl⟩ := same
    exact ⟨_, .neutral, 0, by decide, by simp [translate, signedSum, Signature.xor]⟩
  by_cases h : i < j ∨ i = j ∧ 1 ≤ (u + 15 - t) % 15 ∧ (u + 15 - t) % 15 ≤ 7
  · exact oriented T hseed width hi hj ht hu h hov
  have swap (a b : Signature) : a.xor b = b.xor a := by simp [Signature.xor, Nat.xor_comm]
  rw [swap]
  rw [Nat.and_comm] at hov
  exact oriented T hseed width hj hi hu ht (by omega) hov

private theorem pool_index {g l : Nat → Nat} {raw : List Signature} {a : Signature}
    (ha : a ∈ orbitPool g l raw) :
    a = ⟨0, 0⟩ ∨ ∃ i < (raw.map (normalizeSeed g)).length, ∃ t < 15,
      Nat.repeat (signedStep g l) t (seedAt (raw.map (normalizeSeed g)) i) = a := by
  simp only [orbitPool, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range] at ha
  rcases ha with hz | ⟨b, hb, t, ht, rfl⟩
  · exact Or.inl hz
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_map_of_mem (f := normalizeSeed g) hb)
  exact Or.inr ⟨i, hi, t, ht, by simp only [seedAt, List.getElem?_eq_getElem hi,
    Option.getD_some, he]⟩

private theorem normalized_subset (g l : Nat → Nat) (raw : List Signature) :
    raw.map (normalizeSeed g) ⊆ orbitPool g l raw := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  simp only [orbitPool, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inr ⟨b, hb, 0, by decide, rfl⟩

private theorem normalized_width (g : Nat → Nat) (raw : List Signature) :
    ∀ a ∈ raw.map (normalizeSeed g), a.detectors &&& detectorMask = a.detectors := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  simp only [normalizeSeed, shear, Nat.and_assoc, Nat.and_self]

/-- Cover every ordered matching row by translating a neutral, singleton or bitmap pair.
The only inventory premise is event inclusion in the generated pool. -/
theorem matchingPairRows_bitmap_cover {g l : Nat → Nat} {raw : List Signature} {c : Contract}
    (T : Transport (orbitPool g l raw) (signedStep g l) rotate)
    (events : c.events.map Event.signature ⊆ orbitPool g l raw)
    (row : Signature) (hr : row ∈ matchingPairRows id c) :
    ∃ xs, BitmapRep (raw.map (normalizeSeed g)) (signedStep g l) xs ∧
      ∃ t < 15, signedSum (translate (signedStep g l) t xs) = row := by
  have mem (a : Event) (ha : a ∈ c.events) : a.signature ∈ orbitPool g l raw :=
    events (List.mem_map_of_mem ha)
  simp only [matchingPairRows, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter, overlaps, decide_eq_true_eq] at hr
  rcases hr with ⟨a, ha, rfl⟩ | ⟨a, ha, b, ⟨hb, hov⟩, rfl⟩
  · change Covered _ _ a.signature
    rcases pool_index (mem a ha) with hz | ⟨i, hi, t, ht, he⟩
    · exact ⟨_, .neutral, 0, by decide, hz.symm⟩
    · exact ⟨_, .single i hi, t, ht, by simp [translate, signedSum, he, Signature.xor]⟩
  · change Covered _ _ (a.signature.xor b.signature)
    rcases pool_index (mem a ha) with hz | ⟨i, hi, t, ht, he⟩
    · simp [hz] at hov
    rcases pool_index (mem b hb) with hz | ⟨j, hj, u, hu, he'⟩
    · simp [hz] at hov
    rw [← he, ← he'] at hov ⊢
    exact pair_covered T (normalized_subset g l raw) (normalized_width g raw) hi hj ht hu hov

/-- Check every set partner bit for one (i, s) row. The anchor sees the full signed
sum's detector mask before any projection inside the lookup. -/
def checkPartners (seeds : List Signature) (step : Signature → Signature)
    (anchor : Nat → Bool) (lookup : Nat → Option Nat) (columns : Nat → Nat) (i s : Nat) : Bool :=
  let a := seedAt seeds i
  let mask := partnerBitmap columns a.detectors i s
  (List.range seeds.length).all fun j ↦
    !mask.testBit j || checkAnchors anchor lookup fun t ↦
      signedSum (translate step t [a, Nat.repeat step s (seedAt seeds j)])

/-- Separate finite obligations for a single shared anchor and lookup. Each row can
be discharged independently. Precomputed columns can replace `incidence seeds` by equality. -/
structure BitmapChecks (seeds : List Signature) (step : Signature → Signature)
    (anchor : Nat → Bool) (lookup : Nat → Option Nat) : Prop where
  neutral : checkAnchors anchor lookup (fun _ ↦ ⟨0, 0⟩) = true
  single : ∀ i < seeds.length, checkAnchors anchor lookup
    (fun t ↦ signedSum (translate step t [seedAt seeds i])) = true
  pair : ∀ i < seeds.length, ∀ s < 15,
    checkPartners seeds step anchor lookup (incidence seeds) i s = true

variable {anchor : Nat → Bool} {lookup : Nat → Option Nat}

private theorem check_rep (h : BitmapChecks seeds step anchor lookup)
    (width : ∀ a ∈ seeds, a.detectors &&& detectorMask = a.detectors)
    {xs : List Signature} (hx : BitmapRep seeds step xs) :
    checkAnchors anchor lookup (fun t ↦ signedSum (translate step t xs)) = true := by
  cases hx with
  | neutral => exact h.neutral
  | single i hi => exact h.single i hi
  | pair i s j hi hs hit =>
    have hj := ((partnerBitmap_iff seeds (width _ (seedAt_mem hi)) i s j).mp hit).1
    have check := List.all_eq_true.mp (h.pair i hi s hs) j (List.mem_range.mpr hj)
    simpa only [hit, Bool.not_true, Bool.false_or] using check

-- Construct only a logical witness for the list-based transport theorem.
private theorem collect_reps (rows : List Signature) (h : ∀ row ∈ rows, Covered seeds step row) :
    ∃ reps : List (List Signature), (∀ xs ∈ reps, BitmapRep seeds step xs) ∧
      ∀ row ∈ rows, ∃ xs ∈ reps, ∃ t < 15, signedSum (translate step t xs) = row := by
  induction rows with
  | nil => exact ⟨[], by simp⟩
  | cons row rows ih =>
    obtain ⟨hrow, hrows⟩ := List.forall_mem_cons.mp h
    obtain ⟨xs, hx, ht⟩ := hrow
    obtain ⟨reps, hr, hc⟩ := ih hrows
    refine ⟨xs :: reps, List.forall_mem_cons.mpr ⟨hx, hr⟩, ?_⟩
    rw [List.forall_mem_cons]
    refine ⟨⟨xs, by simp, ht⟩, fun a ha ↦ ?_⟩
    obtain ⟨ys, hy, hu⟩ := hc a ha
    exact ⟨ys, List.mem_cons_of_mem _ hy, hu⟩

/-- Apply the obligations directly to any inventory in spatial order, including
an auxiliary contract that contains every orbit-pool entry. -/
theorem matchingPairRows_agreement_in_pool {g l : Nat → Nat} {raw : List Signature}
    {c : Contract} (T : Transport (orbitPool g l raw) (signedStep g l) rotate)
    (events : c.events.map Event.signature ⊆ orbitPool g l raw)
    (checks : BitmapChecks (raw.map (normalizeSeed g)) (signedStep g l) anchor lookup) :
    SignatureAgreement (matchingPairRows id c) := by
  obtain ⟨reps, hr, hc⟩ := collect_reps _ (matchingPairRows_bitmap_cover T events)
  have width := normalized_width g raw
  exact matchingPairRows_agreement_of_spatial T
    (fun xs hx ↦ rep_subset T (normalized_subset g l raw) width (hr xs hx)) hc
    (fun xs hx ↦ check_rep checks width (hr xs hx))

/-- The bitmap obligations imply matching agreement in the original detector coordinates. -/
theorem matchingPairRows_agreement_of_bitmap {g l : Nat → Nat} {raw : List Signature}
    {c : Contract} (T : Transport (orbitPool g l raw) (signedStep g l) rotate)
    (events : (relabelContract c).events.map Event.signature ⊆ orbitPool g l raw)
    (checks : BitmapChecks (raw.map (normalizeSeed g)) (signedStep g l) anchor lookup) :
    SignatureAgreement (matchingPairRows id c) := by
  apply (matchingPairRows_agreement_relabel_iff c).mp
  exact matchingPairRows_agreement_in_pool T events checks

/-- X agreement needs only event admission and the shared X checks. -/
theorem matchingPairRows_agreement_of_bitmapX {raw : List Signature} {c : Contract}
    (events : (relabelContract c).events.map Event.signature ⊆ poolX raw)
    (checks : BitmapChecks (raw.map (normalizeSeed gaugeX)) stepX anchor lookup) :
    SignatureAgreement (matchingPairRows id c) :=
  matchingPairRows_agreement_of_bitmap (transportX raw) events checks

/-- Z agreement needs only event admission and the shared Z checks. -/
theorem matchingPairRows_agreement_of_bitmapZ {raw : List Signature} {c : Contract}
    (events : (relabelContract c).events.map Event.signature ⊆ poolZ raw)
    (checks : BitmapChecks (raw.map (normalizeSeed gaugeZ)) stepZ anchor lookup) :
    SignatureAgreement (matchingPairRows id c) :=
  matchingPairRows_agreement_of_bitmap (transportZ raw) events checks

/-- Decode a #823 candidate at the requested 52-bit key. Reject a missing word, a
word outside 62 bits or a mismatched key. The low ten bits encode the logical mask. -/
def decodePacked (fetch : Nat → Option Nat) (key : Nat) : Option Nat :=
  match fetch key with
  | none => none
  | some w => if w < 2 ^ 62 ∧ w >>> 10 = key then some (w &&& 1023) else none

/-- One deterministic lookup shared by all represented rows. The projection need
not be injective since a hit still has to match the actual signed observable. -/
def projectedLookup (coeffs : List (Nat × Nat)) (fetch : Nat → Option Nat) (d : Nat) :
    Option Nat :=
  decodePacked fetch (xorDetectorProjection coeffs d)

/-- Wrap both ways and retain just the positive half of nonzero diagonal shifts. -/
theorem partnerBitmap_control :
    let cols := incidence [⟨1, 0⟩, ⟨16384, 0⟩, ⟨2, 0⟩]
    let diag := incidence [⟨32767, 0⟩]
    partnerBitmap cols 1 0 1 = 2 ∧ partnerBitmap cols 1 0 14 = 4 ∧
    partnerBitmap diag 32767 0 0 = 0 ∧ partnerBitmap diag 32767 0 7 = 1 ∧
    partnerBitmap diag 32767 0 8 = 0 := by
  decide +kernel

-- Z seed indices 24 and 252, relative shift 10, in the #816 canonical ordering.
private def zLeft : Signature := ⟨3 <<< 255, 0⟩
private def zSeed : Signature := ⟨0x20800000000000000000000000000000001cc00441 <<< 255, 0⟩

private def zRow (t : Nat) : Signature :=
  signedSum (translate stepZ t [zLeft, Nat.repeat stepZ 10 zSeed])

-- The lowest occupied lane of this sum begins at bit 255.
private def zAnchor (d : Nat) : Bool := ((d >>> 255) &&& 32767) == 16912

-- Restrict the #823 projection to the union of the three anchored supports.
private def zWeights : List (Nat × Nat) :=
  [(259, 0x6f70422c65537), (264, 0x9952b53b146ad), (269, 0x1557e3882cd17),
   (270, 0x75ffc601de80), (271, 0x426da3f515a9e), (272, 0x15a7f39c15c19),
   (275, 0x89a271482dd45), (276, 0x75569e6b3d0a3), (277, 0xa8b7132b63897),
   (280, 0xd776c2c7117b4), (281, 0xa473d57585e5a), (282, 0xa24290755e3c9),
   (408, 0x275a0389b8111), (413, 0xbf7d08dbb8ccf), (418, 0x33c6111c6cc39),
   (424, 0x3c65849bc1338), (429, 0xeb403d0d426e4), (434, 0x3c29026ff86e)]

private def zLookup (last : Nat) : Nat → Option Nat :=
  projectedLookup zWeights fun k ↦
    [0, 0xb39a19eb52a381c, 0x14db21b963a0fc17, last].find? (fun w ↦ (w >>> 10) == k)

/-- The selected Z pair has three tied orientations with different signed labels.
The restricted packed table passes all three checks. -/
theorem bitmapZ_positive_control :
    (partnerBitmap (incidence [zLeft, zSeed]) zLeft.detectors 0 10).testBit 1 = true ∧
    ((List.range 15).filter (fun t ↦ zAnchor (zRow t).detectors)) = [4, 9, 14] ∧
    [4, 9, 14].map (fun t ↦ (zRow t).observables) = [23, 26, 28] ∧
    checkAnchors zAnchor (zLookup 0x2e9c9a044d90601a) zRow = true := by
  decide +kernel

/-- Flipping only the low bit of the final packed word leaves the first hit valid,
while the shift-nine hit and the overall check fail. -/
theorem bitmapZ_negative_control :
    let bad := zLookup 0x2e9c9a044d90601b
    checkIndexedMatchingRow bad (zRow 4) = true ∧
    checkIndexedMatchingRow bad (zRow 9) = false ∧
    checkAnchors zAnchor bad zRow = false := by
  decide +kernel

end SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial
