import SKEFTHawking.FaultTolerance.CircuitFaultIndexedMatching

/-!
# Spatial transport for matching certificates

The spatial shift acts on individual event signatures. A relation check on the signed
generators suffices to transport arbitrary sums, even when the observable masks change.
A single lookup then needs only the detector-selected translates of orbit representatives.
For the spatial replay, select zero and every mask whose lowest occupied 15-bit lane
is maximal among its cyclic rotations. The proof allows any detector predicate meeting
each orbit. Applying it to a concrete inventory still requires proof of the transport
conditions, orbit coverage and lookup checks in the chosen detector coordinates.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial

/-- XOR of both masks, with repetitions allowed and the empty sum neutral. -/
def signedSum (xs : List Signature) : Signature :=
  xs.foldr Signature.xor ⟨0, 0⟩

/-- A cyclic action on the generators. The relation check only needs to test the
observable component of the image of each signed zero sum. -/
structure Transport (pool : List Signature) (step : Signature → Signature) (rot : Nat → Nat) :
    Prop where
  closed : ∀ a ∈ pool, step a ∈ pool
  period : ∀ a ∈ pool, Nat.repeat step 15 a = a
  additive : ∀ x y, rot (x ^^^ y) = rot x ^^^ rot y
  detectors : ∀ a ∈ pool, (step a).detectors = rot a.detectors
  kernel : ∀ xs ⊆ pool, signedSum xs = ⟨0, 0⟩ → (signedSum (xs.map step)).observables = 0

private theorem repeat_add {α : Type} (f : α → α) (i j : Nat) (a : α) :
    Nat.repeat f (i + j) a = Nat.repeat f j (Nat.repeat f i a) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

private theorem repeat_mod {α : Type} {f : α → α} {a : α}
    (ha : Nat.repeat f 15 a = a) (i : Nat) :
    Nat.repeat f (i % 15) a = Nat.repeat f i a := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < 15
    · rw [Nat.mod_eq_of_lt hi]
    have h := ih (i - 15) (by omega)
    rw [show (i - 15) % 15 = i % 15 by omega] at h
    calc
      _ = Nat.repeat f (i - 15) a := h
      _ = Nat.repeat f (15 + (i - 15)) a := by rw [repeat_add, ha]
      _ = _ := by rw [show 15 + (i - 15) = i by omega]

/-- A free period-fifteen first endpoint suffices for fifteen distinct unordered
translates. A swap would give a collision at twice the offset. -/
theorem unorderedPair_free {α : Type} {f : α → α} {a b : α}
    (ha : Nat.repeat f 15 a = a)
    (hfree : ∀ i < 15, ∀ j < 15, Nat.repeat f i a = Nat.repeat f j a → i = j)
    {i j : Nat} (hi : i < 15) (hj : j < 15)
    (heq : (Nat.repeat f i a = Nat.repeat f j a ∧ Nat.repeat f i b = Nat.repeat f j b) ∨
      (Nat.repeat f i a = Nat.repeat f j b ∧ Nat.repeat f i b = Nat.repeat f j a)) :
    i = j := by
  rcases heq with h | ⟨hab, hba⟩
  · exact hfree i hi j hj h.1
  have h : Nat.repeat f ((i + i) % 15) a = Nat.repeat f ((j + j) % 15) a := by
    rw [repeat_mod ha, repeat_mod ha, repeat_add, hab, ← repeat_add, Nat.add_comm j i,
      repeat_add f i j, hba, ← repeat_add]
  have := hfree _ (by omega) _ (by omega) h
  omega

private theorem signedSum_append (xs ys : List Signature) :
    signedSum (xs ++ ys) = (signedSum xs).xor (signedSum ys) := by
  induction xs with
  | nil => simp [signedSum, Signature.xor]
  | cons x xs ih =>
    change x.xor (signedSum (xs ++ ys)) = (x.xor (signedSum xs)).xor (signedSum ys)
    rw [ih]
    simp only [Signature.xor, Nat.xor_assoc]

private theorem signature_eq {a b : Signature} (hd : a.detectors = b.detectors)
    (ho : a.observables = b.observables) : a = b := by
  cases a
  cases b
  congr

private theorem xor_zero_iff (a b : Signature) : a.xor b = ⟨0, 0⟩ ↔ a = b := by
  constructor
  · intro h
    calc
      a = (a.xor b).xor b := by simp [Signature.xor, Nat.xor_assoc]
      _ = b := by rw [h]; simp [Signature.xor]
  · rintro rfl
    simp [Signature.xor]

variable {pool xs ys : List Signature} {step : Signature → Signature} {rot : Nat → Nat}

private theorem Transport.rotate (T : Transport pool step rot) (hx : xs ⊆ pool) :
    (signedSum (xs.map step)).detectors = rot (signedSum xs).detectors := by
  induction xs with
  | nil =>
    have h := T.additive 0 0
    simp only [Nat.xor_self] at h
    exact h.symm
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.cons_subset.mp hx
    change (step x).detectors ^^^ (signedSum (xs.map step)).detectors =
      rot (x.detectors ^^^ (signedSum xs).detectors)
    rw [T.additive, T.detectors x hx, ih hxs]

private theorem Transport.preserve (T : Transport pool step rot)
    (hx : xs ⊆ pool) (hy : ys ⊆ pool) (h : signedSum xs = signedSum ys) :
    signedSum (xs.map step) = signedSum (ys.map step) := by
  have hz : signedSum (xs ++ ys) = ⟨0, 0⟩ := by rw [signedSum_append, xor_zero_iff, h]
  have ho := T.kernel _ (List.append_subset.mpr ⟨hx, hy⟩) hz
  apply (xor_zero_iff _ _).mp
  rw [List.map_append, signedSum_append] at ho
  apply signature_eq
  · change (signedSum (xs.map step)).detectors ^^^ (signedSum (ys.map step)).detectors = 0
    rw [T.rotate hx, T.rotate hy, h, Nat.xor_self]
  · exact ho

/-- Shift the individual generators before adding their signed labels. -/
def translate (step : Signature → Signature) (i : Nat) (xs : List Signature) : List Signature :=
  xs.map (Nat.repeat step i)

private theorem translate_succ (step : Signature → Signature) (i : Nat) (xs : List Signature) :
    translate step (i + 1) xs = (translate step i xs).map step := by
  rw [translate, translate, List.map_map]
  rfl

private theorem Transport.subset (T : Transport pool step rot) (hx : xs ⊆ pool) (i : Nat) :
    translate step i xs ⊆ pool := by
  induction i with
  | zero => simpa [translate, Nat.repeat] using hx
  | succ i ih =>
    rw [translate_succ]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact T.closed x (ih hx)

private theorem Transport.compose (T : Transport pool step rot) (hx : xs ⊆ pool) (i j : Nat) :
    translate step j (translate step i xs) = translate step ((i + j) % 15) xs := by
  simp only [translate, List.map_map]
  apply List.map_congr_left
  intro a ha
  rw [repeat_mod (T.period a (hx ha)), repeat_add]
  rfl

/-- A detector collision survives any common shift. -/
theorem Transport.detector_eq (T : Transport pool step rot) (hx : xs ⊆ pool) (hy : ys ⊆ pool)
    (i : Nat) (h : (signedSum xs).detectors = (signedSum ys).detectors) :
    (signedSum (translate step i xs)).detectors = (signedSum (translate step i ys)).detectors := by
  induction i with
  | zero => simpa [translate, Nat.repeat] using h
  | succ i ih =>
    rw [translate_succ, translate_succ, T.rotate (T.subset hx i), T.rotate (T.subset hy i), ih]

private theorem Transport.forward (T : Transport pool step rot) (hx : xs ⊆ pool) (hy : ys ⊆ pool)
    (i : Nat) (h : signedSum xs = signedSum ys) :
    signedSum (translate step i xs) = signedSum (translate step i ys) := by
  induction i with
  | zero => simpa [translate, Nat.repeat] using h
  | succ i ih =>
    rw [translate_succ, translate_succ]
    exact T.preserve (T.subset hx i) (T.subset hy i) ih

/-- Transport is well-defined and injective on the signed span, including sums with
nonunique representations. Its inverse shifts by the complementary offset. -/
theorem Transport.signed_eq_iff (T : Transport pool step rot) (hx : xs ⊆ pool) (hy : ys ⊆ pool)
    (i : Nat) : signedSum (translate step i xs) = signedSum (translate step i ys) ↔
      signedSum xs = signedSum ys := by
  refine ⟨fun h ↦ ?_, T.forward hx hy i⟩
  have h' := T.forward (T.subset hx i) (T.subset hy i) (15 - i % 15) h
  rw [T.compose hx, T.compose hy, show (i + (15 - i % 15)) % 15 = 0 by omega] at h'
  simpa [translate, Nat.repeat] using h'

/-- Require a hit and check every hit against the shared lookup, including ties. -/
def checkAnchors (anchor : Nat → Bool) (lookup : Nat → Option Nat)
    (orbit : Nat → Signature) : Bool :=
  (List.range 15).any (fun t ↦ anchor (orbit t).detectors) &&
    (List.range 15).all (fun t ↦
      !anchor (orbit t).detectors || checkIndexedMatchingRow lookup (orbit t))

/-- A checked orbit can be entered at any offset without losing a hit or a check. -/
private theorem Transport.reindex (T : Transport pool step rot) (hx : xs ⊆ pool)
    {anchor : Nat → Bool} {lookup : Nat → Option Nat}
    (h : checkAnchors anchor lookup (fun t ↦ signedSum (translate step t xs)) = true)
    (i : Nat) :
    checkAnchors anchor lookup (fun t ↦ signedSum (translate step t (translate step i xs))) =
      true := by
  simp only [checkAnchors, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
    T.compose hx] at h ⊢
  obtain ⟨⟨t, ht, hit⟩, checks⟩ := h
  constructor
  · refine ⟨(t + 15 - i % 15) % 15, by omega, ?_⟩
    rwa [show (i + (t + 15 - i % 15) % 15) % 15 = t by omega]
  · exact fun t _ ↦ checks _ (by omega)

private theorem anchored_row {anchor : Nat → Bool} {lookup : Nat → Option Nat}
    {orbit : Nat → Signature} (h : checkAnchors anchor lookup orbit = true)
    {t : Nat} (ht : t < 15) (ha : anchor (orbit t).detectors = true) :
    lookup (orbit t).detectors = some (orbit t).observables ∧
      ((orbit t).detectors = 0 → (orbit t).observables = 0) := by
  have hc := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 t (List.mem_range.mpr ht)
  simp only [ha, Bool.not_true, Bool.false_or, checkIndexedMatchingRow, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hc
  exact hc

/-- A detector-only anchor selects a common shift for any two colliding rows.
Coverage must include all singletons and overlapping pairs, including repeated
signatures and self-pairs. The empty list can represent the neutral row. -/
theorem matchingPairRows_agreement_of_spatial (T : Transport pool step rot)
    {contract : Contract} {reps : List (List Signature)}
    {anchor : Nat → Bool} {lookup : Nat → Option Nat}
    (hpool : ∀ xs ∈ reps, xs ⊆ pool)
    (hcover : ∀ row ∈ matchingPairRows id contract, ∃ xs ∈ reps, ∃ i < 15,
      signedSum (translate step i xs) = row)
    (hcheck : ∀ xs ∈ reps,
      checkAnchors anchor lookup (fun t ↦ signedSum (translate step t xs)) = true) :
    SignatureAgreement (matchingPairRows id contract) := by
  have checked (row : Signature) (hr : row ∈ matchingPairRows id contract) :
      ∃ xs ⊆ pool, signedSum xs = row ∧
        checkAnchors anchor lookup (fun t ↦ signedSum (translate step t xs)) = true := by
    obtain ⟨xs, hx, i, _, rfl⟩ := hcover row hr
    exact ⟨_, T.subset (hpool xs hx) i, rfl, T.reindex (hpool xs hx) (hcheck xs hx) i⟩
  constructor
  · intro a ha hd
    obtain ⟨xs, hx, rfl, hc⟩ := checked a ha
    obtain ⟨t, ht, hit⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp hc).1
    have hnil : [] ⊆ pool := by simp
    have hz := T.detector_eq hx hnil t hd
    have ho := (anchored_row hc (List.mem_range.mp ht) hit).2 hz
    rw [(T.signed_eq_iff hx hnil t).mp (signature_eq hz ho)]
    rfl
  · intro a ha b hb hd
    obtain ⟨xs, hx, rfl, hc⟩ := checked a ha
    obtain ⟨ys, hy, rfl, hc'⟩ := checked b hb
    obtain ⟨t, ht, hit⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp hc).1
    have hd' := T.detector_eq hx hy t hd
    have hx' := (anchored_row hc (List.mem_range.mp ht) hit).1
    have hy' := (anchored_row hc' (List.mem_range.mp ht) (hd' ▸ hit)).1
    rw [hd'] at hx'
    have ho := Option.some.inj (hx'.symm.trans hy')
    rw [(T.signed_eq_iff hx hy t).mp (signature_eq hd' ho)]

private def tiedMask : Nat := 32767 <<< 15

private def tiedLeft (t : Nat) : Signature := ⟨1 <<< t, 0⟩

private def tiedRight (t : Nat) : Signature :=
  ⟨(1 <<< t) ||| tiedMask, 1 <<< (t % 5)⟩

private def tiedRow (t : Nat) : Signature := (tiedLeft t).xor (tiedRight t)

private def tiedLookup (d : Nat) : Option Nat :=
  if d = tiedMask then some 1 else none

/-- The same detector tie with the initial logical mask held fixed passes. -/
theorem tiedAnchor_positive_control :
    checkAnchors (· == tiedMask) tiedLookup
      (fun t ↦ ⟨(tiedRow t).detectors, (tiedRow 0).observables⟩) = true := by
  decide

/-- All fifteen overlapping pairs tie on detectors. Checking just the first
orientation misses the conflicting observable at the next orientation. -/
theorem tiedAnchor_negative_control :
    (List.range 15).all (fun t ↦
      decide (((tiedLeft t).detectors &&& (tiedRight t).detectors) ≠ 0) &&
      ((tiedRow t).detectors == tiedMask) &&
      ((tiedRow t).observables == (1 <<< (t % 5)))) = true ∧
    (tiedRow 0).observables ≠ (tiedRow 1).observables ∧
    checkIndexedMatchingRow tiedLookup (tiedRow 0) = true ∧
    checkIndexedMatchingRow tiedLookup (tiedRow 1) = false ∧
    checkAnchors (· == tiedMask) tiedLookup tiedRow = false := by
  decide

end SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial
