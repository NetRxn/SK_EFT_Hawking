import SKEFTHawking.FaultTolerance.CircuitFaultDistanceShort
import Std.Data.TreeMap.Lemmas

/-!
# A sharded exact checker for fault cost three

One set detector bit of the first signature must also occur in the second or
third signature of a triple whose detector XOR is zero. The checker uses that
bit to restrict its pair scan. It compares each tested pair only to singletons
at the exact detector XOR, so a logical quadruple does not force rejection.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

private def detectorObservableIndex : List Signature → Std.TreeMap Nat Nat
  | [] => ∅
  | row :: rest => (detectorObservableIndex rest).insert row.detectors row.observables

private theorem detectorObservableIndex_at {pool : List Signature}
    (hagree : SignatureAgreement pool) {row : Signature} (hr : row ∈ pool)
    (fallback : Nat) :
    (detectorObservableIndex pool).getD row.detectors fallback = row.observables := by
  induction pool with
  | nil => simp at hr
  | cons head tail ih =>
    rw [detectorObservableIndex, Std.TreeMap.getD_insert]
    by_cases heq : head.detectors = row.detectors
    · rw [if_pos (Nat.compare_eq_eq.mpr heq)]
      exact hagree.2 head (by simp) row hr heq
    · rw [if_neg (fun h => heq (Nat.compare_eq_eq.mp h))]
      have htail : row ∈ tail := by
        rcases List.mem_cons.mp hr with rfl | ht
        · exact (heq rfl).elim
        · exact ht
      exact ih ⟨fun r h => hagree.1 r (List.mem_cons_of_mem _ h),
        fun a ha b hb => hagree.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩ htail

private def signaturesByDetectorBit (width : Nat) (pool : List Signature) :
    Array (List Signature) :=
  Array.ofFn (n := width) fun bit => pool.filter fun row => row.detectors.testBit bit

private def checkTriplePair (singletons : Std.TreeMap Nat Nat) (a b : Signature) : Bool :=
  let pair := a.xor b
  singletons.getD pair.detectors pair.observables == pair.observables

/-- Scan the ordered pairs anchored at nonzero rows in `left`. The index and
detector buckets are computed from the whole `pool`. The greatest set bit of
each checked row must be in range. -/
def checkTripleSignatureShard (width : Nat) (pool left : List Signature) : Bool :=
  let singletons := detectorObservableIndex pool
  let byBit := signaturesByDetectorBit width pool
  left.all fun a =>
    if a.detectors = 0 then true
    else match byBit[a.detectors.log2]? with
    | none => false
    | some bucket => bucket.all (checkTriplePair singletons a)

private theorem triplePair_of_checked_anchor {width : Nat} {pool left : List Signature}
    (hagree : SignatureAgreement pool) (hcheck : checkTripleSignatureShard width pool left = true)
    {a b c : Signature} (ha : a ∈ left) (ha0 : a.detectors ≠ 0) (hb : b ∈ pool) (hc : c ∈ pool)
    (hbit : b.detectors.testBit a.detectors.log2 = true)
    (hdet : a.detectors ^^^ b.detectors = c.detectors) :
    a.observables ^^^ b.observables = c.observables := by
  simp only [checkTripleSignatureShard, List.all_eq_true] at hcheck
  have hrow := hcheck a ha
  rw [if_neg ha0] at hrow
  rw [signaturesByDetectorBit, Array.getElem?_ofFn] at hrow
  by_cases hwidth : a.detectors.log2 < width
  · simp only [dif_pos hwidth] at hrow
    have hmem : b ∈ pool.filter (fun row => row.detectors.testBit a.detectors.log2) :=
      List.mem_filter.mpr ⟨hb, hbit⟩
    have hpair := (List.all_eq_true.mp hrow) b hmem
    simp only [checkTriplePair, Signature.xor, beq_iff_eq, hdet] at hpair
    rw [detectorObservableIndex_at hagree hc] at hpair
    exact hpair.symm
  · simp [hwidth] at hrow

/-- If a checked row and two pool signatures have zero joint detector parity,
their observable parity is zero. Agreement handles zero detector rows and
makes the singleton lookup exact. -/
theorem tripleSignatureShard_sound {width : Nat} {pool left : List Signature}
    (hagree : SignatureAgreement pool) (hcheck : checkTripleSignatureShard width pool left = true)
    {a b c : Signature} (ha : a ∈ left) (hap : a ∈ pool) (hb : b ∈ pool) (hc : c ∈ pool)
    (hdet : a.detectors ^^^ b.detectors = c.detectors) :
    a.observables ^^^ b.observables = c.observables := by
  by_cases ha0 : a.detectors = 0
  · have hbc : b.detectors = c.detectors := by simpa [ha0] using hdet
    rw [hagree.1 a hap ha0, Nat.zero_xor]
    exact hagree.2 b hb c hc hbc
  · have hab : a.detectors.testBit a.detectors.log2 = true := Nat.testBit_log2 ha0
    by_cases hbbit : b.detectors.testBit a.detectors.log2 = true
    · exact triplePair_of_checked_anchor hagree hcheck ha ha0 hb hc hbbit hdet
    · have hcbit : c.detectors.testBit a.detectors.log2 = true := by
        rw [← hdet, Nat.testBit_xor, hab]
        cases hbval : b.detectors.testBit a.detectors.log2 <;> simp_all
      have hswap : a.detectors ^^^ c.detectors = b.detectors := by
        rw [← hdet, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      have hobs := triplePair_of_checked_anchor hagree hcheck ha ha0 hc hb hcbit hswap
      rw [← hobs, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem eq_of_xor_eq_zero {x y : Nat} (h : x ^^^ y = 0) : x = y := by
  calc
    x = (x ^^^ y) ^^^ y := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    _ = y := by rw [h, Nat.zero_xor]

/-- Verified shards covering the signature pool exclude every admitted logical
fault through cost three. The pool can safely contain extra signatures. -/
theorem excludesThrough_three_of_tripleShards {contract : Contract} {width : Nat}
    {pool : List Signature} {shards : List (List Signature)}
    (hcover : contract.events.map Event.signature ⊆ pool)
    (hagree : SignatureAgreement pool) (hshardCover : pool ⊆ shards.flatten)
    (hchecks : ∀ left ∈ shards, checkTripleSignatureShard width pool left = true) :
    excludesThrough contract 3 = true := by
  have hshort : excludesThrough contract 2 = true :=
    excludesThrough_two_of_agreement ⟨fun a ha => hagree.1 a (hcover ha),
      fun a ha b hb => hagree.2 a (hcover ha) b (hcover hb)⟩
  rw [excludesThrough_iff] at hshort ⊢
  intro w hw hf
  by_cases hs : w.length ≤ 2
  · exact hshort w hs hf
  have hlen : w.length = 3 := by omega
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : Event, w = [a, b, c] := by
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ := w <;> simp_all
  have hmem (row : Event) (hm : row ∈ [a, b, c]) : row.signature ∈ pool :=
    hcover (List.mem_map_of_mem (hf.1.1 row hm))
  have ha := hmem a (by simp)
  obtain ⟨left, hleft, hal⟩ := List.mem_flatten.mp (hshardCover ha)
  have hzero : (a.signature.detectors ^^^ b.signature.detectors) ^^^ c.signature.detectors = 0 := by
    simpa only [parity, Signature.xor, Nat.xor_zero, Nat.xor_assoc] using hf.2.1
  have hobs := tripleSignatureShard_sound hagree (hchecks left hleft)
    hal ha (hmem b (by simp)) (hmem c (by simp)) (eq_of_xor_eq_zero hzero)
  apply hf.2.2
  simp only [parity, Signature.xor, Nat.xor_zero, ← Nat.xor_assoc, hobs, Nat.xor_self]

namespace Calibration

private def tripleBenignPool : List Signature := [⟨1, 1⟩, ⟨2, 2⟩, ⟨3, 3⟩]

private def tripleLogicalPool : List Signature := [⟨1, 1⟩, ⟨2, 2⟩, ⟨3, 0⟩]

theorem triple_checker_checks_second_or_third_anchor :
    checkTripleSignatureShard 2 tripleBenignPool [⟨2, 2⟩] = true ∧
    checkTripleSignatureShard 2 tripleLogicalPool [⟨2, 2⟩] = false := by
  decide +kernel

theorem triple_checker_rejects_out_of_range_anchor :
    checkTripleSignatureShard 1 tripleBenignPool [⟨2, 2⟩] = false := by
  decide +kernel

private def logicalFourPool : List Signature := [⟨1, 1⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨7, 0⟩]

theorem triple_checker_allows_logical_quadruple :
    checkTripleSignatureShard 3 logicalFourPool logicalFourPool = true ∧
    ((1 : Nat) ^^^ 2 ^^^ 4 ^^^ 7 = 0) ∧ ((1 : Nat) ^^^ 0 ^^^ 0 ^^^ 0 ≠ 0) := by
  decide +kernel

end Calibration

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
