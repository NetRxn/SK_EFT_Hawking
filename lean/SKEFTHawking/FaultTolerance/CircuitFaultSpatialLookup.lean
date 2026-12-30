import SKEFTHawking.FaultTolerance.CircuitFaultSpatialBitmap

/-!
# A shared paged lookup for spatial matching

The directory is addressed by the top sixteen bits of a 52-bit key. Each page
stores a count followed by 48-bit little-endian fields, low field first. A field
contains 36 key bits above ten observable bits, with two clear guard bits.

The reader and the projection are untrusted choices of a deterministic function.
Acceptance still requires the same lookup at every anchored row. The cache
theorem below checks the full detector masks separately from the projected keys.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial

/-- Read a packed word. Test all fields simultaneously, rejecting malformed pages,
misses and duplicate hits for the queried key. The high flag prevents a borrow
across field boundaries. The selected field is reduced modulo 2^48 − 1. -/
def fetchPage (directory : Nat → Nat × Nat) (key : Nat) : Option Nat :=
  let (n, data) := directory (key >>> 36)
  if key ≥ 2 ^ 52 ∨ n = 0 ∨ n > 255 then none else
  if data >>> (48 * n) ≠ 0 then none else
  let ones := ((1 <<< (48 * n)) - 1) / (2 ^ 48 - 1)
  if data &&& (ones * (3 <<< 46)) ≠ 0 then none else
  let flag := ones <<< 47
  let mask := 2 ^ 36 - 1
  let delta := (data ^^^ (((key &&& mask) * ones) <<< 10)) &&& (ones * (mask <<< 10))
  let hits := flag ^^^ (((flag ||| delta) - (ones <<< 10)) &&& flag)
  if hits = 0 ∨ hits &&& (hits - 1) ≠ 0 then none else
  let field := (data &&& ((hits >>> 47) * (2 ^ 46 - 1))) % (2 ^ 48 - 1)
  some (((key >>> 36) <<< 46) ||| field)

/-- Projection coefficients used by the #823 receipt, indexed in spatial order. -/
def spatialWeights : List (Nat × Nat) :=
  (List.range 750).map fun i ↦
    let mask := 2 ^ 64 - 1
    let x := (0x249823 + (i + 1) * 0x9e3779b97f4a7c15) &&& mask
    let y := ((x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9) &&& mask
    let z := ((y ^^^ (y >>> 27)) * 0x94d049bb133111eb) &&& mask
    (i, (z ^^^ (z >>> 31)) &&& (2 ^ 52 - 1))

/-- Take every maximal rotation of the lowest occupied lane, including all shifts
for the neutral mask. The largest bit of d XOR (d − 1) locates the lowest set bit. -/
def laneAnchor (d : Nat) : Bool :=
  let lane := (d >>> (15 * ((d ^^^ (d - 1)).log2 / 15))) &&& 32767
  (List.range 15).all fun t ↦
    decide ((((lane <<< t) ||| (lane >>> (15 - t))) &&& 32767) ≤ lane)

/-- A cached endpoint stores its unprojected mask and the signed projected row. -/
def cacheEndpoint (coeffs : List (Nat × Nat)) (a : Signature) : IndexedMatchingSignature :=
  ⟨a.detectors, ⟨xorDetectorProjection coeffs a.detectors, a.observables⟩⟩

private def combine (a b : IndexedMatchingSignature) : IndexedMatchingSignature :=
  ⟨a.fullDetectors ^^^ b.fullDetectors, a.projected.xor b.projected⟩

private theorem combine_cache (cs : List (Nat × Nat)) (a b : Signature) :
    combine (cacheEndpoint cs a) (cacheEndpoint cs b) = cacheEndpoint cs (a.xor b) := by
  simp only [combine, cacheEndpoint, Signature.xor, xorDetectorProjection_xor]

/-- An anchor sees the full detector mask. Test neutrality on this same mask,
even if projection has a nontrivial kernel. -/
def checkCachedOrbit (anchor : Nat → Bool) (fetch : Nat → Option Nat)
    (orbit : Nat → IndexedMatchingSignature) : Bool :=
  (List.range 15).any (fun t ↦ anchor (orbit t).fullDetectors) &&
    (List.range 15).all fun t ↦
      let r := orbit t
      !anchor r.fullDetectors ||
        ((decodePacked fetch r.projected.detectors == some r.projected.observables) &&
          decide (r.fullDetectors = 0 → r.projected.observables = 0))

variable {cs : List (Nat × Nat)} {anchor : Nat → Bool} {fetch : Nat → Option Nat}

theorem checkAnchors_of_cache {orbit : Nat → Signature} {table : Nat → IndexedMatchingSignature}
    (correct : ∀ t < 15, table t = cacheEndpoint cs (orbit t))
    (checked : checkCachedOrbit anchor fetch table = true) :
    checkAnchors anchor (projectedLookup cs fetch) orbit = true := by
  simp only [checkAnchors, checkCachedOrbit, Bool.and_eq_true, List.any_eq_true,
    List.all_eq_true, List.mem_range] at checked ⊢
  obtain ⟨⟨t, ht, ha⟩, hall⟩ := checked
  rw [correct t ht] at ha
  refine ⟨⟨t, ht, ha⟩, fun u hu ↦ ?_⟩
  have h := hall u hu
  rw [correct u hu] at h
  exact h

/-- One bitmap row using precomputed endpoints at translations 0 through 28.
The second translation is the relative offset plus the common shift. -/
def checkCachedPartners (len : Nat) (cache : Nat → Nat → IndexedMatchingSignature)
    (anchor : Nat → Bool) (fetch : Nat → Option Nat) (columns : Nat → Nat) (i s : Nat) : Bool :=
  let mask := partnerBitmap columns (cache i 0).fullDetectors i s
  (List.range len).all fun j ↦
    !mask.testBit j || checkCachedOrbit anchor fetch fun t ↦
      combine (cache i t) (cache j (s + t))

private theorem shifted (step : Signature → Signature) (a : Signature) (s t : Nat) :
    Nat.repeat step (s + t) a = Nat.repeat step t (Nat.repeat step s a) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg step ih

/-- Certify the endpoints once and reuse their projected keys across all matching
pairs. There is no injectivity assumption on the projection or the page reader. -/
theorem bitmapChecks_of_cache {seeds : List Signature} {step : Signature → Signature}
    {cache : Nat → Nat → IndexedMatchingSignature}
    (correct : ∀ i < seeds.length, ∀ t < 29,
      cache i t = cacheEndpoint cs (Nat.repeat step t (seedAt seeds i)))
    (neutral : checkAnchors anchor (projectedLookup cs fetch) (fun _ ↦ ⟨0, 0⟩) = true)
    (single : ∀ i < seeds.length, checkCachedOrbit anchor fetch (cache i) = true)
    (pair : ∀ i < seeds.length, ∀ s < 15,
      checkCachedPartners seeds.length cache anchor fetch (incidence seeds) i s = true) :
    BitmapChecks seeds step anchor (projectedLookup cs fetch) := by
  refine ⟨neutral, ?_, ?_⟩
  · intro i hi
    apply checkAnchors_of_cache _ (single i hi)
    intro t ht
    simpa [signedSum, translate, Signature.xor] using correct i hi t (by omega)
  · intro i hi s hs
    have h := pair i hi s hs
    simp only [checkPartners, checkCachedPartners, List.all_eq_true, List.mem_range] at h ⊢
    intro j hj
    have hj' := h j hj
    rw [correct i hi 0 (by decide)] at hj'
    rw [Bool.or_eq_true] at hj' ⊢
    refine hj'.imp (fun e ↦ e) (fun e ↦ checkAnchors_of_cache ?_ e)
    intro t ht
    rw [correct i hi t (by omega), correct j hj (s + t) (by omega), combine_cache, shifted]
    simp [signedSum, translate, Signature.xor]

/-- Repeated matches, missing records, guard bits, high tails, wrong returned keys
and out-of-domain inputs fail even when the low observable bits look plausible. -/
theorem page_rejections :
    fetchPage (fun _ ↦ (2, 0)) 0 = none ∧
    fetchPage (fun _ ↦ (1, 0)) 1 = none ∧
    fetchPage (fun _ ↦ (1, 2 ^ 46)) 0 = none ∧
    fetchPage (fun _ ↦ (1, 2 ^ 48)) 0 = none ∧
    fetchPage (fun _ ↦ (1, 0)) (2 ^ 52) = none ∧
    decodePacked (fun _ ↦ some 1024) 0 = none := by
  decide +kernel

end SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial
