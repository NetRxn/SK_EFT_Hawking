import SKEFTHawking.FaultTolerance.CircuitFaultSpatialMatching
import SKEFTHawking.FaultTolerance.CircuitFaultStarCertificate

/-!
# Spatial matching with a detector-dependent observable action

For the detector layout in `scripts/research/spatial_matching.py`, a shear converts
the signed shift to independent detector and logical actions. Their fifteenth powers
fix each basis input, hence every masked input. The X and Z instances give transport
on orbit pools for arbitrary seed lists. Identifying such a pool with the circuit
inventory and checking coverage and lookup agreement are separate obligations.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial

/-- All fifty detector lanes, in spatial order. -/
def detectorMask : Nat := 2 ^ 750 - 1

/-- The low bit of every 15-bit lane. -/
def firstMask : Nat := detectorMask / 32767

/-- Advance each lane by one site, wrapping its top bit to its low bit. -/
def rotate (d : Nat) : Nat :=
  ((d <<< 1) &&& (detectorMask ^^^ firstMask)) ||| ((d >>> 14) &&& firstMask)

/-- Rotation distributes over arbitrary detector sums, including unmasked inputs. -/
theorem rotate_xor (x y : Nat) : rotate (x ^^^ y) = rotate x ^^^ rotate y := by
  have disjoint : (detectorMask ^^^ firstMask) &&& firstMask = 0 := by decide +kernel
  apply Nat.eq_of_testBit_eq
  intro i
  have hf := congrArg (fun d : Nat ↦ d.testBit i) disjoint
  simp only [rotate, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_xor, Nat.zero_testBit] at hf ⊢
  cases h : firstMask.testBit i <;>
    simp [h, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right] at hf ⊢
  simp [hf]

private theorem repeat_xor {f : Nat → Nat} (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (k x y : Nat) : Nat.repeat f k (x ^^^ y) = Nat.repeat f k x ^^^ Nat.repeat f k y := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg f ih).trans (hf _ _)

private theorem mask_succ (x n : Nat) :
    x &&& (2 ^ (n + 1) - 1) =
      (x &&& (2 ^ n - 1)) ^^^ (if x.testBit n then 1 <<< n else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : n = i
  · subst i
    cases hx : x.testBit n <;> simp [Nat.one_shiftLeft, hx]
  · have hi : i < n + 1 ↔ i < n := by omega
    cases hx : x.testBit n <;> simp [Nat.one_shiftLeft, hi, h]

/-- It suffices to test a linear action on the one-bit inputs in its declared width. -/
theorem period_of_basis {f : Nat → Nat} (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    {k n : Nat} (hb : ∀ i ∈ List.range n, Nat.repeat f k (1 <<< i) = 1 <<< i) (x : Nat) :
    Nat.repeat f k (x &&& (2 ^ n - 1)) = x &&& (2 ^ n - 1) := by
  have hz : Nat.repeat f k 0 = 0 := by simpa only [Nat.xor_self] using repeat_xor hf k 0 0
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have top := hb n (List.mem_range.mpr (Nat.lt_succ_self _))
    have low := ih fun i hi ↦ hb i (List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hi)))
    rw [mask_succ, repeat_xor hf, low]
    split <;> simp only [top, hz]

private theorem rotate_basis : ∀ i ∈ List.range 750,
    Nat.repeat rotate 15 (1 <<< i) = 1 <<< i := by
  decide +kernel

/-- Logical columns in increasing bit order for X. -/
def logicalX : Nat → Nat :=
  xorDetectorProjection ((List.range 10).zip [23, 25, 10, 31, 16, 864, 448, 576, 704, 832])

/-- Logical columns in increasing bit order for Z. -/
def logicalZ : Nat → Nat :=
  xorDetectorProjection ((List.range 10).zip [15, 5, 6, 11, 17, 32, 576, 896, 704, 864])

/-- Assign up to fifteen gauge columns in site order to each listed detector lane. -/
def laneGauge (lanes columns : List Nat) : Nat → Nat :=
  xorDetectorProjection (lanes.flatMap fun lane ↦
    ((List.range 15).map (fun t ↦ lane * 15 + t)).zip columns)

/-- Detector contribution to the change of X observable coordinates. -/
def gaugeX : Nat → Nat :=
  laneGauge [8, 17, 27, 37, 47, 49] [0, 9, 0, 31, 0, 17, 11, 20, 17, 10, 31, 30, 10, 2, 6]

/-- Detector contribution to the change of Z observable coordinates. -/
def gaugeZ : Nat → Nat :=
  laneGauge [8, 18, 28, 38, 48, 49]
    [0, 870, 0, 106, 0, 264, 80, 78, 549, 632, 582, 100, 768, 286, 315]

private theorem logicalX_basis : ∀ i ∈ List.range 10,
    Nat.repeat logicalX 15 (1 <<< i) = 1 <<< i := by
  decide +kernel

private theorem logicalZ_basis : ∀ i ∈ List.range 10,
    Nat.repeat logicalZ 15 (1 <<< i) = 1 <<< i := by
  decide +kernel

/-- Change observable coordinates by a detector-dependent XOR. -/
def shear (g : Nat → Nat) (a : Signature) : Signature :=
  ⟨a.detectors, a.observables ^^^ g a.detectors⟩

private theorem shear_twice (g : Nat → Nat) (a : Signature) : shear g (shear g a) = a := by
  simp [shear, Nat.xor_assoc]

/-- Conjugate independent detector and logical rotations by the gauge shear. -/
def signedStep (g l : Nat → Nat) (a : Signature) : Signature :=
  shear g ⟨rotate a.detectors, l (shear g a).observables⟩

private theorem shear_xor {g : Nat → Nat} (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (a b : Signature) : shear g (a.xor b) = (shear g a).xor (shear g b) := by
  simp only [shear, Signature.xor, hg, Nat.xor_assoc]
  rw [← Nat.xor_assoc b.observables, Nat.xor_comm b.observables, Nat.xor_assoc]

private theorem signedStep_xor {g l : Nat → Nat} (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hl : ∀ x y, l (x ^^^ y) = l x ^^^ l y) (a b : Signature) :
    signedStep g l (a.xor b) = (signedStep g l a).xor (signedStep g l b) := by
  rw [signedStep, signedStep, signedStep, ← shear_xor hg, shear_xor hg a b]
  simp only [Signature.xor, rotate_xor, hl]

private theorem signedStep_zero {g l : Nat → Nat} (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hl : ∀ x y, l (x ^^^ y) = l x ^^^ l y) : signedStep g l ⟨0, 0⟩ = ⟨0, 0⟩ := by
  simpa only [Signature.xor, Nat.xor_self] using signedStep_xor hg hl ⟨0, 0⟩ ⟨0, 0⟩

/-- Signed transport commutes with arbitrary sums, without a pool membership assumption. -/
theorem signedSum_step {g l : Nat → Nat} (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hl : ∀ x y, l (x ^^^ y) = l x ^^^ l y) (xs : List Signature) :
    signedSum (xs.map (signedStep g l)) = signedStep g l (signedSum xs) := by
  induction xs with
  | nil => exact (signedStep_zero hg hl).symm
  | cons x xs ih =>
    change (signedStep g l x).xor (signedSum (xs.map _)) = signedStep g l (x.xor (signedSum xs))
    rw [ih, signedStep_xor hg hl]

/-- The intermediate coordinate changes cancel for any number of shifts. -/
theorem repeat_signedStep (g l : Nat → Nat) (a : Signature) (n : Nat) :
    Nat.repeat (signedStep g l) n (shear g a) =
      shear g ⟨Nat.repeat rotate n a.detectors, Nat.repeat l n a.observables⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (congrArg (signedStep g l) ih).trans ?_
    rw [signedStep, shear_twice]
    rfl

/-- Spatial transport of X signatures in the original observable coordinates. -/
def stepX : Signature → Signature := signedStep gaugeX logicalX

/-- Spatial transport of Z signatures in the original observable coordinates. -/
def stepZ : Signature → Signature := signedStep gaugeZ logicalZ

/-- An X replay row changes label under a one-site shift. -/
theorem stepX_control :
    stepX ⟨0x19d000000000000000000000000000000, 58⟩ =
      ⟨0x19d000000000000000000000000000000 <<< 1, 892⟩ := by
  decide +kernel

/-- A Z replay row changes label under a one-site shift. -/
theorem stepZ_control :
    stepZ ⟨0x173000000000000000000000000000000, 9⟩ =
      ⟨0x173000000000000000000000000000000 <<< 1, 28⟩ := by
  decide +kernel

/-- Clip the detector mask to 750 bits and the gauged observable to ten bits.
Inputs and outputs both use the original observable coordinates. -/
def normalizeSeed (g : Nat → Nat) (a : Signature) : Signature :=
  let d := a.detectors &&& detectorMask
  shear g ⟨d, (a.observables ^^^ g d) &&& (2 ^ 10 - 1)⟩

private theorem projection_mask {cs : List (Nat × Nat)}
    (h : ∀ c ∈ cs, c.2 < 2 ^ 10) (x : Nat) :
    xorDetectorProjection cs x &&& (2 ^ 10 - 1) = xorDetectorProjection cs x := by
  induction cs with
  | nil => simp [xorDetectorProjection]
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := List.forall_mem_cons.mp h
    specialize ih hcs
    simp only [xorDetectorProjection, List.foldr_cons] at ih ⊢
    split
    · rw [Nat.and_xor_distrib_right, ih, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hc]
    · exact ih

private theorem mask_eq_of_lt {x n : Nat} (h : x < 2 ^ n) : x &&& (2 ^ n - 1) = x :=
  (Nat.and_two_pow_sub_one_eq_mod x n).trans (Nat.mod_eq_of_lt h)

private theorem normalizeSeed_eq {cs : List (Nat × Nat)}
    (h : ∀ c ∈ cs, c.2 < 2 ^ 10) (a : Signature)
    (hd : a.detectors < 2 ^ 750) (ho : a.observables < 2 ^ 10) :
    normalizeSeed (xorDetectorProjection cs) a = a := by
  simp only [normalizeSeed, detectorMask, mask_eq_of_lt hd, shear, Nat.and_xor_distrib_right,
    mask_eq_of_lt ho, projection_mask h,
    Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Normalization leaves every in-range X signature unchanged. -/
theorem normalizeSeedX (a : Signature) (hd : a.detectors < 2 ^ 750) (ho : a.observables < 2 ^ 10) :
    normalizeSeed gaugeX a = a := by
  unfold gaugeX laneGauge
  exact normalizeSeed_eq (by decide +kernel) a hd ho

/-- Normalization leaves every in-range Z signature unchanged. -/
theorem normalizeSeedZ (a : Signature) (hd : a.detectors < 2 ^ 750) (ho : a.observables < 2 ^ 10) :
    normalizeSeed gaugeZ a = a := by
  unfold gaugeZ laneGauge
  exact normalizeSeed_eq (by decide +kernel) a hd ho

private theorem seed_period {g l : Nat → Nat} (hl : ∀ x y, l (x ^^^ y) = l x ^^^ l y)
    (hb : ∀ i ∈ List.range 10, Nat.repeat l 15 (1 <<< i) = 1 <<< i) (a : Signature) :
    Nat.repeat (signedStep g l) 15 (normalizeSeed g a) = normalizeSeed g a := by
  unfold normalizeSeed
  dsimp only
  rw [repeat_signedStep]
  simp only [detectorMask, period_of_basis rotate_xor rotate_basis, period_of_basis hl hb]

/-- Include neutral and all fifteen translates of each normalized signed seed.
Repetitions and shorter orbits are allowed. -/
def orbitPool (g l : Nat → Nat) (seeds : List Signature) : List Signature :=
  ⟨0, 0⟩ :: seeds.flatMap fun a ↦
    (List.range 15).map fun i ↦ Nat.repeat (signedStep g l) i (normalizeSeed g a)

private theorem period_offset {f : Signature → Signature} {a : Signature}
    (ha : Nat.repeat f 15 a = a) (i : Nat) :
    Nat.repeat f 15 (Nat.repeat f i a) = Nat.repeat f i a := by
  have commute (n : Nat) (b : Signature) :
      Nat.repeat f n (f b) = f (Nat.repeat f n b) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg f ih
  induction i with
  | zero => exact ha
  | succ i ih => exact (commute 15 _).trans (congrArg f ih)

/-- A linear gauge and a linear logical action of period dividing fifteen give all five
spatial transport obligations on the generated pool. -/
theorem transport_of_gauge {g l : Nat → Nat} (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hl : ∀ x y, l (x ^^^ y) = l x ^^^ l y)
    (hb : ∀ i ∈ List.range 10, Nat.repeat l 15 (1 <<< i) = 1 <<< i)
    (seeds : List Signature) : Transport (orbitPool g l seeds) (signedStep g l) rotate := by
  have hz := signedStep_zero hg hl
  refine ⟨?_, ?_, rotate_xor, fun _ _ ↦ rfl, ?_⟩
  · intro a ha
    simp only [orbitPool, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range] at ha ⊢
    rcases ha with rfl | ⟨s, hs, i, hi, rfl⟩
    · exact Or.inl hz
    right
    refine ⟨s, hs, ?_⟩
    by_cases h : i + 1 < 15
    · exact ⟨i + 1, h, rfl⟩
    · have : i = 14 := by omega
      subst i
      exact ⟨0, by decide, (seed_period (g := g) hl hb s).symm⟩
  · intro a ha
    simp only [orbitPool, List.mem_cons, List.mem_flatMap, List.mem_map] at ha
    rcases ha with rfl | ⟨s, _, i, _, rfl⟩
    · suffices ∀ n, Nat.repeat (signedStep g l) n ⟨0, 0⟩ = ⟨0, 0⟩ from this 15
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg (signedStep g l) ih).trans hz
    · exact period_offset (seed_period hl hb s) i
  · intro xs _ h
    rw [signedSum_step hg hl, h, hz]

/-- Generated X inventory in spatial detector order. -/
def poolX : List Signature → List Signature := orbitPool gaugeX logicalX

/-- Generated Z inventory in spatial detector order. -/
def poolZ : List Signature → List Signature := orbitPool gaugeZ logicalZ

/-- The X shift transports signed sums on every generated X pool. -/
theorem transportX (seeds : List Signature) : Transport (poolX seeds) stepX rotate :=
  transport_of_gauge (g := gaugeX) (l := logicalX)
    (xorDetectorProjection_xor _) (xorDetectorProjection_xor _) logicalX_basis seeds

/-- The Z shift transports signed sums on every generated Z pool. -/
theorem transportZ (seeds : List Signature) : Transport (poolZ seeds) stepZ rotate :=
  transport_of_gauge (g := gaugeZ) (l := logicalZ)
    (xorDetectorProjection_xor _) (xorDetectorProjection_xor _) logicalZ_basis seeds

end SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial
