import SKEFTHawking.FaultTolerance.CircuitFaultSpatialSource
import SKEFTHawking.FaultTolerance.CircuitFaultDistanceWeightFour

/-!
# Exclusion through four faults by folding detector lanes

Fold detectors before forming pairs and leave the logical masks unchanged.
A single total function for all unordered pairs of projected rows suffices,
including the diagonal and neutral padding. No overlap, orbit or distinctness
condition is imposed on these pairs. Concrete source inclusion and validation
of every block are separate obligations.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial.Fold

private def fields (lanes : List Nat) (width offset : Nat) : List (Nat × Nat) :=
  lanes.flatMap fun lane ↦ (List.range width).map fun t ↦ (15 * lane + t, 1 <<< (offset + t))

/-- Columns of the remainder of x^i modulo x^5 + x^4 + x^2 + 1 over GF(2),
in ascending order. The low coefficient is the constant term. -/
def tagColumns : List Nat := [1, 2, 4, 8, 16, 21, 31, 11, 22, 25, 7, 14, 28, 13, 26]

/-- Measurement syndromes in reverse time, starting with the final data
syndrome. The earliest comparison uses an implicit zero predecessor. -/
def differences : List Nat → List Nat
  | [] => []
  | x :: xs => (x ^^^ xs.headD 0) :: differences xs

def sumMasks : List Nat → Nat
  | [] => 0
  | x :: xs => x ^^^ sumMasks xs

/-- The first component includes the final difference. -/
def alternating : List Nat → Nat × Nat
  | [] => (0, 0)
  | x :: xs => let p := alternating xs; (x ^^^ p.2, p.1)

/-- Telescoping and alternating sums work for either parity of the round
count. Each internal syndrome contributes exactly once to each color. -/
theorem difference_sums (xs : List Nat) :
    sumMasks (differences xs) = xs.headD 0 ∧
    alternating (differences xs) = (sumMasks xs, xs.headD 0 ^^^ sumMasks xs) := by
  induction xs with
  | nil => simp [differences, sumMasks, alternating]
  | cons x xs ih =>
    have cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    constructor <;> simp only [differences, sumMasks, alternating, ih.1, ih.2, List.headD_cons,
      Nat.xor_assoc, cancel, Nat.xor_self, Nat.xor_zero]

/-- Remainder in the same low five bits as the high tag in the X projection. -/
def tag := xorDetectorProjection ((List.range 15).zip tagColumns)

theorem tag_xor (a b : Nat) : tag (a ^^^ b) = tag a ^^^ tag b :=
  xorDetectorProjection_xor _ a b

/-- The two columns and their shifts represent the thirty final X data
responses on the ordinary syndrome lanes. This control checks the masks,
independently of their correspondence with a parsed circuit. -/
def dataX : List Nat :=
  [0x641, 0x19d].flatMap fun d ↦ (List.range 15).map fun i ↦
    ((d <<< i) ||| (d >>> (15 - i))) &&& 32767

theorem dataX_zero : ∀ x ∈ dataX, tag x = 0 := by decide +kernel

theorem dataX_sums {xs : List Nat} (member : ∀ x ∈ xs, x ∈ dataX) :
    tag (sumMasks xs) = 0 := by
  induction xs with
  | nil => decide +kernel
  | cons x xs ih =>
    rw [sumMasks, tag_xor, dataX_zero _ (member _ (by simp)), Nat.zero_xor]
    exact ih fun y hy ↦ member y (List.mem_cons_of_mem _ hy)

/-- Either alternating choice gives the same X tag on these final data
columns, and more generally on any final syndrome with vanishing remainder. -/
theorem tag_alternating (h : Nat) (zero : tag h = 0) (rounds : List Nat) :
    let p := alternating (differences (h :: rounds))
    tag p.1 = tag (sumMasks rounds) ∧ tag p.2 = tag (sumMasks rounds) := by
  dsimp only
  constructor <;> simp only [(difference_sums (h :: rounds)).2, sumMasks, List.headD_cons,
    tag_xor, zero, Nat.zero_xor]

private def tags : List (Nat × Nat) :=
  [17, 37, 49].flatMap fun lane ↦
    ((List.range 15).map (fun i ↦ 15 * lane + i)).zip (tagColumns.map fun x ↦ x <<< 75)

/-- Spatial input lanes. The first 60 bits fold four flag lanes per round.
The next 15 fold six syndrome lanes. X retains five extra bits on alternating rounds. -/
def columns : Basis → List (Nat × Nat)
  | .x => fields [4, 13, 23, 33, 43] 60 0 ++ fields [8, 17, 27, 37, 47, 49] 15 60 ++ tags
  | .z => fields [0, 9, 19, 29, 39] 60 0 ++ fields [8, 18, 28, 38, 48, 49] 15 60

/-- The input detector mask is in source order. -/
def project (b : Basis) (s : Signature) : Signature :=
  ⟨xorDetectorProjection (columns b) (relabel s.detectors), s.observables⟩

theorem project_xor (b : Basis) (x y : Signature) :
    project b (x.xor y) = (project b x).xor (project b y) := by
  simp only [project, Signature.xor, relabel_xor, xorDetectorProjection_xor]

private theorem project_zero (b : Basis) : project b ⟨0, 0⟩ = ⟨0, 0⟩ := by
  have h := project_xor b ⟨0, 0⟩ ⟨0, 0⟩
  simpa only [Signature.xor, Nat.xor_self] using h

/-- Pair labels via three packed pages. This choice has no trust role. The
checker compares the answer with each actual XOR at its actual detector key. -/
def packedLabel (n a b c key : Nat) : Nat :=
  let z := ((key * 0x679b1989d51deaf1158ad03efe93b65a27a1db7d) >>> 80) &&& (2 ^ 64 - 1)
  ((a >>> (10 * (z % n))) ^^^ (b >>> (10 * ((z >>> 21) % n))) ^^^
    (c >>> (10 * ((z >>> 42) % n)))) &&& 1023

/-- Check one block internally and against the complete suffix. -/
def checkBlock (label : Nat → Nat) (tail : List Signature) : List Signature → Bool
  | [] => true
  | a :: rest =>
    (a :: (rest ++ tail)).all (fun b ↦
      label (a.detectors ^^^ b.detectors) == (a.observables ^^^ b.observables)) &&
    checkBlock label tail rest

def Agrees (label : Nat → Nat) (pool : List Signature) : Prop :=
  ∀ a ∈ pool, ∀ b ∈ pool, label (a.detectors ^^^ b.detectors) = a.observables ^^^ b.observables

variable {label : Nat → Nat} {pool tail block : List Signature}

theorem empty (label : Nat → Nat) : Agrees label [] := by simp [Agrees]

/-- Assemble independently checked blocks, with one common label function. -/
theorem prepend (h : checkBlock label tail block = true) (ht : Agrees label tail) :
    Agrees label (block ++ tail) := by
  induction block with
  | nil => exact ht
  | cons a rest ih =>
    rw [checkBlock, Bool.and_eq_true, List.all_eq_true] at h
    have hr := ih h.2
    simp only [List.cons_append]
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hx₁
    · exact beq_iff_eq.mp (h.1 y hy)
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [Nat.xor_comm, Nat.xor_comm x.observables]
      exact beq_iff_eq.mp (h.1 x (List.mem_cons_of_mem _ hx₁))
    exact hr x hx₁ y hy

variable {basis : Basis} {c : Contract}

private theorem two (hn : (⟨0, 0⟩ : Signature) ∈ pool)
    (ha : Agrees label pool) (w : List Event) (hw : w.length ≤ 2)
    (hm : ∀ e ∈ w, project basis e.signature ∈ pool) :
    label (project basis (parity w)).detectors = (parity w).observables := by
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩ := w
  · simpa only [parity, project_zero, Nat.xor_self] using ha _ hn _ hn
  · have h := ha _ (hm a (by simp)) _ hn
    simp only [parity, project_xor, project_zero]
    simp only [Signature.xor, Nat.xor_zero]
    simpa only [project, Nat.xor_zero] using h
  · have h := ha _ (hm a (by simp)) _ (hm b (by simp))
    simp only [parity, project_xor, project_zero]
    simp only [Signature.xor, Nat.xor_zero]
    exact h
  · simp only [List.length_cons] at hw
    omega

/-- The two projected pair keys agree whenever the original detector XOR
vanishes. Pool coverage can safely forget locations for this lower bound. -/
theorem excludes_four (hn : (⟨0, 0⟩ : Signature) ∈ pool) (ha : Agrees label pool)
    (hm : ∀ e ∈ c.events, project basis e.signature ∈ pool) :
    excludesThrough c 4 = true := by
  rw [excludesThrough_iff]
  intro w hw hf
  have mem (e : Event) (he : e ∈ w) := hm e (hf.1.1 e he)
  have left := two hn ha (w.take 2) (by simp) (basis := basis)
    (fun e he ↦ mem e (List.mem_of_mem_take he))
  have right := two hn ha (w.drop 2) (by rw [List.length_drop]; omega) (basis := basis)
    (fun e he ↦ mem e (List.mem_of_mem_drop he))
  have split : parity w = (parity (w.take 2)).xor (parity (w.drop 2)) := by
    rw [← parity_append, List.take_append_drop]
  have hd := hf.2.1
  rw [split, Signature.xor] at hd
  have he : (parity (w.take 2)).detectors = (parity (w.drop 2)).detectors := by
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using
      congrArg (fun z ↦ z ^^^ (parity (w.drop 2)).detectors) hd
  apply hf.2.2
  rw [split, Signature.xor]
  simp only [project, he] at left right
  rw [← left, ← right, Nat.xor_self]

/-- Original occurrence membership, with no default value on failed propagation. -/
def Covers (basis : Basis) (schedule : List ExpandedInstruction) (pool : List Signature) : Prop :=
  ∀ f ∈ sourceOccurrences schedule, ∃ s, forwardSignature schedule f = some s ∧ project basis s ∈ pool

/-- Reuse ordered replay if the full spatial pool maps into the smaller set. -/
theorem covers_of_slots {schedule : List ExpandedInstruction} {rows spatial : List Signature}
    {chunks : List (Nat × Nat)} (packed : packedSourceSignatures schedule = some rows)
    (checked : checkSourceFrom spatial.toArray rows.toArray 0 chunks = true)
    (folded : ∀ s ∈ spatial, (⟨xorDetectorProjection (columns basis) s.detectors,
      s.observables⟩ : Signature) ∈ pool) : Covers basis schedule pool := by
  intro f hf
  obtain ⟨s, hs, hm⟩ := source_forward_mem packed checked hf
  exact ⟨s, hs, folded _ hm⟩

/-- The witness uses the original event signatures and location constraints. -/
theorem source_distance_five {schedule : List ExpandedInstruction} {w : List Event}
    (hn : (⟨0, 0⟩ : Signature) ∈ pool) (ha : Agrees label pool)
    (hc : Covers basis schedule pool) (len : w.length = 5)
    (upper : replay (sourceContract schedule fun f ↦
      (forwardSignature schedule f).getD ⟨0, 0⟩) w = true) :
    ExactDistance (sourceContract schedule fun f ↦
      (forwardSignature schedule f).getD ⟨0, 0⟩) 5 := by
  apply checkDistance_sound (witness := w)
  refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨decide_eq_true len, upper⟩,
    excludes_four (basis := basis) hn ha ?_⟩
  intro e he
  obtain ⟨f, hf, rfl⟩ := mem_sourceContract_iff.mp he
  obtain ⟨s, hs, hm⟩ := hc f hf
  simpa only [hs, Option.getD_some] using hm

/-- Two individually consistent blocks can disagree across the boundary.
The diagonal also requires the neutral key to return zero. -/
theorem boundary_control :
    let a : List Signature := [⟨1, 1⟩, ⟨4, 1⟩]
    let b : List Signature := [⟨2, 0⟩, ⟨7, 0⟩]
    let label := fun _ : Nat ↦ 0
    checkBlock label [] a = true ∧
    checkBlock label [] b = true ∧
    checkBlock label b a = false ∧
    checkBlock (fun _ ↦ 1) [] [⟨1, 1⟩] = false := by
  decide +kernel

end SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial.Fold
