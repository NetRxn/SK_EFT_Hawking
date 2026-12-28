/-
Faults inside the circuits that measure the checks of a CSS code.

One error type is followed, say `X`. A round measures the checks that detect it
(rows of `H`, one target ancilla each) and the checks of its own type (rows of
`S`, one control ancilla each). The CNOTs run in `D` layers: `τH r i` is the
layer in which the ancilla of the detecting check `r` meets qubit `i`, and
`τS r i` the same for the checks of `S`. An `X` error on a qubit is copied to
the ancillas of `H` it meets later; an `X` error on a control ancilla is copied
to the qubits that ancilla meets later. For `Z` errors the two matrices change
places.

The state of a round is the `X` part of the Pauli frame relative to the ideal
circuit, a binary vector on qubits and ancillas (`Wire`). Elementary faults are
a flip of one wire before any layer or after the last one, and a joint flip of
the two wires of a CNOT just after it.

* `exists_light_spread`: the qubit error left by one elementary fault agrees up
  to a row of `S` with one of weight at most `max 1 (w/2)`.
* `measured_eq_record`: running `T` faulty rounds measures the record of a
  space-time history (`circuitHistory`) in the sense of
  `RepeatedMeasurementThreshold`.

The statements hold for all layer assignments. A physical circuit needs more: the
gates of a layer must be disjoint, and without faults the ancillas must measure
the checks. `Valid` states both. If gates of one layer share a wire, `layer` is a
simultaneous update and need not be a sequence of gates.

Every round starts from fresh ancillas: `initial` puts zeros on them, and a
preparation fault is a flip before layer `0`.
-/

import SKEFTHawking.FaultTolerance.RepeatedMeasurementThreshold

namespace SKEFTHawking.FaultTolerance

open Finset Matrix

/-- Qubits, control ancillas (one per row of `S`), target ancillas (one per row
of `H`). -/
abbrev Wire (ι σ ρ : Type*) := ι ⊕ σ ⊕ ρ

/-- Frames: the flipped wires. -/
abbrev Frame (ι σ ρ : Type*) := Wire ι σ ρ → ZMod 2

/-- One round of check measurement in `D` layers of CNOTs. -/
structure RoundCircuit (ι σ ρ : Type*) (D : ℕ) where
  /-- The checks of the error's own type. -/
  S : Matrix σ ι (ZMod 2)
  /-- The checks that detect the error. -/
  H : Matrix ρ ι (ZMod 2)
  /-- The layer of the CNOT between a control ancilla and a qubit. -/
  τS : σ → ι → Fin D
  /-- The layer of the CNOT between a qubit and a target ancilla. -/
  τH : ρ → ι → Fin D

namespace RoundCircuit

variable {ι σ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype ρ] [DecidableEq ρ] {D T : ℕ} (C : RoundCircuit ι σ ρ D)

/-- The action of the CNOTs of layer `j` on a frame. -/
def layer (j : Fin D) (f : Frame ι σ ρ) : Frame ι σ ρ
  | .inl i => f (.inl i) + ∑ r, if C.τS r i = j then C.S r i * f (.inr (.inl r)) else 0
  | .inr (.inl r) => f (.inr (.inl r))
  | .inr (.inr r) => f (.inr (.inr r)) + ∑ i, if C.τH r i = j then C.H r i * f (.inl i) else 0

/-- A schedule that a circuit can run. Two different CNOTs of one layer share no
wire, and each control ancilla meets, before the target ancilla of a check
does, an even number of the qubits common to both. The last condition makes a flip of a
freshly prepared control ancilla, which has no physical effect, invisible to
all checks, so that the checks can be measured together. This presumes that the
rows of `S` and `H` are orthogonal, as in a CSS code. -/
structure Valid : Prop where
  controlAncilla : ∀ r i i', C.S r i ≠ 0 → C.S r i' ≠ 0 → C.τS r i = C.τS r i' → i = i'
  targetAncilla : ∀ r i i', C.H r i ≠ 0 → C.H r i' ≠ 0 → C.τH r i = C.τH r i' → i = i'
  qubitControl : ∀ i r r', C.S r i ≠ 0 → C.S r' i ≠ 0 → C.τS r i = C.τS r' i → r = r'
  qubitTarget : ∀ i r r', C.H r i ≠ 0 → C.H r' i ≠ 0 → C.τH r i = C.τH r' i → r = r'
  qubitBoth : ∀ i r r', C.S r i ≠ 0 → C.H r' i ≠ 0 → C.τS r i ≠ C.τH r' i
  crossing : ∀ r r', (∑ i, if C.τS r i < C.τH r' i then C.S r i * C.H r' i else 0) = 0

/-- The frame before layer `k` (after the last layer for `k = D`), when the
flips `κ j` are inserted before layer `j`; the flips `κ k` are included. -/
def frameAt (κ : Fin (D + 1) → Frame ι σ ρ) (k : Fin (D + 1)) : Frame ι σ ρ :=
  Fin.induction (motive := fun _ => Frame ι σ ρ) (κ 0) (fun j f => C.layer j f + κ j.succ) k

omit [DecidableEq ι] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
theorem frameAt_zero (κ : Fin (D + 1) → Frame ι σ ρ) : C.frameAt κ 0 = κ 0 := rfl

omit [DecidableEq ι] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
theorem frameAt_succ (κ : Fin (D + 1) → Frame ι σ ρ) (j : Fin D) :
    C.frameAt κ j.succ = C.layer j (C.frameAt κ j.castSucc) + κ j.succ := by
  simp only [frameAt, Fin.induction_succ]

omit [DecidableEq ι] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
theorem layer_add (j : Fin D) (f g : Frame ι σ ρ) :
    C.layer j (f + g) = C.layer j f + C.layer j g := by
  funext x
  rcases x with i | r | r
  · simp only [layer, Pi.add_apply]
    rw [add_add_add_comm, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun r _ => by split <;> ring
  · rfl
  · simp only [layer, Pi.add_apply]
    rw [add_add_add_comm, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun r _ => by split <;> ring

omit [DecidableEq ι] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
theorem layer_smul (j : Fin D) (a : ZMod 2) (f : Frame ι σ ρ) :
    C.layer j (a • f) = a • C.layer j f := by
  funext x
  rcases x with i | r | r <;> simp only [layer, Pi.smul_apply, smul_eq_mul]
  · rw [mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun r _ => by split <;> ring
  · rw [mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun r _ => by split <;> ring

/-- The frame at the end of a round is linear in the inserted flips. -/
def run : (Fin (D + 1) → Frame ι σ ρ) →ₗ[ZMod 2] Frame ι σ ρ where
  toFun κ := C.frameAt κ (Fin.last D)
  map_add' κ κ' := by
    induction Fin.last D using Fin.induction with
    | zero => rfl
    | succ j ih => rw [frameAt_succ, frameAt_succ, frameAt_succ, ih, layer_add]
                   simp only [Pi.add_apply]; abel
  map_smul' a κ := by
    simp only [RingHom.id_apply]
    induction Fin.last D using Fin.induction with
    | zero => rfl
    | succ j ih => rw [frameAt_succ, frameAt_succ, ih, layer_smul, smul_add]; rfl

omit [DecidableEq ι] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
/-- A property of frames that holds for the inserted flips and is preserved by
sums and layers holds at the end of the round. -/
theorem run_induction {P : Frame ι σ ρ → Prop} (hadd : ∀ f g, P f → P g → P (f + g))
    (hlayer : ∀ j f, P f → P (C.layer j f)) {κ : Fin (D + 1) → Frame ι σ ρ}
    (hκ : ∀ j, P (κ j)) : P (C.run κ) := by
  change P (C.frameAt κ (Fin.last D))
  induction Fin.last D using Fin.induction with
  | zero => exact hκ 0
  | succ j ih => rw [frameAt_succ]; exact hadd _ _ (hlayer _ _ ih) (hκ _)

/-- The qubit error `x` present at the start of a round. -/
def initial (x : ι → ZMod 2) : Fin (D + 1) → Frame ι σ ρ :=
  Pi.single 0 (Sum.elim x 0)

omit [DecidableEq ι] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
/-- Without faults the qubit error is unchanged and the target ancillas show its
syndrome. -/
theorem run_initial (x : ι → ZMod 2) :
    C.run (initial x) = Sum.elim x (Sum.elim 0 (C.H *ᵥ x)) := by
  have key : ∀ k : Fin (D + 1), C.frameAt (initial x) k =
      Sum.elim x (Sum.elim 0 fun r =>
        ∑ i, if (C.τH r i).castSucc < k then C.H r i * x i else 0) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      rw [frameAt_zero]
      funext y
      rcases y with i | r | r <;> simp [initial]
    | succ j ih =>
      rw [frameAt_succ, ih]
      funext y
      rcases y with i | r | r
      · simp [layer, initial]
      · simp [layer, initial]
      · simp only [layer, initial, Pi.add_apply, Sum.elim_inr, Sum.elim_inl]
        rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), Pi.zero_apply, add_zero, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rcases lt_trichotomy (C.τH r i) j with h | h | h
        · have h1 : (C.τH r i).castSucc < j.succ := by
            rw [Fin.lt_def] at h ⊢
            simp only [Fin.val_castSucc, Fin.val_succ]; omega
          simp [h, h1, h.ne]
        · subst h; simp
        · have h1 : ¬ (C.τH r i).castSucc < j.succ := by
            rw [Fin.lt_def] at h ⊢
            simp only [Fin.val_castSucc, Fin.val_succ]; omega
          have h2 : ¬ C.τH r i < j := not_lt.2 h.le
          simp [h1, h2, h.ne']
  change C.frameAt (initial x) (Fin.last D) = _
  rw [key]
  funext y
  rcases y with i | r | r <;> simp [mulVec, dotProduct, Fin.castSucc_lt_last]

/-! ### Elementary faults -/

/-- Elementary faults of one round: a flip of one wire before layer `k`, or
after the last layer for `k = D`; a joint flip of both wires of a CNOT with a
control ancilla; the same with a target ancilla. -/
abbrev Fault := (Fin (D + 1) × Wire ι σ ρ) ⊕ {g : σ × ι // C.S g.1 g.2 ≠ 0} ⊕
  {g : ρ × ι // C.H g.1 g.2 ≠ 0}

instance instDecidableEqFault : DecidableEq C.Fault := fun a b => instDecidableEqSum a b

instance instDecidableEqRoundFault : DecidableEq (Fin T × C.Fault) :=
  fun a b => instDecidableEqProd a b

/-- The flips inserted by an elementary fault. -/
def kick : C.Fault → Fin (D + 1) → Frame ι σ ρ
  | .inl (k, y) => Pi.single k (Pi.single y 1)
  | .inr (.inl g) => Pi.single (C.τS g.1.1 g.1.2).succ
      (Pi.single (.inl g.1.2) 1 + Pi.single (.inr (.inl g.1.1)) 1)
  | .inr (.inr g) => Pi.single (C.τH g.1.1 g.1.2).succ
      (Pi.single (.inl g.1.2) 1 + Pi.single (.inr (.inr g.1.1)) 1)

/-- The qubit error left at the end of the round by one elementary fault. -/
def spread (x : C.Fault) : ι → ZMod 2 := fun i => C.run (C.kick x) (.inl i)

/-- The wrong target ancillas at the end of the round after one elementary
fault. -/
def misread (x : C.Fault) : ρ → ZMod 2 := fun r => C.run (C.kick x) (.inr (.inr r))

/-- Frames caused by a flip of qubit `i`. -/
private def QubitFrame (i : ι) (f : Frame ι σ ρ) : Prop :=
  (∀ r, f (.inr (.inl r)) = 0) ∧ (∀ j, j ≠ i → f (.inl j) = 0) ∧
    ∀ r, C.H r i = 0 → f (.inr (.inr r)) = 0

/-- Frames caused by a flip of the control ancilla `r`. -/
private def ControlFrame (r : σ) (f : Frame ι σ ρ) : Prop :=
  (∀ r', r' ≠ r → f (.inr (.inl r')) = 0) ∧ (∀ j, C.S r j = 0 → f (.inl j) = 0) ∧
    ∀ r', (∀ j, C.S r j ≠ 0 → C.H r' j = 0) → f (.inr (.inr r')) = 0

/-- Frames caused by a flip of the target ancilla `r`. -/
private def TargetFrame (r : ρ) (f : Frame ι σ ρ) : Prop :=
  (∀ r', f (.inr (.inl r')) = 0) ∧ (∀ j, f (.inl j) = 0) ∧
    ∀ r', r' ≠ r → f (.inr (.inr r')) = 0

omit [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
private theorem run_qubitFrame {i : ι} {κ : Fin (D + 1) → Frame ι σ ρ}
    (hκ : ∀ j, C.QubitFrame i (κ j)) : C.QubitFrame i (C.run κ) := by
  refine C.run_induction (fun f g hf hg => ?_) (fun j f hf => ?_) hκ
  · refine ⟨fun r => ?_, fun j hj => ?_, fun r hr => ?_⟩
    · simp [hf.1 r, hg.1 r]
    · simp [hf.2.1 j hj, hg.2.1 j hj]
    · simp [hf.2.2 r hr, hg.2.2 r hr]
  · refine ⟨fun r => hf.1 r, fun j' hj => ?_, fun r hr => ?_⟩
    · simp [layer, hf.1, hf.2.1 j' hj]
    · simp only [layer, hf.2.2 r hr, zero_add]
      refine sum_eq_zero fun j' _ => ?_
      by_cases h : j' = i
      · subst h; simp [hr]
      · simp [hf.2.1 j' h]

omit [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
private theorem run_controlFrame {r : σ} {κ : Fin (D + 1) → Frame ι σ ρ}
    (hκ : ∀ j, C.ControlFrame r (κ j)) : C.ControlFrame r (C.run κ) := by
  refine C.run_induction (fun f g hf hg => ?_) (fun j f hf => ?_) hκ
  · refine ⟨fun r' h => ?_, fun j hj => ?_, fun r' h => ?_⟩
    · simp [hf.1 r' h, hg.1 r' h]
    · simp [hf.2.1 j hj, hg.2.1 j hj]
    · simp [hf.2.2 r' h, hg.2.2 r' h]
  · refine ⟨fun r' h => hf.1 r' h, fun j' hj => ?_, fun r' h => ?_⟩
    · simp only [layer, hf.2.1 j' hj, zero_add]
      refine sum_eq_zero fun r' _ => ?_
      by_cases h : r' = r
      · subst h; simp [hj]
      · simp [hf.1 r' h]
    · simp only [layer, hf.2.2 r' h, zero_add]
      refine sum_eq_zero fun j' _ => ?_
      by_cases hj : C.S r j' = 0
      · simp [hf.2.1 j' hj]
      · simp [h j' hj]

omit [DecidableEq ι] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
private theorem run_targetFrame {r : ρ} {κ : Fin (D + 1) → Frame ι σ ρ}
    (hκ : ∀ j, TargetFrame (ι := ι) (σ := σ) r (κ j)) :
    TargetFrame (ι := ι) (σ := σ) r (C.run κ) := by
  refine C.run_induction (fun f g hf hg => ?_) (fun j f hf => ?_) hκ
  · refine ⟨fun r' => ?_, fun j => ?_, fun r' h => ?_⟩
    · simp [hf.1 r', hg.1 r']
    · simp [hf.2.1 j, hg.2.1 j]
    · simp [hf.2.2 r' h, hg.2.2 r' h]
  · refine ⟨fun r' => hf.1 r', fun j' => ?_, fun r' h => ?_⟩
    · simp [layer, hf.1, hf.2.1]
    · simp [layer, hf.2.1, hf.2.2 r' h]

/-- The wire whose flip an elementary fault amounts to: for a joint flip the
control ancilla, or the qubit when the other wire is a target ancilla. -/
def source : C.Fault → Wire ι σ ρ
  | .inl (_, y) => y
  | .inr (.inl g) => .inr (.inl g.1.1)
  | .inr (.inr g) => .inl g.1.2

/-- The checks that a flip of a wire can reach. -/
def near : Wire ι σ ρ → Finset ρ
  | .inl i => univ.filter fun r => C.H r i ≠ 0
  | .inr (.inl r) => (univ.filter fun i => C.S r i ≠ 0).biUnion
      fun i => univ.filter fun r' => C.H r' i ≠ 0
  | .inr (.inr r) => {r}

omit [Fintype ρ] in
private theorem qubitFrame_run {x : C.Fault} {i : ι} (h : C.source x = .inl i) :
    C.QubitFrame i (C.run (C.kick x)) := by
  refine C.run_qubitFrame fun j => ?_
  rcases x with ⟨k, y⟩ | g | g
  · obtain rfl : y = .inl i := h
    by_cases hj : j = k
    · subst hj
      refine ⟨fun r => by simp [kick], fun j' hj' => by simp [kick, hj'], fun r _ => by simp [kick]⟩
    · exact ⟨fun r => by simp [kick, hj], fun j' _ => by simp [kick, hj],
        fun r _ => by simp [kick, hj]⟩
  · simp [source] at h
  · obtain rfl : g.1.2 = i := by simpa [source] using h
    by_cases hj : j = (C.τH g.1.1 g.1.2).succ
    · subst hj
      refine ⟨fun r => by simp [kick], fun j' hj' => by simp [kick, hj'], fun r hr => ?_⟩
      have : r ≠ g.1.1 := by rintro rfl; exact g.2 hr
      simp [kick, this]
    · exact ⟨fun r => by simp [kick, hj], fun j' _ => by simp [kick, hj],
        fun r _ => by simp [kick, hj]⟩

omit [Fintype ρ] in
private theorem controlFrame_run {x : C.Fault} {r : σ} (h : C.source x = .inr (.inl r)) :
    C.ControlFrame r (C.run (C.kick x)) := by
  refine C.run_controlFrame fun j => ?_
  rcases x with ⟨k, y⟩ | g | g
  · obtain rfl : y = .inr (.inl r) := h
    by_cases hj : j = k
    · subst hj
      exact ⟨fun r' hr' => by simp [kick, hr'], fun j' _ => by simp [kick], fun r' _ => by
        simp [kick]⟩
    · exact ⟨fun r' _ => by simp [kick, hj], fun j' _ => by simp [kick, hj],
        fun r' _ => by simp [kick, hj]⟩
  · obtain rfl : g.1.1 = r := by simpa [source] using h
    by_cases hj : j = (C.τS g.1.1 g.1.2).succ
    · subst hj
      refine ⟨fun r' hr' => by simp [kick, hr'], fun j' hj' => ?_, fun r' _ => by simp [kick]⟩
      have : j' ≠ g.1.2 := by rintro rfl; exact g.2 hj'
      simp [kick, this]
    · exact ⟨fun r' _ => by simp [kick, hj], fun j' _ => by simp [kick, hj],
        fun r' _ => by simp [kick, hj]⟩
  · simp [source] at h

omit [Fintype ρ] in
private theorem targetFrame_run {x : C.Fault} {r : ρ} (h : C.source x = .inr (.inr r)) :
    TargetFrame (ι := ι) (σ := σ) r (C.run (C.kick x)) := by
  refine C.run_targetFrame fun j => ?_
  rcases x with ⟨k, y⟩ | g | g
  · obtain rfl : y = .inr (.inr r) := h
    by_cases hj : j = k
    · subst hj
      exact ⟨fun r' => by simp [kick], fun j' => by simp [kick], fun r' hr' => by
        simp [kick, hr']⟩
    · exact ⟨fun r' => by simp [kick, hj], fun j' => by simp [kick, hj],
        fun r' _ => by simp [kick, hj]⟩
  · simp [source] at h
  · simp [source] at h

/-- An elementary fault reaches only the checks near its source: neither their
ancillas nor, in later rounds, their syndrome bits are changed otherwise. -/
theorem reach_eq_zero {x : C.Fault} {r : ρ} (hr : r ∉ C.near (C.source x)) :
    C.misread x r = 0 ∧ (C.H *ᵥ C.spread x) r = 0 := by
  rcases h : C.source x with i | r' | r' <;> rw [h] at hr
  · obtain ⟨-, h2, h3⟩ := C.qubitFrame_run h
    have hi : C.H r i = 0 := by simpa [near] using hr
    refine ⟨h3 r hi, sum_eq_zero fun j _ => ?_⟩
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [spread, h2 j hj]
  · obtain ⟨-, h2, h3⟩ := C.controlFrame_run h
    have hi : ∀ j, C.S r' j ≠ 0 → C.H r j = 0 := by simpa [near] using hr
    refine ⟨h3 r hi, sum_eq_zero fun j _ => ?_⟩
    by_cases hj : C.S r' j = 0
    · simp [spread, h2 j hj]
    · simp [hi j hj]
  · obtain ⟨-, h2, h3⟩ := C.targetFrame_run h
    have hr' : r ≠ r' := by simpa [near] using hr
    exact ⟨h3 r hr', sum_eq_zero fun j _ => by simp [spread, h2 j]⟩

omit [Fintype ρ] in
/-- **A single fault spreads lightly.** Up to a row of `S`, the qubit error left
by an elementary fault has weight at most `max 1 (w/2)`, where `w` bounds the
weight of the rows of `S`: a control ancilla copies its flip to part of its
check, and the part or its complement has at most half the weight. -/
theorem exists_light_spread {w : ℕ} (hS : ∀ r, (univ.filter fun i => C.S r i ≠ 0).card ≤ w)
    (x : C.Fault) : ∃ v : ι → ZMod 2, (binSupp v).card ≤ max 1 (w / 2) ∧
      C.spread x + v ∈ CSSCode.rowSpace C.S := by
  have hself : ∀ v : ι → ZMod 2, v + v = 0 := fun v => by
    funext i; exact CharTwo.add_self_eq_zero _
  rcases h : C.source x with i | r | r
  · obtain ⟨-, h2, -⟩ := C.qubitFrame_run h
    refine ⟨C.spread x, le_trans (card_le_one.2 ?_) (le_max_left _ _), by
      rw [hself]; exact Submodule.zero_mem _⟩
    have key : ∀ j ∈ binSupp (C.spread x), j = i := fun j hj => by
      by_contra hne; exact mem_binSupp.1 hj (h2 j hne)
    intro a ha b hb
    rw [key a ha, key b hb]
  · obtain ⟨-, h2, -⟩ := C.controlFrame_run h
    have hsub : ∀ j, C.S r j = 0 → C.spread x j = 0 := h2
    have hbin : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hcompl : binSupp (C.spread x + C.S r) =
        (univ.filter fun i => C.S r i ≠ 0) \ binSupp (C.spread x) := by
      ext j
      simp only [mem_binSupp, Pi.add_apply, mem_sdiff, mem_filter, mem_univ, true_and, not_not]
      by_cases hj : C.S r j = 0
      · simp [hj, hsub j hj]
      · by_cases hx : C.spread x j = 0
        · simp [hj, hx]
        · rw [hbin _ hj, hbin _ hx]; simp [CharTwo.add_self_eq_zero]
    have hsub' : binSupp (C.spread x) ⊆ univ.filter fun i => C.S r i ≠ 0 := fun j hj => by
      simp only [mem_filter, mem_univ, true_and]
      exact fun h0 => mem_binSupp.1 hj (hsub j h0)
    have hcard := card_sdiff_add_card_eq_card hsub'
    have hw := hS r
    by_cases hle : (binSupp (C.spread x)).card ≤ w / 2
    · exact ⟨C.spread x, hle.trans (le_max_right _ _), by
        rw [hself]; exact Submodule.zero_mem _⟩
    · refine ⟨C.spread x + C.S r, le_trans ?_ (le_max_right _ _), ?_⟩
      · rw [hcompl]; omega
      · rw [← add_assoc, hself, zero_add]
        exact Submodule.subset_span ⟨r, rfl⟩
  · obtain ⟨-, h2, -⟩ := C.targetFrame_run h
    have h0 : C.spread x = 0 := funext h2
    refine ⟨0, by simp [binSupp], ?_⟩
    rw [h0, add_zero]; exact Submodule.zero_mem _

/-! ### Several rounds -/

/-- The flips inserted in one round by a set of elementary faults. -/
def kicks (f : C.Fault → ZMod 2) : Fin (D + 1) → Frame ι σ ρ := ∑ x, f x • C.kick x

/-- The qubit error before each round, and after the last faulty round, when the
circuit runs with the faults `f`. -/
def qubitError (f : Fin T × C.Fault → ZMod 2) (t : Fin (T + 1)) : ι → ZMod 2 :=
  Fin.induction (motive := fun _ => ι → ZMod 2) 0
    (fun u e i => C.run (initial e + C.kicks fun x => f (u, x)) (.inl i)) t

/-- The bits measured in each faulty round, and the syndrome in the perfect last
round, relative to the ideal circuit. -/
def measured (f : Fin T × C.Fault → ZMod 2) (t : Fin (T + 1)) : ρ → ZMod 2 :=
  Fin.lastCases (motive := fun _ => ρ → ZMod 2) (C.H *ᵥ C.qubitError f (Fin.last T))
    (fun u r => C.run (initial (C.qubitError f u.castSucc) + C.kicks fun x => f (u, x))
      (.inr (.inr r))) t

/-- The space-time history equivalent to a set of faults: a fault in round `t`
is a qubit error before round `t + 1` and flips in round `t`. -/
def circuitHistory (T : ℕ) : (Fin T × C.Fault → ZMod 2) →ₗ[ZMod 2] Loc ι ρ T → ZMod 2 where
  toFun f
    | .inl (t, i) => Fin.cases (motive := fun _ => ZMod 2) 0
        (fun u => ∑ x, f (u, x) * C.spread x i) t
    | .inr (u, r) => ∑ x, f (u, x) * C.misread x r
  map_add' f g := by
    funext y
    rcases y with ⟨t, i⟩ | ⟨u, r⟩
    · induction t using Fin.cases <;> simp [add_mul, sum_add_distrib]
    · simp [add_mul, sum_add_distrib]
  map_smul' a f := by
    funext y
    rcases y with ⟨t, i⟩ | ⟨u, r⟩
    · induction t using Fin.cases <;> simp [mul_sum, mul_assoc, -Fintype.sum_sum_type]
    · simp [mul_sum, mul_assoc, -Fintype.sum_sum_type]

theorem run_kicks (f : C.Fault → ZMod 2) (y : Wire ι σ ρ) :
    C.run (C.kicks f) y = ∑ x, f x * C.run (C.kick x) y := by
  simp [kicks, map_sum, Finset.sum_apply]

theorem qubitError_eq_accumulated (f : Fin T × C.Fault → ZMod 2) (t : Fin (T + 1)) :
    C.qubitError f t = accumulated (C.circuitHistory T f) t := by
  induction t using Fin.induction with
  | zero => rw [accumulated_zero]; rfl
  | succ u ih =>
    rw [accumulated_succ, ← ih]
    funext i
    have h1 : C.qubitError f u.succ i =
        C.run (initial (C.qubitError f u.castSucc) + C.kicks fun x => f (u, x)) (.inl i) := by
      simp only [qubitError, Fin.induction_succ]
    rw [h1, map_add, Pi.add_apply, run_initial, run_kicks]
    rfl

/-- **The circuit measures the record of its space-time history.** -/
theorem measured_eq_record (f : Fin T × C.Fault → ZMod 2) :
    C.measured f = record C.H (C.circuitHistory T f) := by
  funext t
  induction t using Fin.lastCases with
  | last =>
    rw [record, flips_last, add_zero, ← qubitError_eq_accumulated]
    simp [measured]
  | cast u =>
    funext r
    have h1 : C.measured f u.castSucc r =
        C.run (initial (C.qubitError f u.castSucc) + C.kicks fun x => f (u, x))
          (.inr (.inr r)) := by simp [measured]
    rw [h1, map_add, Pi.add_apply, run_initial, run_kicks, record, Pi.add_apply,
      flips_castSucc, ← qubitError_eq_accumulated]
    rfl

theorem total_circuitHistory (f : Fin T × C.Fault → ZMod 2) :
    total (C.circuitHistory T f) = C.qubitError f (Fin.last T) := by
  rw [total_eq_accumulated, qubitError_eq_accumulated]

end RoundCircuit

end SKEFTHawking.FaultTolerance
