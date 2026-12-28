/-
Faults in the measurement circuit as edges of a graph.

`flipRun` gives the effect of one flipped wire in a round of check measurement, for
every schedule (`run_single`), and `run_kick` reduces every elementary fault of a valid
schedule to the flip of one wire: a joint flip after a CNOT amounts to a flip of its
control before it.

`GraphSchedule` states what makes the faults of one error type edges of a graph: every
qubit lies in two detecting checks, and every check of the other type meets its four
qubits in an order in which the last two have a syndrome of two checks. For the toric
code this means that a check turns around its site. If it meets opposite qubits one
after the other, a fault between them changes four bits and the structure does not
exist.

For such a schedule every elementary fault either changes no bit and leaves a product
of checks, or belongs to one of four kinds of class (`FaultClass`) and changes exactly
the two bits at the ends of its class (`flip_spec`). All faults of a class leave the
same qubit error up to checks. A smallest set of elementary faults with a given record
gives a smallest set of classes with that record (`classes_decoder`), so
`IsMinFaultDecoder` is minimum-weight matching on the graph of classes, with weight 1
for every class.
-/

import SKEFTHawking.FaultTolerance.CircuitNoiseThreshold
import SKEFTHawking.FaultTolerance.MatchingThreshold

namespace SKEFTHawking.FaultTolerance

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

namespace RoundCircuit

variable {ι σ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype ρ] [DecidableEq ρ] {D T : ℕ} (C : RoundCircuit ι σ ρ D)

/-! ### Flips in a round -/

omit [DecidableEq ι] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
theorem layer_zero (j : Fin D) : C.layer j 0 = 0 := by
  funext x; rcases x with i | r | r <;> simp [layer]

omit [DecidableEq ι] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
/-- Flips before a layer amount to their images after it. -/
theorem run_single_castSucc (j : Fin D) (f : Frame ι σ ρ) :
    C.run (Pi.single j.castSucc f) = C.run (Pi.single j.succ (C.layer j f)) := by
  have h0 : ∀ (k : Fin (D + 1)) (g : Frame ι σ ρ) (l : Fin (D + 1)), l < k →
      C.frameAt (Pi.single k g) l = 0 := by
    intro k g l
    induction l using Fin.induction with
    | zero => intro h; rw [frameAt_zero, Pi.single_eq_of_ne h.ne]
    | succ l ih =>
      intro h
      rw [frameAt_succ, ih ((Fin.castSucc_lt_succ).trans h), layer_zero, Pi.single_eq_of_ne h.ne,
        add_zero]
  have key : ∀ l : Fin (D + 1), j.succ ≤ l →
      C.frameAt (Pi.single j.castSucc f) l = C.frameAt (Pi.single j.succ (C.layer j f)) l := by
    intro l
    induction l using Fin.induction with
    | zero => intro h; exact absurd h (not_le.2 (Fin.succ_pos j))
    | succ l ih =>
      intro h
      rcases h.lt_or_eq with h | h
      · have h1 : j.succ ≤ l.castSucc := by
          rw [Fin.lt_def] at h; rw [Fin.le_def]
          simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢; omega
        rw [frameAt_succ, frameAt_succ, ih h1, Pi.single_eq_of_ne h.ne',
          Pi.single_eq_of_ne ((Fin.castSucc_lt_succ).trans h).ne']
      · obtain rfl := Fin.succ_injective _ h
        have h2 : C.frameAt (Pi.single j.castSucc f) j.castSucc = f := by
          rcases Fin.eq_zero_or_eq_succ j.castSucc with h3 | ⟨i, h3⟩
          · rw [h3, frameAt_zero, Pi.single_eq_same]
          · rw [h3, frameAt_succ, ← h3, Pi.single_eq_same,
              h0 _ _ _ (h3 ▸ Fin.castSucc_lt_succ), layer_zero, zero_add]
        rw [frameAt_succ, frameAt_succ, h2, h0 _ _ _ Fin.castSucc_lt_succ, layer_zero,
          Pi.single_eq_same, Pi.single_eq_of_ne (Fin.castSucc_lt_succ).ne', zero_add, add_zero]
  exact key _ (Fin.le_last _)

/-- The qubit errors after flips `f` before layer `k` have run through the layers
before `l`. -/
private def flowQubit (k l : ℕ) (f : Frame ι σ ρ) (i : ι) : ZMod 2 :=
  f (.inl i) + ∑ s, if k ≤ (C.τS s i).val ∧ (C.τS s i).val < l then
    C.S s i * f (.inr (.inl s)) else 0

/-- The same for the target ancillas. -/
private def flowTarget (k l : ℕ) (f : Frame ι σ ρ) (r : ρ) : ZMod 2 :=
  f (.inr (.inr r)) + ∑ i, if k ≤ (C.τH r i).val ∧ (C.τH r i).val < l then
    C.H r i * C.flowQubit k (C.τH r i).val f i else 0

omit [DecidableEq ι] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
private theorem frameAt_single (k : Fin (D + 1)) (f : Frame ι σ ρ) (l : Fin (D + 1)) :
    C.frameAt (Pi.single k f) l = if l < k then 0 else
      Sum.elim (C.flowQubit k.val l.val f)
        (Sum.elim (fun s => f (.inr (.inl s))) (C.flowTarget k.val l.val f)) := by
  have hstart : Sum.elim (C.flowQubit k.val k.val f)
      (Sum.elim (fun s => f (.inr (.inl s))) (C.flowTarget k.val k.val f)) = f := by
    have h : ∀ n : ℕ, ¬(k.val ≤ n ∧ n < k.val) := fun n => by omega
    funext y
    rcases y with i | r | r <;> simp [flowQubit, flowTarget, h]
  induction l using Fin.induction with
  | zero =>
    rw [frameAt_zero]
    by_cases hk : k = 0
    · subst hk; rw [ite_eq_right (lt_irrefl _), hstart, Pi.single_eq_same]
    · rw [ite_eq_left (Fin.pos_of_ne_zero hk), Pi.single_eq_of_ne (Ne.symm hk)]
  | succ j ih =>
    rw [frameAt_succ, ih]
    by_cases h1 : j.succ < k
    · rw [ite_eq_left h1, ite_eq_left ((Fin.castSucc_lt_succ).trans h1), layer_zero,
        Pi.single_eq_of_ne h1.ne, add_zero]
    rw [ite_eq_right h1]
    by_cases h2 : j.castSucc < k
    · have h3 : k = j.succ := by
        rw [Fin.lt_def] at h1 h2; ext
        simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2 ⊢; omega
      subst h3
      rw [ite_eq_left h2, layer_zero, zero_add, Pi.single_eq_same, hstart]
    have h3 : k.val ≤ j.val := by
      rw [Fin.lt_def] at h2; simpa using h2
    have h4 : j.succ ≠ k := by rintro rfl; simp at h3
    have hstep : ∀ τ : Fin D, ∀ c : ZMod 2,
        (if k.val ≤ τ.val ∧ τ.val < j.val then c else 0) + (if τ = j then c else 0) =
          if k.val ≤ τ.val ∧ τ.val < j.val + 1 then c else 0 := by
      intro τ c
      by_cases h5 : τ = j
      · subst h5; simp [h3]
      · have h6 : τ.val ≠ j.val := fun h => h5 (Fin.ext h)
        have h7 : (k.val ≤ τ.val ∧ τ.val < j.val + 1) = (k.val ≤ τ.val ∧ τ.val < j.val) := by
          refine propext ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
        rw [ite_eq_right h5, add_zero]; simp only [h7]
    rw [ite_eq_right h2, Pi.single_eq_of_ne h4, add_zero]
    funext y
    rcases y with i | s | r
    · simp only [layer, Sum.elim_inl, Sum.elim_inr, flowQubit, Fin.val_castSucc, Fin.val_succ]
      rw [add_assoc, ← sum_add_distrib]
      exact congrArg _ (sum_congr rfl fun s _ => hstep _ _)
    · rfl
    · simp only [layer, Sum.elim_inl, Sum.elim_inr, flowTarget, Fin.val_castSucc, Fin.val_succ]
      rw [add_assoc, ← sum_add_distrib]
      refine congrArg _ (sum_congr rfl fun i _ => ?_)
      rw [← hstep]
      congr 1
      by_cases h5 : C.τH r i = j
      · rw [ite_eq_left h5, ite_eq_left h5, h5]
      · rw [ite_eq_right h5, ite_eq_right h5]

omit [DecidableEq ι] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
/-- **The effect of flips inserted before layer `k`.** A flipped control ancilla is
copied to the qubits it meets from layer `k` on, and a flipped qubit to the target
ancillas it meets later. -/
theorem run_single (k : Fin (D + 1)) (f : Frame ι σ ρ) :
    C.run (Pi.single k f) =
      Sum.elim (fun i => f (.inl i) + ∑ s, if k.val ≤ (C.τS s i).val then
          C.S s i * f (.inr (.inl s)) else 0)
        (Sum.elim (fun s => f (.inr (.inl s))) fun r => f (.inr (.inr r)) +
          ∑ i, if k.val ≤ (C.τH r i).val then C.H r i * (f (.inl i) +
            ∑ s, if k.val ≤ (C.τS s i).val ∧ (C.τS s i).val < (C.τH r i).val then
              C.S s i * f (.inr (.inl s)) else 0) else 0) := by
  change C.frameAt _ (Fin.last D) = _
  rw [frameAt_single, ite_eq_right (not_lt.2 (Fin.le_last k))]
  funext y
  rcases y with i | s | r <;> simp [flowQubit, flowTarget]

/-- The frame at the end of a round after a flip of the wire `y` before layer `k`. -/
def flipRun (k : Fin (D + 1)) (y : Wire ι σ ρ) : Frame ι σ ρ :=
  C.run (Pi.single k (Pi.single y 1))

omit [Fintype ρ] in
theorem flipRun_target (k : Fin (D + 1)) (r : ρ) :
    C.flipRun k (.inr (.inr r)) = Pi.single (.inr (.inr r)) 1 := by
  rw [flipRun, run_single]
  funext y
  rcases y with i | s | r' <;> simp [Pi.single_apply]

omit [Fintype ρ] in
theorem flipRun_qubit (k : Fin (D + 1)) (i : ι) :
    C.flipRun k (.inl i) = Sum.elim (Pi.single i 1)
      (Sum.elim 0 fun r => if k.val ≤ (C.τH r i).val then C.H r i else 0) := by
  rw [flipRun, run_single]
  funext y
  rcases y with i' | s | r
  · simp [Pi.single_apply]
  · simp
  · simp only [Sum.elim_inr]
    rw [sum_eq_single i (fun i' _ h => by simp [h]) (by simp)]
    simp

omit [Fintype ρ] in
theorem flipRun_control (k : Fin (D + 1)) (s : σ) :
    C.flipRun k (.inr (.inl s)) =
      Sum.elim (fun i => if k.val ≤ (C.τS s i).val then C.S s i else 0)
        (Sum.elim (Pi.single s 1) fun r => ∑ i, if k.val ≤ (C.τS s i).val ∧
          (C.τS s i).val < (C.τH r i).val then C.H r i * C.S s i else 0) := by
  rw [flipRun, run_single]
  funext y
  have hs : ∀ (P : σ → Prop) [DecidablePred P] (i : ι),
      (∑ s', if P s' then C.S s' i *
        (Pi.single (.inr (.inl s)) 1 : Frame ι σ ρ) (.inr (.inl s')) else 0) =
        if P s then C.S s i else 0 := fun P _ i => by
    rw [sum_eq_single s (fun s' _ h => by simp [h]) (by simp)]; simp
  rcases y with i | s' | r
  · simp only [Sum.elim_inl]
    rw [hs fun s' => k.val ≤ (C.τS s' i).val]
    simp
  · simp [Pi.single_apply]
  · simp only [Sum.elim_inr]
    rw [Pi.single_eq_of_ne (by simp), zero_add]
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.single_eq_of_ne (by simp), zero_add,
      hs fun s' => k.val ≤ (C.τS s' i).val ∧ (C.τS s' i).val < (C.τH r i).val]
    by_cases h1 : k.val ≤ (C.τS s i).val ∧ (C.τS s i).val < (C.τH r i).val
    · rw [ite_eq_left (h1.1.trans h1.2.le), ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1, mul_zero, ite_self]

/-! ### Every elementary fault amounts to a flip of one wire -/

/-- A flip of one wire before a layer that has the effect of an elementary fault. A
joint flip after a CNOT amounts to a flip of its control before it. -/
def toFlip : C.Fault → Fin (D + 1) × Wire ι σ ρ
  | .inl x => x
  | .inr (.inl g) => ((C.τS g.1.1 g.1.2).castSucc, .inr (.inl g.1.1))
  | .inr (.inr g) => ((C.τH g.1.1 g.1.2).castSucc, .inl g.1.2)

omit [Fintype ρ] in
theorem run_kick (hV : C.Valid) (x : C.Fault) :
    C.run (C.kick x) = C.flipRun (C.toFlip x).1 (C.toFlip x).2 := by
  have hbin : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  rcases x with x | ⟨⟨s, i⟩, hg⟩ | ⟨⟨r, i⟩, hg⟩
  · rfl
  · rw [toFlip, flipRun, run_single_castSucc]
    simp only [kick]
    congr 2
    funext y
    rcases y with i' | s' | r
    · simp only [layer, Pi.add_apply]
      rw [sum_eq_single s (fun s' _ h => by simp [h]) (by simp)]
      by_cases hi : i' = i
      · subst hi; simp [hbin _ hg]
      · by_cases h0 : C.S s i' = 0
        · simp [hi, h0]
        · have : C.τS s i' ≠ C.τS s i := fun h => hi (hV.controlAncilla s i' i h0 hg h)
          simp [hi, this]
    · simp [layer]
    · simp [layer]
  · rw [toFlip, flipRun, run_single_castSucc]
    simp only [kick]
    congr 2
    funext y
    rcases y with i' | s' | r'
    · simp [layer]
    · simp [layer]
    · simp only [layer, Pi.add_apply]
      rw [sum_eq_single i (fun i' _ h => by simp [h]) (by simp)]
      by_cases hr : r' = r
      · subst hr; simp [hbin _ hg]
      · by_cases h0 : C.H r' i = 0
        · simp [hr, h0]
        · have : C.τH r' i ≠ C.τH r i := fun h => hr (hV.qubitTarget i r' r h0 hg h)
          simp [hr, this]

/-! ### Schedules whose faults are edges of a graph -/

/-- An eight-layer schedule in which every fault changes at most two bits. Every
qubit lies in two detecting checks, `fst` and `snd`, and meets the second two layers
after the first. Every check of the other type has four qubits, met in consecutive
layers from `start` on; the last two of them have the two detecting checks `hookFst`
and `hookSnd` as syndrome. One type of check is measured before the other. A qubit
that comes first or last in a check does so in one check only; `partner` names that
check and the qubit it meets next to it. -/
structure GraphSchedule (C : RoundCircuit ι σ ρ 8) where
  valid : C.Valid
  /-- The check that sees the qubit first. -/
  fst : ι → ρ
  /-- The check that sees the qubit second. -/
  snd : ι → ρ
  /-- The layer in which the first check meets the qubit. -/
  step : ι → ℕ
  H_eq : ∀ r i, C.H r i = (if fst i = r then 1 else 0) + if snd i = r then 1 else 0
  layer_fst : ∀ i, (C.τH (fst i) i).val = step i
  layer_snd : ∀ i, (C.τH (snd i) i).val = step i + 2
  /-- The first layer of the checks of the error's own type. -/
  start : ℕ
  /-- The qubits of a check of the error's own type in the order in which it meets them. -/
  qubit : σ → Fin 4 → ι
  S_eq : ∀ s i, C.S s i = ∑ j, if qubit s j = i then 1 else 0
  layer_qubit : ∀ s j, (C.τS s (qubit s j)).val = start + j.val
  orthogonal : ∀ r s, ∑ i, C.H r i * C.S s i = 0
  /-- Whether the checks of the error's own type come before the detecting ones. -/
  before : Bool
  order : ∀ s r i, if before then C.τS s i < C.τH r i else C.τH r i < C.τS s i
  /-- One end of the error left by a fault in the middle of a check. -/
  hookFst : σ → ρ
  /-- The other end. -/
  hookSnd : σ → ρ
  hook_eq : ∀ r s, C.H r (qubit s 2) + C.H r (qubit s 3) =
    (if hookFst s = r then 1 else 0) + if hookSnd s = r then 1 else 0
  /-- The CNOT next to the one where the qubit comes first or last. -/
  partner : ι → σ × ι
  partner_first : ∀ s, partner (qubit s 0) = (s, qubit s 1)
  partner_last : ∀ s, partner (qubit s 3) = (s, qubit s 2)
  card_fst_le : ∀ r, (univ.filter fun i => fst i = r).card ≤ 2
  card_snd_le : ∀ r, (univ.filter fun i => snd i = r).card ≤ 2
  card_hookFst_le : ∀ r, (univ.filter fun s => hookFst s = r).card ≤ 1
  card_hookSnd_le : ∀ r, (univ.filter fun s => hookSnd s = r).card ≤ 1

/-- Classes of faults, the edges of the matching graph. In this order: a wrong
measured bit; a qubit error between two rounds; a qubit error that only the second of
its checks sees in the same round; the error left by a fault in the middle of a
check. -/
abbrev FaultClass (ι σ ρ : Type*) (T : ℕ) :=
  (Fin T × ρ) ⊕ (Fin (T + 1) × ι) ⊕ (Fin T × ι) ⊕ (Fin T × σ)

/-- The vector of an optional class. -/
def classVec {η : Type*} [DecidableEq η] : Option η → η → ZMod 2
  | none => 0
  | some e => Pi.single e 1

namespace GraphSchedule

variable {C : RoundCircuit ι σ ρ 8} (G : C.GraphSchedule)

omit [DecidableEq σ] [Fintype ρ] in
theorem fst_ne_snd (i : ι) : G.fst i ≠ G.snd i := fun h => by
  have h1 := G.layer_fst i
  have h2 := G.layer_snd i
  rw [← h] at h2
  omega

omit [DecidableEq σ] [Fintype ρ] in
theorem qubit_injective (s : σ) : Function.Injective (G.qubit s) := fun j j' h => by
  have h1 := G.layer_qubit s j
  have h2 := G.layer_qubit s j'
  rw [← h] at h2
  exact Fin.ext (by omega)

/-- The time at which the detecting checks see a fault of round `u` on an ancilla of
the other type. -/
def seen (u : Fin T) : Fin (T + 1) := if G.before then u.castSucc else u.succ

/-- One end of a class. -/
def src : FaultClass ι σ ρ T → Fin (T + 1) × ρ
  | .inl (u, r) => (u.castSucc, r)
  | .inr (.inl (t, i)) => (t, G.fst i)
  | .inr (.inr (.inl (u, i))) => (u.castSucc, G.snd i)
  | .inr (.inr (.inr (u, s))) => (G.seen u, G.hookFst s)

/-- The other end. -/
def tgt : FaultClass ι σ ρ T → Fin (T + 1) × ρ
  | .inl (u, r) => (u.succ, r)
  | .inr (.inl (t, i)) => (t, G.snd i)
  | .inr (.inr (.inl (u, i))) => (u.succ, G.fst i)
  | .inr (.inr (.inr (u, s))) => (G.seen u, G.hookSnd s)

/-- A qubit error left by the faults of a class. -/
def rep : FaultClass ι σ ρ T → ι → ZMod 2
  | .inl _ => 0
  | .inr (.inl (_, i)) => Pi.single i 1
  | .inr (.inr (.inl (_, i))) => Pi.single i 1
  | .inr (.inr (.inr (_, s))) => Pi.single (G.qubit s 2) 1 + Pi.single (G.qubit s 3) 1

/-- The class of a flip of a wire before layer `k` of round `u`. -/
def flipClass (u : Fin T) (k : ℕ) : Wire ι σ ρ → Option (FaultClass ι σ ρ T)
  | .inl i =>
    if k ≤ G.step i then some (.inr (.inl (u.castSucc, i)))
    else if k ≤ G.step i + 2 then some (.inr (.inr (.inl (u, i))))
    else some (.inr (.inl (u.succ, i)))
  | .inr (.inl s) =>
    if k = G.start + 1 then some (.inr (.inl (G.seen u, G.qubit s 0)))
    else if k = G.start + 2 then some (.inr (.inr (.inr (u, s))))
    else if k = G.start + 3 then some (.inr (.inl (G.seen u, G.qubit s 3)))
    else none
  | .inr (.inr r) => some (.inl (u, r))

/-- The bits changed by a frame `φ` at the end of round `u`. -/
def changed (C : RoundCircuit ι σ ρ 8) (u : Fin T) (φ : Frame ι σ ρ) : Fin (T + 1) × ρ → ZMod 2 :=
  fun x => (if u.succ = x.1 then (C.H *ᵥ fun i => φ (.inl i)) x.2 else 0) +
    if u.castSucc = x.1 ∨ u.succ = x.1 then φ (.inr (.inr x.2)) else 0

omit [DecidableEq σ] [Fintype ρ] in
theorem H_mulVec_single (i : ι) (r : ρ) :
    (C.H *ᵥ Pi.single i 1) r = (if G.fst i = r then 1 else 0) + if G.snd i = r then 1 else 0 := by
  rw [mulVec_single_one, ← G.H_eq]; rfl

theorem incidence_mulVec_classVec (e : FaultClass ι σ ρ T) (t : Fin (T + 1)) (r : ρ) :
    (incidence G.src G.tgt *ᵥ classVec (some e)) (t, r) =
      (if G.src e = (t, r) then 1 else 0) + if G.tgt e = (t, r) then 1 else 0 := by
  rw [classVec, mulVec_single_one]; rfl

/-- The qubit error left by a set of classes. -/
def repLin : (FaultClass ι σ ρ T → ZMod 2) →ₗ[ZMod 2] ι → ZMod 2 :=
  Fintype.linearCombination (ZMod 2) G.rep

theorem repLin_classVec (e : FaultClass ι σ ρ T) : G.repLin (classVec (some e)) = G.rep e := by
  rw [repLin, classVec, Fintype.linearCombination_apply_single, one_smul]

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
private theorem add_self_mem {C : RoundCircuit ι σ ρ 8} {v : ι → ZMod 2} :
    v + v ∈ CSSCode.rowSpace C.S := by
  have : v + v = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  rw [this]; exact Submodule.zero_mem _

private theorem ends_early {A B F S : Prop} [Decidable A] [Decidable B] [Decidable F] [Decidable S]
    (h : ¬(A ∧ B)) : ((if B then ((if F then 1 else 0) + if S then 1 else 0) else 0) +
      if A ∨ B then ((if F then 1 else 0) + if S then 1 else 0) else 0 : ZMod 2) =
        (if A ∧ F then 1 else 0) + if A ∧ S then 1 else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hF : F <;> by_cases hS : S <;>
    simp only [hA, hB, hF, hS] at h ⊢ <;> first | (simp at h; done) | decide

private theorem ends_diag {A B F S : Prop} [Decidable A] [Decidable B] [Decidable F] [Decidable S]
    (h : ¬(A ∧ B)) : ((if B then ((if F then 1 else 0) + if S then 1 else 0) else 0) +
      if A ∨ B then (if S then 1 else 0) else 0 : ZMod 2) =
        (if A ∧ S then 1 else 0) + if B ∧ F then 1 else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hF : F <;> by_cases hS : S <;>
    simp only [hA, hB, hF, hS] at h ⊢ <;> first | (simp at h; done) | decide

/-- The class of a flipped qubit has the right ends and the right qubit error. -/
private theorem flip_qubit (u : Fin T) (k : Fin 9) (i : ι) :
    changed C u (C.flipRun k (.inl i)) =
        incidence G.src G.tgt *ᵥ classVec (G.flipClass u k.val (.inl i)) ∧
      (fun j => C.flipRun k (.inl i) (.inl j)) +
        G.repLin (classVec (G.flipClass u k.val (.inl i))) ∈ CSSCode.rowSpace C.S := by
  have hread : ∀ r, C.flipRun k (.inl i) (.inr (.inr r)) =
      (if k.val ≤ G.step i ∧ G.fst i = r then 1 else 0) +
        if k.val ≤ G.step i + 2 ∧ G.snd i = r then 1 else 0 := by
    intro r
    rw [flipRun_qubit]
    simp only [Sum.elim_inr]
    rw [G.H_eq]
    by_cases h1 : G.fst i = r
    · subst h1
      simp [G.layer_fst, (G.fst_ne_snd i).symm]
    · by_cases h2 : G.snd i = r
      · subst h2; simp [G.layer_snd, h1]
      · simp [h1, h2]
  have hq : (fun j => C.flipRun k (.inl i) (.inl j)) = Pi.single i 1 := by
    rw [flipRun_qubit]; rfl
  have hu : u.castSucc ≠ u.succ := (Fin.castSucc_lt_succ).ne
  have h2 := CharTwo.add_self_eq_zero (1 : ZMod 2)
  constructor
  · funext ⟨t, r⟩
    have hAB : ¬(u.castSucc = t ∧ u.succ = t) := fun h => hu (h.1.trans h.2.symm)
    simp only [changed, hq, hread, G.H_mulVec_single, flipClass]
    by_cases h1 : k.val ≤ G.step i
    · have h3 : k.val ≤ G.step i + 2 := by omega
      simp only [h1, h3, ite_true, true_and, G.incidence_mulVec_classVec, src, tgt, Prod.mk.injEq]
      exact ends_early hAB
    by_cases h3 : k.val ≤ G.step i + 2
    · simp only [h1, h3, ite_true, ite_false, true_and, false_and, zero_add,
        G.incidence_mulVec_classVec, src, tgt, Prod.mk.injEq]
      exact ends_diag hAB
    · simp only [h1, h3, ite_false, false_and, add_zero, ite_self,
        G.incidence_mulVec_classVec, src, tgt, Prod.mk.injEq]
      by_cases h4 : u.succ = t <;> simp [h4]
  · rw [hq]
    simp only [flipClass]
    split_ifs <;> rw [repLin_classVec] <;> exact add_self_mem

/-- A flipped target ancilla is a wrong measured bit. -/
private theorem flip_target (u : Fin T) (k : Fin 9) (r₀ : ρ) :
    changed C u (C.flipRun k (.inr (.inr r₀))) =
        incidence G.src G.tgt *ᵥ classVec (G.flipClass u k.val (.inr (.inr r₀))) ∧
      (fun j => C.flipRun k (.inr (.inr r₀)) (.inl j)) +
        G.repLin (classVec (G.flipClass u k.val (.inr (.inr r₀)))) ∈ CSSCode.rowSpace C.S := by
  have hu : u.castSucc ≠ u.succ := (Fin.castSucc_lt_succ).ne
  have hq : (fun j => C.flipRun k (.inr (.inr r₀)) (.inl j)) = 0 := by
    rw [flipRun_target]; funext j; simp
  constructor
  · funext ⟨t, r⟩
    simp only [changed, hq, flipClass, G.incidence_mulVec_classVec, src, tgt, Prod.mk.injEq]
    rw [flipRun_target, mulVec_zero]
    by_cases h4 : u.castSucc = t <;> by_cases h5 : u.succ = t <;> by_cases h6 : r₀ = r <;>
      simp_all [eq_comm]
  · rw [hq, zero_add]
    simp only [flipClass]
    rw [repLin_classVec]; exact Submodule.zero_mem _

omit [Fintype ρ] in
/-- The qubits that a control ancilla flipped before layer `k` still meets. -/
private theorem control_spread (k : Fin 9) (s : σ) :
    (fun j => C.flipRun k (.inr (.inl s)) (.inl j)) =
      ∑ j : Fin 4, if k.val ≤ G.start + j.val then Pi.single (G.qubit s j) 1 else 0 := by
  funext i
  rw [flipRun_control]
  simp only [Sum.elim_inl, Finset.sum_apply]
  rw [G.S_eq, ← mul_boole, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : G.qubit s j = i
  · subst h
    rw [G.layer_qubit]
    by_cases hk : k.val ≤ G.start + j.val <;> simp [hk]
  · split_ifs <;> simp [Ne.symm h]

omit [Fintype ρ] in
/-- A flipped control ancilla changes the bits of the syndrome of the error it
leaves, at one time. -/
private theorem changed_control (u : Fin T) (k : Fin 9) (s : σ) (t : Fin (T + 1)) (r : ρ) :
    changed C u (C.flipRun k (.inr (.inl s))) (t, r) = if G.seen u = t then
      (C.H *ᵥ fun j => C.flipRun k (.inr (.inl s)) (.inl j)) r else 0 := by
  have hu : u.castSucc ≠ u.succ := (Fin.castSucc_lt_succ).ne
  have hread : C.flipRun k (.inr (.inl s)) (.inr (.inr r)) = if G.before then
      (C.H *ᵥ fun j => C.flipRun k (.inr (.inl s)) (.inl j)) r else 0 := by
    rw [flipRun_control]
    simp only [Sum.elim_inr, Sum.elim_inl]
    by_cases hb : G.before
    · rw [ite_eq_left hb]
      refine sum_congr rfl fun i _ => ?_
      have h1 := G.order s r i
      rw [ite_eq_left hb, Fin.lt_def] at h1
      change _ = C.H r i * (if k.val ≤ (C.τS s i).val then C.S s i else 0)
      by_cases h2 : k.val ≤ (C.τS s i).val
      · rw [ite_eq_left ⟨h2, h1⟩, ite_eq_left h2]
      · rw [ite_eq_right fun h => h2 h.1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right hb]
      refine sum_eq_zero fun i _ => ite_eq_right fun h => ?_
      have h1 := G.order s r i
      rw [ite_eq_right hb, Fin.lt_def] at h1
      omega
  simp only [changed, hread, seen]
  generalize (C.H *ᵥ fun j => C.flipRun k (.inr (.inl s)) (.inl j)) r = x
  have hx := CharTwo.add_self_eq_zero x
  by_cases hb : G.before <;> by_cases h4 : u.castSucc = t <;> by_cases h5 : u.succ = t <;>
    simp_all

private theorem flip_control (u : Fin T) (k : Fin 9) (s : σ) :
    changed C u (C.flipRun k (.inr (.inl s))) =
        incidence G.src G.tgt *ᵥ classVec (G.flipClass u k.val (.inr (.inl s))) ∧
      (fun j => C.flipRun k (.inr (.inl s)) (.inl j)) +
        G.repLin (classVec (G.flipClass u k.val (.inr (.inl s)))) ∈ CSSCode.rowSpace C.S := by
  have hrow : ∑ j : Fin 4, (Pi.single (G.qubit s j) 1 : ι → ZMod 2) = C.S s := by
    funext i
    rw [Finset.sum_apply, G.S_eq]
    exact sum_congr rfl fun j _ => by rw [Pi.single_apply]; simp [eq_comm]
  have hrow0 : C.H *ᵥ C.S s = 0 := funext fun r => G.orthogonal r s
  have hrowm : C.S s ∈ CSSCode.rowSpace C.S := Submodule.subset_span ⟨s, rfl⟩
  have hself : ∀ v : ι → ZMod 2, v + v = 0 := fun v => funext fun _ => CharTwo.add_self_eq_zero _
  -- the class accounts for the error that is left, up to a check
  have key : ∀ e : Option (FaultClass ι σ ρ T),
      (fun j => C.flipRun k (.inr (.inl s)) (.inl j)) + G.repLin (classVec e) ∈
        ({0, C.S s} : Set (ι → ZMod 2)) →
      (∀ t r, (incidence G.src G.tgt *ᵥ classVec e) (t, r) =
        if G.seen u = t then (C.H *ᵥ G.repLin (classVec e)) r else 0) →
      changed C u (C.flipRun k (.inr (.inl s))) = incidence G.src G.tgt *ᵥ classVec e ∧
        (fun j => C.flipRun k (.inr (.inl s)) (.inl j)) + G.repLin (classVec e) ∈
          CSSCode.rowSpace C.S := by
    intro e h1 h2
    constructor
    · funext ⟨t, r⟩
      rw [h2, G.changed_control]
      have h3 : C.H *ᵥ ((fun j => C.flipRun k (.inr (.inl s)) (.inl j)) +
          G.repLin (classVec e)) = 0 := by
        rcases h1 with h1 | h1
        · rw [h1, mulVec_zero]
        · rw [Set.mem_singleton_iff.1 h1, hrow0]
      rw [mulVec_add] at h3
      exact ite_congr rfl (fun _ => CharTwo.add_eq_zero.1 (congrFun h3 r)) fun _ => rfl
    · rcases h1 with h1 | h1
      · rw [h1]; exact Submodule.zero_mem _
      · rw [Set.mem_singleton_iff.1 h1]; exact hrowm
  have hnone : G.repLin (classVec (none : Option (FaultClass ι σ ρ T))) = 0 := map_zero _
  have hspread := G.control_spread k s
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [Fin.sum_univ_four] at hrow
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, h3, add_zero] at hspread
  refine key _ ?_ fun t r => ?_
  · rw [hspread]
    simp only [flipClass]
    by_cases h1 : k.val = G.start + 1
    · right
      rw [ite_eq_left h1, repLin_classVec, h1, Set.mem_singleton_iff, ← hrow]
      simp [rep]; abel
    by_cases h2 : k.val = G.start + 2
    · left
      rw [ite_eq_right h1, ite_eq_left h2, repLin_classVec, h2]
      simp [rep, hself]
    by_cases h3 : k.val = G.start + 3
    · left
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, repLin_classVec, h3]
      simp [rep, hself]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, hnone, add_zero]
    by_cases h4 : k.val ≤ G.start
    · right
      rw [Set.mem_singleton_iff, ← hrow, ite_eq_left h4, ite_eq_left (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega)]
    · left
      rw [ite_eq_right h4, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      simp
  · have hspace : ∀ i, (incidence G.src G.tgt *ᵥ
        classVec (some (.inr (.inl (G.seen u, i)) : FaultClass ι σ ρ T))) (t, r) =
          if G.seen u = t then
            (C.H *ᵥ G.repLin (classVec (some (.inr (.inl (G.seen u, i)) : FaultClass ι σ ρ T)))) r
          else 0 := fun i => by
      rw [G.incidence_mulVec_classVec, repLin_classVec]
      simp only [rep, src, tgt, Prod.mk.injEq, G.H_mulVec_single]
      by_cases h4 : G.seen u = t <;> simp [h4]
    simp only [flipClass]
    by_cases h1 : k.val = G.start + 1
    · rw [ite_eq_left h1]; exact hspace _
    by_cases h2 : k.val = G.start + 2
    · rw [ite_eq_right h1, ite_eq_left h2, G.incidence_mulVec_classVec, repLin_classVec]
      simp only [rep, src, tgt, Prod.mk.injEq, mulVec_add]
      rw [mulVec_single_one, mulVec_single_one]
      change _ = if _ then C.H r (G.qubit s 2) + C.H r (G.qubit s 3) else 0
      rw [G.hook_eq r s]
      by_cases h4 : G.seen u = t <;> simp [h4]
    by_cases h3 : k.val = G.start + 3
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; exact hspace _
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, hnone, mulVec_zero]
      simp [classVec]

/-- **Single faults are edges.** A flip of a wire changes the bits at the two ends
of its class and leaves the qubit error of the class, up to a check. If it has no
class it changes no bit and leaves a product of checks. -/
theorem flip_spec (u : Fin T) (k : Fin 9) (y : Wire ι σ ρ) :
    changed C u (C.flipRun k y) =
        incidence G.src G.tgt *ᵥ classVec (G.flipClass u k.val y) ∧
      (fun j => C.flipRun k y (.inl j)) + G.repLin (classVec (G.flipClass u k.val y)) ∈
        CSSCode.rowSpace C.S := by
  rcases y with i | s | r
  exacts [G.flip_qubit u k i, G.flip_control u k s, G.flip_target u k r]

/-! ### From sets of faults to sets of classes -/

/-- The class of an elementary fault. -/
def faultClass (y : Fin T × C.Fault) : Option (FaultClass ι σ ρ T) :=
  G.flipClass y.1 (C.toFlip y.2).1.val (C.toFlip y.2).2

/-- The classes hit an odd number of times by a set of faults. -/
def classes : (Fin T × C.Fault → ZMod 2) →ₗ[ZMod 2] FaultClass ι σ ρ T → ZMod 2 :=
  Fintype.linearCombination (ZMod 2) fun y => classVec (G.faultClass y)

theorem classes_apply (f : Fin T × C.Fault → ZMod 2) :
    G.classes f = ∑ y, f y • classVec (G.faultClass y) := rfl

/-- A set of faults changes the bits at the boundary of its set of classes. -/
theorem faultMatrix_mulVec_eq (f : Fin T × C.Fault → ZMod 2) :
    C.faultMatrix T *ᵥ f = incidence G.src G.tgt *ᵥ G.classes f := by
  have h1 : incidence G.src G.tgt *ᵥ G.classes f =
      ∑ y, f y • (incidence G.src G.tgt *ᵥ classVec (G.faultClass y)) := by
    rw [classes_apply, ← Matrix.mulVecLin_apply, map_sum]
    exact sum_congr rfl fun y _ => by rw [map_smul, Matrix.mulVecLin_apply]
  rw [h1]
  funext ⟨t, r⟩
  rw [Finset.sum_apply]
  refine sum_congr rfl fun ⟨u, x⟩ _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm (f _), faultClass, ← (G.flip_spec u _ _).1,
    ← C.run_kick G.valid]
  exact congrArg (· * _) (C.faultMatrix_apply t r u x)

/-- A set of faults leaves the qubit error of its classes, up to checks. -/
theorem qubitError_add_mem (f : Fin T × C.Fault → ZMod 2) :
    C.qubitError f (Fin.last T) + G.repLin (G.classes f) ∈ CSSCode.rowSpace C.S := by
  rw [C.qubitError_last, classes_apply, map_sum, ← sum_add_distrib]
  refine Submodule.sum_mem _ fun ⟨u, x⟩ _ => ?_
  rw [map_smul, ← smul_add]
  refine Submodule.smul_mem _ _ ?_
  have h := (G.flip_spec u (C.toFlip x).1 (C.toFlip x).2).2
  rwa [← C.run_kick G.valid] at h

theorem card_classes_le (f : Fin T × C.Fault → ZMod 2) :
    (binSupp (G.classes f)).card ≤ (binSupp f).card := by
  have h : binSupp (G.classes f) ⊆ (binSupp f).biUnion fun y => (G.faultClass y).toFinset := by
    intro e he
    have he' : (∑ y, f y • classVec (G.faultClass y)) e ≠ 0 := mem_binSupp.1 he
    rw [Finset.sum_apply] at he'
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero he'
    refine mem_biUnion.2 ⟨y, mem_binSupp.2 (left_ne_zero_of_mul hy), ?_⟩
    have h1 := right_ne_zero_of_mul hy
    cases h2 : G.faultClass y with
    | none => rw [h2] at h1; exact absurd rfl h1
    | some e' =>
      rw [h2] at h1
      by_cases h3 : e = e'
      · simp [h3]
      · exact absurd (Pi.single_eq_of_ne h3 _) h1
  refine (card_le_card h).trans ((card_biUnion_le_card_mul _ _ 1 fun y _ => ?_).trans_eq
    (mul_one _))
  cases G.faultClass y <;> simp

omit [DecidableEq σ] [Fintype ρ] in
theorem step_lt (i : ι) : G.step i + 2 < 8 := by
  rw [← G.layer_snd]; exact (C.τH _ _).2

omit [DecidableEq σ] [Fintype ρ] in
theorem start_lt (s : σ) : G.start + 3 < 8 :=
  (G.layer_qubit s 3) ▸ (C.τS s (G.qubit s 3)).2

omit [DecidableEq σ] [Fintype ρ] in
theorem flipClass_early {u : Fin T} {k : ℕ} {i : ι} (h : k ≤ G.step i) :
    G.flipClass u k (.inl i) = some (.inr (.inl (u.castSucc, i))) := ite_eq_left h

omit [DecidableEq σ] [Fintype ρ] in
theorem flipClass_between {u : Fin T} {k : ℕ} {i : ι} (h : G.step i < k) (h' : k ≤ G.step i + 2) :
    G.flipClass u k (.inl i) = some (.inr (.inr (.inl (u, i)))) :=
  (ite_eq_right (not_le.2 h)).trans (ite_eq_left h')

omit [DecidableEq σ] [Fintype ρ] in
theorem flipClass_late {u : Fin T} {k : ℕ} {i : ι} (h : G.step i + 2 < k) :
    G.flipClass u k (.inl i) = some (.inr (.inl (u.succ, i))) :=
  (ite_eq_right (not_le.2 (by omega))).trans (ite_eq_right (not_le.2 h))

omit [DecidableEq σ] [Fintype ρ] in
theorem flipClass_hook (u : Fin T) (s : σ) :
    G.flipClass u (G.start + 2) (.inr (.inl s)) = some (.inr (.inr (.inr (u, s)))) :=
  (ite_eq_right (by omega)).trans (ite_eq_left rfl)

omit [DecidableEq σ] [Fintype ρ] in
/-- Every class is the class of some elementary fault. -/
theorem exists_faultClass_eq (hT : 1 ≤ T) (e : FaultClass ι σ ρ T) :
    ∃ y : Fin T × C.Fault, G.faultClass y = some e := by
  rcases e with ⟨u, r⟩ | ⟨t, i⟩ | ⟨u, i⟩ | ⟨u, s⟩
  · exact ⟨(u, .inl (0, .inr (.inr r))), rfl⟩
  · induction t using Fin.lastCases with
    | last =>
      obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
      exact ⟨(Fin.last n, .inl (Fin.last 8, .inl i)), G.flipClass_late (G.step_lt i)⟩
    | cast u => exact ⟨(u, .inl (0, .inl i)), G.flipClass_early (Nat.zero_le _)⟩
  · have := G.step_lt i
    exact ⟨(u, .inl (⟨G.step i + 1, by omega⟩, .inl i)),
      G.flipClass_between (Nat.lt_succ_self _) (Nat.le_succ _)⟩
  · have := G.start_lt s
    exact ⟨(u, .inl (⟨G.start + 2, by omega⟩, .inr (.inl s))), G.flipClass_hook u s⟩

/-- A set of classes comes from a set of faults that is no larger. -/
theorem exists_classes_eq (hT : 1 ≤ T) (c : FaultClass ι σ ρ T → ZMod 2) :
    ∃ f : Fin T × C.Fault → ZMod 2, G.classes f = c ∧ (binSupp f).card ≤ (binSupp c).card := by
  choose y hy using G.exists_faultClass_eq hT
  refine ⟨∑ e, c e • Pi.single (y e) 1, ?_, ?_⟩
  · rw [map_sum]
    have h : ∀ e, G.classes (c e • Pi.single (y e) 1) = c e • Pi.single e 1 := fun e => by
      rw [map_smul, classes, Fintype.linearCombination_apply_single, one_smul, hy]; rfl
    rw [sum_congr rfl fun e _ => h e]
    funext e
    rw [Finset.sum_apply, sum_eq_single e (fun e' _ h => by simp [h]) (by simp)]
    simp
  · refine (card_le_card (t := (binSupp c).image y) fun x hx => ?_).trans card_image_le
    have hx' := mem_binSupp.1 hx
    rw [Finset.sum_apply] at hx'
    obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero hx'
    refine mem_image.2 ⟨e, mem_binSupp.2 (left_ne_zero_of_mul he), ?_⟩
    by_contra hne
    exact right_ne_zero_of_mul he (Pi.single_eq_of_ne (Ne.symm hne) _)

/-- **Same decoder.** The classes of a smallest set of elementary faults are a
smallest set of classes with the same record. -/
theorem classes_decoder (hT : 1 ≤ T)
    {Dec : (Fin (T + 1) → ρ → ZMod 2) → Fin T × C.Fault → ZMod 2} (hDec : C.IsMinFaultDecoder Dec)
    (f : Fin T × C.Fault → ZMod 2) :
    incidence G.src G.tgt *ᵥ G.classes (Dec (C.measured f)) =
        incidence G.src G.tgt *ᵥ G.classes f ∧
      ∀ c, incidence G.src G.tgt *ᵥ c = incidence G.src G.tgt *ᵥ G.classes f →
        (binSupp (G.classes (Dec (C.measured f)))).card ≤ (binSupp c).card := by
  constructor
  · rw [← faultMatrix_mulVec_eq, ← faultMatrix_mulVec_eq]
    exact (C.measured_eq_iff _ _).1 (hDec f).1
  · intro c hc
    obtain ⟨g, rfl, hg⟩ := G.exists_classes_eq hT c
    rw [← faultMatrix_mulVec_eq, ← faultMatrix_mulVec_eq] at hc
    rw [← (C.measured_eq_iff _ _).2 hc]
    exact (G.card_classes_le _).trans ((hDec g).2.trans hg)

/-! ### The graph of classes -/

/-- A weight for each kind of class: wrong bits, qubit errors between rounds, qubit
errors inside a round, and faults in the middle of a check. -/
def kindWeight (a b c d : ℕ) : FaultClass ι σ ρ T → ℕ
  | .inl _ => a
  | .inr (.inl _) => b
  | .inr (.inr (.inl _)) => c
  | .inr (.inr (.inr _)) => d

private theorem card_ends_le {α β γ δ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    [DecidableEq δ] {f : α → γ} (hf : Function.Injective f) {g : β → δ} {n : ℕ} {x : γ × δ}
    (hg : (univ.filter fun b => g b = x.2).card ≤ n) :
    (univ.filter fun e : α × β => (f e.1, g e.2) = x).card ≤ n := by
  refine le_trans (card_le_card_of_injOn Prod.snd (fun e he => ?_) fun e he e' he' h => ?_) hg
  · have := (mem_filter.1 he).2
    simp [← this]
  · have h1 := (mem_filter.1 he).2
    have h2 := (mem_filter.1 he').2
    exact Prod.ext (hf (congrArg Prod.fst (h1.trans h2.symm))) h

omit [DecidableEq ι] [DecidableEq σ] [DecidableEq ρ] in
private theorem sum_ends_le (a b c d : ℕ) {P : FaultClass ι σ ρ T → Prop} [DecidablePred P]
    (h1 : (univ.filter fun x => P (.inl x)).card ≤ 1)
    (h2 : (univ.filter fun x => P (.inr (.inl x))).card ≤ 2)
    (h3 : (univ.filter fun x => P (.inr (.inr (.inl x)))).card ≤ 2)
    (h4 : (univ.filter fun x => P (.inr (.inr (.inr x)))).card ≤ 1) :
    ∑ e ∈ univ.filter P, kindWeight a b c d e ≤ a + 2 * b + 2 * c + d := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [kindWeight, ← sum_filter, sum_const, smul_eq_mul]
  nlinarith [Nat.mul_le_mul_right a h1, Nat.mul_le_mul_right b h2, Nat.mul_le_mul_right c h3,
    Nat.mul_le_mul_right d h4]

omit [DecidableEq σ] [Fintype ρ] in
theorem seen_injective : Function.Injective (G.seen (T := T)) := by
  intro u u' h
  unfold seen at h
  split at h
  · exact Fin.castSucc_injective _ h
  · exact Fin.succ_injective _ h

/-- The classes with a given end: two wrong bits, four qubit errors between rounds,
four inside a round and two faults in the middle of a check. -/
theorem sum_edges_le (a b c d : ℕ) (x : Fin (T + 1) × ρ) :
    ∑ e ∈ univ.filter (fun e => G.src e = x ∨ G.tgt e = x), kindWeight a b c d e ≤
      2 * a + 4 * b + 4 * c + 2 * d := by
  have hid : (univ.filter fun r : ρ => r = x.2).card ≤ 1 := by simp [filter_eq']
  have h1 := sum_ends_le a b c d (P := fun e : FaultClass ι σ ρ T => G.src e = x)
    (card_ends_le (Fin.castSucc_injective _) (g := id) hid)
    (card_ends_le Function.injective_id (G.card_fst_le _))
    (card_ends_le (Fin.castSucc_injective _) (G.card_snd_le _))
    (card_ends_le G.seen_injective (G.card_hookFst_le _))
  have h2 := sum_ends_le a b c d (P := fun e : FaultClass ι σ ρ T => G.tgt e = x)
    (card_ends_le (Fin.succ_injective _) (g := id) hid)
    (card_ends_le Function.injective_id (G.card_snd_le _))
    (card_ends_le (Fin.succ_injective _) (G.card_fst_le _))
    (card_ends_le G.seen_injective (G.card_hookSnd_le _))
  classical
  rw [filter_or]
  have h3 := sum_union_inter (s₁ := univ.filter fun e => G.src e = x)
    (s₂ := univ.filter fun e => G.tgt e = x) (f := kindWeight a b c d)
  omega

theorem sum_otherEdges_le (a b c d n : ℕ) (hn : ∀ e : FaultClass ι σ ρ T, n ≤ kindWeight a b c d e)
    {e : FaultClass ι σ ρ T} {x : Fin (T + 1) × ρ} (he : G.src e = x ∨ G.tgt e = x) :
    ∑ e' ∈ otherEdges G.src G.tgt e x, kindWeight a b c d e' + n ≤
      2 * a + 4 * b + 4 * c + 2 * d := by
  classical
  refine le_trans ?_ (G.sum_edges_le a b c d x)
  have h : otherEdges G.src G.tgt e x =
      (univ.filter fun e => G.src e = x ∨ G.tgt e = x).erase e := by
    ext e'; simp [otherEdges]
  rw [h, ← sum_erase_add _ _ (mem_filter.2 ⟨mem_univ e, he⟩)]
  exact Nat.add_le_add_left (hn e) _

omit [DecidableEq σ] in
/-- A set of classes that changes no bit leaves an error without syndrome. -/
theorem H_mulVec_repLin_eq_zero {x : FaultClass ι σ ρ T → ZMod 2}
    (hx : incidence G.src G.tgt *ᵥ x = 0) : C.H *ᵥ G.repLin x = 0 := by
  have key : ∀ (e : FaultClass ι σ ρ T) (r : ρ),
      (C.H *ᵥ G.rep e) r = ∑ t, incidence G.src G.tgt (t, r) e := by
    intro e r
    simp only [incidence, sum_add_distrib]
    have h : ∀ y : Fin (T + 1) × ρ,
        (∑ t, if y = (t, r) then (1 : ZMod 2) else 0) = if y.2 = r then 1 else 0 := by
      rintro ⟨t, r'⟩; by_cases h : r' = r <;> simp [h]
    rw [h, h]
    rcases e with ⟨u, r'⟩ | ⟨t, i⟩ | ⟨u, i⟩ | ⟨u, s⟩
    · simp only [rep, src, tgt, mulVec_zero, Pi.zero_apply]
      exact (CharTwo.add_self_eq_zero _).symm
    · exact G.H_mulVec_single i r
    · exact (G.H_mulVec_single i r).trans (add_comm _ _)
    · simp only [rep, src, tgt, mulVec_add]
      rw [mulVec_single_one, mulVec_single_one]
      exact G.hook_eq r s
  have h1 : C.H *ᵥ G.repLin x = ∑ e, x e • (C.H *ᵥ G.rep e) := by
    rw [repLin, Fintype.linearCombination_apply, ← Matrix.mulVecLin_apply, map_sum]
    exact sum_congr rfl fun e _ => by rw [map_smul, Matrix.mulVecLin_apply]
  funext r
  rw [h1, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, key, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  have h2 := congrFun hx (t, r)
  exact (sum_congr rfl fun e _ => mul_comm _ _).trans h2

end GraphSchedule

end RoundCircuit
end SKEFTHawking.FaultTolerance
