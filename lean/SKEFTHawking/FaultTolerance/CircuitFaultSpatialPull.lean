import SKEFTHawking.FaultTolerance.CircuitFaultSpatialFold
import Batteries.Tactic.OpenPrivate

/-!
# Projected source coverage by a backwards calculation

Build a path of local statements about the original forward interpreter.
The cut before an instruction assigns a signed value to an arbitrary
valid relative frame and record. A fault-free step preserves that value.
When the source address reaches the current instruction, one admitted
alternative adds a single pool row. This gives successful propagation
and membership without expanding a table of whole-program replays.

The body can be reused when it restores the same frame coefficients and
prepends one fixed list of record coefficients. The output proof must still
link those coefficients to every detector and named observable. The final
example exercises a joint location with two nonzero individual responses
that cancel together. No concrete circuit inventory is assumed here.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial.Fold.Pull

open private forwardStep from SKEFTHawking.FaultTolerance.CircuitFaultForward

/-- A validity condition and the remaining signed output at a program boundary. -/
structure Cut where
  valid : ForwardState → Prop
  value : ForwardState → Signature

/-- The addressed group, alternative and joint effect must all match. -/
def Accept (ins : ExpandedInstruction) (f : SourceOccurrence) : Prop :=
  ∃ g, ins.faultGroups[f.source.location.targetGroup]? = some g ∧
    f.source.alternative ∈ g.labels ∧ f.effect = g.effect f.source.alternative

/-- The ordinary transition preserves the signed value. A selected fault must add one pool
element in that same transition. -/
def Step (pool : List Signature) (a b : Cut) (ins : ExpandedInstruction) : Prop :=
  ∀ s, a.valid s →
  (∃ t, forwardStep s ins none = some t ∧ b.valid t ∧ b.value t = a.value s) ∧
  (∀ f, Accept ins f → ∃ t, forwardStep s ins (some f) = some t ∧ b.valid t ∧
    ∃ v ∈ pool, b.value t = (a.value s).xor v)

/-- Local single-instruction certificates, in forward program order. -/
inductive Path (pool : List Signature) : Cut → List ExpandedInstruction → Cut → Prop
  | nil (a : Cut) : Path pool a [] a
  | cons {a b c ins xs} : Step pool a b ins → Path pool b xs c → Path pool a (ins :: xs) c

variable {pool : List Signature} {a b c : Cut} {xs ys : List ExpandedInstruction}

/-- Join certificates at the same intermediate cut. -/
theorem Path.append (h : Path pool a xs b) (k : Path pool b ys c) :
    Path pool a (xs ++ ys) c := by
  induction h with
  | nil => exact k
  | cons first _ ih => exact .cons first (ih k)

private def go (xs : List ExpandedInstruction) (i : Nat) (f : SourceOccurrence) (s : ForwardState) :=
  (xs.zipIdx i).foldlM (fun state (ins, j) ↦
    forwardStep state ins (if j = f.source.location.instruction then some f else none)) s

private theorem go_cons {x : ExpandedInstruction} {i : Nat} {s : ForwardState} {f : SourceOccurrence} :
    go (x :: xs) i f s =
      (forwardStep s x (if i = f.source.location.instruction then some f else none) >>=
        go xs (i + 1) f) := by
  simp only [go, List.zipIdx_cons, List.foldlM_cons]
  rfl

private theorem clean (h : Path pool a xs b) (f : SourceOccurrence) (i : Nat)
    (past : f.source.location.instruction < i) {s : ForwardState} (hs : a.valid s) :
    ∃ t, go xs i f s = some t ∧ b.valid t ∧ b.value t = a.value s := by
  induction h generalizing i s with
  | nil => exact ⟨s, rfl, hs, rfl⟩
  | cons first _ ih =>
    obtain ⟨u, hu, hv, hw⟩ := (first s hs).1
    obtain ⟨t, ht, hv', hw'⟩ := ih (i+1) (by omega) hv
    exact ⟨t, by rw [go_cons, ite_eq_right (by omega), hu]; exact ht, hv', hw'.trans hw⟩

private theorem hit (h : Path pool a xs b) (f : SourceOccurrence) (i j : Nat)
    (idx : f.source.location.instruction = i + j) (ins : ExpandedInstruction)
    (pos : xs[j]? = some ins) (ok : Accept ins f) {s : ForwardState} (hs : a.valid s) :
    ∃ t, go xs i f s = some t ∧ b.valid t ∧ ∃ v ∈ pool, b.value t = (a.value s).xor v := by
  induction h generalizing i j s with
  | nil => simp at pos
  | cons first rest ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at pos
      subst ins
      obtain ⟨u, hu, hv, v, hm, hw⟩ := (first s hs).2 f ok
      obtain ⟨t, ht, hv', hw'⟩ := clean rest f (i+1) (by omega) hv
      exact ⟨t, by rw [go_cons, ite_eq_left (by omega), hu]; exact ht, hv', v, hm, hw'.trans hw⟩
    | succ j =>
      obtain ⟨u, hu, hv, hw⟩ := (first s hs).1
      obtain ⟨t, ht, hv', v, hm, hw'⟩ := ih (i+1) j (by omega) (by simpa using pos) hv
      rw [hw] at hw'
      exact ⟨t, by rw [go_cons, ite_eq_right (by omega), hu]; exact ht, hv', v, hm, hw'⟩

/-- An arbitrary admitted source takes its unique addressed step once. The suffix is
fault-free, and failure of the original interpreter is excluded. -/
theorem covers_of_path {basis : Basis} (h : Path pool a xs b)
    (start : a.valid {}) (zero : a.value {} = ⟨0, 0⟩)
    (finish : ∀ s, b.valid s → b.value s = project basis s.signature) :
    Covers basis xs pool := by
  intro f hf
  obtain ⟨ins, group, hi, hg, hl, he⟩ := mem_sourceOccurrences_iff.mp hf
  obtain ⟨s, hs, hv, v, hm, hw⟩ := hit h f 0 _ (Nat.zero_add _).symm ins hi ⟨group, hg, hl, he⟩ start
  refine ⟨s.signature, ?_, ?_⟩
  · rw [forwardSignature, runSingleFault, ite_eq_left (matchesSourceOccurrence_iff.mpr hf)]
    exact congrArg (Option.map ForwardState.signature) hs
  · rw [← finish s hv, hw, zero]
    simpa only [Signature.xor, Nat.zero_xor] using hm

local infixl:65 " ⊻ " => Signature.xor
/-- The neutral signed response. -/
def zeroS : Signature := ⟨0,0⟩

private theorem assoc (a b c : Signature) : a ⊻ b ⊻ c = a ⊻ (b ⊻ c) := by
  simp only [Signature.xor, Nat.xor_assoc]

private theorem comm (a b : Signature) : a ⊻ b = b ⊻ a := by
  simp only [Signature.xor, Nat.xor_comm]

private theorem shift (a b c : Signature) : a ⊻ b ⊻ c = a ⊻ c ⊻ b := by
  rw [assoc, comm b c, ← assoc]

@[local simp] private theorem zero_right (a : Signature) : a ⊻ zeroS = a := by
  simp only [Signature.xor, zeroS, Nat.xor_zero]

@[local simp] private theorem zero_left (a : Signature) : zeroS ⊻ a = a := by
  rw [comm, zero_right]

@[local simp] private theorem twice (a b : Signature) : a ⊻ b ⊻ b = a := by
  simp only [Signature.xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Evaluate a column list on bits in ascending index order. -/
def sumIf : List Signature → (Nat → Bool) → Signature
  | [], _ => zeroS
  | v :: vs, f => (if f 0 then v else zeroS) ⊻ sumIf vs (fun i ↦ f (i+1))

/-- XOR into a coefficient, filling any gap with zero. -/
def bump : List Signature → Nat → Signature → List Signature
  | [], 0, v => [v]
  | [], q + 1, v => zeroS :: bump [] q v
  | a :: xs, 0, v => (a ⊻ v) :: xs
  | a :: xs, q + 1, v => a :: bump xs q v

/-- Transposing one XOR update to the coefficient side. -/
theorem sum_bump (w : List Signature) (q : Nat) (v : Signature) (f : Nat → Bool) :
    sumIf (bump w q v) f = sumIf w f ⊻ (if f q then v else zeroS) := by
  induction q generalizing w f with
  | zero =>
    cases w with
    | nil => simp [sumIf, bump]
    | cons a xs =>
      cases h : f 0 <;> simp [sumIf, bump, h, shift a v]
  | succ q ih =>
    cases w with
    | nil =>
      simp only [bump, sumIf, ite_self, zero_left]
      simpa only [sumIf, zero_left] using ih [] (fun i ↦ f (i+1))
    | cons a xs =>
      simp only [bump, sumIf, ih, assoc]

/-- Effect of toggling one input bit at an arbitrary address. -/
theorem sum_flip (w : List Signature) (q : Nat) (b : Bool) (f : Nat → Bool) :
    sumIf w (fun i ↦ f i ^^ (if i = q then b else false)) =
      sumIf w f ⊻ (if b then w.getD q zeroS else zeroS) := by
  induction w generalizing q f with
  | nil => simp [sumIf]
  | cons a xs ih =>
    cases q with
    | zero =>
      simp only [sumIf, ite_true, Nat.succ_ne_zero, ite_false, Bool.xor_false,
        List.getD_cons_zero]
      cases b <;> cases f 0 <;> simp [comm a]
    | succ q =>
      simp only [sumIf, Nat.zero_ne_add_one, ite_false, Bool.xor_false, Nat.succ.injEq,
        List.getD_cons_succ, ih, assoc]

open private maskedBit maskedBit_testBit PauliFrame.cx PauliFrame.reset PauliFrame.inject
  PauliFrame.injectEffect from SKEFTHawking.FaultTolerance.CircuitFaultForward

/-- Evaluate an indexed list on the low bits of a Pauli mask. -/
def dot (w : List Signature) (m : Nat) := sumIf w m.testBit

/-- Extract exactly the affected coefficient for a conditional mask flip. -/
theorem dot_toggle (w : List Signature) (m q : Nat) (b : Bool) :
    dot w (m ^^^ maskedBit b q) = dot w m ⊻ (if b then w.getD q zeroS else zeroS) := by
  unfold dot
  have hx : Nat.testBit (m ^^^ maskedBit b q) =
      fun i ↦ m.testBit i ^^ (if i = q then b else false) := by
    funext i
    rw [Nat.testBit_xor, maskedBit_testBit]
  rw [hx, sum_flip]

/-- Signed responses of each X and Z frame bit. -/
structure Weights where
  x : List Signature
  z : List Signature

/-- Sum of frame contributions at an instruction boundary. -/
def Weights.eval (w : Weights) (f : PauliFrame) := dot w.x f.x ⊻ dot w.z f.z

/-- Backward CNOT update. Transfer X from target to control, Z from control to target. -/
def Weights.cx (w : Weights) (p : QubitPair) : Weights :=
  ⟨bump w.x p.first (w.x.getD p.second zeroS), bump w.z p.second (w.z.getD p.first zeroS)⟩

/-- Clear both components at a reset target. -/
def Weights.clear (w : Weights) (q : Nat) : Weights :=
  ⟨bump w.x q (w.x.getD q zeroS), bump w.z q (w.z.getD q zeroS)⟩

/-- Transposed CNOT agrees with the original forward frame update. -/
theorem eval_cx (w : Weights) (f : PauliFrame) (p : QubitPair) :
    w.eval (PauliFrame.cx f p) = (w.cx p).eval f := by
  simp only [Weights.eval, PauliFrame.cx, Weights.cx, dot_toggle]
  simp only [dot, sum_bump]

/-- Transposed reset agrees with clearing the forward frame. -/
theorem eval_clear (w : Weights) (f : PauliFrame) (q : Nat) :
    w.eval (PauliFrame.reset f q) = (w.clear q).eval f := by
  simp only [Weights.eval, PauliFrame.reset, Weights.clear, dot_toggle]
  simp only [dot, sum_bump]

/-- Signed response of a Pauli on one qubit. -/
def Weights.kick (w : Weights) (q : Nat) : Pauli → Signature
  | .identity => zeroS
  | .x => w.x.getD q zeroS
  | .z => w.z.getD q zeroS
  | .y => w.x.getD q zeroS ⊻ w.z.getD q zeroS

/-- An injected Pauli adds its full signed response. -/
theorem eval_inject (w : Weights) (f : PauliFrame) (q : Nat) (p : Pauli) :
    w.eval (PauliFrame.inject f q p) = w.eval f ⊻ w.kick q p := by
  have tog (vs : List Signature) (m : Nat) :
      dot vs (m ^^^ (1 <<< q)) = dot vs m ⊻ vs.getD q zeroS := dot_toggle vs m q true
  cases p <;> simp only [Weights.eval, PauliFrame.inject, Weights.kick, tog, zero_right]
  · exact shift _ _ _
  · rw [assoc]
  · rw [← assoc, shift _ (w.x.getD q zeroS), assoc _ _ (w.z.getD q zeroS)]

/-- Response of one noise alternative, including both digits at a paired location. -/
def Weights.effect (w : Weights) : AtomicEffect → Signature
  | .pauli q p => w.kick q p
  | .pauliPair pair p r => w.kick pair.first p ⊻ w.kick pair.second r
  | .readoutFlip _ _ => zeroS

/-- The joint response is added in one step of the original semantics. -/
theorem eval_effect (w : Weights) (f : PauliFrame) (e : AtomicEffect) :
    w.eval (PauliFrame.injectEffect f e) = w.eval f ⊻ w.effect e := by
  cases e <;> simp only [PauliFrame.injectEffect, Weights.effect, eval_inject, assoc, zero_right]

/-- Pre-detector cut with one column per current record entry, newest first. -/
def timed (w : Weights) (rs : List Signature) : Cut where
  valid := fun s ↦ s.detectorCount = 0 ∧ s.signature = zeroS ∧ s.newestFirst.length = rs.length
  value := fun s ↦ w.eval s.frame ⊻ sumIf rs (fun i ↦ s.newestFirst.getD i false)

variable {pool : List Signature} {ins : ExpandedInstruction} {w : Weights} {rs : List Signature}

/-- Instructions whose source effects are injected directly into the frame. -/
def Noise : ExpandedInstruction → Prop
  | .xError _ | .zError _ | .depolarizeOne _ | .depolarizeTwo _ => True
  | _ => False

/-- Pool inclusion of each full alternative suffices at a noise instruction. -/
theorem noise_step (hn : Noise ins)
    (mem : ∀ g ∈ ins.faultGroups, ∀ l ∈ g.labels, w.effect (g.effect l) ∈ pool) :
    Step pool (timed w rs) (timed w rs) ins := by
  have clean (s : ForwardState) : forwardStep s ins none = some s := by
    cases ins <;> simp_all only [Noise, forwardStep]
  have kick (s : ForwardState) (f : SourceOccurrence) :
      forwardStep s ins (some f) = some {s with frame := PauliFrame.injectEffect s.frame f.effect} := by
    cases ins <;> simp_all only [Noise, forwardStep]
  intro s hs
  refine ⟨⟨s, clean s, hs, rfl⟩, ?_⟩
  rintro f ⟨g, hg, hl, he⟩
  refine ⟨_, kick s f, hs, w.effect f.effect, ?_, ?_⟩
  · rw [he]
    exact mem _ (List.mem_of_getElem? hg) _ hl
  · simp only [timed, eval_effect]
    exact shift _ _ _

/-- A tick has no source and preserves the signed value. -/
theorem tick_step : Step pool (timed w rs) (timed w rs) .tick := by
  intro s hs
  refine ⟨⟨s, rfl, hs, rfl⟩, ?_⟩
  rintro f ⟨g, hg, _⟩
  simp [ExpandedInstruction.faultGroups] at hg

/-- Reverse a whole CNOT list, including overlapping gates, in the required order. -/
theorem cx_step (qs : List QubitPair) :
    Step pool (timed (qs.foldr (fun q t ↦ Weights.cx t q) w) rs)
      (timed w rs) (.cx qs) := by
  have law (f : PauliFrame) : w.eval (qs.foldl PauliFrame.cx f) =
      (qs.foldr (fun q t ↦ Weights.cx t q) w).eval f := by
    induction qs generalizing f with
    | nil => rfl
    | cons q qs ih => rw [List.foldl_cons, ih, eval_cx, List.foldr_cons]
  intro s hs
  refine ⟨⟨{s with frame := qs.foldl PauliFrame.cx s.frame}, rfl, hs, ?_⟩, ?_⟩
  · simp only [timed, law]
  · rintro f ⟨g, hg, _⟩
    simp [ExpandedInstruction.faultGroups] at hg

/-- Reverse an ordered reset list. -/
theorem reset_step (basis : Basis) (qs : List Nat) :
    Step pool (timed (qs.foldr (fun q t ↦ Weights.clear t q) w) rs)
      (timed w rs) (.reset basis qs) := by
  have law (f : PauliFrame) : w.eval (qs.foldl PauliFrame.reset f) =
      (qs.foldr (fun q t ↦ Weights.clear t q) w).eval f := by
    induction qs generalizing f with
    | nil => rfl
    | cons q qs ih => rw [List.foldl_cons, ih, eval_clear, List.foldr_cons]
  intro s hs
  refine ⟨⟨{s with frame := qs.foldl PauliFrame.reset s.frame}, rfl, hs, ?_⟩, ?_⟩
  · simp only [timed, law]
  · rintro f ⟨g, hg, _⟩
    simp [ExpandedInstruction.faultGroups] at hg

open private measurementRecord PauliFrame.measureFlip from SKEFTHawking.FaultTolerance.CircuitFaultForward

/-- Feed a record coefficient back to the component measured in the chosen basis. -/
def Weights.addRead (w : Weights) (b : Basis) (q : Nat) (v : Signature) : Weights :=
  match b with
  | .x => ⟨w.x, bump w.z q v⟩
  | .z => ⟨bump w.x q v, w.z⟩

/-- The extra frame weight contributes exactly when the ideal relative measurement flips. -/
theorem eval_addRead (w : Weights) (b : Basis) (q : Nat) (v : Signature) (f : PauliFrame) :
    (w.addRead b q v).eval f =
      w.eval f ⊻ (if PauliFrame.measureFlip f b q then v else zeroS) := by
  cases b <;> simp only [Weights.eval, Weights.addRead, PauliFrame.measureFlip, dot, sum_bump]
  · exact (assoc _ _ _).symm
  · exact shift _ _ _

private def flip (b : Basis) (q j : Nat) : Option SourceOccurrence → Bool
  | none => false
  | some f => decide (f.source.location.targetGroup = j ∧ f.effect = .readoutFlip b q)

private def record (b : Basis) (f : PauliFrame) (fault : Option SourceOccurrence)
    (j : Nat) (qs : List Nat) (bits : List Bool) :=
  (qs.zipIdx j).foldl (fun acc p ↦
    (PauliFrame.measureFlip f b p.1 ^^ flip b p.1 p.2 fault) :: acc) bits

private theorem record_cons {b : Basis} {f : PauliFrame} {fault : Option SourceOccurrence}
    {j q : Nat} {qs : List Nat} {bits : List Bool} :
    record b f fault j (q::qs) bits = record b f fault (j+1) qs
      ((PauliFrame.measureFlip f b q ^^ flip b q j fault)::bits) := by
  simp only [record, List.zipIdx_cons, List.foldl_cons]

private theorem record_len (b : Basis) (f : PauliFrame) (fault : Option SourceOccurrence)
    (j : Nat) (qs : List Nat) (bits : List Bool) :
    (record b f fault j qs bits).length = qs.length + bits.length := by
  induction qs generalizing j bits with
  | nil => simp [record]
  | cons q qs ih => rw [record_cons, ih, List.length_cons, List.length_cons]; omega

/-- Measurement targets paired with signed coefficients in written order. -/
abbrev Reads := List (Nat × Signature)

/-- Transfer measurement coefficients to the frame before reading any target. -/
def beforeRead (b : Basis) (w : Weights) (ps : Reads) :=
  ps.foldr (fun p t ↦ Weights.addRead t b p.1 p.2) w

private def delta (b : Basis) (fault : Option SourceOccurrence) : Nat → Reads → Signature
  | _, [] => zeroS
  | j, (q,v) :: ps => (if flip b q j fault then v else zeroS) ⊻ delta b fault (j+1) ps

private theorem delta_clean (b : Basis) (j : Nat) (ps : Reads) :
    delta b none j ps = zeroS := by
  induction ps generalizing j with
  | nil => rfl
  | cons p ps ih => simp [delta, flip, ih]

private theorem delta_past (b : Basis) (f : SourceOccurrence) (j : Nat) (ps : Reads)
    (past : f.source.location.targetGroup < j) : delta b (some f) j ps = zeroS := by
  induction ps generalizing j with
  | nil => rfl
  | cons p ps ih =>
    simp [delta, flip, Nat.ne_of_lt past, ih (j+1) (by omega)]

private theorem delta_mem (b : Basis) (f : SourceOccurrence) (j : Nat) (ps : Reads)
    (hn : zeroS ∈ pool) (all : ∀ p ∈ ps, p.2 ∈ pool) : delta b (some f) j ps ∈ pool := by
  induction ps generalizing j with
  | nil => exact hn
  | cons p ps ih =>
    rcases p with ⟨q,v⟩
    rw [delta]
    split
    · next h =>
      have eq : f.source.location.targetGroup = j :=
        (show f.source.location.targetGroup = j ∧ f.effect = .readoutFlip b q from of_decide_eq_true h).1
      rw [delta_past b f (j+1) ps (by omega), zero_right]
      exact all (q,v) (by simp)
    · rw [zero_left]
      exact ih _ fun p hp ↦ all p (List.mem_cons_of_mem _ hp)
private def hist (rs : List Signature) (bits : List Bool) := sumIf rs (fun i ↦ bits.getD i false)

private theorem hist_cons (r : Signature) (rs : List Signature) (x : Bool) (xs : List Bool) :
    hist (r :: rs) (x :: xs) = (if x then r else zeroS) ⊻ hist rs xs := by
  simp only [hist, sumIf, List.getD_cons_zero, List.getD_cons_succ]

private theorem swap_read (a v c d : Signature) (x y : Bool) :
    a ⊻ ((if x ^^ y then v else zeroS) ⊻ c) ⊻ d =
    a ⊻ (if x then v else zeroS) ⊻ c ⊻ ((if y then v else zeroS) ⊻ d) := by
  cases x <;> cases y <;> simp only [Bool.false_xor, Bool.true_xor,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, zero_left, zero_right]
  · rw [← assoc, shift a v, assoc (a ⊻ c)]
  · rw [← assoc]
  · rw [← assoc _ v d, shift a v, twice]

private theorem eval_record (b : Basis) (f : PauliFrame) (fault : Option SourceOccurrence)
    (j : Nat) (ps : Reads) (bits : List Bool) (rs : List Signature) (w : Weights) :
    w.eval f ⊻ hist ((ps.map Prod.snd).reverse ++ rs)
      (record b f fault j (ps.map Prod.fst) bits) =
    (beforeRead b w ps).eval f ⊻ hist rs bits ⊻ delta b fault j ps := by
  induction ps generalizing j bits rs with
  | nil => simp [beforeRead, record, delta]
  | cons p ps ih =>
    rcases p with ⟨q,v⟩
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      record_cons, ih, hist_cons, delta]
    change _ = ((beforeRead b w ps).addRead b q v).eval f ⊻ _ ⊻ _
    rw [eval_addRead]
    exact swap_read _ _ _ _ _ _

/-- A noisy measurement inserts its coefficients in newest-first order. An addressed flip
changes at most one record, even for repeated targets. -/
theorem measure_step (b : Basis) (ps : Reads) (hn : zeroS ∈ pool) (all : ∀ p ∈ ps, p.2 ∈ pool) :
    Step pool (timed (beforeRead b w ps) rs)
      (timed w ((ps.map Prod.snd).reverse ++ rs)) (.measure b true (ps.map Prod.fst)) := by
  intro s hs
  let out (fault : Option SourceOccurrence) : ForwardState :=
    {s with newestFirst := record b s.frame fault 0 (ps.map Prod.fst) s.newestFirst}
  have step (fault : Option SourceOccurrence) :
      forwardStep s (.measure b true (ps.map Prod.fst)) fault = some (out fault) := by
    cases fault <;> rfl
  have valid (fault : Option SourceOccurrence) :
      (timed w ((ps.map Prod.snd).reverse ++ rs)).valid (out fault) := by
    refine ⟨hs.1, hs.2.1, ?_⟩
    simp only [out, record_len, hs.2.2, List.length_map, List.length_append, List.length_reverse]
  constructor
  · refine ⟨_, step none, valid none, ?_⟩
    have eq := eval_record b s.frame none 0 ps s.newestFirst rs w
    rw [delta_clean, zero_right] at eq
    exact eq
  · intro f _
    exact ⟨_, step (some f), valid (some f), _, delta_mem b f 0 ps hn all,
      eval_record b s.frame (some f) 0 ps s.newestFirst rs w⟩

/-- XOR an output coefficient into each one-based lookback, retaining repetitions. -/
def scatter (v : Signature) (is : List Nat) (rs : List Signature) :=
  is.foldr (fun d t ↦ bump t (d - 1) v) rs

private theorem scatter_hist {bits : List Bool} {is : List Nat} {b : Bool}
    (h : LookbackParity bits is b) (v : Signature) (rs : List Signature) :
    hist (scatter v is rs) bits = hist rs bits ⊻ (if b then v else zeroS) := by
  induction h with
  | nil => simp [scatter]
  | @cons i val acc tail hi _ ih =>
    have eq : bits.getD i false = val := by simp [List.getD, hi]
    change hist (bump (scatter v tail rs) i v) bits = _
    unfold hist at ih ⊢
    rw [sum_bump, eq, ih]
    cases val <;> cases acc <;> simp

private theorem resolve {bits : List Bool} {is : List Nat} (n : Nat)
    (hl : bits.length = n) (ok : ∀ d ∈ is, 0 < d ∧ d ≤ n) :
    ∃ bit, lookbackParity bits is = some bit ∧ LookbackParity bits is bit := by
  have hv := (lookbackParity_has_value_iff (record := bits) (lookbacks := is)).mpr (by simpa only [hl] using ok)
  obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp hv
  exact ⟨b, h, lookbackParity_eq_some_iff.mp h⟩

/-- Detector or observable cut with a known detector counter and record length. -/
def output (b : Basis) (n d : Nat) (rs : List Signature) : Cut where
  valid s := s.detectorCount = d ∧ s.newestFirst.length = n
  value s := project b s.signature ⊻ hist rs s.newestFirst

private theorem pzero (b : Basis) : project b zeroS = zeroS := by
  have h := project_xor b zeroS zeroS
  simpa only [zeroS, Signature.xor, Nat.xor_self] using h

private theorem proj_toggle (basis : Basis) (a v : Signature) (bit : Bool) :
    project basis (a ⊻ (if bit then v else zeroS)) =
    project basis a ⊻ (if bit then project basis v else zeroS) := by
  rw [project_xor]
  cases bit <;> simp [pzero]

variable {basis : Basis} {n d : Nat} {is : List Nat} {v : Signature}

/-- Transport one projected detector column through its actual lookback parity. -/
theorem detector_step (hi : ∀ i ∈ is, 0 < i ∧ i ≤ n)
    (col : project basis ⟨1 <<< d, 0⟩ = v) :
    Step pool (output basis n d (scatter v is rs))
      (output basis n (d+1) rs) (.detector is) := by
  intro s hs
  obtain ⟨hd, hl⟩ := hs
  obtain ⟨bit, h, hp⟩ := resolve n hl hi
  let t : ForwardState :=
    {s with detectorCount := d + 1, signature := s.signature ⊻ (if bit then ⟨1 <<< d, 0⟩ else zeroS)}
  refine ⟨⟨t, ?_, ⟨rfl, hl⟩, ?_⟩, ?_⟩
  · cases bit <;> simp [t, forwardStep, h, hd, maskedBit, Signature.xor, zeroS]
  · simp only [t, output, proj_toggle, col, scatter_hist hp]
    rw [shift, assoc]
  · rintro f ⟨g, hg, _⟩
    simp [ExpandedInstruction.faultGroups] at hg

/-- Transport a named observable through its actual lookbacks without dropping its sign. -/
theorem observable_step (k : Nat) (hi : ∀ i ∈ is, 0 < i ∧ i ≤ n)
    (col : project basis ⟨0, 1 <<< k⟩ = v) :
    Step pool (output basis n d (scatter v is rs))
      (output basis n d rs) (.observableInclude k is) := by
  intro s hs
  obtain ⟨hd, hl⟩ := hs
  obtain ⟨bit, h, hp⟩ := resolve n hl hi
  let t : ForwardState :=
    {s with signature := s.signature ⊻ (if bit then ⟨0, 1 <<< k⟩ else zeroS)}
  refine ⟨⟨t, ?_, ⟨hd, hl⟩, ?_⟩, ?_⟩
  · cases bit <;> simp [t, forwardStep, h, maskedBit, Signature.xor, zeroS]
  · simp only [t, output, proj_toggle, col, scatter_hist hp]
    rw [shift, assoc]
  · rintro f ⟨g, hg, _⟩
    simp [ExpandedInstruction.faultGroups] at hg
private theorem sum_empty (rs : List Signature) : sumIf rs (fun _ ↦ false) = zeroS := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [sumIf, ih]

/-- The empty initial state has zero signed response, regardless of its weights. -/
theorem start_value (w : Weights) : (timed w []).value {} = zeroS := by
  have hz : Nat.testBit 0 = fun _ ↦ false := by
    funext i
    exact Nat.zero_testBit i
  simp only [timed, Weights.eval, dot, hz, sum_empty, sumIf, zero_left]

/-- The final empty coefficient list reads exactly the projected original signature. -/
theorem output_value (b : Basis) (n d : Nat) (s : ForwardState) :
    (output b n d []).value s = project b s.signature := by
  simp [output, hist, sumIf]

/-- Zero frame columns at the final measurement. Explicit padding to the 210 physical indices
permits literal equality at round boundaries. -/
def emptyWeights : Weights :=
  ⟨List.replicate 210 zeroS, List.replicate 210 zeroS⟩

private theorem sum_zeros (n : Nat) (f : Nat → Bool) :
    sumIf (List.replicate n zeroS) f = zeroS := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, sumIf, ite_self, ih, zero_left]

private theorem empty_eval (f : PauliFrame) : emptyWeights.eval f = zeroS := by
  simp only [Weights.eval, emptyWeights, dot, sum_zeros, zero_left]

/-- At the final readout, transfer from the frame representation to output evaluation. -/
theorem last_step {a : Cut} (h : Step pool a (timed emptyWeights rs) ins) (b : Basis) :
    Step pool a (output b rs.length 0 rs) ins := by
  have adapt (t : ForwardState) (ht : (timed emptyWeights rs).valid t) :
      (output b rs.length 0 rs).valid t ∧
      (output b rs.length 0 rs).value t = (timed emptyWeights rs).value t := by
    refine ⟨⟨ht.1, ht.2.2⟩, ?_⟩
    simp [output, timed, ht.2.1, pzero, empty_eval, hist]
  intro s hs
  obtain ⟨⟨t, ht, hv, hw⟩, hit⟩ := h s hs
  refine ⟨⟨t, ht, (adapt t hv).1, (adapt t hv).2.trans hw⟩, ?_⟩
  intro f hf
  obtain ⟨u, hu, hv', v, hm, hw'⟩ := hit f hf
  exact ⟨u, hu, (adapt u hv').1, v, hm, (adapt u hv').2.trans hw'⟩

/-- Reuse a single certified body on every copy. The round record coefficients must agree for
every earlier history. -/
theorem fixed_body (w : Weights) (xs : List ExpandedInstruction)
    (block : List Signature)
    (one : ∀ rs, Path pool (timed w rs) xs (timed w (block ++ rs)))
    (k : Nat) (rs : List Signature) :
    Path pool (timed w rs) (List.replicate k xs).flatten
      (timed w ((List.replicate k block).flatten ++ rs)) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
      List.replicate_succ, List.flatten_cons, List.append_assoc]
    exact ih.append (one _)

end SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial.Fold.Pull

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial.Fold.Pull.Canary

def pair : QubitPair := ⟨1, 0, by decide⟩
def row : Signature := ⟨1,1⟩
def rows : List Signature := [zeroS, row]
def ps : Reads := [(0, row)]
def after := beforeRead .z emptyWeights ps
def before := after.cx pair
def start := before.clear 0
def noise := ExpandedInstruction.depolarizeTwo [pair]
def ops : List ExpandedInstruction :=
  [.reset .z [0], noise, .cx [pair], .measure .z true [0], .detector [1], .observableInclude 0 [1]]

/-- All fifteen paired alternatives and the readout use the same signed pool. -/
theorem covered : Covers .z ops rows := by
  have obs : Step rows (output .z 1 1 [⟨0,1⟩]) (output .z 1 1 []) (.observableInclude 0 [1]) :=
    observable_step 0 (is := [1]) (v := ⟨0,1⟩) (by decide +kernel) (by decide +kernel)
  have det : Step rows (output .z 1 0 [row]) (output .z 1 1 [⟨0,1⟩]) (.detector [1]) :=
    detector_step (is := [1]) (v := ⟨1,0⟩) (by decide +kernel) (by decide +kernel)
  have m : Step rows (timed after []) (output .z 1 0 [row]) (.measure .z true [0]) :=
    last_step (measure_step (w := emptyWeights) (rs := []) .z ps
      (by decide +kernel) (by decide +kernel)) .z
  have c : Step rows (timed before []) (timed after []) (.cx [pair]) :=
    cx_step (w := after) [pair]
  have k : Step rows (timed before []) (timed before []) noise :=
    noise_step (ins := noise) (w := before) (by trivial) (by decide +kernel)
  have r : Step rows (timed start []) (timed before []) (.reset .z [0]) :=
    reset_step (w := before) .z [0]
  have p : Path rows (timed start []) ops (output .z 1 1 []) :=
    .cons r (.cons k (.cons c (.cons m (.cons det (.cons obs (.nil _))))))
  exact covers_of_path p ⟨rfl, rfl, rfl⟩ (start_value start) (fun s _ ↦ output_value .z 1 1 s)

/-- The two single X responses cancel for the one joint X-X alternative. -/
theorem joint_control :
    before.effect ((TargetGroup.depolarizeTwo pair).effect 4) = row ∧
    before.effect ((TargetGroup.depolarizeTwo pair).effect 1) = row ∧
    before.effect ((TargetGroup.depolarizeTwo pair).effect 5) = zeroS ∧
    row ∉ [zeroS] := by decide +kernel

end SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial.Fold.Pull.Canary
