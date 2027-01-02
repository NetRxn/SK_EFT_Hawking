/-
A noise threshold for CSS codes of bounded degree under faults anywhere in the
circuits that measure the checks.

Setting. `T` rounds of check measurement with one bare ancilla per check
(`SyndromeCircuit`), then one perfect round. For each error type the elementary
faults of all rounds are local stochastic noise at rate `p`. The two types are
decoded separately: the decoder sees the bits that detect the type and takes a
smallest set of elementary faults that explains them.

Result. With checks of weight at most `w` and qubits in at most `c` checks of
each type, `D` layers of CNOTs and `s = max 1 (w/2)`, below `p₀ = 1/(2ek)²` one
error type is decoded wrongly with probability at most
`(N/k) (p/p₀)^(⌈d/s⌉/2) / (1 - (p/p₀)^(1/2))`. Here `N` is the number of
elementary faults, `T` times the number in one round, and `k` depends on `w`,
`c` and `D` only (`circuitDegree`). For `d ≥ 1` the bound holds with a further factor
`1/⌈d/s⌉` (`RoundCircuit.measure_circuit_failure_le_div`,
`CSSCode.measure_circuit_failure_le_div`). For fixed `p < p₀` the failure
probability of a family of codes tends to zero when `w`, `c` and `D` are bounded
and `d` grows faster than `log N`.

Reasons for the two constants. One fault can leave an error of weight `s`, so
`⌈d/s⌉` faults may suffice for a logical error; no special gate order is assumed
that would avoid this. The degree `k` counts every fault that can touch a check,
which makes `p₀` very small; for the toric code with `D = 8` it is about
`1.35 × 10⁻⁹`. The theorem gives a threshold for every such family, not a
realistic number. `ToricCircuitThreshold` has a better one for the toric code with
one gate order.

Schedules. The proofs hold for every assignment of layers. The statements
describe a circuit when the schedule is `RoundCircuit.Valid`;
`ToricCode.valid_xRound` and `ToricCode.valid_zRound` give a valid schedule with
`D = 8` for the toric code.

Noise on circuit locations. Suppose the preparations, idle wires, CNOTs and
measurements fail with local stochastic noise at rate `p`, a failed location
suffering one of several kinds of error. For each error type, the kind is the
part of the error of that type, so a location and a kind cause at most one
elementary fault. `LocalStoch.of_types` gives rate `p` for
the pairs of a location and a kind. Different locations can cause the same
elementary fault, for example the last CNOT on an ancilla and its measurement.
If at most `m` pairs cause each elementary fault, `LocalStoch.of_fibers` gives
rate `m p` for elementary faults, so the threshold for `p` is `p₀/m`. The value
of `m` for a given circuit is not formalized; in a valid schedule only the last
layer and the measurement act at the same place, which suggests `m = 2`.

Sources. Gottesman (arXiv:1310.2984) describes measurement with one bare ancilla
per check, where one fault spreads to several qubits at the cost of a smaller
threshold, and for Shor's method maps circuit faults to errors on qubits and on measured bits. The
cluster count goes back to Kovalev and Pryadko (arXiv:1208.2317).
-/

import SKEFTHawking.FaultTolerance.SyndromeCircuit

namespace SKEFTHawking.FaultTolerance

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Let the locations fail with local stochastic noise and let a failed location
suffer the error of kind `kind ω l`. Then the events "location `l` fails with
kind `q`" are local stochastic at the same rate: two kinds at one location
exclude each other. -/
theorem LocalStoch.of_types {κ q : Type*} {μ : Measure Ω} {fail : κ → Set Ω} {p : ℝ≥0∞}
    (h : LocalStoch μ fail p) (kind : Ω → κ → q) :
    LocalStoch μ (fun x : κ × q => fail x.1 ∩ {ω | kind ω x.1 = x.2}) p := by
  classical
  intro R
  by_cases hinj : Set.InjOn Prod.fst (R : Set (κ × q))
  · refine (measure_mono fun ω hω => ?_).trans
      ((h (R.image Prod.fst)).trans_eq (by rw [card_image_of_injOn hinj]))
    simp only [Set.mem_iInter, mem_image] at hω ⊢
    rintro l ⟨x, hx, rfl⟩
    exact (hω x hx).1
  · have hempty : (⋂ x ∈ R, fail x.1 ∩ {ω | kind ω x.1 = x.2}) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hω
      simp only [Set.mem_iInter] at hω
      refine hinj fun x hx y hy hxy => Prod.ext hxy ?_
      have h1 : kind ω x.1 = x.2 := (hω x hx).2
      have h2 : kind ω y.1 = y.2 := (hω y hy).2
      rw [← h1, ← h2, hxy]
    rw [hempty, measure_empty]
    exact zero_le

/-- Let each event `y` occur only when one of at most `m` locations in `g y` fails,
the sets `g y` being disjoint. If the locations fail with local stochastic noise
at rate `p`, the events are local stochastic at rate `m p`. -/
theorem LocalStoch.of_fibers {κ η : Type*} {μ : Measure Ω} {fail : κ → Set Ω} {p : ℝ≥0∞}
    (h : LocalStoch μ fail p) {g : η → Finset κ} {m : ℕ} (hm : ∀ y, (g y).card ≤ m)
    (hdisj : ∀ y y', y ≠ y' → Disjoint (g y) (g y')) :
    LocalStoch μ (fun y => ⋃ x ∈ g y, fail x) (m * p) := by
  classical
  intro R
  have hsub : (⋂ y ∈ R, ⋃ x ∈ g y, fail x) ⊆
      ⋃ c ∈ R.pi g, ⋂ x ∈ R.attach.image (fun y => c y.1 y.2), fail x := by
    intro ω hω
    simp only [Set.mem_iInter, Set.mem_iUnion] at hω
    choose c hc hcf using hω
    simp only [Set.mem_iUnion, Set.mem_iInter]
    refine ⟨c, mem_pi.2 hc, fun x hx => ?_⟩
    obtain ⟨y, -, rfl⟩ := mem_image.1 hx
    exact hcf _ _
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ (p ^ R.card) fun c hc => ?_).trans ?_
  · refine (h _).trans_eq ?_
    rw [card_image_of_injective, card_attach]
    intro y z hyz
    by_contra hne
    have h1 := mem_pi.1 hc y.1 y.2
    have h2 := mem_pi.1 hc z.1 z.2
    have hyz' : c y.1 y.2 = c z.1 z.2 := hyz
    rw [hyz'] at h1
    exact disjoint_left.1 (hdisj _ _ fun h => hne (Subtype.ext h)) h1 h2
  · rw [card_pi, nsmul_eq_mul, mul_pow]
    gcongr
    exact_mod_cast prod_le_pow_card _ _ _ fun y _ => hm y

namespace RoundCircuit

variable {ι σ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype ρ] [DecidableEq ρ] {D T : ℕ} (C : RoundCircuit ι σ ρ D)

/-- The check matrix over elementary faults: the changes of the measured
syndrome between rounds. -/
def faultMatrix (T : ℕ) : Matrix (Fin (T + 1) × ρ) (Fin T × C.Fault) (ZMod 2) :=
  LinearMap.toMatrix' ((Matrix.mulVecLin (historyMatrix C.H T)).comp (C.circuitHistory T))

theorem faultMatrix_mulVec (f : Fin T × C.Fault → ZMod 2) :
    C.faultMatrix T *ᵥ f = historyMatrix C.H T *ᵥ C.circuitHistory T f := by
  rw [faultMatrix, LinearMap.toMatrix'_mulVec]; rfl

/-- `Dec` maps every measured record to a set of elementary faults with the same
record and at most as many faults as any other explanation. -/
def IsMinFaultDecoder (Dec : (Fin (T + 1) → ρ → ZMod 2) → Fin T × C.Fault → ZMod 2) : Prop :=
  ∀ f : Fin T × C.Fault → ZMod 2, C.measured (Dec (C.measured f)) = C.measured f ∧
    (binSupp (Dec (C.measured f))).card ≤ (binSupp f).card

theorem measured_eq_iff (f g : Fin T × C.Fault → ZMod 2) :
    C.measured f = C.measured g ↔ C.faultMatrix T *ᵥ f = C.faultMatrix T *ᵥ g := by
  rw [measured_eq_record, measured_eq_record, record_eq_iff, faultMatrix_mulVec,
    faultMatrix_mulVec]

/-- A minimum-fault decoder exists. -/
theorem exists_isMinFaultDecoder (T : ℕ) :
    ∃ Dec : (Fin (T + 1) → ρ → ZMod 2) → Fin T × C.Fault → ZMod 2, C.IsMinFaultDecoder Dec := by
  classical
  obtain ⟨Dec, hD⟩ := exists_isMinWeightDecoder (C.faultMatrix T)
  let pre : (Fin (T + 1) → ρ → ZMod 2) → Fin T × C.Fault → ZMod 2 := fun m =>
    if hm : ∃ f, C.measured f = m then hm.choose else 0
  have hpre : ∀ f : Fin T × C.Fault → ZMod 2, C.measured (pre (C.measured f)) = C.measured f :=
    fun f => by
      have hm : ∃ g : Fin T × C.Fault → ZMod 2, C.measured g = C.measured f := ⟨f, rfl⟩
      simp only [pre, dite_eq_left hm]
      exact hm.choose_spec
  refine ⟨fun m => Dec (C.faultMatrix T *ᵥ pre m), fun f => ?_⟩
  have h1 := (C.measured_eq_iff _ _).1 (hpre f)
  simp only [h1]
  exact ⟨(C.measured_eq_iff _ _).2 (hD f).1, (hD f).2⟩

private theorem exists_decoder_of_faults
    {Dec : (Fin (T + 1) → ρ → ZMod 2) → Fin T × C.Fault → ZMod 2} (hD : C.IsMinFaultDecoder Dec) :
    ∃ D', IsMinWeightDecoder (C.faultMatrix T) D' ∧
      ∀ f, D' (C.faultMatrix T *ᵥ f) = Dec (C.measured f) := by
  classical
  let pre : (Fin (T + 1) × ρ → ZMod 2) → Fin T × C.Fault → ZMod 2 := fun s =>
    if hs : ∃ f, C.faultMatrix T *ᵥ f = s then hs.choose else 0
  have key : ∀ f : Fin T × C.Fault → ZMod 2,
      C.measured (pre (C.faultMatrix T *ᵥ f)) = C.measured f := fun f => by
    have hs : ∃ g : Fin T × C.Fault → ZMod 2, C.faultMatrix T *ᵥ g = C.faultMatrix T *ᵥ f :=
      ⟨f, rfl⟩
    simp only [pre, dite_eq_left hs]
    exact (C.measured_eq_iff _ _).2 hs.choose_spec
  refine ⟨fun s => Dec (C.measured (pre s)), fun f => ?_, fun f => by simp only [key]⟩
  simp only [key]
  exact ⟨(C.measured_eq_iff _ _).1 (hD f).1, (hD f).2⟩

/-! ### Fault distance -/

/-- The final qubit error is the sum of the errors left by the single faults. -/
theorem qubitError_last (f : Fin T × C.Fault → ZMod 2) :
    C.qubitError f (Fin.last T) = ∑ y : Fin T × C.Fault, f y • C.spread y.2 := by
  rw [← total_circuitHistory]
  funext i
  have : total (C.circuitHistory T f) i =
      ∑ t : Fin (T + 1), C.circuitHistory T f (.inl (t, i)) := rfl
  rw [this, Fin.sum_univ_succ, Fintype.sum_prod_type, Finset.sum_apply]
  have h0 : C.circuitHistory T f (.inl (0, i)) = 0 := rfl
  rw [h0, zero_add]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.sum_apply]
  rfl

/-- **Fault distance.** If every nontrivial zero-syndrome operator has weight at
least `d`, a set of faults that changes no measured bit and leaves a nontrivial
operator has at least `d / max 1 (w/2)` elements. -/
theorem le_mul_card_of_undetected {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w : ℕ}
    (hSW : CSSCode.rowSpace C.S ≤ W) (horth : ∀ v ∈ W, C.H *ᵥ v = 0)
    (hS : ∀ r, (univ.filter fun i => C.S r i ≠ 0).card ≤ w)
    (hd : ∀ v : ι → ZMod 2, C.H *ᵥ v = 0 → v ∉ W → d ≤ (binSupp v).card)
    {f : Fin T × C.Fault → ZMod 2} (hf : C.faultMatrix T *ᵥ f = 0)
    (hfW : C.qubitError f (Fin.last T) ∉ W) :
    d ≤ max 1 (w / 2) * (binSupp f).card := by
  classical
  choose v hv hvW using C.exists_light_spread hS
  set e := C.qubitError f (Fin.last T) with he
  -- replace the spread of each fault by its light representative
  let e' : ι → ZMod 2 := ∑ y : Fin T × C.Fault, f y • v y.2
  have hsum : e = ∑ y : Fin T × C.Fault, f y • C.spread y.2 := C.qubitError_last f
  have hdiff : e + e' ∈ W := by
    have : e + e' = ∑ y : Fin T × C.Fault, f y • (C.spread y.2 + v y.2) := by
      rw [hsum]; simp only [e', smul_add, sum_add_distrib]
    rw [this]
    exact W.sum_mem fun y _ => W.smul_mem _ (hSW (hvW y.2))
  have he0 : C.H *ᵥ e = 0 := by
    rw [he, ← total_circuitHistory]
    exact mulVec_total_eq_zero (by rw [← faultMatrix_mulVec, hf])
  have he'0 : C.H *ᵥ e' = 0 := by
    have h1 := horth _ hdiff
    rwa [mulVec_add, he0, zero_add] at h1
  have he'W : e' ∉ W := fun h => hfW (by
    have h1 := W.sub_mem hdiff h
    rwa [add_sub_cancel_right] at h1)
  have hsupp : binSupp e' ⊆ (binSupp f).biUnion fun y => binSupp (v y.2) := by
    intro i hi
    have hi' : e' i ≠ 0 := mem_binSupp.1 hi
    simp only [e', Finset.sum_apply] at hi'
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero hi'
    have h1 : f y * v y.2 i ≠ 0 := hy
    exact mem_biUnion.2 ⟨y, mem_binSupp.2 (left_ne_zero_of_mul h1),
      mem_binSupp.2 (right_ne_zero_of_mul h1)⟩
  calc d ≤ (binSupp e').card := hd e' he'0 he'W
    _ ≤ (binSupp f).card * max 1 (w / 2) :=
        (card_le_card hsupp).trans (card_biUnion_le_card_mul _ _ _ fun y _ => hv y.2)
    _ = _ := mul_comm _ _

/-! ### Degree -/

/-- The bits changed by one elementary fault of round `u`. A wrong ancilla changes
the bit of round `u` and that of the next one, since the bits compare successive
rounds; the qubit error left by the fault changes its syndrome in the next one. -/
theorem faultMatrix_apply (t : Fin (T + 1)) (r : ρ) (u : Fin T) (x : C.Fault) :
    C.faultMatrix T (t, r) (u, x) = (if u.succ = t then (C.H *ᵥ C.spread x) r else 0) +
      if u.castSucc = t ∨ u.succ = t then C.misread x r else 0 := by
  classical
  have h1 : C.faultMatrix T (t, r) (u, x) =
      (historyMatrix C.H T *ᵥ C.circuitHistory T (Pi.single (u, x) 1)) (t, r) := by
    rw [← faultMatrix_mulVec, mulVec_single_one]; rfl
  have hq : ∀ (u' : Fin T) (i : ι),
      C.circuitHistory T (Pi.single (u, x) 1) (.inl (u'.succ, i)) =
        if u' = u then C.spread x i else 0 := fun u' i => by
    change ∑ x', (Pi.single (u, x) 1 : Fin T × C.Fault → ZMod 2) (u', x') * C.spread x' i = _
    split
    · subst_vars
      rw [sum_eq_single x (fun x' _ hx => by simp [hx]) (by simp)]; simp
    · exact sum_eq_zero fun x' _ => by simp [*]
  have hm : ∀ (u' : Fin T) (r' : ρ),
      C.circuitHistory T (Pi.single (u, x) 1) (.inr (u', r')) =
        if u' = u then C.misread x r' else 0 := fun u' r' => by
    change ∑ x', (Pi.single (u, x) 1 : Fin T × C.Fault → ZMod 2) (u', x') * C.misread x' r' = _
    split
    · subst_vars
      rw [sum_eq_single x (fun x' _ hx => by simp [hx]) (by simp)]; simp
    · exact sum_eq_zero fun x' _ => by simp [*]
  rw [h1, historyMatrix_mulVec]
  have h2 : (C.H *ᵥ fun i => C.circuitHistory T (Pi.single (u, x) 1) (.inl (t, i))) r =
      if u.succ = t then (C.H *ᵥ C.spread x) r else 0 := by
    induction t using Fin.cases with
    | zero =>
      rw [ite_eq_right (Fin.succ_ne_zero u)]
      exact sum_eq_zero fun i _ => mul_zero _
    | succ u' =>
      simp only [hq, Fin.succ_inj, eq_comm (a := u')]
      split
      · rfl
      · exact sum_eq_zero fun i _ => mul_zero _
  have h3 : (∑ u' : Fin T, if u'.castSucc = t ∨ u'.succ = t then
        C.circuitHistory T (Pi.single (u, x) 1) (.inr (u', r)) else 0) =
      if u.castSucc = t ∨ u.succ = t then C.misread x r else 0 := by
    rw [sum_eq_single u (fun u' _ hu => by simp [hm, hu]) (by simp)]
    simp [hm]
  rw [h2, h3]

/-- An elementary fault changes the measured syndrome only in its own round and
the next one, and only at checks near its source. -/
theorem faultMatrix_ne_zero {t : Fin (T + 1)} {r : ρ} {u : Fin T} {x : C.Fault}
    (h : C.faultMatrix T (t, r) (u, x) ≠ 0) :
    (u.castSucc = t ∨ u.succ = t) ∧ r ∈ C.near (C.source x) := by
  classical
  rw [faultMatrix_apply] at h
  by_contra hcon
  refine h ?_
  by_cases ht : u.castSucc = t ∨ u.succ = t
  · have hr : r ∉ C.near (C.source x) := fun hr => hcon ⟨ht, hr⟩
    obtain ⟨h4, h5⟩ := C.reach_eq_zero hr
    simp [h4, h5]
  · have ht' : u.succ ≠ t := fun h => ht (Or.inr h)
    rw [ite_eq_right ht, ite_eq_right ht', add_zero]

/-- A bound for the number of elementary faults of one round that can change a
given bit. -/
def faultsPerCheck (w c D : ℕ) : ℕ := (D + 1) * (w + w * c + 1) + w * c * w + w * c

omit [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem card_near_le {w c : ℕ} (hw : 1 ≤ w) (hc : 1 ≤ c)
    (hS : ∀ r, (univ.filter fun i => C.S r i ≠ 0).card ≤ w)
    (hHc : ∀ i, (univ.filter fun r => C.H r i ≠ 0).card ≤ c) (y : Wire ι σ ρ) :
    (C.near y).card ≤ w * c := by
  rcases y with i | r | r
  · exact (hHc i).trans (Nat.le_mul_of_pos_left _ hw)
  · exact (card_biUnion_le_card_mul _ _ c fun i _ => hHc i).trans (Nat.mul_le_mul_right _ (hS r))
  · simpa [near] using Nat.mul_le_mul hw hc

omit [DecidableEq ι] in
/-- The control ancillas from which a flip can reach the check `r`. -/
private theorem card_control_near_le {w c : ℕ}
    (hSc : ∀ i, (univ.filter fun r => C.S r i ≠ 0).card ≤ c)
    (hH : ∀ r, (univ.filter fun i => C.H r i ≠ 0).card ≤ w) (r : ρ) :
    (univ.filter fun r' : σ => r ∈ C.near (.inr (.inl r'))).card ≤ w * c := by
  have hsub : (univ.filter fun r' : σ => r ∈ C.near (.inr (.inl r'))) ⊆
      (univ.filter fun i => C.H r i ≠ 0).biUnion
        fun i => univ.filter fun r' => C.S r' i ≠ 0 := by
    intro r' hr'
    obtain ⟨i, h1, h2⟩ : ∃ i, C.S r' i ≠ 0 ∧ C.H r i ≠ 0 := by
      have h := (mem_filter.1 hr').2
      simpa [near] using h
    exact mem_biUnion.2 ⟨i, by simpa using h2, by simpa using h1⟩
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ c fun i _ => hSc i).trans
    (Nat.mul_le_mul_right _ (hH r)))

theorem card_faults_near_le {w c : ℕ}
    (hS : ∀ r, (univ.filter fun i => C.S r i ≠ 0).card ≤ w)
    (hSc : ∀ i, (univ.filter fun r => C.S r i ≠ 0).card ≤ c)
    (hH : ∀ r, (univ.filter fun i => C.H r i ≠ 0).card ≤ w)
    (hHc : ∀ i, (univ.filter fun r => C.H r i ≠ 0).card ≤ c) (r : ρ) :
    (univ.filter fun x : C.Fault => r ∈ C.near (C.source x)).card ≤ faultsPerCheck w c D := by
  classical
  have hctrl := C.card_control_near_le hSc hH r
  -- single wires
  have h1 : (univ.filter fun y : Wire ι σ ρ => r ∈ C.near y).card ≤ w + w * c + 1 := by
    rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, ← card_filter, ← card_filter,
      ← card_filter, ← add_assoc]
    refine add_le_add (add_le_add ?_ hctrl) ?_
    · simpa [near] using hH r
    · exact card_le_one.2 fun a ha b hb => by
        simp only [near, mem_filter, mem_univ, true_and, mem_singleton] at ha hb
        rw [← ha, ← hb]
  -- CNOTs with a control ancilla
  have h2 : (univ.filter fun g : {g : σ × ι // C.S g.1 g.2 ≠ 0} =>
      r ∈ C.near (.inr (.inl g.1.1))).card ≤ w * c * w := by
    refine le_trans (card_le_card_of_injOn (t := (univ.filter fun r' : σ =>
      r ∈ C.near (.inr (.inl r'))).biUnion fun r' =>
        (univ.filter fun i => C.S r' i ≠ 0).image fun i => (r', i)) Subtype.val ?_
        Subtype.val_injective.injOn) ?_
    · intro g hg
      have hg' : r ∈ C.near (.inr (.inl g.1.1)) := (mem_filter.1 hg).2
      exact mem_biUnion.2 ⟨g.1.1, by simpa using hg',
        mem_image.2 ⟨g.1.2, by simpa using g.2, rfl⟩⟩
    · exact (card_biUnion_le_card_mul _ _ w fun r' _ => card_image_le.trans (hS r')).trans
        (Nat.mul_le_mul_right _ hctrl)
  -- CNOTs with a target ancilla
  have h3 : (univ.filter fun g : {g : ρ × ι // C.H g.1 g.2 ≠ 0} =>
      r ∈ C.near (.inl g.1.2)).card ≤ w * c := by
    refine le_trans (card_le_card_of_injOn (t := (univ.filter fun i => C.H r i ≠ 0).biUnion
      fun i => (univ.filter fun r' => C.H r' i ≠ 0).image fun r' => (r', i)) Subtype.val ?_
        Subtype.val_injective.injOn) ?_
    · intro g hg
      have hg' : C.H r g.1.2 ≠ 0 := by simpa [near] using (mem_filter.1 hg).2
      exact mem_biUnion.2 ⟨g.1.2, by simpa using hg',
        mem_image.2 ⟨g.1.1, by simpa using g.2, rfl⟩⟩
    · exact (card_biUnion_le_card_mul _ _ c fun i _ => card_image_le.trans (hHc i)).trans
        (Nat.mul_le_mul_right _ (hH r))
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    faultsPerCheck, add_assoc]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · refine (sum_le_card_nsmul univ _ (w + w * c + 1) fun k _ => ?_).trans_eq (by simp)
    rw [← card_filter]; exact h1
  · rw [← card_filter]; exact h2
  · rw [← card_filter]; exact h3

/-- The rounds in which a fault can change the syndrome bit of round `t`. -/
private theorem card_rounds_le (t : Fin (T + 1)) :
    (univ.filter fun u : Fin T => u.castSucc = t ∨ u.succ = t).card ≤ 2 := by
  classical
  rw [filter_or]
  refine (card_union_le _ _).trans (add_le_add (card_le_one.2 fun a ha b hb => ?_)
    (card_le_one.2 fun a ha b hb => ?_))
  · exact Fin.castSucc_injective _ ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  · exact Fin.succ_injective _ ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)

/-- The constant `k`: one less than a bound for the number of elementary faults
that share a changed bit with a given one. -/
def circuitDegree (w c D : ℕ) : ℕ := 2 * (w * c) * (2 * faultsPerCheck w c D - 1) - 1

theorem one_le_circuitDegree {w c : ℕ} (hw : 1 ≤ w) (hc : 1 ≤ c) (D : ℕ) :
    1 ≤ circuitDegree w c D := by
  have h1 : 1 ≤ w * c := Nat.mul_pos hw hc
  have h2 : 1 ≤ faultsPerCheck w c D := by unfold faultsPerCheck; omega
  have h3 : 2 * 1 * 1 ≤ 2 * (w * c) * (2 * faultsPerCheck w c D - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold circuitDegree; omega

theorem degree_faultMatrix_le {w c : ℕ} (hw : 1 ≤ w) (hc : 1 ≤ c)
    [DecidableRel (qubitGraph (C.faultMatrix T)).Adj]
    (hS : ∀ r, (univ.filter fun i => C.S r i ≠ 0).card ≤ w)
    (hSc : ∀ i, (univ.filter fun r => C.S r i ≠ 0).card ≤ c)
    (hH : ∀ r, (univ.filter fun i => C.H r i ≠ 0).card ≤ w)
    (hHc : ∀ i, (univ.filter fun r => C.H r i ≠ 0).card ≤ c) (y : Fin T × C.Fault) :
    (qubitGraph (C.faultMatrix T)).degree y ≤ circuitDegree w c D + 1 := by
  classical
  have hrow : ∀ s, (univ.filter fun y => C.faultMatrix T s y ≠ 0).card ≤
      2 * faultsPerCheck w c D := by
    rintro ⟨t, r⟩
    refine (card_le_card (t := (univ.filter fun u : Fin T => u.castSucc = t ∨ u.succ = t) ×ˢ
      univ.filter fun x : C.Fault => r ∈ C.near (C.source x)) ?_).trans ?_
    · rintro ⟨u, x⟩ hy
      have h := C.faultMatrix_ne_zero (mem_filter.1 hy).2
      exact mem_product.2 ⟨by simpa using h.1, by simpa using h.2⟩
    · rw [card_product]
      exact Nat.mul_le_mul (card_rounds_le t) (C.card_faults_near_le hS hSc hH hHc r)
  have hcol : ∀ y, (univ.filter fun s => C.faultMatrix T s y ≠ 0).card ≤ 2 * (w * c) := by
    rintro ⟨u, x⟩
    refine (card_le_card (t := ({u.castSucc, u.succ} : Finset (Fin (T + 1))) ×ˢ
      C.near (C.source x)) ?_).trans ?_
    · rintro ⟨t, r⟩ hs
      have h := C.faultMatrix_ne_zero (mem_filter.1 hs).2
      refine mem_product.2 ⟨?_, h.2⟩
      rw [mem_insert, mem_singleton]
      exact h.1.imp Eq.symm Eq.symm
    · rw [card_product]
      exact Nat.mul_le_mul card_le_two (C.card_near_le hw hc hS hHc _)
  refine (degree_qubitGraph_le hrow hcol y).trans (le_of_eq ?_)
  have := one_le_circuitDegree hw hc D
  unfold circuitDegree at this ⊢
  omega

/-! ### Threshold for one error type -/

/-- The fault distance as a lower bound `⌈d/s⌉`, for the operators seen by the fault matrix. -/
private theorem le_card_of_undetected {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w : ℕ}
    (hSW : CSSCode.rowSpace C.S ≤ W) (horth : ∀ v ∈ W, C.H *ᵥ v = 0)
    (hS : ∀ r, (univ.filter fun i => C.S r i ≠ 0).card ≤ w)
    (hd : ∀ v : ι → ZMod 2, C.H *ᵥ v = 0 → v ∉ W → d ≤ (binSupp v).card)
    (g : Fin T × C.Fault → ZMod 2) (hg : C.faultMatrix T *ᵥ g = 0)
    (hgW : g ∉ W.comap (total ∘ₗ C.circuitHistory T)) :
    (d + max 1 (w / 2) - 1) / max 1 (w / 2) ≤ (binSupp g).card := by
  have hs : 0 < max 1 (w / 2) := lt_max_of_lt_left one_pos
  have h1 : C.qubitError g (Fin.last T) ∉ W := by
    rw [← total_circuitHistory]; exact hgW
  have h2 := C.le_mul_card_of_undetected hSW horth hS hd hg h1
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs).2 ?_)
  rw [Nat.succ_mul, mul_comm]
  omega

/-- The wrong outcomes, written with the fault matrix. -/
private theorem failure_set_eq {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {Dec : (Fin (T + 1) → ρ → ZMod 2) → Fin T × C.Fault → ZMod 2}
    {D' : (Fin (T + 1) × ρ → ZMod 2) → Fin T × C.Fault → ZMod 2}
    (hDD' : ∀ f, D' (C.faultMatrix T *ᵥ f) = Dec (C.measured f)) {Ω' : Type*}
    (f : Ω' → Fin T × C.Fault → ZMod 2) :
    {ω | C.qubitError (f ω) (Fin.last T) +
        C.qubitError (Dec (C.measured (f ω))) (Fin.last T) ∉ W} =
      {ω | f ω + D' (C.faultMatrix T *ᵥ f ω) ∉ W.comap (total ∘ₗ C.circuitHistory T)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Submodule.mem_comap, LinearMap.comp_apply, map_add, hDD',
    total_circuitHistory]

/-- **Threshold under circuit faults, one error type.** Let checks have weight at
most `w`, qubits lie in at most `c` checks of each type, and nontrivial
zero-syndrome operators have weight at least `d`. If the elementary faults of
`T` rounds are local stochastic noise at rate `p < p₀ = 1/(2ek)²` with
`k = circuitDegree w c D`, then after a perfect last round the correction of a
minimum-fault decoder leaves a nontrivial operator with probability at most
`(N/k) (p/p₀)^(⌈d/s⌉/2) / (1 - (p/p₀)^(1/2))`, where `s = max 1 (w/2)` and `N` is
the number of elementary faults in `T` rounds. -/
theorem measure_circuit_failure_le {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w c : ℕ}
    (hw : 1 ≤ w) (hc : 1 ≤ c)
    (hSW : CSSCode.rowSpace C.S ≤ W) (horth : ∀ v ∈ W, C.H *ᵥ v = 0)
    (hS : ∀ r, (univ.filter fun i => C.S r i ≠ 0).card ≤ w)
    (hSc : ∀ i, (univ.filter fun r => C.S r i ≠ 0).card ≤ c)
    (hH : ∀ r, (univ.filter fun i => C.H r i ≠ 0).card ≤ w)
    (hHc : ∀ i, (univ.filter fun r => C.H r i ≠ 0).card ≤ c)
    (hd : ∀ v : ι → ZMod 2, C.H *ᵥ v = 0 → v ∉ W → d ≤ (binSupp v).card)
    {Dec : (Fin (T + 1) → ρ → ZMod 2) → Fin T × C.Fault → ZMod 2} (hDec : C.IsMinFaultDecoder Dec)
    {μ : Measure Ω} {fail : Fin T × C.Fault → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < clusterThreshold (circuitDegree w c D))
    {f : Ω → Fin T × C.Fault → ZMod 2} (hf : ∀ ω y, f ω y ≠ 0 → ω ∈ fail y) :
    μ {ω | C.qubitError (f ω) (Fin.last T) +
        C.qubitError (Dec (C.measured (f ω))) (Fin.last T) ∉ W} ≤
      ENNReal.ofReal ((T * Fintype.card C.Fault : ℕ) / circuitDegree w c D *
        (√(p / clusterThreshold (circuitDegree w c D)) ^
            ((d + max 1 (w / 2) - 1) / max 1 (w / 2)) /
          (1 - √(p / clusterThreshold (circuitDegree w c D))))) := by
  classical
  obtain ⟨D', hD', hDD'⟩ := C.exists_decoder_of_faults hDec
  have hmain := measure_decodingFailure_le (H := C.faultMatrix T) (one_le_circuitDegree hw hc D)
    (C.degree_faultMatrix_le hw hc hS hSc hH hHc) (C.le_card_of_undetected hSW horth hS hd)
    hD' hloc hp hf
  rwa [Fintype.card_prod, Fintype.card_fin, ← C.failure_set_eq hDD'] at hmain

/-- **Threshold under circuit faults, one error type, with the factor `1/⌈d/s⌉`.** Under the
hypotheses of `RoundCircuit.measure_circuit_failure_le` and for `d ≥ 1`, the correction leaves a
nontrivial operator with probability at most
`(N/(⌈d/s⌉ k)) (p/p₀)^(⌈d/s⌉/2) / (1 - (p/p₀)^(1/2))`. The factor is `1/⌈d/s⌉` and not `1/d`
because the sets that are counted consist of faults, and `⌈d/s⌉` is the bound for the number of
faults in an undetected nontrivial set. -/
theorem measure_circuit_failure_le_div {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w c : ℕ}
    (hd1 : 1 ≤ d) (hw : 1 ≤ w) (hc : 1 ≤ c)
    (hSW : CSSCode.rowSpace C.S ≤ W) (horth : ∀ v ∈ W, C.H *ᵥ v = 0)
    (hS : ∀ r, (univ.filter fun i => C.S r i ≠ 0).card ≤ w)
    (hSc : ∀ i, (univ.filter fun r => C.S r i ≠ 0).card ≤ c)
    (hH : ∀ r, (univ.filter fun i => C.H r i ≠ 0).card ≤ w)
    (hHc : ∀ i, (univ.filter fun r => C.H r i ≠ 0).card ≤ c)
    (hd : ∀ v : ι → ZMod 2, C.H *ᵥ v = 0 → v ∉ W → d ≤ (binSupp v).card)
    {Dec : (Fin (T + 1) → ρ → ZMod 2) → Fin T × C.Fault → ZMod 2} (hDec : C.IsMinFaultDecoder Dec)
    {μ : Measure Ω} {fail : Fin T × C.Fault → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < clusterThreshold (circuitDegree w c D))
    {f : Ω → Fin T × C.Fault → ZMod 2} (hf : ∀ ω y, f ω y ≠ 0 → ω ∈ fail y) :
    μ {ω | C.qubitError (f ω) (Fin.last T) +
        C.qubitError (Dec (C.measured (f ω))) (Fin.last T) ∉ W} ≤
      ENNReal.ofReal ((T * Fintype.card C.Fault : ℕ) /
          (((d + max 1 (w / 2) - 1) / max 1 (w / 2) : ℕ) * circuitDegree w c D) *
        (√(p / clusterThreshold (circuitDegree w c D)) ^
            ((d + max 1 (w / 2) - 1) / max 1 (w / 2)) /
          (1 - √(p / clusterThreshold (circuitDegree w c D))))) := by
  classical
  obtain ⟨D', hD', hDD'⟩ := C.exists_decoder_of_faults hDec
  have hmain := measure_decodingFailure_le_div (H := C.faultMatrix T)
    (Nat.div_pos (by omega) (lt_max_of_lt_left one_pos)) (one_le_circuitDegree hw hc D)
    (C.degree_faultMatrix_le hw hc hS hSc hH hHc) (C.le_card_of_undetected hSW horth hS hd)
    hD' hloc hp hf
  rwa [Fintype.card_prod, Fintype.card_fin, ← C.failure_set_eq hDD'] at hmain

omit [DecidableEq ι] in
private theorem card_support_le {α : Type*} [Fintype α] (M : Matrix α ι (ZMod 2)) {w : ℕ}
    (hM : ∀ r, (univ.filter fun i => M r i ≠ 0).card ≤ w) :
    Fintype.card {g : α × ι // M g.1 g.2 ≠ 0} ≤ Fintype.card α * w := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  refine (sum_le_card_nsmul univ _ w fun r _ => ?_).trans_eq (by rw [card_univ, smul_eq_mul])
  rw [← card_filter]; exact hM r

omit [DecidableEq ι] [DecidableEq σ] [DecidableEq ρ] in
/-- The number of elementary faults in one round is linear in the number of
qubits and checks. -/
theorem card_fault_le {w : ℕ}
    (hS : ∀ r, (univ.filter fun i => C.S r i ≠ 0).card ≤ w)
    (hH : ∀ r, (univ.filter fun i => C.H r i ≠ 0).card ≤ w) :
    Fintype.card C.Fault ≤ (D + 1) * (Fintype.card ι + Fintype.card σ + Fintype.card ρ) +
      (Fintype.card σ + Fintype.card ρ) * w := by
  classical
  have h1 := card_support_le C.S hS
  have h2 := card_support_le C.H hH
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_sum, Fintype.card_sum]
  rw [add_mul (Fintype.card σ), ← add_assoc (Fintype.card ι)]
  exact add_le_add le_rfl (add_le_add h1 h2)

end RoundCircuit

/-! ### CSS codes -/

namespace CSSCode

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
  [Fintype ρ'] [DecidableEq ρ'] {D T : ℕ}

omit [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] in
theorem HZ_mulVec_eq_zero (Q : CSSCode ρ ρ' ι) {v : ι → ZMod 2} (hv : v ∈ rowSpace Q.HX) :
    Q.HZ *ᵥ v = 0 := by
  have hle : rowSpace Q.HX ≤ LinearMap.ker (Matrix.mulVecLin Q.HZ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun r' => ?_)
    have h1 := congrFun (congrFun Q.orthogonal r) r'
    exact (sum_congr rfl fun i _ => mul_comm _ _).trans (Matrix.mul_apply.symm.trans h1)
  simpa using hle hv

omit [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] in
theorem HX_mulVec_eq_zero (Q : CSSCode ρ ρ' ι) {v : ι → ZMod 2} (hv : v ∈ rowSpace Q.HZ) :
    Q.HX *ᵥ v = 0 := by
  have hle : rowSpace Q.HZ ≤ LinearMap.ker (Matrix.mulVecLin Q.HX) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r', rfl⟩
    refine LinearMap.mem_ker.2 (funext fun r => ?_)
    have h1 := congrFun (congrFun Q.orthogonal r) r'
    exact Matrix.mul_apply.symm.trans h1
  simpa using hle hv

/-- The measurement round as `X` errors see it: `τX r i` and `τZ r i` are the
layers of the CNOTs between qubit `i` and the ancillas of the `X`-type and the
`Z`-type checks. The `X`-type ancillas are controls, the `Z`-type ones targets. -/
def xRound (Q : CSSCode ρ ρ' ι) (τX : ρ → ι → Fin D) (τZ : ρ' → ι → Fin D) :
    RoundCircuit ι ρ ρ' D := ⟨Q.HX, Q.HZ, τX, τZ⟩

/-- The same round as `Z` errors see it: they travel through a CNOT from target
to control, so the two kinds of ancillas change places. -/
def zRound (Q : CSSCode ρ ρ' ι) (τX : ρ → ι → Fin D) (τZ : ρ' → ι → Fin D) :
    RoundCircuit ι ρ' ρ D := ⟨Q.HZ, Q.HX, τZ, τX⟩

/-- The outcome is wrong: the `X` or the `Z` part of the final qubit error,
after the correction, is a nontrivial logical operator. -/
def CircuitFailure (Q : CSSCode ρ ρ' ι) {τX : ρ → ι → Fin D} {τZ : ρ' → ι → Fin D}
    (DX : (Fin (T + 1) → ρ' → ZMod 2) → Fin T × (Q.xRound τX τZ).Fault → ZMod 2)
    (DZ : (Fin (T + 1) → ρ → ZMod 2) → Fin T × (Q.zRound τX τZ).Fault → ZMod 2)
    (fX : Fin T × (Q.xRound τX τZ).Fault → ZMod 2)
    (fZ : Fin T × (Q.zRound τX τZ).Fault → ZMod 2) : Prop :=
  (Q.xRound τX τZ).qubitError fX (Fin.last T) + (Q.xRound τX τZ).qubitError
      (DX ((Q.xRound τX τZ).measured fX)) (Fin.last T) ∉ rowSpace Q.HX ∨
    (Q.zRound τX τZ).qubitError fZ (Fin.last T) + (Q.zRound τX τZ).qubitError
      (DZ ((Q.zRound τX τZ).measured fZ)) (Fin.last T) ∉ rowSpace Q.HZ

omit [DecidableEq ι] [DecidableEq ρ] [DecidableEq ρ'] in
/-- The bounds for the two error types add up. Both are at most `T N / κ q`, where `N` bounds the
number of elementary faults of one round. -/
private theorem measure_union_le_of_faults (Q : CSSCode ρ ρ' ι) {w : ℕ}
    (hrowX : ∀ r, (univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hrowZ : ∀ r, (univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    (τX : ρ → ι → Fin D) (τZ : ρ' → ι → Fin D) {μ : Measure Ω} {A B : Set Ω} {κ q : ℝ}
    (hκ : 0 ≤ κ) (hq0 : 0 ≤ q)
    (h1 : μ A ≤ ENNReal.ofReal ((T * Fintype.card (Q.xRound τX τZ).Fault : ℕ) / κ * q))
    (h2 : μ B ≤ ENNReal.ofReal ((T * Fintype.card (Q.zRound τX τZ).Fault : ℕ) / κ * q)) :
    μ (A ∪ B) ≤
      ENNReal.ofReal (2 * T * ((D + 1) * (Fintype.card ι + Fintype.card ρ + Fintype.card ρ') +
          (Fintype.card ρ + Fintype.card ρ') * w) / κ * q) := by
  set N : ℕ := (D + 1) * (Fintype.card ι + Fintype.card ρ + Fintype.card ρ') +
    (Fintype.card ρ + Fintype.card ρ') * w with hN
  have hN1 : Fintype.card (Q.xRound τX τZ).Fault ≤ N :=
    (Q.xRound τX τZ).card_fault_le hrowX hrowZ
  have hN2 : Fintype.card (Q.zRound τX τZ).Fault ≤ N :=
    ((Q.zRound τX τZ).card_fault_le hrowZ hrowX).trans_eq (by rw [hN]; ring)
  have hbound : ∀ m : ℕ, m ≤ N → ENNReal.ofReal ((T * m : ℕ) / κ * q) ≤
      ENNReal.ofReal ((T * N : ℕ) / κ * q) := fun m hm => by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hq0)
    gcongr
  refine (measure_union_le _ _).trans
    ((add_le_add (h1.trans (hbound _ hN1)) (h2.trans (hbound _ hN2))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hq0) (mul_nonneg (by positivity) hq0)]
  congr 1
  rw [hN]; push_cast; ring

/-- **Threshold for CSS codes of bounded degree under circuit faults.** Checks
have weight at most `w`, qubits lie in at most `c` checks of each type, and each
of `T` rounds uses one ancilla per check and `D` layers of CNOTs. No condition on
the order is needed for the bound; it describes a circuit when the schedule is
`RoundCircuit.Valid`. For each error type the elementary faults are local
stochastic noise at rate `p < p₀ = 1/(2ek)²`, `k = circuitDegree w c D`; the last
round is perfect. Then minimum-fault decoding of the two types fails with
probability at most
`(2TN/k) (p/p₀)^(⌈d/s⌉/2) / (1 - (p/p₀)^(1/2))`, where `s = max 1 (w/2)` and
`N = (D+1)(n + |ρ| + |ρ'|) + (|ρ| + |ρ'|) w`. -/
theorem measure_circuit_failure_le (Q : CSSCode ρ ρ' ι) {d w c : ℕ}
    (hd : Q.DistanceAtLeast d) (hw : 1 ≤ w) (hc : 1 ≤ c)
    (hrowX : ∀ r, (univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hcolX : ∀ i, (univ.filter fun r => Q.HX r i ≠ 0).card ≤ c)
    (hrowZ : ∀ r, (univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    (hcolZ : ∀ i, (univ.filter fun r => Q.HZ r i ≠ 0).card ≤ c)
    {τX : ρ → ι → Fin D} {τZ : ρ' → ι → Fin D}
    {DX : (Fin (T + 1) → ρ' → ZMod 2) → Fin T × (Q.xRound τX τZ).Fault → ZMod 2}
    (hDX : (Q.xRound τX τZ).IsMinFaultDecoder DX)
    {DZ : (Fin (T + 1) → ρ → ZMod 2) → Fin T × (Q.zRound τX τZ).Fault → ZMod 2}
    (hDZ : (Q.zRound τX τZ).IsMinFaultDecoder DZ)
    {μ : Measure Ω} {p : ℝ≥0}
    (hp : (p : ℝ) < clusterThreshold (RoundCircuit.circuitDegree w c D))
    {failX : Fin T × (Q.xRound τX τZ).Fault → Set Ω} (hlocX : LocalStoch μ failX p)
    {failZ : Fin T × (Q.zRound τX τZ).Fault → Set Ω} (hlocZ : LocalStoch μ failZ p)
    {fX : Ω → Fin T × (Q.xRound τX τZ).Fault → ZMod 2} (hfX : ∀ ω y, fX ω y ≠ 0 → ω ∈ failX y)
    {fZ : Ω → Fin T × (Q.zRound τX τZ).Fault → ZMod 2} (hfZ : ∀ ω y, fZ ω y ≠ 0 → ω ∈ failZ y) :
    μ {ω | Q.CircuitFailure DX DZ (fX ω) (fZ ω)} ≤
      ENNReal.ofReal (2 * T * ((D + 1) * (Fintype.card ι + Fintype.card ρ + Fintype.card ρ') +
          (Fintype.card ρ + Fintype.card ρ') * w) / RoundCircuit.circuitDegree w c D *
        (√(p / clusterThreshold (RoundCircuit.circuitDegree w c D)) ^
            ((d + max 1 (w / 2) - 1) / max 1 (w / 2)) /
          (1 - √(p / clusterThreshold (RoundCircuit.circuitDegree w c D))))) := by
  have h1 := (Q.xRound τX τZ).measure_circuit_failure_le hw hc le_rfl
    (fun v hv => Q.HZ_mulVec_eq_zero hv) hrowX hcolX hrowZ hcolZ hd.1 hDX hlocX hp hfX
  have h2 := (Q.zRound τX τZ).measure_circuit_failure_le hw hc le_rfl
    (fun v hv => Q.HX_mulVec_eq_zero hv) hrowZ hcolZ hrowX hcolX hd.2 hDZ hlocZ hp hfZ
  have hx1 : √((p : ℝ) / clusterThreshold (RoundCircuit.circuitDegree w c D)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow,
      div_lt_one (clusterThreshold_pos (RoundCircuit.one_le_circuitDegree hw hc D))]
    exact hp
  exact Q.measure_union_le_of_faults hrowX hrowZ τX τZ (by positivity)
    (div_nonneg (by positivity) (by linarith)) h1 h2

/-- **Threshold for CSS codes of bounded degree under circuit faults, with the factor
`1/⌈d/s⌉`.** Under the hypotheses of `CSSCode.measure_circuit_failure_le` and for `d ≥ 1`,
minimum-fault decoding of the two types fails with probability at most
`(2TN/(⌈d/s⌉ k)) (p/p₀)^(⌈d/s⌉/2) / (1 - (p/p₀)^(1/2))`, where `s = max 1 (w/2)` and
`N = (D+1)(n + |ρ| + |ρ'|) + (|ρ| + |ρ'|) w`. -/
theorem measure_circuit_failure_le_div (Q : CSSCode ρ ρ' ι) {d w c : ℕ}
    (hd1 : 1 ≤ d) (hd : Q.DistanceAtLeast d) (hw : 1 ≤ w) (hc : 1 ≤ c)
    (hrowX : ∀ r, (univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hcolX : ∀ i, (univ.filter fun r => Q.HX r i ≠ 0).card ≤ c)
    (hrowZ : ∀ r, (univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    (hcolZ : ∀ i, (univ.filter fun r => Q.HZ r i ≠ 0).card ≤ c)
    {τX : ρ → ι → Fin D} {τZ : ρ' → ι → Fin D}
    {DX : (Fin (T + 1) → ρ' → ZMod 2) → Fin T × (Q.xRound τX τZ).Fault → ZMod 2}
    (hDX : (Q.xRound τX τZ).IsMinFaultDecoder DX)
    {DZ : (Fin (T + 1) → ρ → ZMod 2) → Fin T × (Q.zRound τX τZ).Fault → ZMod 2}
    (hDZ : (Q.zRound τX τZ).IsMinFaultDecoder DZ)
    {μ : Measure Ω} {p : ℝ≥0}
    (hp : (p : ℝ) < clusterThreshold (RoundCircuit.circuitDegree w c D))
    {failX : Fin T × (Q.xRound τX τZ).Fault → Set Ω} (hlocX : LocalStoch μ failX p)
    {failZ : Fin T × (Q.zRound τX τZ).Fault → Set Ω} (hlocZ : LocalStoch μ failZ p)
    {fX : Ω → Fin T × (Q.xRound τX τZ).Fault → ZMod 2} (hfX : ∀ ω y, fX ω y ≠ 0 → ω ∈ failX y)
    {fZ : Ω → Fin T × (Q.zRound τX τZ).Fault → ZMod 2} (hfZ : ∀ ω y, fZ ω y ≠ 0 → ω ∈ failZ y) :
    μ {ω | Q.CircuitFailure DX DZ (fX ω) (fZ ω)} ≤
      ENNReal.ofReal (2 * T * ((D + 1) * (Fintype.card ι + Fintype.card ρ + Fintype.card ρ') +
          (Fintype.card ρ + Fintype.card ρ') * w) /
          (((d + max 1 (w / 2) - 1) / max 1 (w / 2) : ℕ) * RoundCircuit.circuitDegree w c D) *
        (√(p / clusterThreshold (RoundCircuit.circuitDegree w c D)) ^
            ((d + max 1 (w / 2) - 1) / max 1 (w / 2)) /
          (1 - √(p / clusterThreshold (RoundCircuit.circuitDegree w c D))))) := by
  have h1 := (Q.xRound τX τZ).measure_circuit_failure_le_div hd1 hw hc le_rfl
    (fun v hv => Q.HZ_mulVec_eq_zero hv) hrowX hcolX hrowZ hcolZ hd.1 hDX hlocX hp hfX
  have h2 := (Q.zRound τX τZ).measure_circuit_failure_le_div hd1 hw hc le_rfl
    (fun v hv => Q.HX_mulVec_eq_zero hv) hrowZ hcolZ hrowX hcolX hd.2 hDZ hlocZ hp hfZ
  have hx1 : √((p : ℝ) / clusterThreshold (RoundCircuit.circuitDegree w c D)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow,
      div_lt_one (clusterThreshold_pos (RoundCircuit.one_le_circuitDegree hw hc D))]
    exact hp
  exact Q.measure_union_le_of_faults hrowX hrowZ τX τZ (by positivity)
    (div_nonneg (by positivity) (by linarith)) h1 h2

end CSSCode

/-! ### The toric code -/

namespace ToricCode

/-- **Toric code under circuit faults.** `T` rounds on the `L × L` torus with one
ancilla per check and `D` layers of CNOTs, elementary faults of each
error type local stochastic at rate `p < p₀ = 1/(2ek)²` with
`k = circuitDegree 4 2 D`, and a perfect last round: the outcome is wrong with
probability at most
`(8T(D+3)L²/k) (p/p₀)^(⌈L/2⌉/2) / (1 - (p/p₀)^(1/2))`. -/
theorem toric_measure_circuit_failure_le (L : ℕ) [NeZero L] {D T : ℕ}
    {τX τZ : Site L → Edge L → Fin D}
    {DX : (Fin (T + 1) → Site L → ZMod 2) → Fin T × ((code L).xRound τX τZ).Fault → ZMod 2}
    (hDX : ((code L).xRound τX τZ).IsMinFaultDecoder DX)
    {DZ : (Fin (T + 1) → Site L → ZMod 2) → Fin T × ((code L).zRound τX τZ).Fault → ZMod 2}
    (hDZ : ((code L).zRound τX τZ).IsMinFaultDecoder DZ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0}
    (hp : (p : ℝ) < clusterThreshold (RoundCircuit.circuitDegree 4 2 D))
    {failX : Fin T × ((code L).xRound τX τZ).Fault → Set Ω} (hlocX : LocalStoch μ failX p)
    {failZ : Fin T × ((code L).zRound τX τZ).Fault → Set Ω} (hlocZ : LocalStoch μ failZ p)
    {fX : Ω → Fin T × ((code L).xRound τX τZ).Fault → ZMod 2}
    (hfX : ∀ ω y, fX ω y ≠ 0 → ω ∈ failX y)
    {fZ : Ω → Fin T × ((code L).zRound τX τZ).Fault → ZMod 2}
    (hfZ : ∀ ω y, fZ ω y ≠ 0 → ω ∈ failZ y) :
    μ {ω | (code L).CircuitFailure DX DZ (fX ω) (fZ ω)} ≤
      ENNReal.ofReal (8 * T * (D + 3) * (L : ℝ) ^ 2 / RoundCircuit.circuitDegree 4 2 D *
        (√(p / clusterThreshold (RoundCircuit.circuitDegree 4 2 D)) ^ ((L + 1) / 2) /
          (1 - √(p / clusterThreshold (RoundCircuit.circuitDegree 4 2 D))))) := by
  refine ((code L).measure_circuit_failure_le (d := L) (w := 4) (c := 2) (distanceAtLeast L)
    (by norm_num) (by norm_num) starMatrix_row_card starMatrix_col_card faceMatrix_row_card
    faceMatrix_col_card hDX hDZ hp hlocX hlocZ hfX hfZ).trans_eq ?_
  have h1 : (Fintype.card (Edge L) : ℝ) = 2 * (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast; ring
  have h2 : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast; ring
  have h3 : (L + max 1 (4 / 2) - 1) / max 1 (4 / 2) = (L + 1) / 2 := by norm_num
  rw [h1, h2, h3]
  congr 2; push_cast; ring

/-- **Toric code under circuit faults, prefactor linear in `L`.** Under the hypotheses of
`toric_measure_circuit_failure_le` the outcome is wrong with probability at most
`(16T(D+3)L/k) (p/p₀)^(⌈L/2⌉/2) / (1 - (p/p₀)^(1/2))`. -/
theorem toric_measure_circuit_failure_le_div (L : ℕ) [NeZero L] {D T : ℕ}
    {τX τZ : Site L → Edge L → Fin D}
    {DX : (Fin (T + 1) → Site L → ZMod 2) → Fin T × ((code L).xRound τX τZ).Fault → ZMod 2}
    (hDX : ((code L).xRound τX τZ).IsMinFaultDecoder DX)
    {DZ : (Fin (T + 1) → Site L → ZMod 2) → Fin T × ((code L).zRound τX τZ).Fault → ZMod 2}
    (hDZ : ((code L).zRound τX τZ).IsMinFaultDecoder DZ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0}
    (hp : (p : ℝ) < clusterThreshold (RoundCircuit.circuitDegree 4 2 D))
    {failX : Fin T × ((code L).xRound τX τZ).Fault → Set Ω} (hlocX : LocalStoch μ failX p)
    {failZ : Fin T × ((code L).zRound τX τZ).Fault → Set Ω} (hlocZ : LocalStoch μ failZ p)
    {fX : Ω → Fin T × ((code L).xRound τX τZ).Fault → ZMod 2}
    (hfX : ∀ ω y, fX ω y ≠ 0 → ω ∈ failX y)
    {fZ : Ω → Fin T × ((code L).zRound τX τZ).Fault → ZMod 2}
    (hfZ : ∀ ω y, fZ ω y ≠ 0 → ω ∈ failZ y) :
    μ {ω | (code L).CircuitFailure DX DZ (fX ω) (fZ ω)} ≤
      ENNReal.ofReal (16 * T * (D + 3) * L / RoundCircuit.circuitDegree 4 2 D *
        (√(p / clusterThreshold (RoundCircuit.circuitDegree 4 2 D)) ^ ((L + 1) / 2) /
          (1 - √(p / clusterThreshold (RoundCircuit.circuitDegree 4 2 D))))) := by
  refine ((code L).measure_circuit_failure_le_div (d := L) (w := 4) (c := 2) (NeZero.pos L)
    (distanceAtLeast L) (by norm_num) (by norm_num) starMatrix_row_card starMatrix_col_card
    faceMatrix_row_card faceMatrix_col_card hDX hDZ hp hlocX hlocZ hfX hfZ).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have h1 : (Fintype.card (Edge L) : ℝ) = 2 * (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast; ring
  have h2 : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast; ring
  have h3 : (L + max 1 (4 / 2) - 1) / max 1 (4 / 2) = (L + 1) / 2 := by norm_num
  have hk := RoundCircuit.one_le_circuitDegree (w := 4) (c := 2) (by norm_num) (by norm_num) D
  have hk' : (0 : ℝ) < RoundCircuit.circuitDegree 4 2 D := by exact_mod_cast hk
  have hx1 : √((p : ℝ) / clusterThreshold (RoundCircuit.circuitDegree 4 2 D)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (clusterThreshold_pos hk)]; exact hp
  have hL : 0 < L := NeZero.pos L
  have hm : (0 : ℝ) < ((L + 1) / 2 : ℕ) := by
    exact_mod_cast Nat.div_pos (by omega : 2 ≤ L + 1) two_pos
  have hLm : (L : ℝ) ≤ 2 * ((L + 1) / 2 : ℕ) := by
    exact_mod_cast (by omega : L ≤ 2 * ((L + 1) / 2))
  rw [h1, h2, h3]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (by positivity) (by linarith))
  rw [div_le_div_iff₀ (mul_pos hm hk') hk']
  calc _ = 8 * T * (D + 3) * L * RoundCircuit.circuitDegree 4 2 D * (L : ℝ) := by
        push_cast; ring
    _ ≤ 8 * T * (D + 3) * L * RoundCircuit.circuitDegree 4 2 D *
        (2 * ((L + 1) / 2 : ℕ)) := by gcongr
    _ = _ := by ring

/-- `CSSCode.measure_failure_le_div` for the toric code with one perfect round: the prefactor is
`(4/5) L` where `toric_measure_failure_le` has `(4/5) L²`. -/
example (L : ℕ) [NeZero L] {DX DZ : (Site L → ZMod 2) → Edge L → ZMod 2}
    (hDX : IsMinWeightDecoder (code L).HZ DX) (hDZ : IsMinWeightDecoder (code L).HX DZ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {fail : Edge L → Set Ω} {p : ℝ≥0}
    (hloc : LocalStoch μ fail p) (hp : (p : ℝ) < clusterThreshold 5)
    {eX eZ : Ω → Edge L → ZMod 2} (heX : ∀ ω i, eX ω i ≠ 0 → ω ∈ fail i)
    (heZ : ∀ ω i, eZ ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | (code L).LogicalFailure DX DZ (eX ω) (eZ ω)} ≤
      ENNReal.ofReal (4 / 5 * L *
        (((p : ℝ) / clusterThreshold 5) ^ ((L : ℝ) / 2) / (1 - √(p / clusterThreshold 5)))) := by
  refine ((code L).measure_failure_le_div (d := L) (w := 4) (c := 2) (k := 5) (NeZero.pos L)
    (distanceAtLeast L) (by norm_num) (by norm_num) starMatrix_row_card starMatrix_col_card
    faceMatrix_row_card faceMatrix_col_card hDX hDZ hloc hp heX heZ).trans_eq ?_
  have hcard : (Fintype.card (Edge L) : ℝ) = 2 * (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast; ring
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [hcard]
  congr 2
  push_cast
  field_simp
  norm_num

section Schedule

variable {L : ℕ}

/-- The layers of the CNOTs of the vertex checks: layers `0` to `3`. -/
def starLayer (s : Site L) (e : Edge L) : Fin 8 :=
  match e with
  | (a, false) => if a = s then 0 else 1
  | (a, true) => if a = s then 2 else 3

/-- The layers of the CNOTs of the face checks: layers `4` to `7`. -/
def faceLayer (s : Site L) (e : Edge L) : Fin 8 :=
  match e with
  | (a, false) => if a = s then 4 else 5
  | (a, true) => if a = s then 6 else 7

theorem starLayer_lt_faceLayer (s s' : Site L) (e : Edge L) : starLayer s e < faceLayer s' e := by
  obtain ⟨a, b⟩ := e
  cases b <;> simp only [starLayer, faceLayer] <;> split <;> split <;> decide

private theorem starMatrix_ne_zero {s a : Site L} {b : Bool} (h : starMatrix s (a, b) ≠ 0)
    (hne : a ≠ s) : a = if b then (s.1, s.2 - 1) else (s.1 - 1, s.2) := by
  by_contra hcon
  cases b <;> simp_all [starMatrix]

private theorem faceMatrix_ne_zero {s a : Site L} {b : Bool} (h : faceMatrix s (a, b) ≠ 0)
    (hne : a ≠ s) : s = if b then (a.1 - 1, a.2) else (a.1, a.2 - 1) := by
  by_contra hcon
  cases b <;> simp_all [faceMatrix, eq_comm]

private theorem starLayer_edge {s : Site L} {e e' : Edge L} (h : starMatrix s e ≠ 0)
    (h' : starMatrix s e' ≠ 0) (hl : starLayer s e = starLayer s e') : e = e' := by
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  have key := @starMatrix_ne_zero L s
  cases b <;> cases b' <;> simp only [starLayer] at hl <;> split at hl <;> split at hl <;>
    first
    | exact absurd hl (by decide)
    | (subst_vars; rfl)
    | rw [key h (by assumption), key h' (by assumption)]

private theorem starLayer_site {s s' : Site L} {e : Edge L} (h : starMatrix s e ≠ 0)
    (h' : starMatrix s' e ≠ 0) (hl : starLayer s e = starLayer s' e) : s = s' := by
  obtain ⟨a, b⟩ := e
  cases b <;> simp only [starLayer] at hl <;> split at hl <;> split at hl <;>
    first
    | exact absurd hl (by decide)
    | (subst_vars; rfl)
    | (have h1 := starMatrix_ne_zero h (by assumption)
       have h2 := starMatrix_ne_zero h' (by assumption)
       rw [h1] at h2
       simpa [Prod.ext_iff] using h2)

private theorem faceLayer_edge {s : Site L} {e e' : Edge L} (h : faceMatrix s e ≠ 0)
    (h' : faceMatrix s e' ≠ 0) (hl : faceLayer s e = faceLayer s e') : e = e' := by
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  cases b <;> cases b' <;> simp only [faceLayer] at hl <;> split at hl <;> split at hl <;>
    first
    | exact absurd hl (by decide)
    | (subst_vars; rfl)
    | (have h1 := faceMatrix_ne_zero h (by assumption)
       have h2 := faceMatrix_ne_zero h' (by assumption)
       rw [h1] at h2
       simpa [Prod.ext_iff] using h2)

private theorem faceLayer_site {s s' : Site L} {e : Edge L} (h : faceMatrix s e ≠ 0)
    (h' : faceMatrix s' e ≠ 0) (hl : faceLayer s e = faceLayer s' e) : s = s' := by
  obtain ⟨a, b⟩ := e
  cases b <;> simp only [faceLayer] at hl <;> split at hl <;> split at hl <;>
    first
    | exact absurd hl (by decide)
    | (subst_vars; rfl)
    | rw [faceMatrix_ne_zero h (by assumption), faceMatrix_ne_zero h' (by assumption)]

/-- Measuring first all vertex checks and then all face checks is a valid
schedule with eight layers. -/
theorem valid_xRound [NeZero L] :
    ((code L).xRound (starLayer (L := L)) faceLayer).Valid where
  controlAncilla _ _ _ h h' hl := starLayer_edge h h' hl
  targetAncilla _ _ _ h h' hl := faceLayer_edge h h' hl
  qubitControl _ _ _ h h' hl := starLayer_site h h' hl
  qubitTarget _ _ _ h h' hl := faceLayer_site h h' hl
  qubitBoth _ _ _ _ _ := (starLayer_lt_faceLayer _ _ _).ne
  crossing r r' := by
    refine (sum_congr rfl fun i _ => ite_eq_left (starLayer_lt_faceLayer r r' i)).trans ?_
    exact Matrix.mul_apply.symm.trans (congrFun (congrFun (code L).orthogonal r) r')

/-- The same schedule is valid as `Z` errors see it. -/
theorem valid_zRound [NeZero L] :
    ((code L).zRound (starLayer (L := L)) faceLayer).Valid where
  controlAncilla _ _ _ h h' hl := faceLayer_edge h h' hl
  targetAncilla _ _ _ h h' hl := starLayer_edge h h' hl
  qubitControl _ _ _ h h' hl := faceLayer_site h h' hl
  qubitTarget _ _ _ h h' hl := starLayer_site h h' hl
  qubitBoth _ _ _ _ _ := (starLayer_lt_faceLayer _ _ _).ne'
  crossing r r' := sum_eq_zero fun i _ =>
    ite_eq_right (not_lt.2 (starLayer_lt_faceLayer r' r i).le)

end Schedule

/-- For `D = 8` layers `p₀` lies between `1.34 × 10⁻⁹` and `1.35 × 10⁻⁹`. -/
theorem clusterThreshold_circuit_bounds :
    1.34e-9 < clusterThreshold (RoundCircuit.circuitDegree 4 2 8) ∧
      clusterThreshold (RoundCircuit.circuitDegree 4 2 8) < 1.35e-9 := by
  have hk : RoundCircuit.circuitDegree 4 2 8 = 5007 := by decide
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < (2 * Real.exp 1 * (5007 : ℕ)) ^ 2 := by positivity
  rw [hk, clusterThreshold]
  constructor
  · rw [lt_div_iff₀ hpos]; push_cast; nlinarith
  · rw [div_lt_iff₀ hpos]; push_cast; nlinarith

/-- **Exponentially long storage under circuit faults.** Fix the number `D` of
layers, a rate `p < p₀ = 1/(2ek)²` with `k = circuitDegree 4 2 D`, and `b ≥ 1`
with `b (p/p₀)^(1/4) < 1`. For each `ε > 0` every sufficiently large torus
survives any number `T ≤ b^L` of rounds with failure probability at most `ε`,
for all schedules with `D` layers, all local stochastic faults at rate `p` and
all minimum-fault decoders. -/
theorem exists_forall_toric_circuit_failure_le (D : ℕ) {p : ℝ≥0}
    (hp : (p : ℝ) < clusterThreshold (RoundCircuit.circuitDegree 4 2 D)) {b : ℝ} (hb : 1 ≤ b)
    (hbp : b * √(√((p : ℝ) / clusterThreshold (RoundCircuit.circuitDegree 4 2 D))) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℕ, (T : ℝ) ≤ b ^ L →
      ∀ {τX τZ : Site L → Edge L → Fin D}
        {DX : (Fin (T + 1) → Site L → ZMod 2) → Fin T × ((code L).xRound τX τZ).Fault → ZMod 2}
        {DZ : (Fin (T + 1) → Site L → ZMod 2) → Fin T × ((code L).zRound τX τZ).Fault → ZMod 2},
        ((code L).xRound τX τZ).IsMinFaultDecoder DX →
        ((code L).zRound τX τZ).IsMinFaultDecoder DZ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        {failX : Fin T × ((code L).xRound τX τZ).Fault → Set Ω}
        {failZ : Fin T × ((code L).zRound τX τZ).Fault → Set Ω},
        LocalStoch μ failX p → LocalStoch μ failZ p →
      ∀ {fX : Ω → Fin T × ((code L).xRound τX τZ).Fault → ZMod 2}
        {fZ : Ω → Fin T × ((code L).zRound τX τZ).Fault → ZMod 2},
        (∀ ω y, fX ω y ≠ 0 → ω ∈ failX y) → (∀ ω y, fZ ω y ≠ 0 → ω ∈ failZ y) →
        μ {ω | (code L).CircuitFailure DX DZ (fX ω) (fZ ω)} ≤ ENNReal.ofReal ε := by
  have hk := RoundCircuit.one_le_circuitDegree (w := 4) (c := 2) (by norm_num) (by norm_num) D
  set k := RoundCircuit.circuitDegree 4 2 D with hkdef
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp0 : 0 < clusterThreshold k := clusterThreshold_pos hk
  set x := √((p : ℝ) / clusterThreshold k) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x < 1 := by
    rw [hx, Real.sqrt_lt' one_pos, one_pow, div_lt_one hp0]; exact hp
  have hy0 : 0 ≤ √x := Real.sqrt_nonneg _
  have hy1 : √x ≤ 1 := Real.sqrt_le_one.2 hx1.le
  have hlim : Filter.Tendsto
      (fun L : ℕ => 8 * (D + 3) / k / (1 - x) * ((L : ℝ) ^ 2 * (b * √x) ^ L))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2
      (mul_nonneg (by linarith) hy0) hbp).const_mul (8 * (D + 3) / k / (1 - x))
  obtain ⟨L₀, hL₀⟩ := (hlim.eventually_le_const hε).exists_forall_of_atTop
  refine ⟨L₀, fun L _ hL T hT τX τZ DX DZ hDX hDZ Ω _ μ failX failZ hX hZ fX fZ hfX hfZ =>
    (toric_measure_circuit_failure_le L hDX hDZ hp hX hZ hfX hfZ).trans
      (ENNReal.ofReal_le_ofReal (le_trans ?_ (hL₀ L hL)))⟩
  rw [← hkdef, ← hx, mul_pow]
  have h1 : x ^ ((L + 1) / 2) ≤ √x ^ L := by
    calc x ^ ((L + 1) / 2) = √x ^ (2 * ((L + 1) / 2)) := by rw [pow_mul, Real.sq_sqrt hx0]
      _ ≤ √x ^ L := pow_le_pow_of_le_one hy0 hy1 (by omega)
  have h2 : 0 < 1 - x := by linarith
  calc 8 * (T : ℝ) * (D + 3) * (L : ℝ) ^ 2 / k * (x ^ ((L + 1) / 2) / (1 - x))
      ≤ 8 * b ^ L * (D + 3) * (L : ℝ) ^ 2 / k * (√x ^ L / (1 - x)) := by gcongr
    _ = _ := by ring

end ToricCode

end SKEFTHawking.FaultTolerance
