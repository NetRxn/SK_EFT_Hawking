import SKEFTHawking.FiniteStrategySchedule
import SKEFTHawking.QuantumNetwork.DiamondBudget

/-! Reflected strategies with several unread steps in the gap. Between the reversed
instrument of a stationary tree and the tree itself the process may pass through a list of
channels, each a step of the process tree whose outcome is not read. The histories of the
resulting tree that encode a pair of histories of the original tree carry all of its
weight, and the kernel of those weights is the kernel of the effects with the composed
Heisenberg map of the list inserted. It depends on the list only through its state action,
so one channel with the same action gives the same kernel, and a list of slices of reset
and block dephasing gives the schedule kernel. A list run in reverse order and then in
order gives a positive semidefinite kernel when each step is symmetric for the form of the
state, whether or not the steps commute. When each step leaves the state unchanged, the
same holds with the reversals of the steps, in the opposite order, as the first half. -/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace SKEFTHawking.FiniteStrategyReflection
open FinitePositiveKernel FiniteKMSGeometry FiniteDephasingSchedule
open QuantumNetwork QuantumNetwork.FiniteInterventionProcess GibbsBlockRelaxation
open QuantumNetwork.FiniteAdaptiveKrausRealization
open FiniteReflectedProcess (joint_posSemidef weight_eq_trace krausMap_timeKraus)
open FinitePositiveKernel.GibbsObservable (Channel.heisenberg)
open FinitePositiveKernel.GibbsObservable.Channel (heisenbergLinear)
open QuantumNetwork.FiniteAdaptiveProcessRobustness (heisenberg_trace)

variable {n : Type*} [Fintype n] [DecidableEq n] {o k : ℕ}

/-- An unread step of the gap: a channel on the system, given by Kraus operators. -/
structure Unread (n : Type*) [Fintype n] [DecidableEq n] where
  /-- The number of Kraus operators. -/
  arity : ℕ
  /-- The Kraus operators. -/
  kraus : Fin arity → Matrix n n ℂ
  /-- The Kraus operators are normalized. -/
  isChannel : IsKrausChannel kraus

section Action

/-- The state action of a list of unread steps. The first entry acts first. -/
def gapState : List (Unread n) → Matrix n n ℂ → Matrix n n ℂ
  | [], X => X
  | G :: Gs, X => gapState Gs (krausMap G.kraus X)

/-- The action of a list of unread steps on observables. The Heisenberg map of the first
entry is applied last. -/
def gapHeisenberg : List (Unread n) → Module.End ℂ (Matrix n n ℂ)
  | [] => 1
  | G :: Gs => heisenbergLinear G.kraus * gapHeisenberg Gs

/-- No unread step leaves the state unchanged. -/
theorem gapState_nil (X : Matrix n n ℂ) : gapState ([] : List (Unread n)) X = X := rfl

/-- The first unread step acts first on the state. -/
theorem gapState_cons (G : Unread n) (Gs : List (Unread n)) (X : Matrix n n ℂ) :
    gapState (G :: Gs) X = gapState Gs (krausMap G.kraus X) := rfl

/-- No unread step leaves the observable unchanged. -/
theorem gapHeisenberg_nil : gapHeisenberg ([] : List (Unread n)) = 1 := rfl

/-- The Heisenberg map of the first unread step is applied last. -/
theorem gapHeisenberg_cons (G : Unread n) (Gs : List (Unread n)) (A : Matrix n n ℂ) :
    gapHeisenberg (G :: Gs) A = Channel.heisenberg G.kraus (gapHeisenberg Gs A) := rfl

/-- The state action of a concatenation applies the first list first. -/
theorem gapState_append (Gs Hs : List (Unread n)) (X : Matrix n n ℂ) :
    gapState (Gs ++ Hs) X = gapState Hs (gapState Gs X) := by
  induction Gs generalizing X with
  | nil => rfl
  | cons G Gs ih => exact ih _

/-- The action on observables of a concatenation is the product of the actions. -/
theorem gapHeisenberg_append (Gs Hs : List (Unread n)) :
    gapHeisenberg (Gs ++ Hs) = gapHeisenberg Gs * gapHeisenberg Hs := by
  induction Gs with
  | nil => exact (one_mul _).symm
  | cons G Gs ih =>
    change heisenbergLinear G.kraus * gapHeisenberg (Gs ++ Hs) = _
    rw [ih, ← mul_assoc]
    rfl

/-- The action on observables is dual to the state action for the trace pairing. -/
theorem trace_gapHeisenberg_mul (Gs : List (Unread n)) (A X : Matrix n n ℂ) :
    (gapHeisenberg Gs A * X).trace = (A * gapState Gs X).trace := by
  induction Gs generalizing X with
  | nil => rfl
  | cons G Gs ih => rw [gapHeisenberg_cons, heisenberg_trace, ih, gapState_cons]

/-- The state action of unread steps preserves the trace. -/
theorem trace_gapState (Gs : List (Unread n)) (X : Matrix n n ℂ) :
    (gapState Gs X).trace = X.trace := by
  induction Gs generalizing X with
  | nil => rfl
  | cons G Gs ih => rw [gapState_cons, ih, trace_krausMap G.isChannel]

/-- The action of unread steps on observables fixes the identity. -/
theorem gapHeisenberg_one (Gs : List (Unread n)) : gapHeisenberg Gs 1 = 1 := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun X => ?_
  rw [trace_gapHeisenberg_mul, Matrix.one_mul, Matrix.one_mul, trace_gapState]

/-- The state action of unread steps preserves positive semidefinite matrices. -/
theorem gapState_posSemidef (Gs : List (Unread n)) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (gapState Gs X).PosSemidef := by
  induction Gs generalizing X with
  | nil => exact hX
  | cons G Gs ih => exact ih (krausMap_posSemidef G.kraus hX)

/-- Two unread steps as one: the products of their Kraus operators, the first step acting
first. -/
def Unread.comp (G H : Unread n) : Unread n :=
  ⟨_, composeKraus H.kraus G.kraus, isKrausChannel_composeKraus H.isChannel G.isChannel⟩

/-- The Kraus map of two unread steps as one is the composition of their Kraus maps. -/
theorem Unread.krausMap_comp (G H : Unread n) (X : Matrix n n ℂ) :
    krausMap (G.comp H).kraus X = krausMap H.kraus (krausMap G.kraus X) :=
  krausMap_composeKraus H.kraus G.kraus X

/-- The unread step that does nothing. -/
def Unread.id : Unread n := ⟨1, fun _ => 1, by simp [IsKrausChannel]⟩

/-- A list of unread steps as one unread step. -/
def Unread.ofList : List (Unread n) → Unread n
  | [] => Unread.id
  | G :: Gs => G.comp (Unread.ofList Gs)

/-- The Kraus map of a list of unread steps as one step is the state action of the list. -/
theorem Unread.krausMap_ofList (Gs : List (Unread n)) (X : Matrix n n ℂ) :
    krausMap (Unread.ofList Gs).kraus X = gapState Gs X := by
  induction Gs generalizing X with
  | nil =>
    change ∑ _ : Fin 1, (1 : Matrix n n ℂ) * X * (1 : Matrix n n ℂ)ᴴ = X
    simp
  | cons G Gs ih => rw [Unread.ofList, Unread.krausMap_comp, ih, gapState_cons]

/-- The Heisenberg map of a list of unread steps as one step is the action of the list on
observables. -/
theorem Unread.heisenbergLinear_ofList (Gs : List (Unread n)) :
    heisenbergLinear (Unread.ofList Gs).kraus = gapHeisenberg Gs := by
  refine LinearMap.ext fun A => heisenberg_eq_of_dual _ fun X => ?_
  rw [Unread.krausMap_ofList, trace_gapHeisenberg_mul]

/-- The action of a list of unread steps on observables is the product of the Heisenberg
maps in the order of the list. -/
theorem gapHeisenberg_eq_prod (Gs : List (Unread n)) :
    gapHeisenberg Gs = (Gs.map fun G => heisenbergLinear G.kraus).prod := by
  induction Gs with
  | nil => rfl
  | cons G Gs ih => rw [List.map_cons, List.prod_cons, ← ih]; rfl

/-- Repeating one unread step `m` times gives the `m`-th power of its Heisenberg map. -/
theorem gapHeisenberg_replicate (G : Unread n) (m : ℕ) :
    gapHeisenberg (List.replicate m G) = heisenbergLinear G.kraus ^ m := by
  rw [gapHeisenberg_eq_prod, List.map_replicate, List.prod_replicate]

/-- When the Heisenberg map of every unread step is symmetric for the form of a state, the
form adjoint of the action of the list is the action of the reversed list. -/
theorem form_gapHeisenberg_reverse (S : Root n) (Gs : List (Unread n))
    (hs : ∀ G ∈ Gs, ∀ A B, S.form (Channel.heisenberg G.kraus A) B =
      S.form A (Channel.heisenberg G.kraus B)) (A B : Matrix n n ℂ) :
    S.form (gapHeisenberg Gs.reverse A) B = S.form A (gapHeisenberg Gs B) := by
  induction Gs generalizing A B with
  | nil => rfl
  | cons G Gs ih =>
    rw [List.reverse_cons, gapHeisenberg_append]
    change S.form (gapHeisenberg Gs.reverse (Channel.heisenberg G.kraus A)) B = _
    rw [ih (fun H hH => hs H (List.mem_cons_of_mem _ hH)), hs G List.mem_cons_self,
      gapHeisenberg_cons]

/-- The reversal at the state of an unread step that leaves the state unchanged. -/
def Unread.reverse (S : Root n) (G : Unread n) (hG : krausMap G.kraus S.rho = S.rho) : Unread n :=
  ⟨_, fun z => S.reverse (G.kraus z), (S.isKrausChannel_reverse_iff G.kraus).mpr hG⟩

/-- The reversed steps of a list in the opposite order. -/
def reverseGap (S : Root n) : (Gs : List (Unread n)) → (∀ G ∈ Gs, krausMap G.kraus S.rho = S.rho) →
    List (Unread n)
  | [], _ => []
  | G :: Gs, h => reverseGap S Gs (fun K hK => h K (List.mem_cons_of_mem _ hK)) ++
      [Unread.reverse S G (h G List.mem_cons_self)]

/-- The form adjoint of the action of a list of channels that leave the state unchanged is
the action of the reversed list. -/
theorem form_gapHeisenberg_reverseGap (S : Root n) (Gs : List (Unread n))
    (hG : ∀ G ∈ Gs, krausMap G.kraus S.rho = S.rho)
    (A B : Matrix n n ℂ) :
    S.form (gapHeisenberg (reverseGap S Gs hG) A) B = S.form A (gapHeisenberg Gs B) := by
  induction Gs generalizing A B with
  | nil => rfl
  | cons G Gs ih =>
    rw [reverseGap, gapHeisenberg_append]
    change S.form (gapHeisenberg (reverseGap S Gs _)
      (Channel.heisenberg (fun z => S.reverse (G.kraus z)) A)) B = _
    rw [ih, S.form_heisenberg_reverse, gapHeisenberg_cons]

/-- An instrument whose outcome is not read, as an unread step. -/
def Unread.ofInstrument {q : ℕ} (I : FiniteInstrument n q) : Unread n where
  arity := _
  kraus := (I.relabel fun _ => (0 : Fin 1)).operators 0
  isChannel := by
    simpa [IsKrausChannel] using (I.relabel fun _ => (0 : Fin 1)).normalized

/-- The Kraus map of an instrument whose outcome is not read is the sum of its branches. -/
theorem Unread.krausMap_ofInstrument {q : ℕ} (I : FiniteInstrument n q) (X : Matrix n n ℂ) :
    krausMap (Unread.ofInstrument I).kraus X = ∑ a, I.branch a X := by
  refine (I.relabel_branch (fun _ => (0 : Fin 1)) 0 X).trans ?_
  simp

/-- The Heisenberg map of an instrument whose outcome is not read is the sum of the
Heisenberg maps of its outcomes. -/
theorem Unread.heisenberg_ofInstrument {q : ℕ} (I : FiniteInstrument n q)
    (A : Matrix n n ℂ) : Channel.heisenberg (Unread.ofInstrument I).kraus A =
      ∑ a, Channel.heisenberg (I.operators a) A := by
  refine heisenberg_eq_of_dual _ fun X => ?_
  rw [Unread.krausMap_ofInstrument, Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_mul,
    Matrix.trace_sum]
  exact Finset.sum_congr rfl fun a _ => (heisenberg_trace (I.operators a) A X).symm

end Action

section Continuation
variable (T : Tree n Unit o k) (ho : 0 < o)

/-- The unread steps, each read out with the single gap label, followed by the tree. -/
def continuation : (Gs : List (Unread n)) → Tree n Unit (pairedArity o k) (k + Gs.length)
  | [] => recodeTree (originalLabel o k) ⟨0, ho⟩ T
  | G :: Gs => .node (gapStep o k G.kraus G.isChannel) fun _ => continuation Gs

/-- The history of the continuation that records the gap label at every unread step and
then the history `v` of the tree. -/
def suffixHistory : (Gs : List (Unread n)) → History o k →
    History (pairedArity o k) (k + Gs.length)
  | [], v => recodeHistory (originalLabel o k) v
  | _ :: Gs, v => (gapLabel o k 0, suffixHistory Gs v)

/-- Different histories of the tree give different histories of the continuation. -/
theorem suffixHistory_injective (Gs : List (Unread n)) :
    Function.Injective (suffixHistory (o := o) (k := k) Gs) := by
  induction Gs with
  | nil => exact recodeHistory_injective (originalLabel o k) k
  | cons G Gs ih => exact fun v w he => ih (Prod.mk.inj he).2

/-- The continuation on the history of a tree history: the state action of the unread steps
and then the state map of the history. -/
theorem continuation_run (Gs : List (Unread n)) (v : History o k) (X : Matrix n n ℂ) :
    unJoint (run n Unit _ (continuation T ho Gs) (suffixHistory Gs v) (joint X)) =
      branch T v (gapState Gs X) := by
  induction Gs generalizing X with
  | nil =>
    change unJoint (run n Unit _ (recodeTree (originalLabel o k) ⟨0, ho⟩ T)
      (recodeHistory (originalLabel o k) v) (joint X)) = _
    rw [recode_run]
    rfl
  | cons G Gs ih =>
    change unJoint (run n Unit _ (continuation T ho Gs) (suffixHistory Gs v)
      ((gapStep o k G.kraus G.isChannel).branch n Unit _ (gapLabel o k 0) (joint X))) = _
    rw [gapStep_branch]
    exact ih _

/-- A history of the continuation that does not record a history of the tree after the gap
labels has zero output. -/
theorem continuation_invalid (Gs : List (Unread n))
    (h : History (pairedArity o k) (k + Gs.length))
    (hh : h ∉ Set.range (suffixHistory (o := o) (k := k) Gs))
    (X : Matrix (n × Unit) (n × Unit) ℂ) :
    run n Unit _ (continuation T ho Gs) h X = 0 := by
  induction Gs generalizing X with
  | nil => exact recode_invalid_zero _ _ _ _ hh _
  | cons G Gs ih =>
    rcases h with ⟨b, h⟩
    change run n Unit _ (continuation T ho Gs) h
      ((gapStep o k G.kraus G.isChannel).branch n Unit _ b X) = 0
    by_cases hb : b = gapLabel o k 0
    · subst b
      exact ih h (fun ⟨v, hv⟩ => hh ⟨v, congrArg (Prod.mk (gapLabel o k 0)) hv⟩) _
    · rw [gapStep_invalid o k G.kraus G.isChannel b hb, run_zero]

end Continuation

section Appended
variable (S : Root n) (T : Tree n Unit o k) (ho : 0 < o) (hT : Stationary S T)
variable (Gs : List (Unread n))

/-- The reflected process of a stationary tree with a list of unread steps in the gap: the
reversed instrument of the whole tree, the unread steps in order, and then the tree itself
with its feedback. -/
def appendedTree : Tree n Unit (pairedArity o k) (k + Gs.length + 1) :=
  .node (recodeStep (localStep n Unit _ (reverseInstrument S T hT)) (reverseLabel o k))
    fun _ => continuation T ho Gs

/-- The history of the reflected process that records the reversed history `u`, the gap
label at every unread step and the history `v` of the tree. -/
def appendedHistory (u v : History o k) : History (pairedArity o k) (k + Gs.length + 1) :=
  (reverseLabel o k ((historyEquiv o k).symm u), suffixHistory Gs v)

/-- Different pairs of histories give different histories of the reflected process. -/
theorem appendedHistory_injective : Function.Injective
    (fun uv : History o k × History o k => appendedHistory Gs uv.1 uv.2) := by
  intro ⟨u, v⟩ ⟨u', v'⟩ he
  have h := Prod.mk.inj he
  apply Prod.ext
  · exact (historyEquiv o k).symm.injective ((reverseLabel o k).injective h.1)
  · exact suffixHistory_injective Gs h.2

/-- The reflected process on a pair of histories: the reversed branch of the first, the
state action of the unread steps, and the state map of the second. -/
theorem appended_run (u v : History o k) (X : Matrix n n ℂ) :
    unJoint (run n Unit _ (appendedTree S T ho hT Gs) (appendedHistory Gs u v) (joint X)) =
      branch T v (gapState Gs (reverseBranch S T u X)) := by
  change unJoint (run n Unit _ (continuation T ho Gs) (suffixHistory Gs v)
    ((recodeStep (localStep n Unit _ (reverseInstrument S T hT)) (reverseLabel o k)).branch
      n Unit _ (reverseLabel o k ((historyEquiv o k).symm u)) (joint X))) = _
  rw [recodeStep_branch, localStep_joint, reverseInstrument_branch, Equiv.apply_symm_apply,
    continuation_run]

/-- A history of the reflected process that does not encode a pair of histories of the
tree has zero output. -/
theorem appended_invalid_zero (h : History (pairedArity o k) (k + Gs.length + 1))
    (hh : h ∉ Set.range (fun uv : History o k × History o k => appendedHistory Gs uv.1 uv.2))
    (X : Matrix (n × Unit) (n × Unit) ℂ) :
    run n Unit _ (appendedTree S T ho hT Gs) h X = 0 := by
  rcases h with ⟨a, h⟩
  change run n Unit _ (continuation T ho Gs) h
    ((recodeStep (localStep n Unit _ (reverseInstrument S T hT)) (reverseLabel o k)).branch
      n Unit _ a X) = 0
  by_cases ha : a ∈ Set.range (reverseLabel o k)
  · obtain ⟨a, rfl⟩ := ha
    refine continuation_invalid T ho Gs h (fun ⟨v, hv⟩ => hh ⟨(historyEquiv o k a, v), ?_⟩) _
    exact Prod.ext (congrArg (reverseLabel o k) ((historyEquiv o k).symm_apply_apply a)) hv
  · rw [recodeStep_invalid _ _ a ha, run_zero]

/-- The histories that encode a pair exhaust the reflected process. -/
theorem appended_encoded_sum (X : Matrix (n × Unit) (n × Unit) ℂ) :
    ∑ uv : History o k × History o k,
        run n Unit _ (appendedTree S T ho hT Gs) (appendedHistory Gs uv.1 uv.2) X =
      ∑ h, run n Unit _ (appendedTree S T ho hT Gs) h X :=
  Fintype.sum_of_injective _ (appendedHistory_injective Gs) _ _
    (fun h hh => appended_invalid_zero S T ho hT Gs h hh X) fun _ => rfl

/-- The kernel of chronological weights of the reflected process with a list of unread
steps in the gap, run from the state. The row is the reversed history and the column the
history of the tree. -/
def appendedKernel : Matrix (History o k) (History o k) ℂ :=
  Matrix.of fun u v =>
    ((weight n Unit _ (appendedTree S T ho hT Gs) (appendedHistory Gs u v)
      (joint S.rho) : ℝ) : ℂ)

/-- An entry of the kernel is the pairing of the effect of the second history with the
state action of the unread steps on the weighted effect of the first. -/
theorem appendedKernel_eq_trace (u v : History o k) :
    appendedKernel S T ho hT Gs u v =
      (effect T v * gapState Gs (S.Gamma (effect T u))).trace := by
  change ((weight n Unit _ (appendedTree S T ho hT Gs) (appendedHistory Gs u v)
    (joint S.rho) : ℝ) : ℂ) = _
  rw [weight_eq_trace _ _ (joint_posSemidef S.rho_posDef.posSemidef), ← unJoint_trace,
    appended_run, reverseBranch_rho, trace_branch]

/-- The entries of the kernel are nonnegative. -/
theorem appendedKernel_nonneg (u v : History o k) : 0 ≤ appendedKernel S T ho hT Gs u v :=
  Complex.zero_le_real.mpr (weight_nonneg n Unit _ _ _
    (joint_posSemidef S.rho_posDef.posSemidef))

/-- The entries of the kernel sum to one. -/
theorem appendedKernel_sum : ∑ u, ∑ v, appendedKernel S T ho hT Gs u v = 1 := by
  have e : ∀ u v, appendedKernel S T ho hT Gs u v =
      (run n Unit _ (appendedTree S T ho hT Gs) (appendedHistory Gs u v)
        (joint S.rho)).trace :=
    fun u v => weight_eq_trace _ _ (joint_posSemidef S.rho_posDef.posSemidef)
  simp only [e]
  have he := congrArg Matrix.trace (appended_encoded_sum S T ho hT Gs (joint S.rho))
  rw [Matrix.trace_sum, Matrix.trace_sum, Fintype.sum_prod_type] at he
  rw [he, FiniteInterventionProcess.sum_trace, joint_trace, S.rho_trace]

/-- An entry of the kernel is the form of the effect of the reversed history (row) with
the action of the unread steps on the effect of the history of the tree (column). -/
theorem appendedKernel_apply (u v : History o k) :
    appendedKernel S T ho hT Gs u v = S.form (effect T u) (gapHeisenberg Gs (effect T v)) := by
  rw [appendedKernel_eq_trace, ← trace_gapHeisenberg_mul, S.form_eq_trace_Gamma,
    (effect_isHermitian T u).eq]

/-- The kernel of chronological weights is the kernel of the effects of the complete
histories with the action of the unread steps on observables inserted. -/
theorem appendedKernel_eq_insertedKernel :
    appendedKernel S T ho hT Gs = S.insertedKernel (effect T) (gapHeisenberg Gs) := by
  ext u v
  exact appendedKernel_apply S T ho hT Gs u v

/-- With no unread step the kernel is the form kernel of the effects. -/
theorem appendedKernel_nil :
    appendedKernel S T ho hT [] = S.formKernel (effect T) := by
  ext u v
  exact appendedKernel_apply S T ho hT [] u v

/-- With one unread step the reflected process is the reflected process with that channel
in the gap. -/
theorem appendedTree_singleton (G : Unread n) :
    appendedTree S T ho hT [G] = pairedTree S T ho hT G.kraus G.isChannel := rfl

/-- With one unread step the kernel is the kernel of the reflected process with that
channel in the gap. -/
theorem appendedKernel_singleton (G : Unread n) :
    appendedKernel S T ho hT [G] = kernel S T ho hT G.kraus G.isChannel := by
  rw [appendedKernel_eq_insertedKernel, kernel_eq_insertedKernel]
  rfl

/-- A single channel in the gap that acts on states as the list of unread steps gives the
same kernel as the list. -/
theorem kernel_eq_appendedKernel {m : ℕ} (G : Fin m → Matrix n n ℂ) (hG : IsKrausChannel G)
    (h : ∀ X, krausMap G X = gapState Gs X) :
    kernel S T ho hT G hG = appendedKernel S T ho hT Gs := by
  rw [appendedKernel_eq_insertedKernel]
  exact kernel_eq_insertedKernel_of_dual S T ho hT G hG fun A X => by
    rw [h, trace_gapHeisenberg_mul]

/-- Reading the unread steps as one step does not change the kernel: the kernel of a list
is the kernel of the reflected process with the list as one channel in the gap. -/
theorem appendedKernel_eq_kernel_ofList :
    appendedKernel S T ho hT Gs =
      kernel S T ho hT (Unread.ofList Gs).kraus (Unread.ofList Gs).isChannel :=
  (kernel_eq_appendedKernel S T ho hT Gs _ _ (Unread.krausMap_ofList Gs)).symm

/-- Two lists of unread steps with the same state action give the same kernel. -/
theorem appendedKernel_congr (Hs : List (Unread n)) (h : ∀ X, gapState Gs X = gapState Hs X) :
    appendedKernel S T ho hT Gs = appendedKernel S T ho hT Hs := by
  ext u v
  rw [appendedKernel_eq_trace, appendedKernel_eq_trace, h]

/-- Summing the kernel over the histories of the tree leaves the weight of the reversed
history in the state. -/
theorem appendedKernel_sum_right (u : History o k) :
    ∑ v, appendedKernel S T ho hT Gs u v = (S.rho * effect T u).trace := by
  simp only [appendedKernel_eq_trace, ← Matrix.trace_sum, ← Matrix.sum_mul]
  rw [sum_effect, Matrix.one_mul, trace_gapState, S.trace_Gamma]

/-- Summing the kernel over the reversed histories leaves the weight of the history of the
tree in the state after the unread steps. -/
theorem appendedKernel_sum_left (v : History o k) :
    ∑ u, appendedKernel S T ho hT Gs u v = (gapState Gs S.rho * effect T v).trace := by
  have hs : ∑ u, S.form (effect T u) (gapHeisenberg Gs (effect T v)) =
      S.form (∑ u, effect T u) (gapHeisenberg Gs (effect T v)) := by
    simp only [Root.form, Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.trace_sum]
  simp only [appendedKernel_apply]
  rw [hs, sum_effect, S.form_one_left, Matrix.trace_mul_comm, trace_gapHeisenberg_mul,
    Matrix.trace_mul_comm]

/-- When the unread steps leave the state unchanged, summing the kernel over the reversed
histories leaves the weight of the history of the tree in the state. -/
theorem appendedKernel_sum_left_of_fixed (hρ : gapState Gs S.rho = S.rho) (v : History o k) :
    ∑ u, appendedKernel S T ho hT Gs u v = (S.rho * effect T v).trace := by
  rw [appendedKernel_sum_left, hρ]

/-- The kernel of a concatenation of unread steps has both actions on observables
inserted, the action of the first list applied last. -/
theorem appendedKernel_append (Hs : List (Unread n)) (u v : History o k) :
    appendedKernel S T ho hT (Gs ++ Hs) u v =
      S.form (effect T u) (gapHeisenberg Gs (gapHeisenberg Hs (effect T v))) := by
  rw [appendedKernel_apply, gapHeisenberg_append]
  rfl

/-- The kernel is symmetric when the action of the unread steps on observables is symmetric
for the form of the state. -/
theorem appendedKernel_symm
    (hsymm : ∀ A B, S.form (gapHeisenberg Gs A) B = S.form A (gapHeisenberg Gs B))
    (u v : History o k) :
    appendedKernel S T ho hT Gs u v = appendedKernel S T ho hT Gs v u := by
  rw [appendedKernel_apply S T ho hT Gs u v, ← hsymm, ← S.form_conj_symm,
    ← appendedKernel_apply S T ho hT Gs v u]
  exact Complex.conj_ofReal _

/-- The kernel is Hermitian when the action of the unread steps on observables is symmetric
for the form of the state. -/
theorem appendedKernel_isHermitian
    (hsymm : ∀ A B, S.form (gapHeisenberg Gs A) B = S.form A (gapHeisenberg Gs B)) :
    (appendedKernel S T ho hT Gs).IsHermitian :=
  Matrix.IsHermitian.ext fun u v => by
    rw [appendedKernel_symm S T ho hT Gs hsymm v u]
    exact Complex.conj_ofReal _

/-- The kernel is positive semidefinite when the action of the unread steps on observables
is the square of a map that is symmetric for the form of the state. -/
theorem appendedKernel_posSemidef {ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hψ : ∀ A B, S.form (ψ A) B = S.form A (ψ B))
    (hc : ∀ A, gapHeisenberg Gs A = ψ (ψ A)) :
    (appendedKernel S T ho hT Gs).PosSemidef := by
  rw [appendedKernel_eq_kernel_ofList]
  refine kernel_posSemidef S T ho hT _ _ hψ fun A => ?_
  rw [← hc, ← Unread.heisenbergLinear_ofList]
  rfl

/-- When the action of `Hs` is the form adjoint of the action of `Gs`, a gap that runs `Hs`
and then `Gs` has as kernel the form kernel of the effects under the action of `Gs`. -/
theorem appendedKernel_append_of_adjoint (Hs : List (Unread n))
    (h : ∀ A B, S.form (gapHeisenberg Hs A) B = S.form A (gapHeisenberg Gs B)) :
    appendedKernel S T ho hT (Hs ++ Gs) =
      S.formKernel fun v => gapHeisenberg Gs (effect T v) := by
  ext u v
  have adj : S.form (effect T u) (gapHeisenberg Hs (gapHeisenberg Gs (effect T v))) =
      S.form (gapHeisenberg Gs (effect T u)) (gapHeisenberg Gs (effect T v)) := by
    rw [← S.form_conj_symm, h, S.form_conj_symm]
  rw [appendedKernel_append, adj]
  rfl

/-- A gap that runs a list of unread steps in reverse order and then in order, each step
symmetric for the form, has as kernel the form kernel of the effects under the action of
the list. -/
theorem appendedKernel_reverse_append
    (hs : ∀ G ∈ Gs, ∀ A B, S.form (Channel.heisenberg G.kraus A) B =
      S.form A (Channel.heisenberg G.kraus B)) :
    appendedKernel S T ho hT (Gs.reverse ++ Gs) =
      S.formKernel fun h => gapHeisenberg Gs (effect T h) :=
  appendedKernel_append_of_adjoint S T ho hT Gs _ (form_gapHeisenberg_reverse S Gs hs)

/-- A gap that runs a list of unread steps in reverse order and then in order, each step
symmetric for the form, has a positive semidefinite kernel. The steps need not commute. -/
theorem appendedKernel_reverse_append_posSemidef
    (hs : ∀ G ∈ Gs, ∀ A B, S.form (Channel.heisenberg G.kraus A) B =
      S.form A (Channel.heisenberg G.kraus B)) :
    (appendedKernel S T ho hT (Gs.reverse ++ Gs)).PosSemidef := by
  rw [appendedKernel_reverse_append S T ho hT Gs hs]
  exact S.formKernel_posSemidef _

/-- Any list of channels that leave the state unchanged, preceded by its reversal, gives a
positive semidefinite kernel. -/
theorem appendedKernel_reverseGap_append_posSemidef
    (hG : ∀ G ∈ Gs, krausMap G.kraus S.rho = S.rho) :
    (appendedKernel S T ho hT (reverseGap S Gs hG ++ Gs)).PosSemidef := by
  rw [appendedKernel_append_of_adjoint S T ho hT Gs _ (form_gapHeisenberg_reverseGap S Gs hG)]
  exact S.formKernel_posSemidef _

/-- An unread step that fixes the effects after the later steps of the gap can be left out
without changing the kernel. In particular an instrument whose outcome is not read can be
left out when its summed Heisenberg map fixes those effects. -/
theorem appendedKernel_eq_of_fixed (G : Unread n) (Hs : List (Unread n))
    (h : ∀ v, Channel.heisenberg G.kraus (gapHeisenberg Hs (effect T v)) =
      gapHeisenberg Hs (effect T v)) :
    appendedKernel S T ho hT (Gs ++ G :: Hs) = appendedKernel S T ho hT (Gs ++ Hs) := by
  ext u v
  rw [appendedKernel_append, appendedKernel_append, gapHeisenberg_cons, h]

end Appended

section Slices
variable {κ : Type*} [Fintype κ] (ell : κ → n → ℝ) (w : n → ℝ) (hw : ∀ i, 0 < w i)
variable (hsum : ∑ i, w i = 1)

/-- A slice of reset and block dephasing as an unread step. -/
def sliceUnread (c : Slice) : Unread n :=
  ⟨_, timeKraus ell w c.gamma c.eta c.duration,
    time_normalized ell w (fun i => (hw i).le) hsum _ _ _
      c.gamma_nonneg c.eta_nonneg c.duration_nonneg⟩

/-- The state action of the unread steps of a schedule is the state action of the
schedule. -/
theorem gapState_sliceUnread (s : Schedule) (X : Matrix n n ℂ) :
    gapState (s.map (sliceUnread ell w hw hsum)) X =
      scheduleState (diagonalBlockDephasing ell w hw hsum) s X := by
  induction s generalizing X with
  | nil => exact (scheduleState_nil _ X).symm
  | cons c s ih =>
    change gapState (s.map (sliceUnread ell w hw hsum))
      (krausMap (timeKraus ell w c.gamma c.eta c.duration) X) = _
    rw [ih, krausMap_timeKraus ell w hw hsum, ← scheduleState_append]
    rfl

/-- The action of the unread steps of a schedule on observables is the action of the
schedule on observables. -/
theorem gapHeisenberg_sliceUnread (s : Schedule) :
    gapHeisenberg (s.map (sliceUnread ell w hw hsum)) =
      observable (diagonalBlockDephasing ell w hw hsum) s := by
  refine LinearMap.ext fun A => Matrix.ext_iff_trace_mul_right.mpr fun X => ?_
  rw [trace_gapHeisenberg_mul, gapState_sliceUnread]
  exact (schedulePair _ s).dual A X

variable (T : Tree n Unit o k) (ho : 0 < o) (hT : Stationary (Root.ofWeights w hw hsum) T)

/-- The kernel of the reflected strategy with the slices of a schedule as separate unread
steps in the gap is the schedule kernel of the effects of the complete histories. -/
theorem appendedKernel_sliceUnread (s : Schedule) :
    appendedKernel (Root.ofWeights w hw hsum) T ho hT (s.map (sliceUnread ell w hw hsum)) =
      FiniteDephasingSchedule.kernel (diagonalBlockDephasing ell w hw hsum)
        (effect T) s := by
  rw [← sliceKernel_mergedSlice ell w hw hsum T ho hT s]
  exact (kernel_eq_appendedKernel _ T ho hT _ _ _ fun X => by
    rw [krausMap_timeKraus ell w hw hsum, scheduleState_mergedSlice,
      gapState_sliceUnread]).symm

/-- The kernel of the reflected strategy with the slices of a schedule as separate unread
steps is positive semidefinite. -/
theorem appendedKernel_sliceUnread_posSemidef (s : Schedule) :
    (appendedKernel (Root.ofWeights w hw hsum) T ho hT
      (s.map (sliceUnread ell w hw hsum))).PosSemidef := by
  rw [appendedKernel_sliceUnread]
  exact FiniteDephasingSchedule.kernel_posSemidef _ _ _

/-- Splitting a slice in the gap into unread steps does not change the kernel: the slices
of a schedule as separate steps give the kernel of its merged slice. -/
theorem appendedKernel_sliceUnread_eq_sliceKernel (s : Schedule) :
    appendedKernel (Root.ofWeights w hw hsum) T ho hT (s.map (sliceUnread ell w hw hsum)) =
      sliceKernel ell w hw hsum T ho hT (mergedSlice s) := by
  rw [appendedKernel_sliceUnread, sliceKernel_mergedSlice]

end Slices

end SKEFTHawking.FiniteStrategyReflection
