import SKEFTHawking.FiniteKMSReversal

/-! Reflection of a whole adaptive strategy at a faithful state. An adaptive tree on the
system has, for every complete history, a state map, a Heisenberg map and an effect. The
strategy is stationary when the state maps of all histories together leave the state
unchanged; this is a condition on the whole tree, feedback included. The reversed branch of
a history is the weighted Heisenberg map `Γ ∘ dual ∘ Γ⁻¹`, defined without stationarity.
The reversed branches are the branches of one instrument with an outcome for every complete
history, and that instrument exists exactly when the strategy is stationary.

The reflected process runs the reversed instrument, then a channel in the gap, then the
original tree with its feedback, as one tree of uniform arity. Histories outside the
encoding of a pair of complete histories have zero output. The kernel of chronological
weights of that process, run from the state, is the form of the two effects with the
Heisenberg map of the gap inserted, for every channel in the gap; the row is the reversed
history and the column the history of the tree. Its entries are nonnegative and sum to
one. Each row sums to the weight of its history in the state, and each column does when
the gap leaves the state unchanged. The kernel is symmetric when the Heisenberg map of the
gap is symmetric for the form. When that map is the square of a map that is symmetric for
the form, the kernel is the form kernel of the effects under the latter map, hence positive
semidefinite, and the space reconstructed from it has the dimension of the span of the
images of the effects under it. Recoding the outcomes of the tree into a larger alphabet
changes neither the effects of the encoded histories nor the span. -/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace SKEFTHawking.FiniteStrategyReflection
open FinitePositiveKernel FiniteKMSGeometry
open QuantumNetwork QuantumNetwork.FiniteInterventionProcess
open QuantumNetwork.FiniteAdaptiveKrausRealization
open FiniteReflectedProcess (joint_posSemidef krausMap_joint isKrausChannel_joint
  lift_branch_joint weight_eq_trace)
open FinitePositiveKernel.GibbsObservable (Channel.heisenberg)
open FinitePositiveKernel.GibbsObservable.Channel (heisenbergLinear)
open QuantumNetwork.FiniteAdaptiveProcessRobustness (heisenberg_trace)

variable {n : Type*} [Fintype n] [DecidableEq n] {o k : ℕ}

section Carrier

omit [Fintype n] [DecidableEq n] in
/-- The embedding of system matrices into the joint space with a trivial environment is
additive. -/
theorem joint_add (X Y : Matrix n n ℂ) : joint (X + Y) = joint X + joint Y :=
  Matrix.add_kronecker X Y 1

omit [Fintype n] [DecidableEq n] in
/-- The embedding of system matrices into the joint space with a trivial environment
commutes with scalars. -/
theorem joint_smul (c : ℂ) (X : Matrix n n ℂ) : joint (c • X) = c • joint X :=
  Matrix.smul_kronecker c X 1

end Carrier

section Leaves
variable (T : Tree n Unit o k)

/-- The state map of a complete history of a tree, on the system. -/
def branch (h : History o k) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := unJoint (run n Unit o T h (joint X))
  map_add' X Y := by rw [joint_add, run_add]; rfl
  map_smul' c X := by rw [joint_smul, run_smul]; rfl

/-- The Heisenberg map of a complete history of a tree, on the system. -/
def dual (h : History o k) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := unJoint (leafDual T h (joint Y))
  map_add' X Y := by
    rw [joint_add]
    simp only [leafDual, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    rfl
  map_smul' c X := by
    rw [joint_smul]
    simp only [leafDual, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
    rfl

/-- The effect of a complete history of a tree, on the system. -/
def effect (h : History o k) : Matrix n n ℂ := unJoint (leafEffect T h)

/-- The state branch of a history is the run of the tree along it, read on the system. -/
theorem branch_apply (h : History o k) (X : Matrix n n ℂ) :
    branch T h X = unJoint (run n Unit o T h (joint X)) := rfl

/-- The Heisenberg branch of a history is the dual of the leaf, read on the system. -/
theorem dual_apply (h : History o k) (Y : Matrix n n ℂ) :
    dual T h Y = unJoint (leafDual T h (joint Y)) := rfl

/-- The Heisenberg map of a history sends the identity to its effect. -/
theorem dual_one (h : History o k) : dual T h 1 = effect T h := by
  rw [dual_apply, joint_one]
  rfl

/-- The state map and the Heisenberg map of a history are trace dual. -/
theorem trace_mul_branch (h : History o k) (Y X : Matrix n n ℂ) :
    (Y * branch T h X).trace = (dual T h Y * X).trace := by
  have h1 : Y * branch T h X = unJoint (joint Y * run n Unit o T h (joint X)) := by
    rw [unJoint_mul, unJoint_joint]
    rfl
  have h2 : dual T h Y * X = unJoint (leafDual T h (joint Y) * joint X) := by
    rw [unJoint_mul, unJoint_joint]
    rfl
  rw [h1, h2, unJoint_trace, unJoint_trace, leaf_trace_duality]

/-- The weight of a history on an input is the pairing of its effect with the input. -/
theorem trace_branch (h : History o k) (X : Matrix n n ℂ) :
    (branch T h X).trace = (effect T h * X).trace := by
  have e := trace_mul_branch T h 1 X
  rwa [Matrix.one_mul, dual_one] at e

/-- The effects of all complete histories sum to the identity. -/
theorem sum_effect : ∑ h, effect T h = 1 := by
  simp only [effect]
  rw [← unJoint_sum, leafEffect_sum, unJoint_one]

/-- The effect of a history is positive semidefinite. -/
theorem effect_posSemidef (h : History o k) : (effect T h).PosSemidef := by
  rw [effect, system_leafEffect]
  exact Matrix.posSemidef_sum _ fun z _ => Matrix.posSemidef_conjTranspose_mul_self _

/-- The effect of a history is self-adjoint. -/
theorem effect_isHermitian (h : History o k) : (effect T h).IsHermitian :=
  (effect_posSemidef T h).isHermitian

/-- The Heisenberg map of a history commutes with the adjoint. -/
theorem dual_conjTranspose (h : History o k) (Y : Matrix n n ℂ) :
    (dual T h Y)ᴴ = dual T h Yᴴ := by
  rw [dual_apply, dual_apply, ← unJoint_adjoint, joint_adjoint]
  simp only [leafDual, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The state map of a history preserves positivity. -/
theorem branch_posSemidef (h : History o k) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (branch T h X).PosSemidef := by
  rw [branch_apply, system_run_eq_pathKraus]
  exact Matrix.posSemidef_sum _ fun z _ => hX.mul_mul_conjTranspose_same _

/-- The state maps of all complete histories together preserve the trace. -/
theorem sum_trace_branch (X : Matrix n n ℂ) : ∑ h, (branch T h X).trace = X.trace := by
  simp only [branch_apply, unJoint_trace]
  rw [FiniteInterventionProcess.sum_trace, joint_trace]

/-- A branch of the instrument of complete histories is the state map of its history:
`systemLeafInstrument_branch` stated through `branch`. -/
theorem systemLeafInstrument_branch_eq (a : Fin (Fintype.card (History o k)))
    (X : Matrix n n ℂ) :
    (systemLeafInstrument T).branch a X = branch T (historyEquiv o k a) X :=
  systemLeafInstrument_branch T a X

/-- The Heisenberg map of an outcome of the instrument of complete histories is the
Heisenberg map of its history. -/
theorem heisenberg_systemLeafInstrument (a : Fin (Fintype.card (History o k)))
    (Y : Matrix n n ℂ) :
    Channel.heisenberg ((systemLeafInstrument T).operators a) Y =
      dual T (historyEquiv o k a) Y := by
  rw [dual_apply, ← padded_heisenberg,
    ← (pathEquiv T).sum_comp fun z => (paddedKraus T (historyEquiv o k a) z)ᴴ * joint Y *
      paddedKraus T (historyEquiv o k a) z, unJoint_sum]
  simp only [unJoint_mul, unJoint_adjoint, unJoint_joint]
  rfl

end Leaves

section Node
variable (D : Step n Unit o) (F : Fin o → Tree n Unit o k)

/-- The state map of a history of a node is the state map of the continuation after the
branch of the first step. -/
theorem branch_node (a : Fin o) (h : History o k) (X : Matrix n n ℂ) :
    branch (.node D F) (a, h) X =
      branch (F a) h (unJoint (D.branch n Unit o a (joint X))) := by
  change unJoint (run n Unit o (F a) h (D.branch n Unit o a (joint X))) =
    unJoint (run n Unit o (F a) h (joint (unJoint (D.branch n Unit o a (joint X)))))
  rw [joint_unJoint]

end Node

section Stationary
variable (S : Root n)

/-- The state maps of all complete histories of the tree together leave the state
unchanged. -/
def Stationary (T : Tree n Unit o k) : Prop := ∑ h, branch T h S.rho = S.rho

/-- The tree without steps is stationary. -/
theorem stationary_done : Stationary S (Tree.done : Tree n Unit o 0) := by
  change ∑ _ : Unit, unJoint (joint S.rho) = S.rho
  rw [Fintype.sum_unique, unJoint_joint]

/-- A tree is stationary exactly when the continuations, each run on the unnormalized
state its outcome of the first step produces, together return the state. -/
theorem stationary_node_iff (D : Step n Unit o) (F : Fin o → Tree n Unit o k) :
    Stationary S (.node D F) ↔
      ∑ a, ∑ h, branch (F a) h (unJoint (D.branch n Unit o a (joint S.rho))) = S.rho := by
  change ∑ h : Fin o × History o k, branch (.node D F) h S.rho = S.rho ↔ _
  rw [Fintype.sum_prod_type]
  simp only [branch_node]

/-- A tree is stationary when its first step is and every continuation leaves unchanged,
in total, the unnormalized state it receives. -/
theorem stationary_node (D : Step n Unit o) (F : Fin o → Tree n Unit o k)
    (hD : ∑ a, unJoint (D.branch n Unit o a (joint S.rho)) = S.rho)
    (hF : ∀ a, ∑ h, branch (F a) h (unJoint (D.branch n Unit o a (joint S.rho))) =
      unJoint (D.branch n Unit o a (joint S.rho))) :
    Stationary S (.node D F) := by
  rw [stationary_node_iff]
  simp only [hF, hD]

/-- A tree whose continuation does not depend on the first outcome is stationary when its
first step and the continuation are. -/
theorem stationary_node_const (D : Step n Unit o) (T : Tree n Unit o k)
    (hD : ∑ a, unJoint (D.branch n Unit o a (joint S.rho)) = S.rho)
    (hT : Stationary S T) : Stationary S (.node D fun _ => T) := by
  change ∑ h : Fin o × History o k, branch (.node D fun _ => T) h S.rho = S.rho
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [branch_node, ← map_sum, hD]
  exact hT

variable (T : Tree n Unit o k)

/-- A tree is stationary exactly when the branches of its instrument of complete histories
together leave the state unchanged. -/
theorem stationary_iff :
    Stationary S T ↔ ∑ a, (systemLeafInstrument T).branch a S.rho = S.rho := by
  simp only [systemLeafInstrument_branch_eq]
  rw [(historyEquiv o k).sum_comp fun h => branch T h S.rho]
  rfl

/-- The reversed branch of a complete history: the weighted Heisenberg map of the history.
It is defined whether or not the tree is stationary. -/
def reverseBranch (h : History o k) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  S.Gamma ∘ₗ dual T h ∘ₗ S.GammaInv

/-- The reversed branch of a history: the Heisenberg branch between the inverse of the
state-side map and the state-side map. -/
theorem reverseBranch_apply (h : History o k) (X : Matrix n n ℂ) :
    reverseBranch S T h X = S.Gamma (dual T h (S.GammaInv X)) := rfl

/-- The reversed branch of a history on a weighted observable. -/
theorem reverseBranch_Gamma (h : History o k) (A : Matrix n n ℂ) :
    reverseBranch S T h (S.Gamma A) = S.Gamma (dual T h A) := by
  rw [reverseBranch_apply, S.GammaInv_Gamma]

/-- Run from the state, the reversed branch of a history is its weighted effect. -/
theorem reverseBranch_rho (h : History o k) :
    reverseBranch S T h S.rho = S.Gamma (effect T h) := by
  rw [← S.Gamma_one, reverseBranch_Gamma, dual_one]

/-- The reversed branches of all histories together leave the state unchanged, for every
tree. -/
theorem sum_reverseBranch_rho : ∑ h, reverseBranch S T h S.rho = S.rho := by
  simp only [reverseBranch_rho, ← map_sum]
  rw [sum_effect, S.Gamma_one]

/-- The reversed branch of a history preserves positivity, for every tree. -/
theorem reverseBranch_posSemidef (h : History o k) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (reverseBranch S T h X).PosSemidef := by
  have e := S.krausMap_reverse
    ((systemLeafInstrument T).operators ((historyEquiv o k).symm h)) X
  rw [heisenberg_systemLeafInstrument, Equiv.apply_symm_apply] at e
  rw [reverseBranch_apply, ← e]
  exact krausMap_posSemidef _ hX

/-- The trace of the reversed branches of all histories on an input is the pairing of the
input with the unweighted total output of the tree on the state. -/
theorem sum_trace_reverseBranch (X : Matrix n n ℂ) :
    ∑ h, (reverseBranch S T h X).trace =
      (S.GammaInv (∑ h, branch T h S.rho) * X).trace := by
  have e : ∀ h, (reverseBranch S T h X).trace = (branch T h S.rho * S.GammaInv X).trace := by
    intro h
    rw [reverseBranch_apply, S.trace_Gamma, Matrix.trace_mul_comm, ← trace_mul_branch,
      Matrix.trace_mul_comm]
  simp only [e, ← Matrix.trace_sum, ← Matrix.sum_mul]
  rw [S.GammaInv_apply, S.GammaInv_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- The reversed branches of all histories together preserve the trace exactly when the
tree is stationary. -/
theorem sum_trace_reverseBranch_eq_iff :
    (∀ X, ∑ h, (reverseBranch S T h X).trace = X.trace) ↔ Stationary S T := by
  constructor
  · intro h
    refine (S.GammaInv_eq_one_iff _).mp (Matrix.ext_iff_trace_mul_right.mpr fun X => ?_)
    rw [← sum_trace_reverseBranch, h, Matrix.one_mul]
  · intro h X
    rw [sum_trace_reverseBranch, show ∑ h, branch T h S.rho = S.rho from h, S.GammaInv_rho,
      Matrix.one_mul]

/-- The reversed operators of the instrument of complete histories are complete exactly
when the tree is stationary. -/
theorem reverse_normalized_iff :
    ∑ a, ∑ z, (S.reverse ((systemLeafInstrument T).operators a z))ᴴ *
        S.reverse ((systemLeafInstrument T).operators a z) = 1 ↔ Stationary S T := by
  rw [S.reverse_normalized_iff, stationary_iff]

/-- The reversed instrument of a stationary tree, with one outcome for every complete
history. -/
def reverseInstrument (hT : Stationary S T) :
    FiniteInstrument n (Fintype.card (History o k)) :=
  S.reverseInstrument (systemLeafInstrument T) ((stationary_iff S T).mp hT)

/-- A branch of the reversed instrument is the reversed branch of its history. -/
theorem reverseInstrument_branch (hT : Stationary S T)
    (a : Fin (Fintype.card (History o k))) (X : Matrix n n ℂ) :
    (reverseInstrument S T hT).branch a X = reverseBranch S T (historyEquiv o k a) X := by
  rw [reverseInstrument, S.reverseInstrument_branch, heisenberg_systemLeafInstrument]
  rfl

end Stationary

section Labels
variable (o k)

/-- The number of outcome labels of the reflected process: one for the gap, one for every
complete history of the tree, and the outcomes of the tree. -/
def pairedArity : ℕ := 1 + Fintype.card (History o k) + o

/-- The label of a reversed complete history. -/
def reverseLabel : Fin (Fintype.card (History o k)) ↪ Fin (pairedArity o k) where
  toFun a := ⟨1 + a.val, by have := a.isLt; unfold pairedArity; omega⟩
  inj' := by intro a b h; apply Fin.ext; have := congrArg Fin.val h; simp only at this; omega

/-- The label of an outcome of the tree. -/
def originalLabel : Fin o ↪ Fin (pairedArity o k) where
  toFun a := ⟨1 + Fintype.card (History o k) + a.val, by
    have := a.isLt; unfold pairedArity; omega⟩
  inj' := by intro a b h; apply Fin.ext; have := congrArg Fin.val h; simp only at this; omega

/-- The label of the gap. -/
def gapLabel : Fin 1 ↪ Fin (pairedArity o k) where
  toFun _ := ⟨0, by unfold pairedArity; omega⟩
  inj' := fun _ _ _ => Subsingleton.elim _ _

end Labels

section Steps
variable {m q : ℕ}

/-- The step of an instrument alone acts on the system as the branch of the instrument. -/
theorem localStep_joint (I : FiniteInstrument n q) (a : Fin q) (X : Matrix n n ℂ) :
    (localStep n Unit q I).branch n Unit q a (joint X) = joint (I.branch a X) := by
  rw [localStep_branch, lift_branch_joint]

variable (o k) (G : Fin m → Matrix n n ℂ) (hG : IsKrausChannel G)

/-- The step of the gap: a channel on the system, read out with the single gap label. -/
def gapStep : Step n Unit (pairedArity o k) :=
  recodeStep (channelStep n Unit (fun z => joint (G z)) (isKrausChannel_joint hG))
    (gapLabel o k)

/-- At the gap label the step of the gap acts as the channel. -/
theorem gapStep_branch (X : Matrix n n ℂ) :
    (gapStep o k G hG).branch n Unit _ (gapLabel o k 0) (joint X) = joint (krausMap G X) := by
  rw [gapStep, recodeStep_branch, channelStep_branch, krausMap_joint]

/-- At every other label the step of the gap has zero output. -/
theorem gapStep_invalid (b : Fin (pairedArity o k)) (hb : b ≠ gapLabel o k 0)
    (X : Matrix (n × Unit) (n × Unit) ℂ) : (gapStep o k G hG).branch n Unit _ b X = 0 :=
  recodeStep_invalid _ (gapLabel o k) b
    (by rintro ⟨a, rfl⟩; exact hb (congrArg _ (Subsingleton.elim a 0))) X

end Steps

section Paired
variable (S : Root n) (T : Tree n Unit o k) (ho : 0 < o) (hT : Stationary S T)
variable {m : ℕ} (G : Fin m → Matrix n n ℂ) (hG : IsKrausChannel G)

/-- The reflected process of a stationary tree: the reversed instrument of the whole
tree, the channel of the gap, and then the tree itself with its feedback. -/
def pairedTree : Tree n Unit (pairedArity o k) (k + 2) :=
  .node (recodeStep (localStep n Unit _ (reverseInstrument S T hT)) (reverseLabel o k))
    fun _ => .node (gapStep o k G hG) fun _ => recodeTree (originalLabel o k) ⟨0, ho⟩ T

/-- The history of the reflected process that records the reversed history `u`, the gap
and the history `v` of the tree. -/
def pairedHistory (u v : History o k) : History (pairedArity o k) (k + 2) :=
  (reverseLabel o k ((historyEquiv o k).symm u), gapLabel o k 0,
    recodeHistory (originalLabel o k) v)

/-- Different pairs of histories give different histories of the paired tree. -/
theorem pairedHistory_injective : Function.Injective
    (fun uv : History o k × History o k => pairedHistory uv.1 uv.2) := by
  intro ⟨u, v⟩ ⟨u', v'⟩ he
  have h := Prod.mk.inj he
  apply Prod.ext
  · exact (historyEquiv o k).symm.injective ((reverseLabel o k).injective h.1)
  · exact recodeHistory_injective (originalLabel o k) k (Prod.mk.inj h.2).2

/-- The reflected process on a pair of histories: the reversed branch of the first, the
channel of the gap, and the state map of the second. -/
theorem paired_run (u v : History o k) (X : Matrix n n ℂ) :
    unJoint (run n Unit _ (pairedTree S T ho hT G hG) (pairedHistory u v) (joint X)) =
      branch T v (krausMap G (reverseBranch S T u X)) := by
  change unJoint (run n Unit _ (recodeTree (originalLabel o k) ⟨0, ho⟩ T)
    (recodeHistory (originalLabel o k) v)
    ((gapStep o k G hG).branch n Unit _ (gapLabel o k 0)
      ((recodeStep (localStep n Unit _ (reverseInstrument S T hT)) (reverseLabel o k)).branch
        n Unit _ (reverseLabel o k ((historyEquiv o k).symm u)) (joint X)))) = _
  rw [recodeStep_branch, localStep_joint, reverseInstrument_branch, Equiv.apply_symm_apply,
    gapStep_branch, recode_run]
  rfl

/-- A history of the reflected process that does not encode a pair of histories of the
tree has zero output. -/
theorem paired_invalid_zero (h : History (pairedArity o k) (k + 2))
    (hh : h ∉ Set.range (fun uv : History o k × History o k => pairedHistory uv.1 uv.2))
    (X : Matrix (n × Unit) (n × Unit) ℂ) :
    run n Unit _ (pairedTree S T ho hT G hG) h X = 0 := by
  rcases h with ⟨a, b, v⟩
  change run n Unit _ (recodeTree (originalLabel o k) ⟨0, ho⟩ T) v
    ((gapStep o k G hG).branch n Unit _ b
      ((recodeStep (localStep n Unit _ (reverseInstrument S T hT)) (reverseLabel o k)).branch
        n Unit _ a X)) = 0
  by_cases ha : a ∈ Set.range (reverseLabel o k)
  · obtain ⟨a, rfl⟩ := ha
    by_cases hb : b = gapLabel o k 0
    · subst b
      have hv : v ∉ Set.range (@recodeHistory o (pairedArity o k) (originalLabel o k) k) := by
        rintro ⟨v', rfl⟩
        exact hh ⟨(historyEquiv o k a, v'),
          congrArg (fun a' => (reverseLabel o k a', gapLabel o k 0,
            recodeHistory (originalLabel o k) v')) ((historyEquiv o k).symm_apply_apply a)⟩
      exact recode_invalid_zero _ _ _ _ hv _
    · rw [gapStep_invalid o k G hG b hb, run_zero]
  · rw [recodeStep_invalid _ _ a ha, Step.branch_zero, run_zero]

/-- The histories that encode a pair exhaust the reflected process. -/
theorem paired_encoded_sum (X : Matrix (n × Unit) (n × Unit) ℂ) :
    ∑ uv : History o k × History o k,
        run n Unit _ (pairedTree S T ho hT G hG) (pairedHistory uv.1 uv.2) X =
      ∑ h, run n Unit _ (pairedTree S T ho hT G hG) h X :=
  Fintype.sum_of_injective _ pairedHistory_injective _ _
    (fun h hh => paired_invalid_zero S T ho hT G hG h hh X) fun _ => rfl

/-- The kernel of chronological weights of the reflected process run from the state. The
row is the reversed history and the column the history of the tree. -/
def kernel : Matrix (History o k) (History o k) ℂ :=
  Matrix.of fun u v =>
    ((weight n Unit _ (pairedTree S T ho hT G hG) (pairedHistory u v) (joint S.rho) : ℝ) : ℂ)

/-- An entry of the kernel is the pairing of the effect of the second history with the
gap applied to the weighted effect of the first. -/
theorem kernel_eq_trace (u v : History o k) :
    kernel S T ho hT G hG u v = (effect T v * krausMap G (S.Gamma (effect T u))).trace := by
  change ((weight n Unit _ (pairedTree S T ho hT G hG) (pairedHistory u v)
    (joint S.rho) : ℝ) : ℂ) = _
  rw [weight_eq_trace _ _ (joint_posSemidef S.rho_posDef.posSemidef), ← unJoint_trace,
    paired_run, reverseBranch_rho, trace_branch]

/-- The entries of the kernel are nonnegative. -/
theorem kernel_nonneg (u v : History o k) : 0 ≤ kernel S T ho hT G hG u v :=
  Complex.zero_le_real.mpr (weight_nonneg n Unit _ _ _
    (joint_posSemidef S.rho_posDef.posSemidef))

/-- The entries of the kernel sum to one. -/
theorem kernel_sum : ∑ u, ∑ v, kernel S T ho hT G hG u v = 1 := by
  have e : ∀ u v, kernel S T ho hT G hG u v =
      (run n Unit _ (pairedTree S T ho hT G hG) (pairedHistory u v) (joint S.rho)).trace :=
    fun u v => weight_eq_trace _ _ (joint_posSemidef S.rho_posDef.posSemidef)
  simp only [e]
  have he := congrArg Matrix.trace (paired_encoded_sum S T ho hT G hG (joint S.rho))
  rw [Matrix.trace_sum, Matrix.trace_sum, Fintype.sum_prod_type] at he
  rw [he, FiniteInterventionProcess.sum_trace, joint_trace, S.rho_trace]

include hG in
/-- Summing the kernel over the histories of the tree leaves the weight of the reversed
history in the state. -/
theorem kernel_sum_right (u : History o k) :
    ∑ v, kernel S T ho hT G hG u v = (S.rho * effect T u).trace := by
  simp only [kernel_eq_trace, ← Matrix.trace_sum, ← Matrix.sum_mul]
  rw [sum_effect, Matrix.one_mul, trace_krausMap hG, S.trace_Gamma]

/-- An entry of the kernel is the form of the effect of the reversed history (row) with
the Heisenberg map of the gap applied to the effect of the history of the tree (column),
for every channel in the gap. -/
theorem kernel_apply (u v : History o k) :
    kernel S T ho hT G hG u v = S.form (effect T u) (Channel.heisenberg G (effect T v)) := by
  rw [kernel_eq_trace, ← heisenberg_trace, S.form_eq_trace_Gamma, (effect_isHermitian T u).eq]

/-- The kernel of chronological weights is the kernel of the effects of the complete
histories with the Heisenberg map of the gap inserted. -/
theorem kernel_eq_insertedKernel :
    kernel S T ho hT G hG = S.insertedKernel (effect T) (heisenbergLinear G) := by
  ext u v
  exact kernel_apply S T ho hT G hG u v

/-- An entry of the kernel with any map inserted that is dual to the gap for the trace
pairing. -/
theorem kernel_apply_of_dual {g : Matrix n n ℂ → Matrix n n ℂ}
    (hdual : ∀ A X, (A * krausMap G X).trace = (g A * X).trace) (u v : History o k) :
    kernel S T ho hT G hG u v = S.form (effect T u) (g (effect T v)) := by
  rw [kernel_apply, heisenberg_eq_of_dual G (hdual _)]

/-- The kernel is the kernel of the effects with any linear map inserted that is dual to
the gap for the trace pairing. -/
theorem kernel_eq_insertedKernel_of_dual {g : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hdual : ∀ A X, (A * krausMap G X).trace = (g A * X).trace) :
    kernel S T ho hT G hG = S.insertedKernel (effect T) g := by
  ext u v
  exact kernel_apply_of_dual S T ho hT G hG hdual u v

/-- The kernel is symmetric when the Heisenberg map of the gap is symmetric for the
form. -/
theorem kernel_symm
    (hsymm : ∀ A B, S.form (Channel.heisenberg G A) B = S.form A (Channel.heisenberg G B))
    (u v : History o k) : kernel S T ho hT G hG u v = kernel S T ho hT G hG v u := by
  rw [kernel_apply S T ho hT G hG u v, ← hsymm, ← S.form_conj_symm,
    ← kernel_apply S T ho hT G hG v u]
  exact Complex.conj_ofReal _

/-- The kernel is Hermitian when the Heisenberg map of the gap is symmetric for the
form. -/
theorem kernel_isHermitian
    (hsymm : ∀ A B, S.form (Channel.heisenberg G A) B = S.form A (Channel.heisenberg G B)) :
    (kernel S T ho hT G hG).IsHermitian :=
  Matrix.IsHermitian.ext fun u v => by
    rw [kernel_symm S T ho hT G hG hsymm v u]
    exact Complex.conj_ofReal _

/-- When the gap leaves the state unchanged, summing the kernel over the reversed
histories leaves the weight of the history of the tree in the state. -/
theorem kernel_sum_left (hρ : krausMap G S.rho = S.rho) (v : History o k) :
    ∑ u, kernel S T ho hT G hG u v = (S.rho * effect T v).trace := by
  simp only [kernel_eq_trace]
  have hk : ∑ u, krausMap G (S.Gamma (effect T u)) = krausMap G S.rho := by
    rw [← S.Gamma_one, ← sum_effect T, map_sum]
    simp only [krausMap, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_comm
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, hk, hρ, Matrix.trace_mul_comm]

variable {ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

/-- When the Heisenberg map of the gap is the square of a map that is symmetric for the
form, the kernel is the form kernel of the effects of the complete histories under the
latter map. -/
theorem kernel_eq_formKernel (hψ : ∀ A B, S.form (ψ A) B = S.form A (ψ B))
    (hc : ∀ A, Channel.heisenberg G A = ψ (ψ A)) :
    kernel S T ho hT G hG = S.formKernel fun h => ψ (effect T h) := by
  ext u v
  rw [kernel_apply S T ho hT G hG, S.formKernel_apply, hc, hψ]

/-- When the Heisenberg map of the gap is a map that is symmetric for the form, a second
map, and the first map again, the kernel is the kernel of the effects under the first map
with the second map inserted. -/
theorem kernel_eq_insertedKernel_of_split {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hψ : ∀ A B, S.form (ψ A) B = S.form A (ψ B))
    (hc : ∀ A, Channel.heisenberg G A = ψ (Ψ (ψ A))) :
    kernel S T ho hT G hG = S.insertedKernel (fun h => ψ (effect T h)) Ψ := by
  ext u v
  rw [kernel_apply S T ho hT G hG, hc, ← hψ]
  rfl

/-- When the Heisenberg map of the gap is the square of a map that is symmetric for the
form, the kernel is positive semidefinite. -/
theorem kernel_posSemidef (hψ : ∀ A B, S.form (ψ A) B = S.form A (ψ B))
    (hc : ∀ A, Channel.heisenberg G A = ψ (ψ A)) :
    (kernel S T ho hT G hG).PosSemidef := by
  rw [kernel_eq_formKernel S T ho hT G hG hψ hc]
  exact S.formKernel_posSemidef _

/-- When the Heisenberg map of the gap is the square of a map that is symmetric for the
form, the space reconstructed from the kernel has the dimension of the span of the images
of the effects of the complete histories under the latter map. -/
theorem finrank_kernel (hψ : ∀ A B, S.form (ψ A) B = S.form A (ψ B))
    (hc : ∀ A, Channel.heisenberg G A = ψ (ψ A)) :
    Module.finrank ℂ (Space (kernel S T ho hT G hG)
        (kernel_posSemidef S T ho hT G hG hψ hc)) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range fun h => ψ (effect T h))) :=
  S.finrank_form _ (kernel_eq_formKernel S T ho hT G hG hψ hc)

end Paired

section Recode
variable {q : ℕ} (e : Fin o ↪ Fin q) (a₀ : Fin o) (T : Tree n Unit o k)

/-- Recoding the outcomes keeps the effect of every encoded history. -/
theorem effect_recodeTree (h : History o k) :
    effect (recodeTree e a₀ T) (recodeHistory e h) = effect T h := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun X => ?_
  rw [← trace_branch, ← trace_branch, branch_apply, branch_apply, recode_run]

/-- A history that is not encoded has zero effect in the recoded tree. -/
theorem effect_recodeTree_of_not_mem (h : History q k)
    (hh : h ∉ Set.range (@recodeHistory o q e k)) : effect (recodeTree e a₀ T) h = 0 := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun X => ?_
  rw [← trace_branch, branch_apply, recode_invalid_zero e a₀ T h hh, unJoint_trace,
    Matrix.trace_zero, Matrix.zero_mul, Matrix.trace_zero]

/-- Recoding the outcomes does not change the span of the effects. -/
theorem span_effect_recodeTree :
    Submodule.span ℂ (Set.range (effect (recodeTree e a₀ T))) =
      Submodule.span ℂ (Set.range (effect T)) := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro A ⟨h, rfl⟩
    by_cases hh : h ∈ Set.range (@recodeHistory o q e k)
    · obtain ⟨g, rfl⟩ := hh
      rw [effect_recodeTree]
      exact Submodule.subset_span ⟨g, rfl⟩
    · rw [effect_recodeTree_of_not_mem e a₀ T h hh]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro A ⟨h, rfl⟩
    rw [← effect_recodeTree e a₀ T h]
    exact Submodule.subset_span ⟨recodeHistory e h, rfl⟩

end Recode

section RecodeStationary
variable (S : Root n) {q : ℕ} (e : Fin o ↪ Fin q) (a₀ : Fin o) (T : Tree n Unit o k)

/-- A recoded tree is stationary exactly when the tree is. -/
theorem stationary_recodeTree :
    Stationary S (recodeTree e a₀ T) ↔ Stationary S T := by
  have hs : ∑ h, branch T h S.rho = ∑ h, branch (recodeTree e a₀ T) h S.rho :=
    Fintype.sum_of_injective _ (recodeHistory_injective e k) _ _
      (fun h hh => by
        rw [branch_apply, recode_invalid_zero e a₀ T h hh]
        rfl)
      fun h => by rw [branch_apply, branch_apply, recode_run]
  unfold Stationary
  rw [hs]

end RecodeStationary

end SKEFTHawking.FiniteStrategyReflection
