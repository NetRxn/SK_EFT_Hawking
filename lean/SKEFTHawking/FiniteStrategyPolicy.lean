import SKEFTHawking.FiniteStrategyReflection

/-! Adaptive strategies over reversible branches and gaps. A realization supplies
interventions and gaps that are reversible pairs at a faithful state. A feedback policy
chooses the gap before each further intervention from the outcomes so far. The strategy of
a policy is an adaptive tree: an intervention, then for every outcome the gap and
intervention the policy prescribes, and so on. The effect of a complete history is the
nested Heisenberg action along the policy, outermost first. Run on a weighted observable,
the state map of a history is the weighted nested action in the opposite order, so the
strategy is stationary exactly when those backward actions of the identity sum to the
identity over all histories. The tree of the constant policy `c :: rs` is the positive half
of the reflected process of the realization with central gap `c`. The strategy that starts
with an intervention and then follows the constant policy `rs` is stationary and has the
history effects of the realization; for it the kernel of the reflected strategy is the
kernel of the reflected process. With one round of feedback the strategy is stationary
exactly when the interventions, applied to the sum of the chosen gaps of the first effects,
sum to the identity; when the sum of the interventions is injective this says that the
chosen gaps of the first effects sum to the identity. -/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace SKEFTHawking.FiniteStrategyReflection
open FinitePositiveKernel FiniteKMSGeometry FiniteReflectedProcess
open QuantumNetwork QuantumNetwork.FiniteInterventionProcess
open QuantumNetwork.FiniteAdaptiveKrausRealization

universe u

/-- A feedback policy for `k` further interventions: the gap before the next intervention
and, for each outcome of that intervention, the policy for the remaining ones. -/
def Policy (α : Type u) (o : ℕ) : ℕ → Type u
  | 0 => PUnit
  | k + 1 => α × (Fin o → Policy α o k)

namespace Policy
variable {α : Type u} {o : ℕ}

/-- The policy for no further intervention. -/
def nil : Policy α o 0 := PUnit.unit

/-- The policy with a gap and, for each outcome of the next intervention, a policy for the
remaining ones. -/
def cons {k : ℕ} (r : α) (next : Fin o → Policy α o k) : Policy α o (k + 1) := (r, next)

/-- The policy that uses the gaps of a list in order, whatever the outcomes. -/
def ofList : (rs : List α) → Policy α o rs.length
  | [] => PUnit.unit
  | r :: rs => (r, fun _ => ofList rs)

end Policy

variable {n : Type*} [Fintype n] [DecidableEq n] {S : Root n} {o : ℕ} {α : Type u}
variable (P : Realization S o α)

/-- The tree of a policy: the step of its gap and an intervention, then the tree of the
policy for the outcome. -/
def tailTree : (k : ℕ) → Policy α o k → Tree n Unit o k
  | 0, _ => .done
  | k + 1, π => .node (P.step π.1) fun b => tailTree k (π.2 b)

/-- The strategy of a family of policies: an intervention, then the tree of the policy for
its outcome. -/
def strategyTree {k : ℕ} (π : Fin o → Policy α o k) : Tree n Unit o (k + 1) :=
  .node P.first fun a => tailTree P k (π a)

/-- The effect of a history of the tree of a policy: the gap applied to the branch of the
next outcome applied to the effect of the rest. -/
def tailEffect : (k : ℕ) → Policy α o k → History o k → Matrix n n ℂ
  | 0, _, _ => 1
  | k + 1, π, h => P.gap π.1 (P.branch h.1 (tailEffect k (π.2 h.1) h.2))

/-- The Heisenberg action of a history of the tree of a policy in the opposite order: the
action of the rest applied to the branch of the next outcome applied to the gap. -/
def tailBack : (k : ℕ) → Policy α o k → History o k → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  | 0, _, _ => LinearMap.id
  | k + 1, π, h => tailBack k (π.2 h.1) h.2 ∘ₗ P.branch h.1 ∘ₗ P.gap π.1

/-- The state map of a history of the tree of a policy: the gap, the intervention, and
then the state map of the rest. -/
theorem branch_tailTree_succ (k : ℕ) (π : Policy α o (k + 1)) (b : Fin o) (h : History o k)
    (X : Matrix n n ℂ) :
    branch (tailTree P (k + 1) π) (b, h) X =
      branch (tailTree P k (π.2 b)) h (P.stateBranch b (P.gapState π.1 X)) := by
  change branch (.node (P.step π.1) fun b => tailTree P k (π.2 b)) (b, h) X = _
  rw [branch_node, P.step_branch, unJoint_joint]

/-- The weight of a history of the tree of a policy is the pairing of its effect with the
input. -/
theorem trace_branch_tailTree (k : ℕ) (π : Policy α o k) (h : History o k)
    (X : Matrix n n ℂ) :
    (branch (tailTree P k π) h X).trace = (tailEffect P k π h * X).trace := by
  induction k generalizing X with
  | zero =>
    change (unJoint (joint X)).trace = ((1 : Matrix n n ℂ) * X).trace
    rw [unJoint_joint, Matrix.one_mul]
  | succ k ih =>
    obtain ⟨b, h⟩ := h
    rw [branch_tailTree_succ, ih, (P.branch_pair b).dual, (P.gap_pair π.1).dual]
    rfl

/-- The effect of a history of the tree of a policy is the nested Heisenberg action along
the policy. -/
theorem effect_tailTree (k : ℕ) (π : Policy α o k) (h : History o k) :
    effect (tailTree P k π) h = tailEffect P k π h :=
  Matrix.ext_iff_trace_mul_right.mpr fun X => by
    rw [← trace_branch, trace_branch_tailTree]

/-- The effect of a history of a strategy: the branch of the first outcome applied to the
effect of the policy for that outcome. -/
theorem effect_strategyTree {k : ℕ} (π : Fin o → Policy α o k) (a : Fin o)
    (h : History o k) :
    effect (strategyTree P π) (a, h) = P.branch a (tailEffect P k (π a) h) :=
  Matrix.ext_iff_trace_mul_right.mpr fun X => by
    refine (trace_branch (strategyTree P π) (a, h) X).symm.trans ?_
    change (branch (.node P.first fun a => tailTree P k (π a)) (a, h) X).trace = _
    rw [branch_node, P.first_branch, unJoint_joint, trace_branch_tailTree,
      (P.branch_pair a).dual]

/-- On a weighted observable the state map of a history of the tree of a policy is the
weighted Heisenberg action in the opposite order. -/
theorem branch_tailTree_Gamma (k : ℕ) (π : Policy α o k) (h : History o k)
    (W : Matrix n n ℂ) :
    branch (tailTree P k π) h (S.Gamma W) = S.Gamma (tailBack P k π h W) := by
  induction k generalizing W with
  | zero =>
    change unJoint (joint (S.Gamma W)) = S.Gamma W
    rw [unJoint_joint]
  | succ k ih =>
    obtain ⟨b, h⟩ := h
    rw [branch_tailTree_succ, (P.gap_pair π.1).reverse, (P.branch_pair b).reverse, ih]
    rfl

/-- On a weighted observable the state map of a history of a strategy is the weighted
Heisenberg action in the opposite order. -/
theorem branch_strategyTree_Gamma {k : ℕ} (π : Fin o → Policy α o k) (a : Fin o)
    (h : History o k) (W : Matrix n n ℂ) :
    branch (strategyTree P π) (a, h) (S.Gamma W) =
      S.Gamma (tailBack P k (π a) h (P.branch a W)) := by
  change branch (.node P.first fun a => tailTree P k (π a)) (a, h) (S.Gamma W) = _
  rw [branch_node, P.first_branch, unJoint_joint, (P.branch_pair a).reverse,
    branch_tailTree_Gamma]

/-- A strategy is stationary exactly when the backward Heisenberg actions of the identity
sum to the identity over all complete histories. -/
theorem stationary_strategyTree_iff {k : ℕ} (π : Fin o → Policy α o k) :
    Stationary S (strategyTree P π) ↔
      ∑ h : Fin o × History o k, tailBack P k (π h.1) h.2 (P.branch h.1 1) = 1 := by
  have e : ∑ h : Fin o × History o k, branch (strategyTree P π) h S.rho =
      S.Gamma (∑ h : Fin o × History o k, tailBack P k (π h.1) h.2 (P.branch h.1 1)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    obtain ⟨a, h⟩ := h
    rw [← S.Gamma_one, branch_strategyTree_Gamma]
  change ∑ h : Fin o × History o k, branch (strategyTree P π) h S.rho = S.rho ↔ _
  rw [e]
  constructor
  · intro h
    rw [← S.GammaInv_Gamma (∑ h : Fin o × History o k, _), h, S.GammaInv_rho]
  · intro h
    rw [h, S.Gamma_one]

/-- The effects of a policy sum to the identity. -/
theorem sum_tailEffect (k : ℕ) (π : Policy α o k) : ∑ h, tailEffect P k π h = 1 := by
  simp only [← effect_tailTree]
  exact sum_effect _

/-- Summed over everything that follows, the effects of a strategy that start with one
outcome give the effect of that outcome alone. -/
theorem sum_effect_strategyTree {k : ℕ} (π : Fin o → Policy α o k) (a : Fin o) :
    ∑ h, effect (strategyTree P π) (a, h) = P.branch a 1 := by
  simp only [effect_strategyTree, ← map_sum, sum_tailEffect]

/-- When the effects of the first intervention span all observables, so do the effects of
the complete histories of every strategy. -/
theorem span_effect_strategyTree {k : ℕ} (π : Fin o → Policy α o k)
    (hspan : Submodule.span ℂ (Set.range fun a => P.branch a 1) = ⊤) :
    Submodule.span ℂ (Set.range (effect (strategyTree P π))) = ⊤ := by
  refine top_le_iff.mp (hspan ▸ Submodule.span_le.mpr ?_)
  rintro _ ⟨a, rfl⟩
  change P.branch a 1 ∈ _
  rw [← sum_effect_strategyTree P π a]
  exact Submodule.sum_mem _ fun h _ => Submodule.subset_span ⟨(a, h), rfl⟩

/-- With one round of feedback the strategy is stationary exactly when the interventions,
applied to the sum of the chosen gaps of the first effects, sum to the identity. -/
theorem stationary_strategyTree_one_iff (r : Fin o → α) :
    Stationary S (strategyTree P fun a => Policy.cons (r a) fun _ => Policy.nil) ↔
      ∑ b, P.branch b (∑ a, P.gap (r a) (P.branch a 1)) = 1 := by
  rw [stationary_strategyTree_iff]
  have e : ∑ h : Fin o × History o 1,
        tailBack P 1 (Policy.cons (r h.1) fun _ => Policy.nil) h.2 (P.branch h.1 1) =
      ∑ b, P.branch b (∑ a, P.gap (r a) (P.branch a 1)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    change ∑ h : Fin o × Unit, ∑ a, P.branch h.1 (P.gap (r a) (P.branch a 1)) = _
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, ← map_sum]
  rw [e]

/-- With one round of feedback the strategy is stationary when the chosen gaps applied to
the effects of the first intervention sum to the identity. -/
theorem stationary_strategyTree_one (r : Fin o → α)
    (hr : ∑ a, P.gap (r a) (P.branch a 1) = 1) :
    Stationary S (strategyTree P fun a => Policy.cons (r a) fun _ => Policy.nil) := by
  rw [stationary_strategyTree_one_iff, hr]
  exact P.sum_branch_one

/-- When the sum of the interventions is injective, the strategy with one round of
feedback is stationary exactly when the chosen gaps of the first effects sum to the
identity. -/
theorem stationary_strategyTree_one_iff_of_injective (r : Fin o → α)
    (hinj : Function.Injective fun A : Matrix n n ℂ => ∑ b, P.branch b A) :
    Stationary S (strategyTree P fun a => Policy.cons (r a) fun _ => Policy.nil) ↔
      ∑ a, P.gap (r a) (P.branch a 1) = 1 := by
  rw [stationary_strategyTree_one_iff]
  constructor
  · intro h
    apply hinj
    change ∑ b, P.branch b (∑ a, P.gap (r a) (P.branch a 1)) = ∑ b, P.branch b 1
    rw [h, P.sum_branch_one]
  · intro h
    rw [h, P.sum_branch_one]

/-- The tree of a policy alone is stationary exactly when the backward actions of the
identity sum to the identity over all histories. -/
theorem stationary_tailTree_iff (k : ℕ) (π : Policy α o k) :
    Stationary S (tailTree P k π) ↔ ∑ h, tailBack P k π h 1 = 1 := by
  have e : ∑ h, branch (tailTree P k π) h S.rho = S.Gamma (∑ h, tailBack P k π h 1) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← S.Gamma_one, branch_tailTree_Gamma]
  change ∑ h, branch (tailTree P k π) h S.rho = S.rho ↔ _
  rw [e]
  constructor
  · intro h
    rw [← S.GammaInv_Gamma (∑ h, _), h, S.GammaInv_rho]
  · intro h
    rw [h, S.Gamma_one]

/-- The tree of the policy of a list of gaps is the positive half of the reflected
process. -/
theorem tailTree_ofList (c : α) (rs : List α) :
    tailTree P _ (Policy.ofList (c :: rs)) = P.positiveTree c rs := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    change FiniteInterventionProcess.Tree.node (P.step c)
      (fun _ => tailTree P _ (Policy.ofList (r :: rs))) = _
    rw [ih]
    rfl

/-- The effect of a history under the policy of a list of gaps. -/
theorem tailEffect_ofList (c : α) (rs : List α) (h : History o (rs.length + 1)) :
    tailEffect P _ (Policy.ofList (c :: rs)) h = P.gap c (P.effect rs h) := by
  induction rs generalizing c with
  | nil =>
    change P.gap c (P.branch h.1 1) = _
    rfl
  | cons r rs ih =>
    change P.gap c (P.branch h.1 (tailEffect P _ (Policy.ofList (r :: rs)) h.2)) = _
    rw [ih]
    rfl

/-- The effects of the strategy that ignores the outcomes are the history effects of the
realization. -/
theorem effect_strategyTree_ofList (rs : List α) (h : History o (rs.length + 1)) :
    effect (strategyTree P fun _ => Policy.ofList rs) h = P.effect rs h := by
  obtain ⟨a, h⟩ := h
  rw [effect_strategyTree]
  cases rs with
  | nil => rfl
  | cons r rs =>
    rw [tailEffect_ofList]
    rfl

/-- The backward actions of the identity along a constant policy sum to the identity. -/
theorem sum_tailBack_ofList (rs : List α) :
    ∑ h : History o rs.length, tailBack P _ (Policy.ofList rs) h 1 = 1 := by
  induction rs with
  | nil =>
    change ∑ _ : Unit, (1 : Matrix n n ℂ) = 1
    rw [Fintype.sum_unique]
  | cons r rs ih =>
    change ∑ h : Fin o × History o rs.length,
      tailBack P _ (Policy.ofList rs) h.2 (P.branch h.1 (P.gap r 1)) = 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← map_sum]
    rw [P.gap_one, P.sum_branch_one]
    exact ih

/-- The strategy that ignores the outcomes is stationary. -/
theorem stationary_strategyTree_ofList (rs : List α) :
    Stationary S (strategyTree P fun _ => Policy.ofList (o := o) rs) := by
  rw [stationary_strategyTree_iff, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← map_sum]
  rw [P.sum_branch_one]
  exact sum_tailBack_ofList P rs

/-- For the strategy that ignores the outcomes, the kernel of the reflected strategy with
a channel in the gap that acts as a gap of the realization is the kernel of the reflected
process of the realization. -/
theorem kernel_strategyTree_ofList (rs : List α) (ho : 0 < o) {m : ℕ}
    (G : Fin m → Matrix n n ℂ) (hG : IsKrausChannel G) (c : α)
    (hφ : ∀ X, krausMap G X = P.gapState c X) :
    kernel S (strategyTree P fun _ => Policy.ofList rs) ho
      (stationary_strategyTree_ofList P rs) G hG = P.kernel c rs := by
  ext u v
  rw [kernel_apply_of_dual S _ ho _ G hG
      (fun A X => by rw [hφ]; exact (P.gap_pair c).dual A X),
    effect_strategyTree_ofList, effect_strategyTree_ofList, P.kernel_apply]

end SKEFTHawking.FiniteStrategyReflection
