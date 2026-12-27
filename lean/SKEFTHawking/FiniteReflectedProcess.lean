import SKEFTHawking.FiniteHistoryEffects
import SKEFTHawking.QuantumNetwork.FiniteAdaptiveKrausRealization

/-! The weight of a reflected intervention process is the form of its history effects. A
realization gives, at a faithful state, branches and gaps that are reversible pairs,
together with process steps on the system that act as their state maps. The positive half of
the process starts with the central gap and runs the interventions outward in time; the
negative half runs the same interventions and the other gaps in the opposite order. Run from the
state, the negative half produces the weighted history effect of its outcomes, and the trace
of the positive half on any input is the pairing of the input with the history effect of its
outcomes under the central gap. The kernel of chronological weights of the whole reflected
process is therefore the kernel of the history effects with the central gap inserted. It is
symmetric, its entries are nonnegative and sum to one, summing over the positive half leaves
the weight of the negative history, and summing the outermost outcome of both halves leaves
the kernel of the shorter process. When the central gap is the square of a map that is
symmetric for the form, the kernel is the form kernel of the history effects under that map,
hence positive semidefinite, and the space reconstructed from it has the full dimension when
the map is surjective and the single-intervention effects span all observables. Because the
steps are trace preserving, the branches of the identity sum to the identity and every gap
is unital. An instrument and Kraus channels on the system whose branches and channel maps
are the state maps of reversible pairs at the state give a realization. -/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace SKEFTHawking.FiniteReflectedProcess
open FinitePositiveKernel FiniteKMSGeometry
open QuantumNetwork QuantumNetwork.FiniteInterventionProcess
open QuantumNetwork.FiniteAdaptiveKrausRealization

section Snoc
variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] {o : ℕ}

/-- A tree followed by one more step, the same after every history. -/
def snocTree : {k : ℕ} → Tree S E o k → Step S E o → Tree S E o (k + 1)
  | _, .done, D => .node D fun _ => .done
  | _, .node D next, D' => .node D fun a => snocTree (next a) D'

/-- A history followed by one more outcome. -/
def snocHistory : {k : ℕ} → History o k → Fin o → History o (k + 1)
  | 0, _, a => (a, ())
  | _ + 1, h, a => (h.1, snocHistory h.2 a)

/-- Running a tree followed by a step applies the branch of the step to the run of the
tree. -/
theorem run_snoc {k : ℕ} (T : Tree S E o k) (D : Step S E o) (h : History o k) (a : Fin o)
    (X : Matrix (S × E) (S × E) ℂ) :
    run S E o (snocTree T D) (snocHistory h a) X = D.branch S E o a (run S E o T h X) := by
  induction T generalizing X with
  | done => rfl
  | node D' next ih => exact ih h.1 h.2 _

/-- Appending an outcome is injective in the history and the outcome. -/
theorem snocHistory_injective {k : ℕ} {h h' : History o k} {a a' : Fin o}
    (e : snocHistory h a = snocHistory h' a') : h = h' ∧ a = a' := by
  induction k with
  | zero => exact ⟨rfl, congrArg Prod.fst e⟩
  | succ k ih =>
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨e3, e4⟩ := ih e2
    exact ⟨Prod.ext e1 e3, e4⟩

/-- On a positive semidefinite input the weight of a history is the trace of its run. -/
theorem weight_eq_trace {k : ℕ} (T : Tree S E o k) (h : History o k)
    {X : Matrix (S × E) (S × E) ℂ} (hX : X.PosSemidef) :
    ((weight S E o T h X : ℝ) : ℂ) = (run S E o T h X).trace := by
  have h0 := Complex.le_def.mp (run_posSemidef S E o T h hX).trace_nonneg
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re, weight]
  · rw [Complex.ofReal_im, ← h0.2, Complex.zero_im]

end Snoc

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- The carrier identification of the system with the system and a singleton spectator
preserves positivity. -/
theorem joint_posSemidef {X : Matrix n n ℂ} (hX : X.PosSemidef) : (joint X).PosSemidef :=
  hX.kronecker PosSemidef.one

/-- Process steps on a system that realize reversible branches and gaps at a faithful
state. Each branch and each gap is a reversible pair of a state map and a Heisenberg map.
The first step applies a branch alone; the step of a gap applies the gap and then a
branch. -/
structure Realization (S : Root n) (o : ℕ) (α : Type*) where
  /-- The state map of each outcome. -/
  stateBranch : Fin o → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  /-- The Heisenberg map of each outcome. -/
  branch : Fin o → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  /-- Each outcome is a reversible pair. -/
  branch_pair : ∀ k, S.ReversiblePair (stateBranch k) (branch k)
  /-- The state map of each gap. -/
  gapState : α → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  /-- The Heisenberg map of each gap. -/
  gap : α → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  /-- Each gap is a reversible pair. -/
  gap_pair : ∀ r, S.ReversiblePair (gapState r) (gap r)
  /-- A step that acts as an intervention alone. -/
  first : Step n Unit o
  /-- The first step acts as the state map of its outcome. -/
  first_branch : ∀ a X, first.branch n Unit o a (joint X) = joint (stateBranch a X)
  /-- The step of a gap followed by an intervention. -/
  step : α → Step n Unit o
  /-- The step of a gap acts as the state map of the gap and then of its outcome. -/
  step_branch : ∀ r a X,
    (step r).branch n Unit o a (joint X) = joint (stateBranch a (gapState r X))

omit [DecidableEq n] in
/-- The Kraus map of operators on the system and a singleton spectator is the Kraus map on
the system. -/
theorem krausMap_joint {m : ℕ} (K : Fin m → Matrix n n ℂ) (X : Matrix n n ℂ) :
    krausMap (fun k => joint (K k)) (joint X) = joint (krausMap K X) := by
  simp only [krausMap, joint_sum, joint_mul, joint_adjoint]

/-- A Kraus channel on the system is a Kraus channel on the system and a singleton
spectator. -/
theorem isKrausChannel_joint {m : ℕ} {K : Fin m → Matrix n n ℂ} (hK : IsKrausChannel K) :
    IsKrausChannel fun k => joint (K k) := by
  unfold IsKrausChannel at hK ⊢
  rw [← joint_one, ← hK, joint_sum]
  simp only [joint_mul, joint_adjoint]

/-- The branch of an instrument lifted to a singleton spectator is the branch on the
system. -/
theorem lift_branch_joint {o : ℕ} (I : FiniteInstrument n o) (a : Fin o) (X : Matrix n n ℂ) :
    (I.lift Unit).branch a (joint X) = joint (I.branch a X) :=
  krausMap_joint (I.operators a) X

namespace Realization
variable {S : Root n} {o : ℕ} {α : Type*} (P : Realization S o α)

/-- The effect of a history of outcomes in time order, for a list of gaps whose head is
the gap after the first intervention. -/
def effect : (rs : List α) → History o (rs.length + 1) → Matrix n n ℂ
  | [], u => P.branch u.1 1
  | r :: rs, u => P.branch u.1 (P.gap r (effect rs u.2))

/-- The effect of a single intervention is the branch of its outcome at the identity. -/
theorem effect_nil (u : History o 1) : P.effect [] u = P.branch u.1 1 := rfl

/-- The effect of a longer history: the branch of the first outcome, applied to the first
gap, applied to the effect of the remaining history. -/
theorem effect_cons (r : α) (rs : List α) (u : History o (rs.length + 1 + 1)) :
    P.effect (r :: rs) u = P.branch u.1 (P.gap r (P.effect rs u.2)) := rfl

/-- The identification of histories for a list of gaps with histories for the list of
their Heisenberg maps. -/
def relabel : (rs : List α) →
    History o (rs.length + 1) ≃ History o ((rs.map P.gap).length + 1)
  | [] => Equiv.refl _
  | _ :: rs => Equiv.prodCongr (Equiv.refl _) (relabel rs)

/-- The effects of a realization are the history effects of its Heisenberg branches and
gaps. -/
theorem effect_eq (rs : List α) (u : History o (rs.length + 1)) :
    P.effect rs u = FiniteHistoryEffects.effect P.branch (rs.map P.gap) (P.relabel rs u) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change P.branch u.1 (P.gap r (P.effect rs u.2)) =
      P.branch u.1 (P.gap r (FiniteHistoryEffects.effect P.branch (rs.map P.gap)
        (P.relabel rs u.2)))
    rw [ih]

/-- The effects of a realization and the history effects of its Heisenberg branches and
gaps are the same set of observables. -/
theorem range_effect (rs : List α) :
    Set.range (P.effect rs) =
      Set.range (FiniteHistoryEffects.effect P.branch (rs.map P.gap)) := by
  ext A
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨P.relabel rs u, (P.effect_eq rs u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨(P.relabel rs).symm u, by rw [P.effect_eq, Equiv.apply_symm_apply]⟩

/-- The effects of a realization are self-adjoint. -/
theorem effect_conjTranspose (rs : List α) (u : History o (rs.length + 1)) :
    (P.effect rs u)ᴴ = P.effect rs u := by
  induction rs with
  | nil => rw [effect_nil, (P.branch_pair _).adjoint, conjTranspose_one]
  | cons r rs ih => rw [effect_cons, (P.branch_pair _).adjoint, (P.gap_pair r).adjoint, ih]

/-- The positive half: the step of the central gap, then the steps of the gaps in order,
each followed by an intervention. -/
def positiveTree (c : α) : (rs : List α) → Tree n Unit o (rs.length + 1)
  | [] => .node (P.step c) fun _ => .done
  | r :: rs => .node (P.step c) fun _ => positiveTree r rs

/-- The negative half: an intervention, then the steps of the gaps in the opposite
order. -/
def negativeTree : (rs : List α) → Tree n Unit o (rs.length + 1)
  | [] => .node P.first fun _ => .done
  | r :: rs => snocTree (negativeTree rs) (P.step r)

/-- The outcomes of a history in the opposite order. -/
def negativeHistory : (rs : List α) → History o (rs.length + 1) → History o (rs.length + 1)
  | [], h => h
  | _ :: rs, h => snocHistory (negativeHistory rs h.2) h.1

/-- The reflected process: the negative half followed by the positive half. -/
def reflectedTree (c : α) (rs : List α) :
    Tree n Unit o ((rs.length + 1) + (rs.length + 1)) :=
  appendTree (P.negativeTree rs) fun _ => P.positiveTree c rs

/-- The history of the reflected process with the first history on the negative half and
the second on the positive half. Both arguments list their outcomes from the central gap
outward. -/
def reflectedHistory (rs : List α) (u v : History o (rs.length + 1)) :
    History o ((rs.length + 1) + (rs.length + 1)) :=
  appendHistory (negativeHistory rs u) v

/-- Reversing the order of the outcomes is injective. -/
theorem negativeHistory_injective (rs : List α) :
    Function.Injective (negativeHistory (o := o) rs) := by
  induction rs with
  | nil => exact fun _ _ h => h
  | cons r rs ih =>
    intro u v h
    obtain ⟨h1, h2⟩ := snocHistory_injective h
    exact Prod.ext h2 (ih h1)

/-- Run from the state, the negative half produces the weighted effect of its history. -/
theorem negative_run (rs : List α) (u : History o (rs.length + 1)) :
    run n Unit o (P.negativeTree rs) (negativeHistory rs u) (joint S.rho) =
      joint (S.Gamma (P.effect rs u)) := by
  induction rs with
  | nil =>
    change P.first.branch n Unit o u.1 (joint S.rho) = _
    rw [P.first_branch, ← S.Gamma_one, (P.branch_pair _).reverse]
    rfl
  | cons r rs ih =>
    change run n Unit o (snocTree (P.negativeTree rs) (P.step r))
      (snocHistory (negativeHistory rs u.2) u.1) (joint S.rho) = _
    rw [run_snoc, ih, P.step_branch, (P.gap_pair r).reverse, (P.branch_pair _).reverse]
    rfl

/-- The trace of the positive half on any input is the pairing of the input with the
effect of its history under the central gap. -/
theorem positive_trace (c : α) (rs : List α) (v : History o (rs.length + 1))
    (X : Matrix n n ℂ) :
    (run n Unit o (P.positiveTree c rs) v (joint X)).trace =
      (P.gap c (P.effect rs v) * X).trace := by
  induction rs generalizing c X with
  | nil =>
    change ((P.step c).branch n Unit o v.1 (joint X)).trace = _
    rw [P.step_branch, joint_trace, ← Matrix.one_mul (P.stateBranch v.1 _),
      (P.branch_pair _).dual, (P.gap_pair c).dual]
    rfl
  | cons r rs ih =>
    change (run n Unit o (P.positiveTree r rs) v.2
      ((P.step c).branch n Unit o v.1 (joint X))).trace = _
    rw [P.step_branch, ih, (P.branch_pair _).dual, (P.gap_pair c).dual]
    rfl

/-- The trace of the reflected process run from the state: the effect of the positive
history under the central gap, paired with the weighted effect of the negative
history. -/
theorem reflected_trace (c : α) (rs : List α) (u v : History o (rs.length + 1)) :
    (run n Unit o (P.reflectedTree c rs) (reflectedHistory rs u v) (joint S.rho)).trace =
      (P.gap c (P.effect rs v) * S.Gamma (P.effect rs u)).trace := by
  rw [reflectedTree, reflectedHistory, append_run, negative_run, positive_trace]

/-- The kernel of chronological weights of the reflected process run from the state. The
row is the history of the negative half and the column that of the positive half, each
listed from the central gap outward. -/
def kernel (c : α) (rs : List α) :
    Matrix (History o (rs.length + 1)) (History o (rs.length + 1)) ℂ :=
  Matrix.of fun u v =>
    ((weight n Unit o (P.reflectedTree c rs) (reflectedHistory rs u v) (joint S.rho) : ℝ) : ℂ)

/-- Every entry of the kernel is the form of the effect of the negative history with the
effect of the positive history under the central gap. -/
theorem kernel_apply (c : α) (rs : List α) (u v : History o (rs.length + 1)) :
    P.kernel c rs u v = S.form (P.effect rs u) (P.gap c (P.effect rs v)) := by
  rw [kernel, Matrix.of_apply, weight_eq_trace _ _ (joint_posSemidef S.rho_posDef.posSemidef),
    reflected_trace, S.form_eq_trace_Gamma, effect_conjTranspose]

/-- For every central gap the kernel is the kernel of the history effects with the gap
inserted. -/
theorem kernel_eq_insertedKernel (c : α) (rs : List α) :
    P.kernel c rs = S.insertedKernel (P.effect rs) (P.gap c) := by
  ext u v
  exact P.kernel_apply c rs u v

/-- The kernel is symmetric under exchange of the two halves, for every central gap. -/
theorem kernel_symm (c : α) (rs : List α) (u v : History o (rs.length + 1)) :
    P.kernel c rs u v = P.kernel c rs v u := by
  have hr : (starRingEnd ℂ) (P.kernel c rs u v) = P.kernel c rs u v := by
    rw [kernel, Matrix.of_apply, Complex.conj_ofReal]
  rw [← hr, kernel_apply, kernel_apply, ← (P.gap_pair c).form_symm, S.form_conj_symm]

/-- The kernel is Hermitian, for every central gap. -/
theorem kernel_isHermitian (c : α) (rs : List α) : (P.kernel c rs).IsHermitian := by
  ext u v
  rw [conjTranspose_apply, kernel_symm, kernel, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal]

/-- Summing over the histories of the positive half leaves the weight of the negative
history in the state. -/
theorem kernel_sum_right (c : α) (rs : List α) (u : History o (rs.length + 1)) :
    ∑ v, P.kernel c rs u v = (S.rho * P.effect rs u).trace := by
  have h : ∀ v, P.kernel c rs u v =
      (run n Unit o (P.positiveTree c rs) v (joint (S.Gamma (P.effect rs u)))).trace := by
    intro v
    rw [kernel, Matrix.of_apply,
      weight_eq_trace _ _ (joint_posSemidef S.rho_posDef.posSemidef), reflectedTree,
      reflectedHistory, append_run, negative_run]
  simp_rw [h]
  rw [sum_trace, joint_trace, S.trace_Gamma]

/-- The entries of the kernel are nonnegative weights. -/
theorem kernel_nonneg (c : α) (rs : List α) (u v : History o (rs.length + 1)) :
    0 ≤ P.kernel c rs u v := by
  rw [kernel, Matrix.of_apply]
  exact Complex.zero_le_real.mpr
    (weight_nonneg n Unit o _ _ (joint_posSemidef S.rho_posDef.posSemidef))

/-- The entries of the kernel sum to one: they are the weights of all histories of a
normalized process. -/
theorem kernel_sum (c : α) (rs : List α) : ∑ u, ∑ v, P.kernel c rs u v = 1 := by
  have hd : IsDensityOperator (joint S.rho) :=
    ⟨joint_posSemidef S.rho_posDef.posSemidef, by rw [joint_trace, S.rho_trace]⟩
  have hs := (normalized_weights n Unit o (P.reflectedTree c rs) hd).2
  let e : History o (rs.length + 1) × History o (rs.length + 1) ≃
      History o ((rs.length + 1) + (rs.length + 1)) :=
    (Equiv.prodCongr (Equiv.ofBijective _
      (Finite.injective_iff_bijective.mp (negativeHistory_injective (o := o) rs)))
      (Equiv.refl _)).trans (appendEquiv o _ _)
  rw [← Fintype.sum_prod_type' (f := fun u v => P.kernel c rs u v), ← Complex.ofReal_one,
    ← hs, Complex.ofReal_sum]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

variable {ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

/-- When the central gap is the square of a map that is symmetric for the form, the kernel
of chronological weights is the form kernel of the history effects under that map. -/
theorem kernel_eq_formKernel (c : α) (rs : List α)
    (hψ : ∀ A B, S.form (ψ A) B = S.form A (ψ B)) (hc : ∀ A, P.gap c A = ψ (ψ A)) :
    P.kernel c rs = S.formKernel fun u => ψ (P.effect rs u) := by
  ext u v
  rw [kernel_apply, S.formKernel_apply, hc, hψ]

/-- When the central gap is the square of a map that is symmetric for the form, the kernel
of chronological weights is positive semidefinite. -/
theorem kernel_posSemidef (c : α) (rs : List α)
    (hψ : ∀ A B, S.form (ψ A) B = S.form A (ψ B)) (hc : ∀ A, P.gap c A = ψ (ψ A)) :
    (P.kernel c rs).PosSemidef := by
  rw [P.kernel_eq_formKernel c rs hψ hc]
  exact S.formKernel_posSemidef _

/-- For every central gap, the kernel reindexed by the histories for the list of
Heisenberg maps is the kernel, with the gap inserted, of the history effects of the
Heisenberg branches and gaps. -/
theorem kernel_relabel (c : α) (rs : List α) :
    (P.kernel c rs).submatrix (P.relabel rs).symm (P.relabel rs).symm =
      S.insertedKernel (FiniteHistoryEffects.effect P.branch (rs.map P.gap)) (P.gap c) := by
  ext u v
  rw [submatrix_apply, P.kernel_apply, P.effect_eq, P.effect_eq, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

/-- The state maps of the outcomes preserve the trace in sum. -/
theorem sum_trace_stateBranch (X : Matrix n n ℂ) :
    ∑ k, (P.stateBranch k X).trace = X.trace := by
  have h := P.first.sum_trace n Unit o (joint X)
  simp_rw [P.first_branch, joint_trace] at h
  exact h

/-- The branches of the identity sum to the identity. -/
theorem sum_branch_one : ∑ k, P.branch k 1 = 1 := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun X => ?_
  rw [Finset.sum_mul, trace_sum, Matrix.one_mul, ← P.sum_trace_stateBranch X]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (P.branch_pair k).dual, Matrix.one_mul]

/-- Every gap is unital. -/
theorem gap_one (r : α) : P.gap r 1 = 1 := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun X => ?_
  have h := (P.step r).sum_trace n Unit o (joint X)
  simp_rw [P.step_branch, joint_trace] at h
  rw [← (P.gap_pair r).dual, Matrix.one_mul, Matrix.one_mul, ← h, P.sum_trace_stateBranch]

/-- The state maps of the interventions together leave the state unchanged. -/
theorem sum_stateBranch_rho : ∑ a, P.stateBranch a S.rho = S.rho := by
  rw [← S.Gamma_one]
  simp only [(P.branch_pair _).reverse, ← map_sum]
  rw [P.sum_branch_one]

/-- The effects of every depth sum to the identity. -/
theorem sum_effect (rs : List α) : ∑ u, P.effect rs u = 1 := by
  rw [← FiniteHistoryEffects.sum_effect P.branch (rs.map P.gap) P.sum_branch_one
    (fun g hg => by obtain ⟨r, -, rfl⟩ := List.mem_map.mp hg; exact P.gap_one r)]
  exact Fintype.sum_equiv (P.relabel rs) _ _ fun u => P.effect_eq rs u

/-- A history with one more outcome at the outer end. -/
def outer (r' : α) : (rs : List α) → History o (rs.length + 1) → Fin o →
    History o ((rs ++ [r']).length + 1)
  | [], u, a => (u.1, a, ())
  | _ :: rs, u, a => (u.1, outer r' rs u.2 a)

/-- Summing the outermost outcome removes the outermost gap and intervention from the
effect. -/
theorem sum_effect_outer (r' : α) (rs : List α) (u : History o (rs.length + 1)) :
    ∑ a, P.effect (rs ++ [r']) (outer r' rs u a) = P.effect rs u := by
  induction rs with
  | nil =>
    change ∑ a, P.branch u.1 (P.gap r' (P.branch a 1)) = P.branch u.1 1
    rw [← map_sum, ← map_sum, P.sum_branch_one, P.gap_one]
  | cons r rs ih =>
    change ∑ a, P.branch u.1 (P.gap r (P.effect (rs ++ [r']) (outer r' rs u.2 a))) =
      P.branch u.1 (P.gap r (P.effect rs u.2))
    rw [← map_sum, ← map_sum, ih]

/-- The outer marginal: summing the outermost outcome of both halves gives the kernel of
the process without the outermost gap and intervention. -/
theorem kernel_outer_marginal (c r' : α) (rs : List α) (u v : History o (rs.length + 1)) :
    ∑ a, ∑ b, P.kernel c (rs ++ [r']) (outer r' rs u a) (outer r' rs v b) =
      P.kernel c rs u v := by
  simp_rw [kernel_apply, S.form_eq_trace_Gamma, effect_conjTranspose]
  simp_rw [← trace_sum, ← Finset.sum_mul, ← map_sum, P.sum_effect_outer, ← Finset.mul_sum,
    ← map_sum, P.sum_effect_outer]

/-- The span of the history effects under a linear map, for a realization and for its
Heisenberg branches and gaps. -/
theorem span_effect (rs : List α) (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Submodule.span ℂ (Set.range fun u => Ψ (P.effect rs u)) =
      Submodule.span ℂ (Set.range fun u =>
        Ψ (FiniteHistoryEffects.effect P.branch (rs.map P.gap) u)) := by
  have h1 : (Set.range fun u => Ψ (P.effect rs u)) = Ψ '' Set.range (P.effect rs) :=
    Set.range_comp Ψ _
  have h2 : (Set.range fun u => Ψ (FiniteHistoryEffects.effect P.branch (rs.map P.gap) u)) =
      Ψ '' Set.range (FiniteHistoryEffects.effect P.branch (rs.map P.gap)) :=
    Set.range_comp Ψ _
  rw [h1, h2, P.range_effect]

/-- When the single-intervention effects span all observables and the central gap is the
square of a surjective map that is symmetric for the form, the space reconstructed from
the chronological weights has the full dimension. -/
theorem finrank_kernel (c : α) (rs : List α)
    (hψ : ∀ A B, S.form (ψ A) B = S.form A (ψ B)) (hc : ∀ A, P.gap c A = ψ (ψ A))
    (hspan : Submodule.span ℂ (Set.range fun k => P.branch k 1) = ⊤)
    (hs : Function.Surjective ψ) :
    Module.finrank ℂ (Space (P.kernel c rs) (P.kernel_posSemidef c rs hψ hc)) =
      Fintype.card n * Fintype.card n := by
  rw [S.finrank_form _ (P.kernel_eq_formKernel c rs hψ hc), P.span_effect,
    FiniteHistoryEffects.span_range_comp_eq_top hs
      (FiniteHistoryEffects.span_effect_eq_top P.branch (rs.map P.gap) P.sum_branch_one
        (fun g hgm => by
          obtain ⟨r, -, rfl⟩ := List.mem_map.mp hgm
          exact P.gap_one r) hspan),
    finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one]

/-- The realization given by an instrument and Kraus channels on the system: the branches
of the instrument are the state maps of the outcomes and the Kraus maps of the channels are
the state maps of the gaps. -/
def ofKraus (I : FiniteInstrument n o) (Φ J : Fin o → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hJ : ∀ k, S.ReversiblePair (Φ k) (J k)) (hI : ∀ a X, I.branch a X = Φ a X)
    (m : α → ℕ) (K : (r : α) → Fin (m r) → Matrix n n ℂ) (hK : ∀ r, IsKrausChannel (K r))
    (φ g : α → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hg : ∀ r, S.ReversiblePair (φ r) (g r))
    (hφ : ∀ r X, krausMap (K r) X = φ r X) : Realization S o α where
  stateBranch := Φ
  branch := J
  branch_pair := hJ
  gapState := φ
  gap := g
  gap_pair := hg
  first := localStep n Unit o I
  first_branch a X := by rw [localStep_branch, lift_branch_joint, hI]
  step r :=
    { count := m r
      evolution := fun k => joint (K r k)
      normalized := isKrausChannel_joint (hK r)
      instrument := I }
  step_branch r a X := by
    change (I.lift Unit).branch a (krausMap (fun k => joint (K r k)) (joint X)) = _
    rw [krausMap_joint, lift_branch_joint, hI, hφ]

end Realization

end SKEFTHawking.FiniteReflectedProcess
