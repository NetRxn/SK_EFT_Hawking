import SKEFTHawking.FiniteStrategyPolicy
import SKEFTHawking.FiniteReflectedSchedule

/-! Reflected strategies with a slice of reset and block dephasing in the gap. At a
diagonal faithful state the Kraus operators of a slice act on states as its schedule state
action, so their Heisenberg map is the schedule action on observables. For every stationary
adaptive tree the kernel of chronological weights of the reflected strategy with a slice in
the gap is therefore the schedule kernel of the effects of the complete histories, and it
is positive semidefinite for every slice. With a slice of twice the duration it is the form
kernel of the effects under the action of the slice, and the reconstructed space has the
full dimension exactly when the effects span all observables. More generally, for any
channel in the gap that acts on states as a whole schedule the kernel is the schedule
kernel of the effects; the slice that carries the accumulated doses of the schedule is
such a channel. With a reset in the gap the kernel has the reset map on observables
inserted and is positive semidefinite; the complete reset gives the product of the weights
of the two histories. -/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace SKEFTHawking.FiniteStrategyReflection
open FinitePositiveKernel FiniteKMSGeometry FiniteDephasingSchedule FiniteReflectedProcess
open QuantumNetwork QuantumNetwork.FiniteInterventionProcess GibbsBlockRelaxation
open FinitePositiveKernel.GibbsObservable (Channel.heisenberg)

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] (ell : κ → n → ℝ)
variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) {o k : ℕ}

/-- The Heisenberg map of the operators of a slice is the action of the slice on
observables. -/
theorem heisenberg_timeKraus (c : Slice) (A : Matrix n n ℂ) :
    Channel.heisenberg (timeKraus ell w c.gamma c.eta c.duration) A =
      observable (diagonalBlockDephasing ell w hw hsum) [c] A :=
  heisenberg_eq_of_dual _ fun X => by
    rw [krausMap_timeKraus ell w hw hsum]
    exact (schedulePair _ [c]).dual A X

/-- For any channel in the gap that acts on states as a schedule, the kernel of the
reflected strategy is the schedule kernel of the effects of the complete histories. -/
theorem kernel_eq_scheduleKernel {S : Root n} (D : Dephasing S) (T : Tree n Unit o k)
    (ho : 0 < o) (hT : Stationary S T) {m : ℕ} (G : Fin m → Matrix n n ℂ)
    (hG : IsKrausChannel G) (s : Schedule) (hφ : ∀ X, krausMap G X = scheduleState D s X) :
    kernel S T ho hT G hG = FiniteDephasingSchedule.kernel D (effect T) s :=
  kernel_eq_insertedKernel_of_dual S T ho hT G hG
    fun A X => by rw [hφ]; exact (schedulePair D s).dual A X

variable (T : Tree n Unit o k) (ho : 0 < o) (hT : Stationary (Root.ofWeights w hw hsum) T)

/-- The kernel of chronological weights of the reflected strategy with one slice of reset
and block dephasing in the gap. -/
def sliceKernel (c : Slice) : Matrix (History o k) (History o k) ℂ :=
  kernel (Root.ofWeights w hw hsum) T ho hT (timeKraus ell w c.gamma c.eta c.duration)
    (time_normalized ell w (fun i => (hw i).le) hsum _ _ _ c.gamma_nonneg c.eta_nonneg
      c.duration_nonneg)

/-- The kernel of the reflected strategy with a slice in the gap is the schedule kernel of
the effects of the complete histories for the one-slice schedule. -/
theorem sliceKernel_eq (c : Slice) :
    sliceKernel ell w hw hsum T ho hT c =
      FiniteDephasingSchedule.kernel (diagonalBlockDephasing ell w hw hsum) (effect T) [c] :=
  kernel_eq_scheduleKernel _ T ho hT _ _ [c] (krausMap_timeKraus ell w hw hsum c)

/-- The kernel of the reflected strategy is positive semidefinite for every slice in the
gap. -/
theorem sliceKernel_posSemidef (c : Slice) :
    (sliceKernel ell w hw hsum T ho hT c).PosSemidef := by
  rw [sliceKernel_eq]
  exact FiniteDephasingSchedule.kernel_posSemidef _ _ _

/-- With a slice of twice the duration in the gap, the kernel of the reflected strategy is
the form kernel of the effects under the action of the slice. -/
theorem sliceKernel_twice (c : Slice) :
    sliceKernel ell w hw hsum T ho hT c.twice =
      (Root.ofWeights w hw hsum).formKernel fun h =>
        observable (diagonalBlockDephasing ell w hw hsum) [c] (effect T h) :=
  kernel_eq_formKernel _ T ho hT _ _ (schedulePair _ [c]).form_symm fun A => by
    rw [heisenberg_timeKraus ell w hw hsum, observable_twice]

/-- The space reconstructed from the kernel with a slice of twice the duration in the gap
has the full dimension exactly when the effects of the complete histories span all
observables. -/
theorem finrank_sliceKernel_iff (c : Slice) :
    Module.finrank ℂ (Space (sliceKernel ell w hw hsum T ho hT c.twice)
        (sliceKernel_posSemidef ell w hw hsum T ho hT c.twice)) =
      Fintype.card n * Fintype.card n ↔ Submodule.span ℂ (Set.range (effect T)) = ⊤ := by
  rw [(Root.ofWeights w hw hsum).finrank_form_eq_iff _
    (sliceKernel_twice ell w hw hsum T ho hT c)]
  constructor
  · intro h
    have hinj : Function.Injective
        (observable (diagonalBlockDephasing ell w hw hsum) [c]) :=
      LinearMap.injective_iff_surjective.mpr (observable_surjective _ [c])
    have hm : (Submodule.span ℂ (Set.range (effect T))).map
        (observable (diagonalBlockDephasing ell w hw hsum) [c]) = ⊤ := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact h
    rw [← Submodule.comap_map_eq_of_injective hinj (Submodule.span ℂ (Set.range (effect T))),
      hm, Submodule.comap_top]
  · exact FiniteHistoryEffects.span_range_comp_eq_top (observable_surjective _ [c])

/-- When the effects of the complete histories span all observables, the space
reconstructed from the kernel with a slice of twice the duration in the gap has the full
dimension. -/
theorem finrank_sliceKernel (c : Slice)
    (hspan : Submodule.span ℂ (Set.range (effect T)) = ⊤) :
    Module.finrank ℂ (Space (sliceKernel ell w hw hsum T ho hT c.twice)
        (sliceKernel_posSemidef ell w hw hsum T ho hT c.twice)) =
      Fintype.card n * Fintype.card n :=
  (finrank_sliceKernel_iff ell w hw hsum T ho hT c).mpr hspan

/-- The kernel of the reflected strategy with the merged slice of a schedule in the gap is
the schedule kernel of the effects of the complete histories. -/
theorem sliceKernel_mergedSlice (s : Schedule) :
    sliceKernel ell w hw hsum T ho hT (mergedSlice s) =
      FiniteDephasingSchedule.kernel (diagonalBlockDephasing ell w hw hsum) (effect T) s :=
  kernel_eq_scheduleKernel _ T ho hT _ _ s fun X => by
    rw [krausMap_timeKraus ell w hw hsum, scheduleState_mergedSlice]

section Reset
variable (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)

include hq hq1 in
/-- The Kraus map of the reset operators that keep the input with weight `q` is the reset
state map at the diagonal state. -/
theorem krausMap_resetKraus (X : Matrix n n ℂ) :
    krausMap (GibbsReset.timeKraus w q) X = (Root.ofWeights w hw hsum).resetState q X := by
  rw [GibbsReset.time_state w (fun i => (hw i).le) q hq hq1, Root.resetState_apply,
    Root.ofWeights_rho]
  rfl

/-- The kernel of chronological weights of the reflected strategy with a reset in the gap
that keeps the input with weight `q`. -/
def resetKernel : Matrix (History o k) (History o k) ℂ :=
  kernel (Root.ofWeights w hw hsum) T ho hT (GibbsReset.timeKraus w q)
    (GibbsReset.time_normalized w (fun i => (hw i).le) hsum q hq hq1)

/-- An entry of the kernel with a reset in the gap is the form of the effect of the
reversed history (row) with the reset map on observables applied to the effect of the
history of the tree (column). -/
theorem resetKernel_apply (u v : History o k) :
    resetKernel w hw hsum T ho hT q hq hq1 u v =
      (Root.ofWeights w hw hsum).form (effect T u)
        ((Root.ofWeights w hw hsum).resetHeisenberg q (effect T v)) :=
  kernel_apply_of_dual _ T ho hT _ _ (fun A X => by
    rw [krausMap_resetKraus w hw hsum q hq hq1]
    exact ((Root.ofWeights w hw hsum).resetPair q).dual A X) u v

/-- With the complete reset in the gap the two halves are independent: an entry of the
kernel is the product of the weights of the two histories in the state. -/
theorem resetKernel_zero (u v : History o k) :
    resetKernel w hw hsum T ho hT 0 le_rfl zero_le_one u v =
      ((Root.ofWeights w hw hsum).rho * effect T u).trace *
        ((Root.ofWeights w hw hsum).rho * effect T v).trace := by
  rw [resetKernel_apply, Root.resetHeisenberg_zero, Root.form_smul_right, Root.form_one_right,
    (effect_isHermitian T u).eq, mul_comm]

/-- With a reset of weight `p * p` in the gap, the kernel is the form kernel of the effects
of the complete histories under the reset of weight `p`. -/
theorem resetKernel_mul_self (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    resetKernel w hw hsum T ho hT (p * p) (mul_nonneg hp hp)
        ((mul_le_mul hp1 hp1 hp zero_le_one).trans_eq (mul_one 1)) =
      (Root.ofWeights w hw hsum).formKernel fun h =>
        (Root.ofWeights w hw hsum).resetHeisenberg p (effect T h) := by
  ext u v
  rw [resetKernel_apply, Root.formKernel_apply, ← Root.resetHeisenberg_comp,
    ((Root.ofWeights w hw hsum).resetPair p).form_symm]

/-- The kernel with a reset in the gap is positive semidefinite for every weight. -/
theorem resetKernel_posSemidef : (resetKernel w hw hsum T ho hT q hq hq1).PosSemidef := by
  have h : (resetKernel w hw hsum T ho hT (Real.sqrt q * Real.sqrt q)
      (mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg q))
      ((mul_le_mul (Real.sqrt_le_one.mpr hq1) (Real.sqrt_le_one.mpr hq1) (Real.sqrt_nonneg q)
        zero_le_one).trans_eq (mul_one 1))).PosSemidef := by
    rw [resetKernel_mul_self w hw hsum T ho hT _ (Real.sqrt_nonneg q)
      (Real.sqrt_le_one.mpr hq1)]
    exact (Root.ofWeights w hw hsum).formKernel_posSemidef _
  have key : ∀ (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1), a = b →
      resetKernel w hw hsum T ho hT a ha ha1 = resetKernel w hw hsum T ho hT b hb hb1 := by
    intro a b ha ha1 hb hb1 hab
    subst hab
    rfl
  rw [← key _ _ _ _ hq hq1 (Real.mul_self_sqrt hq)]
  exact h

end Reset

end SKEFTHawking.FiniteStrategyReflection
