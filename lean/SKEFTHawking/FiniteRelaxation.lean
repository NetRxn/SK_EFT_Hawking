import SKEFTHawking.FiniteKMSComparison
import SKEFTHawking.FiniteRetainedReadout
import SKEFTHawking.FiniteStrategyPreparation

/-! Relaxation of states under reset and dephasing, and its limits beside a spectator.

A schedule of reset and dephasing does not move two inputs of equal trace apart when their
difference is Hermitian. The trace distance of the outputs is at most `alpha`, the reset
scalar of the schedule, times that of the inputs, and `alpha` is below one exactly when the
reset dose is positive. The factor is exactly `alpha` when the dephasing map fixes the
difference of the inputs, and exactly `beta` when it annihilates the difference. A reflected
process run from a preparation that has waited through a schedule therefore has a table
within `alpha` times the initial trace distance of its stationary table.

A positive reset dose makes the output of every nonzero positive semidefinite input positive
definite, leaves only the multiples of the state fixed, and keeps the norm of a class only
when its observable is a multiple of the identity. Along schedules whose reset dose
tends to infinity, the trace distance of every density operator from the state tends to zero.

A map on a memory alone does not bring two states of the system closer: beside a memory
state that it sends to a state, the trace distance of the system states is kept. So when the
system has two distinct states, no factor below one bounds the joint trace distance. -/

noncomputable section
open Matrix
open scoped ComplexOrder Kronecker

namespace SKEFTHawking.FiniteDephasingSchedule
open FiniteKMSGeometry QuantumNetwork

variable {n : Type*} [Fintype n] [DecidableEq n] {S : Root n} (T : Dephasing S)

/-- A schedule contracts the trace distance of two inputs of equal trace with a Hermitian
difference by its reset scalar. -/
theorem traceDist_scheduleState_le (s : Schedule) {X Y : Matrix n n ℂ}
    (hXY : (X - Y).IsHermitian) (ht : X.trace = Y.trace) :
    traceDist (scheduleState T s X) (scheduleState T s Y) ≤ alpha s * traceDist X Y := by
  have h := FiniteRetainedReadout.traceNorm_scheduleState_le T s hXY
    (by rw [trace_sub, ht, sub_self])
  rw [map_sub] at h
  unfold traceDist
  linarith

/-- When the dephasing map fixes the difference of two inputs of equal trace, a schedule
scales their trace distance by exactly its reset scalar. -/
theorem traceDist_scheduleState_of_centered (s : Schedule) {X Y : Matrix n n ℂ}
    (ht : X.trace = Y.trace) (hD : T.D (X - Y) = X - Y) :
    traceDist (scheduleState T s X) (scheduleState T s Y) = alpha s * traceDist X Y := by
  unfold traceDist
  rw [← map_sub, scheduleState_of_centered T s (by rw [trace_sub, ht, sub_self]) hD,
    traceNorm_smul_nonneg (alpha_pos s).le]
  ring

/-- When the dephasing map annihilates the difference of two inputs, a schedule scales their
trace distance by exactly its dephasing scalar. -/
theorem traceDist_scheduleState_of_dephased (s : Schedule) {X Y : Matrix n n ℂ}
    (hD : T.D (X - Y) = 0) :
    traceDist (scheduleState T s X) (scheduleState T s Y) = beta s * traceDist X Y := by
  unfold traceDist
  rw [← map_sub, scheduleState_of_dephased T s hD, traceNorm_smul_nonneg (beta_pos s).le]
  ring

/-- The reset mixture toward the state scales the trace distance of inputs of equal trace by
exactly its nonnegative retention. -/
theorem traceDist_resetState (S : Root n) {q : ℝ} (hq : 0 ≤ q) {X Y : Matrix n n ℂ}
    (ht : X.trace = Y.trace) :
    traceDist (S.resetState q X) (S.resetState q Y) = q * traceDist X Y := by
  have h : S.resetState q X - S.resetState q Y = (q : ℂ) • (X - Y) := by
    rw [Root.resetState_apply, Root.resetState_apply, ht]
    module
  unfold traceDist
  rw [h, traceNorm_smul_nonneg hq]
  ring

/-- A state map with nonnegative scalars, the larger below one, sends a positive semidefinite
input of positive trace to a positive definite output. -/
theorem Dephasing.state_posDef {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a < 1)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (ht : 0 < X.trace) : (T.state a b X).PosDef := by
  have h1 : (0 : ℂ) < 1 - (a : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.zero_lt_real.mpr (sub_pos.mpr ha)
  have h2 : (0 : ℂ) ≤ (a : ℂ) - (b : ℂ) := by
    rw [← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr hba)
  rw [T.state_convex, add_assoc]
  exact ((S.rho_posDef.smul ht).smul h1).add_posSemidef
    (((T.posSemidef X hX).smul h2).add (hX.smul (Complex.zero_le_real.mpr hb)))

/-- The reset scalar of a schedule is below one exactly when its reset dose is positive. -/
theorem alpha_lt_one_iff (s : Schedule) : alpha s < 1 ↔ 0 < resetDose s := by
  rw [alpha, Real.exp_lt_one_iff, neg_lt_zero]

/-- A schedule with a positive reset dose sends every nonzero positive semidefinite matrix to
a positive definite one. -/
theorem scheduleState_posDef {s : Schedule} (hs : 0 < resetDose s) {X : Matrix n n ℂ}
    (hX : X.PosSemidef) (h0 : X ≠ 0) : (scheduleState T s X).PosDef :=
  T.state_posDef (beta_pos s).le (beta_le_alpha s) ((alpha_lt_one_iff s).mpr hs) hX
    (hX.trace_nonneg.lt_of_ne fun h => h0 (hX.trace_eq_zero_iff.mp h.symm))

/-- With a positive reset dose the fixed inputs are the multiples of the state. -/
theorem scheduleState_eq_self_iff {s : Schedule} (hs : 0 < resetDose s) (X : Matrix n n ℂ) :
    scheduleState T s X = X ↔ X = X.trace • S.rho := by
  have ha := (alpha_lt_one_iff s).mpr hs
  have hb := (beta_le_alpha s).trans_lt ha
  refine ⟨fun h => ?_, fun h => by rw [h, map_smul, scheduleState_rho]⟩
  have hD : T.D (scheduleState T s X) = T.D X := by rw [h]
  rw [scheduleState, T.state_apply] at h hD
  simp only [map_add, map_sub, map_smul, T.D_rho, T.idem, sub_self, smul_zero, add_zero] at hD
  have h1 : ((1 : ℂ) - alpha s) • (T.D X - X.trace • S.rho) = 0 := by
    rw [sub_smul, one_smul, sub_sub, hD, sub_self]
  have h2 := (smul_eq_zero.mp h1).resolve_left (by
    exact_mod_cast (sub_pos.mpr ha).ne')
  have h3 : ((1 : ℂ) - beta s) • (X - T.D X) = 0 := by
    rw [h2, smul_zero, add_zero, ← sub_eq_zero.mp h2] at h
    rw [sub_smul, one_smul, sub_sub, h, sub_self]
  have h4 := (smul_eq_zero.mp h3).resolve_left (by
    exact_mod_cast (sub_pos.mpr hb).ne')
  rw [sub_eq_zero.mp h4, sub_eq_zero.mp h2]
  simp [S.rho_trace]

/-- A schedule keeps density operators. -/
theorem isDensityOperator_scheduleState (s : Schedule) {X : Matrix n n ℂ}
    (hX : IsDensityOperator X) : IsDensityOperator (scheduleState T s X) :=
  ⟨scheduleState_posSemidef T s hX.1, by rw [scheduleState_trace, hX.2]⟩

/-- After a schedule the trace distance of a density operator from the state is at most the
reset scalar times the initial one. -/
theorem traceDist_scheduleState_rho_le (s : Schedule) {X : Matrix n n ℂ}
    (hX : IsDensityOperator X) :
    traceDist (scheduleState T s X) S.rho ≤ alpha s * traceDist X S.rho := by
  have h := traceDist_scheduleState_le T s (hX.1.isHermitian.sub S.rho_posDef.isHermitian)
    (by rw [hX.2, S.rho_trace])
  rwa [scheduleState_rho] at h

/-- Along schedules whose reset dose tends to infinity, the trace distance of every density
operator from the state tends to zero. -/
theorem tendsto_traceDist_scheduleState_rho {ι : Type*} {l : Filter ι} {s : ι → Schedule}
    (hs : Filter.Tendsto (fun i => resetDose (s i)) l Filter.atTop) {X : Matrix n n ℂ}
    (hX : IsDensityOperator X) :
    Filter.Tendsto (fun i => traceDist (scheduleState T (s i) X) S.rho) l (nhds 0) := by
  refine squeeze_zero (fun i => traceDist_nonneg _ _)
    (fun i => traceDist_scheduleState_rho_le T (s i) hX) ?_
  rw [← zero_mul (traceDist X S.rho)]
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hs).mul_const _

section Transfer
open FinitePositiveKernel FiniteKMSSectors

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable (hE : ∀ u, expectation S (M u) ∈ Submodule.span ℂ (Set.range M))
variable (hD : ∀ u, T.D (M u) ∈ Submodule.span ℂ (Set.range M))

/-- With a positive reset dose a schedule keeps the norm of a class exactly when its
observable is a multiple of the identity. -/
theorem norm_scheduleTransfer_eq_iff {s : Schedule} (hs : 0 < resetDose s) (z : Space K hK) :
    ‖scheduleTransfer T hK hKM hE hD s z‖ = ‖z‖ ↔
      S.coordinates hK hKM z = (S.rho * S.coordinates hK hKM z).trace • 1 := by
  have ha := (alpha_lt_one_iff s).mpr hs
  have hb := (beta_le_alpha s).trans_lt ha
  have hna : ‖(alpha s : ℂ)‖ = alpha s := by
    rw [Complex.norm_real, Real.norm_of_nonneg (alpha_pos s).le]
  have hnb : ‖(beta s : ℂ)‖ = beta s := by
    rw [Complex.norm_real, Real.norm_of_nonneg (beta_pos s).le]
  have hc : ∀ k : Fin 3, ‖(![1, (alpha s : ℂ), (beta s : ℂ)] : Fin 3 → ℂ) k‖ ≤ 1 := by
    intro k
    fin_cases k
    · simp
    · exact hna.le.trans ha.le
    · exact hnb.le.trans hb.le
  refine (T.sectors.norm_transfer_eq_iff hK hKM (T.sector_mem_span hE hD) hc z).trans ?_
  generalize S.coordinates hK hKM z = A
  rw [← expectation_apply]
  constructor
  · intro h
    have h1 : T.D A - expectation S A = 0 := h 1 (hna.trans_lt ha)
    have h2 : A - T.D A = 0 := h 2 (hnb.trans_lt hb)
    rw [← sub_eq_zero.mp h1, ← sub_eq_zero.mp h2]
  · intro h k hk
    have hDA : T.D A = A := by rw [h, T.D_expectation]
    fin_cases k
    · simp at hk
    · change T.D A - expectation S A = 0
      rw [hDA, ← h, sub_self]
    · change A - T.D A = 0
      rw [hDA, sub_self]

end Transfer

end SKEFTHawking.FiniteDephasingSchedule

namespace SKEFTHawking.FiniteStrategyReflection
open FinitePositiveKernel FiniteKMSGeometry FiniteDephasingSchedule
open QuantumNetwork QuantumNetwork.FiniteInterventionProcess

variable {n : Type*} [Fintype n] [DecidableEq n] {o k : ℕ}
variable (S : Root n) (T : Tree n Unit o k) (ho : 0 < o) (hT : Stationary S T)
variable (Gs : List (Unread n)) (D : Dephasing S) (s : Schedule)
variable {σ : Matrix n n ℂ}

/-- After a schedule the table of the reflected process run from a preparation is within the
reset scalar times the initial trace distance of the stationary table, entry by entry. -/
theorem norm_preparedKernel_schedule_sub_le (hσ : IsDensityOperator σ) (u v : History o k) :
    ‖preparedKernel S T ho hT Gs (scheduleState D s σ) u v - appendedKernel S T ho hT Gs u v‖ ≤
      alpha s * traceDist σ S.rho := by
  rw [← preparedKernel_rho]
  exact (norm_preparedKernel_sub_le S T ho hT Gs (isDensityOperator_scheduleState D s hσ)
    ⟨S.rho_posDef.posSemidef, S.rho_trace⟩ u v).trans (traceDist_scheduleState_rho_le D s hσ)

/-- After a schedule the total variation between the two tables is at most the reset scalar
times the initial trace distance. -/
theorem sum_norm_preparedKernel_schedule_sub_le (hσ : IsDensityOperator σ) :
    (∑ u, ∑ v, ‖preparedKernel S T ho hT Gs (scheduleState D s σ) u v -
      appendedKernel S T ho hT Gs u v‖) / 2 ≤ alpha s * traceDist σ S.rho := by
  rw [← preparedKernel_rho]
  exact (sum_norm_preparedKernel_sub_le S T ho hT Gs (isDensityOperator_scheduleState D s hσ)
    ⟨S.rho_posDef.posSemidef, S.rho_trace⟩).trans (traceDist_scheduleState_rho_le D s hσ)

end SKEFTHawking.FiniteStrategyReflection

namespace SKEFTHawking.FiniteMemoryLift
open QuantumNetwork
open QuantumNetwork.FiniteAdaptiveProcessRobustness (traceDist_tensor_right)

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

/-- Two distinct matrices with a Hermitian difference have positive trace distance. -/
theorem traceDist_pos_of_ne {A B : Matrix S S ℂ} (h : (A - B).IsHermitian) (hne : A ≠ B) :
    0 < traceDist A B := by
  refine (traceDist_nonneg A B).lt_of_ne fun h0 => hne (sub_eq_zero.mp ?_)
  have h1 : QuantumNetwork.traceNorm (A - B) = 0 := by unfold traceDist at h0; linarith
  rw [traceNorm_hermitian h, Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _] at h1
  exact h.eigenvalues_eq_zero_iff.mp (funext fun i => abs_eq_zero.mp (h1 i (Finset.mem_univ i)))

/-- A map on the memory keeps the trace distance of two system matrices beside a memory
matrix that it sends to a density operator. -/
theorem traceDist_lift_kronecker (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ) {X : Matrix E E ℂ}
    (hX : IsDensityOperator (Φ X)) (A B : Matrix S S ℂ) :
    traceDist (lift Φ (A ⊗ₖ X)) (lift Φ (B ⊗ₖ X)) = traceDist A B := by
  rw [lift_kronecker, lift_kronecker, traceDist_tensor_right hX]

/-- No factor below one bounds the joint trace distance after a map on the memory alone, as
soon as the map sends one density operator to a density operator and the system has two
distinct states. -/
theorem exists_not_traceDist_lift_le (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ)
    {X : Matrix E E ℂ} (hX : IsDensityOperator X) (hΦ : IsDensityOperator (Φ X))
    {A B : Matrix S S ℂ} (hA : IsDensityOperator A) (hB : IsDensityOperator B)
    (hAB : A ≠ B) {c : ℝ} (hc : c < 1) :
    ∃ Z W : Matrix (S × E) (S × E) ℂ, IsDensityOperator Z ∧ IsDensityOperator W ∧
      c * traceDist Z W < traceDist (lift Φ Z) (lift Φ W) := by
  have hk {C : Matrix S S ℂ} (hC : IsDensityOperator C) : IsDensityOperator (C ⊗ₖ X) :=
    ⟨hC.1.kronecker hX.1, by rw [trace_kronecker, hC.2, hX.2, one_mul]⟩
  refine ⟨A ⊗ₖ X, B ⊗ₖ X, hk hA, hk hB, ?_⟩
  have := traceDist_pos_of_ne (hA.1.isHermitian.sub hB.1.isHermitian) hAB
  rw [traceDist_lift_kronecker Φ hΦ, traceDist_tensor_right hX]
  nlinarith

/-- The same for a positive trace-preserving map on a nonempty memory, which needs no named
memory state. -/
theorem exists_not_traceDist_lift_le_of_positive [Nonempty E]
    (Φ : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ) (hpos : ∀ X, X.PosSemidef → (Φ X).PosSemidef)
    (htr : ∀ X, (Φ X).trace = X.trace) {A B : Matrix S S ℂ} (hA : IsDensityOperator A)
    (hB : IsDensityOperator B) (hAB : A ≠ B) {c : ℝ} (hc : c < 1) :
    ∃ Z W : Matrix (S × E) (S × E) ℂ, IsDensityOperator Z ∧ IsDensityOperator W ∧
      c * traceDist Z W < traceDist (lift Φ Z) (lift Φ W) := by
  obtain ⟨e⟩ := ‹Nonempty E›
  have hX : IsDensityOperator (single e e (1 : ℂ)) := by
    refine ⟨?_, by simp⟩
    rw [← diagonal_single]
    exact PosSemidef.diagonal fun i => by by_cases h : i = e <;> simp [h]
  exact exists_not_traceDist_lift_le Φ hX ⟨hpos _ hX.1, by rw [htr, hX.2]⟩ hA hB hAB hc

end SKEFTHawking.FiniteMemoryLift
