import SKEFTHawking.FiniteMemoryLift
import SKEFTHawking.FiniteDephasingScheduleLindblad
import SKEFTHawking.QuantumNetwork.FiniteFamilyReadout

/-!
Readout of a memory after a reset and dephasing schedule.

A schedule acts on a memory that sits beside a spectator system. Its action on the joint
state is a combination of three maps: the marginal times the stationary state, the lifted
dephasing map, and the identity. For two families of branch states with equal system
marginals at every history, the advantage of a rule after the schedule is `alpha - beta`
times the advantage of the dephased effects plus `beta` times its own, so a rule whose
effects the lifted dephasing map fixes keeps exactly `alpha` times its advantage. When the
lifted dephasing map preserves positivity (`LiftPositive`), the branch distance after the
schedule is at most `alpha` times the branch distance before, and a rule with fixed
effects that attained the branch distance before the schedule has the least error after
it, `(1 - alpha * branchDistance) / 2`. When the lifted dephasing map fixes the branch
differences, the branch distance and the advantage of every rule scale by `alpha`. When it
annihilates them, they scale by `beta`. These two cases do not use positivity of the lift.
The schedule keeps the trace of every branch, so the error of a rule that reads the
history alone does not change. A product with the stationary state does not move, so two
families of such products keep their branch distance under every schedule. The retained
readout is also stated for the branches of two adaptive trees, with the output distance as
branch distance. On the memory alone a traceless Hermitian matrix has after the schedule a
trace norm of at most `alpha` times its own.

`LiftPositive` holds for a dephasing map in Kraus form, for the block expectation of a
signature and for the diagonal part, beside every finite spectator.
-/

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

namespace SKEFTHawking.FiniteRetainedReadout
open FinitePositiveKernel FiniteKMSGeometry FiniteDephasingSchedule FiniteMemoryLift
open QuantumNetwork QuantumNetwork.FiniteFamilyReadout
open QuantumNetwork.FiniteAdaptiveReadoutDiscrimination
open QuantumNetwork.FiniteAdaptiveMapPerturbation
open DiagonalLindblad BlockConditionalExpectation GibbsBlockRelaxation

variable {σ n H : Type*} [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n]
variable {S : Root n} (T : Dephasing S)

/-- On the memory alone, a traceless Hermitian matrix has after the schedule a trace norm of
at most `alpha` times its own. -/
theorem traceNorm_scheduleState_le (s : Schedule) {W : Matrix n n ℂ} (hW : W.IsHermitian)
    (htr : W.trace = 0) :
    QuantumNetwork.traceNorm (scheduleState T s W) ≤ alpha s * QuantumNetwork.traceNorm W := by
  rw [scheduleState_of_trace_eq_zero T s htr]
  exact traceNorm_mix_le (beta_pos s).le (beta_le_alpha s)
    (traceNorm_map_le T.D T.posSemidef T.trace_D hW)

/-- The lifted dephasing map preserves positive semidefinite matrices on the joint system
with spectator `σ`. -/
def LiftPositive (σ : Type*) (T : Dephasing S) : Prop :=
  ∀ Z : Matrix (σ × n) (σ × n) ℂ, Z.PosSemidef → (lift T.D Z).PosSemidef

/-- The state action of a schedule on the memory, beside a spectator system. -/
def retention (s : Schedule) : Matrix (σ × n) (σ × n) ℂ →ₗ[ℂ] Matrix (σ × n) (σ × n) ℂ :=
  lift (scheduleState T s)

omit [Fintype σ] [DecidableEq σ] in
/-- The schedule beside a spectator as a combination of the marginal times the stationary
state, the lifted dephasing map and the identity. -/
theorem retention_apply (s : Schedule) (Z : Matrix (σ × n) (σ × n) ℂ) :
    retention T s Z = (1 - (alpha s : ℂ)) • (marginal Z ⊗ₖ S.rho) +
      ((alpha s : ℂ) - (beta s : ℂ)) • lift T.D Z + (beta s : ℂ) • Z :=
  ext_block fun a b => by
    rw [retention, block_lift, scheduleState, Dephasing.state_convex, block_add, block_add,
      block_smul, block_smul, block_smul, block_kronecker, block_lift, marginal_apply]

omit [Fintype σ] [DecidableEq σ] in
/-- The schedule acts on a product through its memory factor. -/
theorem retention_kronecker (s : Schedule) (A : Matrix σ σ ℂ) (X : Matrix n n ℂ) :
    retention T s (A ⊗ₖ X) = A ⊗ₖ scheduleState T s X :=
  lift_kronecker _ A X

omit [Fintype σ] [DecidableEq σ] in
/-- A product with the stationary state does not move, whatever its system factor. -/
theorem retention_kronecker_rho (s : Schedule) (A : Matrix σ σ ℂ) :
    retention T s (A ⊗ₖ S.rho) = A ⊗ₖ S.rho := by
  rw [retention_kronecker, scheduleState_rho]

omit [Fintype σ] [DecidableEq σ] in
/-- The empty schedule does nothing. -/
theorem retention_nil (Z : Matrix (σ × n) (σ × n) ℂ) : retention T [] Z = Z :=
  ext_block fun a b => by rw [retention, block_lift, scheduleState_nil]

omit [Fintype σ] [DecidableEq σ] in
/-- Concatenated schedules compose. -/
theorem retention_append (s t : Schedule) (Z : Matrix (σ × n) (σ × n) ℂ) :
    retention T (s ++ t) Z = retention T t (retention T s Z) :=
  ext_block fun a b => by
    rw [retention, retention, retention, block_lift, block_lift, block_lift,
      scheduleState_append]

omit [DecidableEq σ] in
/-- The schedule keeps the trace. -/
theorem trace_retention (s : Schedule) (Z : Matrix (σ × n) (σ × n) ℂ) :
    (retention T s Z).trace = Z.trace :=
  trace_lift _ (scheduleState_trace T s) Z

omit [Fintype σ] [DecidableEq σ] in
/-- The schedule keeps the marginal on the system. -/
theorem marginal_retention (s : Schedule) (Z : Matrix (σ × n) (σ × n) ℂ) :
    marginal (retention T s Z) = marginal Z :=
  marginal_lift _ (scheduleState_trace T s) Z

omit [Fintype σ] [DecidableEq σ] in
/-- Under `LiftPositive` the schedule beside a spectator preserves positive semidefinite
matrices. -/
theorem retention_posSemidef [Finite σ] (hT : LiftPositive σ T) (s : Schedule)
    {Z : Matrix (σ × n) (σ × n) ℂ} (hZ : Z.PosSemidef) : (retention T s Z).PosSemidef := by
  rw [retention_apply]
  have h1 : (0 : ℂ) ≤ 1 - (alpha s : ℂ) := by exact_mod_cast sub_nonneg.mpr (alpha_le_one s)
  have h2 : (0 : ℂ) ≤ (alpha s : ℂ) - (beta s : ℂ) := by
    exact_mod_cast sub_nonneg.mpr (beta_le_alpha s)
  have h3 : (0 : ℂ) ≤ (beta s : ℂ) := by exact_mod_cast (beta_pos s).le
  exact (((marginal_posSemidef hZ).kronecker S.rho_posDef.posSemidef).smul h1).add
    ((hT Z hZ).smul h2) |>.add (hZ.smul h3)

omit [Fintype σ] [DecidableEq σ] in
/-- On a matrix with zero marginal the reset part of the schedule drops out. -/
theorem retention_of_marginal_eq_zero (s : Schedule) {W : Matrix (σ × n) (σ × n) ℂ}
    (hm : marginal W = 0) :
    retention T s W = ((alpha s : ℂ) - (beta s : ℂ)) • lift T.D W + (beta s : ℂ) • W := by
  rw [retention_apply, hm, Matrix.zero_kronecker, smul_zero, zero_add]

omit [Fintype σ] [DecidableEq σ] in
/-- A matrix with zero marginal that the lifted dephasing map fixes is scaled by `alpha`. -/
theorem retention_of_fixed (s : Schedule) {W : Matrix (σ × n) (σ × n) ℂ}
    (hm : marginal W = 0) (hD : lift T.D W = W) : retention T s W = (alpha s : ℂ) • W :=
  ext_block fun a b => by
    rw [retention, block_lift, block_smul]
    exact scheduleState_of_centered T s (by rw [← marginal_apply, hm]; rfl)
      (by rw [← block_lift, hD])

omit [Fintype σ] [DecidableEq σ] in
/-- A matrix that the lifted dephasing map annihilates has zero marginal. -/
theorem marginal_eq_zero_of_dephased {W : Matrix (σ × n) (σ × n) ℂ} (hD : lift T.D W = 0) :
    marginal W = 0 := by
  rw [← marginal_lift T.D T.trace_D W, hD, map_zero]

omit [Fintype σ] [DecidableEq σ] in
/-- A matrix that the lifted dephasing map annihilates is scaled by `beta`. -/
theorem retention_of_dephased (s : Schedule) {W : Matrix (σ × n) (σ × n) ℂ}
    (hD : lift T.D W = 0) : retention T s W = (beta s : ℂ) • W :=
  ext_block fun a b => by
    rw [retention, block_lift, block_smul]
    exact scheduleState_of_dephased T s (by rw [← block_lift, hD]; rfl)

/-- Under `LiftPositive`, a Hermitian matrix with zero marginal has after the schedule a
trace norm of at most `alpha` times its own. -/
theorem traceNorm_retention_le (hT : LiftPositive σ T) (s : Schedule)
    {W : Matrix (σ × n) (σ × n) ℂ} (hW : W.IsHermitian) (hm : marginal W = 0) :
    QuantumNetwork.traceNorm (retention T s W) ≤ alpha s * QuantumNetwork.traceNorm W := by
  rw [retention_of_marginal_eq_zero T s hm]
  exact traceNorm_mix_le (beta_pos s).le (beta_le_alpha s)
    (traceNorm_map_le (lift T.D) hT (trace_lift T.D T.trace_D) hW)

omit [DecidableEq σ] in
/-- The lifted dephasing map is its own trace dual. -/
theorem trace_lift_D_mul (W F : Matrix (σ × n) (σ × n) ℂ) :
    (lift T.D W * F).trace = (W * lift T.D F).trace := by
  rw [Matrix.trace_mul_comm, trace_mul_lift T.D T.D T.pair.dual, Matrix.trace_mul_comm]

omit [DecidableEq σ] in
/-- The trace pairing moves the schedule beside a spectator to the lifted observable
action of the same schedule. -/
theorem trace_mul_retention (s : Schedule) (F Z : Matrix (σ × n) (σ × n) ℂ) :
    (F * retention T s Z).trace = (lift (observable T s) F * Z).trace :=
  trace_mul_lift _ _ (schedulePair T s).dual F Z

omit [DecidableEq σ] in
/-- The score of a matrix with zero marginal after the schedule, against any matrix `F`:
`alpha - beta` times its score against the dephased `F` plus `beta` times its score
against `F`. -/
theorem trace_retention_mul (s : Schedule) {W : Matrix (σ × n) (σ × n) ℂ}
    (hm : marginal W = 0) (F : Matrix (σ × n) (σ × n) ℂ) :
    (retention T s W * F).trace =
      ((alpha s : ℂ) - (beta s : ℂ)) * (W * lift T.D F).trace +
        (beta s : ℂ) * (W * F).trace := by
  rw [retention_of_marginal_eq_zero T s hm, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_lift_D_mul, smul_eq_mul,
    smul_eq_mul]

omit [DecidableEq σ] in
/-- Against a matrix that the lifted dephasing map fixes, a matrix with zero marginal
keeps exactly `alpha` times its score. -/
theorem trace_retention_mul_of_fixed (s : Schedule) {W F : Matrix (σ × n) (σ × n) ℂ}
    (hm : marginal W = 0) (hfix : lift T.D F = F) :
    (retention T s W * F).trace = (alpha s : ℂ) * (W * F).trace := by
  rw [trace_retention_mul T s hm, hfix]
  ring

section Family

variable [Fintype H]

/-- The schedule applied to every branch of a family. -/
def retained (s : Schedule) (A : H → Matrix (σ × n) (σ × n) ℂ) :
    H → Matrix (σ × n) (σ × n) ℂ := fun h => retention T s (A h)

omit [Fintype σ] [DecidableEq σ] [Fintype H] in
/-- The difference of two branches after the schedule is the schedule applied to
their difference. -/
theorem retained_sub (s : Schedule) (A B : H → Matrix (σ × n) (σ × n) ℂ) (h : H) :
    retained T s A h - retained T s B h = retention T s (A h - B h) :=
  (map_sub _ _ _).symm

omit [DecidableEq σ] in
/-- The schedule keeps the summed trace of a family. -/
theorem sum_trace_retained (s : Schedule) {A : H → Matrix (σ × n) (σ × n) ℂ}
    (hA : ∑ h, (A h).trace.re = 1) : ∑ h, (retained T s A h).trace.re = 1 := by
  simpa only [retained, trace_retention] using hA

omit [DecidableEq σ] in
/-- Under `LiftPositive` the schedule sends branch families to branch families. -/
theorem isBranchFamily_retained (hT : LiftPositive σ T) (s : Schedule)
    {A : H → Matrix (σ × n) (σ × n) ℂ} (hA : IsBranchFamily A) :
    IsBranchFamily (retained T s A) :=
  isBranchFamily_map _ (fun _ => retention_posSemidef T hT s) (trace_retention T s) hA

omit [DecidableEq σ] in
/-- The schedule keeps the trace of every branch, so a rule that reads the history alone
has the same error before and after it. -/
theorem historyError_retained (s : Schedule) (A B : H → Matrix (σ × n) (σ × n) ℂ)
    (a : H → ℝ) : historyError (retained T s A) (retained T s B) a = historyError A B a :=
  historyError_map _ (trace_retention T s) A B a

/-- Families with the same summed state keep it, so no fixed effect tells them apart after
the schedule. -/
theorem readoutError_retained_const (s : Schedule) {A B : H → Matrix (σ × n) (σ × n) ℂ}
    (hA : ∑ h, (A h).trace.re = 1) (hsum : ∑ h, A h = ∑ h, B h)
    (F : Matrix (σ × n) (σ × n) ℂ) :
    readoutError (retained T s A) (retained T s B) (fun _ => F) = 1 / 2 := by
  refine readoutError_const (sum_trace_retained T s hA) ?_ F
  simp only [retained, ← map_sum, hsum]

/-- Under `LiftPositive`, families with Hermitian differences and equal system marginals
at every history have after the schedule a branch distance of at most `alpha` times their
own. -/
theorem branchDistance_retained_le (hT : LiftPositive σ T) (s : Schedule)
    {A B : H → Matrix (σ × n) (σ × n) ℂ} (hZ : ∀ h, (A h - B h).IsHermitian)
    (hm : ∀ h, marginal (A h) = marginal (B h)) :
    branchDistance (retained T s A) (retained T s B) ≤ alpha s * branchDistance A B := by
  unfold branchDistance
  rw [← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => ?_) zero_le_two
  rw [retained_sub]
  exact traceNorm_retention_le T hT s (hZ h) (by rw [map_sub, hm, sub_self])

omit [DecidableEq σ] in
/-- The advantage of a rule after the schedule is the advantage, before the schedule, of
the effects carried through the lifted observable action. No condition on the families. -/
theorem advantage_retained_observable (s : Schedule) (A B F : H → Matrix (σ × n) (σ × n) ℂ) :
    advantage (retained T s A) (retained T s B) F =
      advantage A B fun h => lift (observable T s) (F h) :=
  advantage_map _ _ (trace_mul_retention T s) A B F

omit [DecidableEq σ] in
/-- With equal system marginals, the advantage of any rule after the schedule is
`alpha - beta` times the advantage of the dephased effects plus `beta` times its own. -/
theorem advantage_retained (s : Schedule) {A B : H → Matrix (σ × n) (σ × n) ℂ}
    (hm : ∀ h, marginal (A h) = marginal (B h)) (F : H → Matrix (σ × n) (σ × n) ℂ) :
    advantage (retained T s A) (retained T s B) F =
      (alpha s - beta s) * advantage A B (fun h => lift T.D (F h)) +
        beta s * advantage A B F := by
  unfold advantage
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [retained_sub, trace_retention_mul T s (by rw [map_sub, hm, sub_self]),
    ← Complex.ofReal_sub, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

omit [DecidableEq σ] in
/-- With equal system marginals, a rule whose effects the lifted dephasing map fixes keeps
exactly `alpha` times its advantage. -/
theorem advantage_retained_of_fixed (s : Schedule) {A B F : H → Matrix (σ × n) (σ × n) ℂ}
    (hm : ∀ h, marginal (A h) = marginal (B h)) (hfix : ∀ h, lift T.D (F h) = F h) :
    advantage (retained T s A) (retained T s B) F = alpha s * advantage A B F := by
  rw [advantage_retained T s hm, show (fun h => lift T.D (F h)) = F from funext hfix]
  ring

/-- Retained readout, under `LiftPositive`. Two branch families have equal system
marginals at every history, and a rule whose effects the lifted dephasing map fixes
attains their branch distance. After the schedule the branch distance is `alpha` times as
large, the same rule has the least error among all rules, and that error is
`(1 - alpha * branchDistance) / 2`. -/
theorem retained_isLeast (hT : LiftPositive σ T) (s : Schedule)
    {A B F : H → Matrix (σ × n) (σ × n) ℂ} (hA : IsBranchFamily A) (hB : IsBranchFamily B)
    (hm : ∀ h, marginal (A h) = marginal (B h)) (hF : ∀ h, IsBinaryPOVM (F h))
    (hfix : ∀ h, lift T.D (F h) = F h) (hopt : advantage A B F = branchDistance A B) :
    branchDistance (retained T s A) (retained T s B) = alpha s * branchDistance A B ∧
      readoutError (retained T s A) (retained T s B) F =
        (1 - alpha s * branchDistance A B) / 2 ∧
      IsLeast {x : ℝ | ∃ G : H → Matrix (σ × n) (σ × n) ℂ, (∀ h, IsBinaryPOVM (G h)) ∧
        readoutError (retained T s A) (retained T s B) G = x}
        ((1 - alpha s * branchDistance A B) / 2) :=
  isLeast_of_retained_advantage (isBranchFamily_retained T hT s hA)
    (isBranchFamily_retained T hT s hB) hF hopt
    (branchDistance_retained_le T hT s (sub_isHermitian hA hB) hm)
    (advantage_retained_of_fixed T s hm hfix)

omit [Fintype σ] [DecidableEq σ] [Fintype H] in
/-- When the lifted dephasing map fixes the branch differences and the system marginals
agree, the schedule scales every branch difference by `alpha`. -/
theorem retained_sub_of_fixed (s : Schedule) {A B : H → Matrix (σ × n) (σ × n) ℂ}
    (hm : ∀ h, marginal (A h) = marginal (B h))
    (hD : ∀ h, lift T.D (A h - B h) = A h - B h) (h : H) :
    retained T s A h - retained T s B h = (alpha s : ℂ) • (A h - B h) := by
  rw [retained_sub, retention_of_fixed T s (by rw [map_sub, hm, sub_self]) (hD h)]

omit [Fintype σ] [DecidableEq σ] [Fintype H] in
/-- When the lifted dephasing map annihilates the branch differences, the schedule scales
every branch difference by `beta`. -/
theorem retained_sub_of_dephased (s : Schedule) {A B : H → Matrix (σ × n) (σ × n) ℂ}
    (hD : ∀ h, lift T.D (A h - B h) = 0) (h : H) :
    retained T s A h - retained T s B h = (beta s : ℂ) • (A h - B h) := by
  rw [retained_sub, retention_of_dephased T s (hD h)]

/-- Branch families with equal system marginals whose differences the lifted dephasing
map fixes: after the schedule the branch distance and the advantage of every rule are
`alpha` times as large, and the least error is `(1 - alpha * branchDistance) / 2`. -/
theorem retained_isLeast_of_fixed (s : Schedule)
    {A B : H → Matrix (σ × n) (σ × n) ℂ} (hA : IsBranchFamily A) (hB : IsBranchFamily B)
    (hm : ∀ h, marginal (A h) = marginal (B h))
    (hD : ∀ h, lift T.D (A h - B h) = A h - B h) :
    branchDistance (retained T s A) (retained T s B) = alpha s * branchDistance A B ∧
      (∀ F : H → Matrix (σ × n) (σ × n) ℂ,
        advantage (retained T s A) (retained T s B) F = alpha s * advantage A B F) ∧
      IsLeast {x : ℝ | ∃ G : H → Matrix (σ × n) (σ × n) ℂ, (∀ h, IsBinaryPOVM (G h)) ∧
        readoutError (retained T s A) (retained T s B) G = x}
        ((1 - alpha s * branchDistance A B) / 2) :=
  isLeast_of_sub_eq_smul (alpha_pos s).le (sub_isHermitian hA hB) (sum_trace_sub hA hB)
    (sum_trace_retained T s hA.2) (retained_sub_of_fixed T s hm hD)

/-- Branch families whose differences the lifted dephasing map annihilates: after the
schedule the branch distance and the advantage of every rule are `beta` times as large,
and the least error is `(1 - beta * branchDistance) / 2`. -/
theorem retained_isLeast_of_dephased (s : Schedule)
    {A B : H → Matrix (σ × n) (σ × n) ℂ} (hA : IsBranchFamily A) (hB : IsBranchFamily B)
    (hD : ∀ h, lift T.D (A h - B h) = 0) :
    branchDistance (retained T s A) (retained T s B) = beta s * branchDistance A B ∧
      (∀ F : H → Matrix (σ × n) (σ × n) ℂ,
        advantage (retained T s A) (retained T s B) F = beta s * advantage A B F) ∧
      IsLeast {x : ℝ | ∃ G : H → Matrix (σ × n) (σ × n) ℂ, (∀ h, IsBinaryPOVM (G h)) ∧
        readoutError (retained T s A) (retained T s B) G = x}
        ((1 - beta s * branchDistance A B) / 2) :=
  isLeast_of_sub_eq_smul (beta_pos s).le (sub_isHermitian hA hB) (sum_trace_sub hA hB)
    (sum_trace_retained T s hA.2) (retained_sub_of_dephased T s hD)

omit [Fintype σ] [DecidableEq σ] [Fintype H] in
/-- A family of products with the stationary state does not move. -/
theorem retained_kronecker_rho (s : Schedule) (a : H → Matrix σ σ ℂ) :
    retained T s (fun h => a h ⊗ₖ S.rho) = fun h => a h ⊗ₖ S.rho :=
  funext fun h => retention_kronecker_rho T s (a h)

/-- Two families of products with the stationary state keep their branch distance under
every schedule. -/
theorem branchDistance_retained_kronecker_rho (s : Schedule) (a b : H → Matrix σ σ ℂ) :
    branchDistance (retained T s fun h => a h ⊗ₖ S.rho) (retained T s fun h => b h ⊗ₖ S.rho) =
      branchDistance (fun h => a h ⊗ₖ S.rho) fun h => b h ⊗ₖ S.rho := by
  rw [retained_kronecker_rho, retained_kronecker_rho]

end Family

section Tree

open QuantumNetwork.FiniteInterventionProcess

variable {o k : ℕ}

/-- Retained readout of two adaptive trees whose memory then undergoes a schedule, under
`LiftPositive`. The branches have equal system marginals at every history, and a rule
whose effects the lifted dephasing map fixes attains the output distance. After the
schedule the branch distance is `alpha` times the output distance, the same rule has the
least error among all rules, and that error is `(1 - alpha * outputDistance) / 2`. -/
theorem tree_retained_isLeast (hT : LiftPositive σ T) (s : Schedule) (U V : Tree σ n o k)
    {X Y : Matrix (σ × n) (σ × n) ℂ} (hX : IsDensityOperator X) (hY : IsDensityOperator Y)
    {F : History o k → Matrix (σ × n) (σ × n) ℂ}
    (hm : ∀ h, marginal (run σ n o U h X) = marginal (run σ n o V h Y))
    (hF : ∀ h, IsBinaryPOVM (F h)) (hfix : ∀ h, lift T.D (F h) = F h)
    (hopt : advantage (fun h => run σ n o U h X) (fun h => run σ n o V h Y) F =
      outputDistance σ n o U V X Y) :
    branchDistance (retained T s fun h => run σ n o U h X)
        (retained T s fun h => run σ n o V h Y) = alpha s * outputDistance σ n o U V X Y ∧
      readoutError (retained T s fun h => run σ n o U h X)
        (retained T s fun h => run σ n o V h Y) F =
        (1 - alpha s * outputDistance σ n o U V X Y) / 2 ∧
      IsLeast {x : ℝ | ∃ G : History o k → Matrix (σ × n) (σ × n) ℂ,
        (∀ h, IsBinaryPOVM (G h)) ∧
        readoutError (retained T s fun h => run σ n o U h X)
          (retained T s fun h => run σ n o V h Y) G = x}
        ((1 - alpha s * outputDistance σ n o U V X Y) / 2) :=
  retained_isLeast T hT s (run_family U hX) (run_family V hY) hm hF hfix hopt

end Tree

section Instances

omit [Fintype σ] [DecidableEq σ] in
/-- A dephasing map in Kraus form satisfies `LiftPositive` beside every finite spectator. -/
theorem liftPositive_of_kraus [Finite σ] {m : ℕ} (K : Fin m → Matrix n n ℂ)
    (hK : ∀ X, T.D X = krausMap K X) : LiftPositive σ T :=
  fun _ hZ => lift_posSemidef_of_kraus K T.D hK hZ

variable {κ : Type*} [Fintype κ] (ell : κ → n → ℝ)

omit [Fintype σ] [DecidableEq σ] in
/-- The lifted block expectation of a signature is the block expectation of the signature
read from the memory index. -/
theorem lift_blockDephasing (S₀ : Root n) (hR : blockExpectation ell S₀.R = S₀.R)
    (Z : Matrix (σ × n) (σ × n) ℂ) :
    lift (blockDephasing ell S₀ hR).D Z =
      blockExpectation (fun r (p : σ × n) => ell r p.2) Z := by
  ext p q
  change (blockDephasing ell S₀ hR).D (block Z p.1 q.1) p.2 q.2 = _
  rw [blockDephasing_D]
  rfl

omit [Fintype σ] [DecidableEq σ] in
/-- The block expectation of a signature satisfies `LiftPositive` beside every finite
spectator. -/
theorem liftPositive_blockDephasing [Finite σ] (S₀ : Root n)
    (hR : blockExpectation ell S₀.R = S₀.R) :
    LiftPositive σ (blockDephasing ell S₀ hR) :=
  liftPositive_of_kraus _ (blockKraus ell) fun X => by
    rw [blockDephasing_D, blockKraus_action]

omit [Fintype σ] [DecidableEq σ] [Fintype n] in
/-- The lifted diagonal part keeps the entries with equal memory indices. -/
theorem lift_diagonalPart (Z : Matrix (σ × n) (σ × n) ℂ) (p q : σ × n) :
    lift diagonalPart Z p q = if p.2 = q.2 then Z p q else 0 := by
  change diagonalPart (block Z p.1 q.1) p.2 q.2 = _
  rw [diagonalPart_apply, Matrix.diagonal_apply]
  split_ifs with h
  · rw [block_apply]
    congr 2
  · rfl

/-- The projector onto the memory basis state `e`, beside the spectator. -/
def memoryProjector (e : n) : Matrix (σ × n) (σ × n) ℂ :=
  Matrix.diagonal fun p => if p.2 = e then 1 else 0

/-- The lifted diagonal part is the pinching by the memory basis projectors. -/
theorem lift_diagonalPart_eq_sum (Z : Matrix (σ × n) (σ × n) ℂ) :
    lift diagonalPart Z = ∑ e, (memoryProjector e)ᴴ * Z * memoryProjector e := by
  ext p q
  have hentry (e : n) : ((memoryProjector e)ᴴ * Z * memoryProjector e :
      Matrix (σ × n) (σ × n) ℂ) p q = if p.2 = e ∧ q.2 = e then Z p q else 0 := by
    unfold memoryProjector
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hp : p.2 = e <;> by_cases hq : q.2 = e <;> simp [hp, hq]
  rw [lift_diagonalPart, Matrix.sum_apply]
  simp only [hentry]
  by_cases hpq : p.2 = q.2
  · simp [hpq]
  · have hne : ∀ e, ¬(p.2 = e ∧ q.2 = e) := fun e h => hpq (h.1.trans h.2.symm)
    simp [hne, hpq]

omit [Fintype σ] [DecidableEq σ] [Fintype n] in
/-- The lifted diagonal part preserves positive semidefinite matrices beside every finite
spectator. -/
theorem lift_diagonalPart_posSemidef [Finite σ] [Finite n] {Z : Matrix (σ × n) (σ × n) ℂ}
    (hZ : Z.PosSemidef) : (lift diagonalPart Z).PosSemidef := by
  classical
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite n
  rw [lift_diagonalPart_eq_sum]
  exact Matrix.posSemidef_sum _ fun e _ => hZ.conjTranspose_mul_mul_same _

variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)

omit [Fintype σ] [DecidableEq σ] in
/-- For a diagonal faithful state the block expectation of a signature satisfies
`LiftPositive` beside every finite spectator. -/
theorem liftPositive_diagonalBlockDephasing [Finite σ] :
    LiftPositive σ (diagonalBlockDephasing ell w hw hsum) :=
  liftPositive_blockDephasing ell _ _

omit [Fintype σ] [DecidableEq σ] in
/-- The diagonal part of a diagonal faithful state satisfies `LiftPositive` beside every
finite spectator. -/
theorem liftPositive_diagonalDephasing [Finite σ] :
    LiftPositive σ (diagonalDephasing w hw hsum) :=
  fun _ hZ => lift_diagonalPart_posSemidef hZ

end Instances

end SKEFTHawking.FiniteRetainedReadout
