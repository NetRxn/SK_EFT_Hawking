import SKEFTHawking.QuantumCrooks.NoisyWork
import SKEFTHawking.QuantumCrooks.ConcreteComplex

/-!
# When a state-independent measurement of work exists

A system with Hamiltonian `H₀ = diag E₀` is driven by a unitary `U` and has the final Hamiltonian
`diag E₁`. Seen at the start, the final Hamiltonian is `K = Uᴴ diag(E₁) U` (`pulledBack`). The
two-point law from the level `i` gives the work `W` the probability
`p(W | i) = ∑_f [E₁ f - E₀ i = W] |U f i|²` (`workLaw`).

A measurement of work that does not depend on the state is a finite family of positive semidefinite
matrices `M_W` with sum one (`WorkPOVM`). Two things are asked of it: on states that are diagonal in
the basis of `H₀` it gives the two-point law (`AgreesTwoPoint`), and for every state its mean is the
change of the mean energy (`HasRightMean`).

## Main results

* `exists_iff_commute`: such a measurement exists exactly when `K` commutes with `H₀`. There is no
  condition on the spectra, and the dimension is any finite one.
* `effect_unique`: if it exists it is unique.
* `third_moment`: for every protocol, the diagonal entry of `(K - H₀)³` differs from the third
  moment of the two-point law by `-∑_j |K i j|² (E₀ j - E₀ i)`. The first two moments agree
  (`first_moment`, `second_moment`).
* `mean_gap`: true mean minus two-point mean is `Tr (K (ρ - diag ρ))`, for every matrix `ρ`.
  `mean_agree_iff`: the two agree for every state exactly when `K` is diagonal.
* `jarzynski`, `second_law`: the Jarzynski equality for the grouped law of `FiniteWork`, and
  `ΔF ≤ ⟨W⟩` for the true mean energy change of a Gibbs start.
* `qubit_noGo`: the qubit protocol of `ConcreteComplex` has no such measurement. `swap_exists` and
  `degenerate_exists` are protocols with `U ≠ 1` that have one. In the second, `K` is not diagonal.

## Scope and sources

The no-go theorem is due to M. Perarnau-Llobet, E. Bäumer, K. V. Hovhannisyan, M. Huber and
A. Acín, Phys. Rev. Lett. 118, 070601 (2017). The equality is due to C. Jarzynski, Phys. Rev. Lett.
78, 2690 (1997), for classical systems, and in the version with two energy measurements to
J. Kurchan, arXiv:cond-mat/0007360 (2000), and H. Tasaki, arXiv:cond-mat/0009244 (2000). All are
cited from memory and the proofs do not rely on them. The hypotheses of the published no-go theorem
have not been compared with the ones used here. No novelty is claimed.
-/

noncomputable section

namespace SKEFTHawking.QuantumCrooks.WorkMeasurement

open Matrix FiniteTPM QuantumNetwork
open FinitePositiveKernel.GibbsReset FinitePositiveKernel.DiagonalLindblad
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
variable (U : Matrix.unitaryGroup n ℂ) (E₀ E₁ : n → ℝ)

/-! ## Definitions -/

/-- The observable `diag E` after the protocol, seen at the start: `Uᴴ diag(E) U`. -/
def pulledBack (E : n → ℝ) : Matrix n n ℂ := U.valᴴ * density E * U.val

/-- Probability of the work `W` in two energy measurements, from the initial level `i`. -/
def workLaw (i : n) (W : ℝ) : ℝ := ∑ f, if E₁ f - E₀ i = W then transition U i f else 0

/-- Change of the mean energy from the state `ρ`: `Tr (diag E₁ U ρ Uᴴ) - Tr (diag E₀ ρ)`. -/
def meanChange (ρ : Matrix n n ℂ) : ℂ :=
  (density E₁ * (U.val * ρ * U.valᴴ)).trace - (density E₀ * ρ).trace

/-- Mean work of the two-point measurement from the state `ρ`. -/
def twoPointMean (ρ : Matrix n n ℂ) : ℂ :=
  ∑ i, ρ i i * ((∑ f, transition U i f * (E₁ f - E₀ i) : ℝ) : ℂ)

/-- A measurement with finitely many real outcomes: positive semidefinite effects with sum one. The
effects do not depend on the measured state.

What this covers: a measurement with labelled outcomes, followed by any postprocessing, also a
random one, that assigns to each label one of finitely many work values and does not depend on the
state. The effects, weighted with the probability of each work value, add up to a `WorkPOVM` with
the same law. This reduction is a remark and not a theorem here. Outside are postprocessing that
depends on the state, measurements on several copies, and quasiprobabilities, whose effects are not
positive.

For degenerate levels the two-point law it is compared with (`workLaw`) has readings of rank one in
the chosen basis of `H₀`, not projections on the whole energy level. -/
structure WorkPOVM (n : Type*) [Fintype n] [DecidableEq n] where
  /-- The possible outcomes. -/
  support : Finset ℝ
  /-- The effect of each outcome. -/
  effect : ℝ → Matrix n n ℂ
  posSemidef : ∀ W, (effect W).PosSemidef
  zero_outside : ∀ W, W ∉ support → effect W = 0
  sum_eq_one : ∑ W ∈ support, effect W = 1

/-- On every state that is diagonal in the basis of `H₀` the measurement gives the two-point law. -/
def AgreesTwoPoint (M : WorkPOVM n) : Prop :=
  ∀ ρ : Matrix n n ℂ, IsDensityOperator ρ → ρ.IsDiag → ∀ W,
    (M.effect W * ρ).trace = ∑ i, ρ i i * (workLaw U E₀ E₁ i W : ℂ)

/-- On every state the mean of the measurement is the change of the mean energy. -/
def HasRightMean (M : WorkPOVM n) : Prop :=
  ∀ ρ : Matrix n n ℂ, IsDensityOperator ρ →
    ∑ W ∈ M.support, (W : ℂ) * (M.effect W * ρ).trace = meanChange U E₀ E₁ ρ

/-! ## Moments -/

private theorem unitary_mul : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.prop

private theorem unitary_mul' : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.prop

private theorem pulledBack_apply (E : n → ℝ) (i j : n) :
    pulledBack U E i j = ∑ f, star (U.val f i) * E f * U.val f j := by
  simp [pulledBack, density, Matrix.mul_apply, Matrix.diagonal_apply]

private theorem pulledBack_diag (E : n → ℝ) (i : n) :
    pulledBack U E i i = ((∑ f, transition U i f * E f : ℝ) : ℂ) := by
  rw [pulledBack_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Complex.ofReal_mul, transition, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

private theorem pulledBack_mul (A B : n → ℝ) :
    pulledBack U A * pulledBack U B = pulledBack U fun f ↦ A f * B f := by
  have h : density A * density B = density fun f ↦ A f * B f := by
    simp [density, Matrix.diagonal_mul_diagonal]
  rw [pulledBack, pulledBack, pulledBack, ← h]
  calc U.valᴴ * density A * U.val * (U.valᴴ * density B * U.val)
      = U.valᴴ * density A * (U.val * U.valᴴ) * density B * U.val := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [unitary_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]

omit [Fintype n] in
private theorem density_hermitian (E : n → ℝ) : (density E).IsHermitian := by
  rw [density, Matrix.isHermitian_diagonal_iff]
  intro i
  simp [IsSelfAdjoint, Complex.conj_ofReal]

private theorem pulledBack_hermitian (E : n → ℝ) : (pulledBack U E).IsHermitian :=
  isHermitian_conjTranspose_mul_mul _ (density_hermitian E)

private theorem pulledBack_sq_diag (i : n) :
    (pulledBack U E₁ * pulledBack U E₁) i i =
      ((∑ j, Complex.normSq (pulledBack U E₁ i j) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← (pulledBack_hermitian U E₁).apply j i, Complex.star_def, Complex.mul_conj]

/-- First moment: the diagonal of `K - H₀` is the mean of the two-point law. -/
theorem first_moment (i : n) : (pulledBack U E₁ - density E₀) i i =
    ((∑ f, transition U i f * (E₁ f - E₀ i) : ℝ) : ℂ) := by
  rw [Matrix.sub_apply, pulledBack_diag, density, Matrix.diagonal_apply_eq, ← Complex.ofReal_sub]
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_transition, one_mul]

/-- Second moment: the diagonal of `(K - H₀)²` is the second moment of the two-point law. -/
theorem second_moment (i : n) :
    ((pulledBack U E₁ - density E₀) * (pulledBack U E₁ - density E₀)) i i =
      ((∑ f, transition U i f * (E₁ f - E₀ i) ^ 2 : ℝ) : ℂ) := by
  have h : ((pulledBack U E₁ - density E₀) * (pulledBack U E₁ - density E₀)) i i =
      (pulledBack U E₁ * pulledBack U E₁) i i - 2 * E₀ i * pulledBack U E₁ i i +
        (E₀ i : ℂ) ^ 2 := by
    rw [sub_mul, mul_sub, mul_sub]
    simp only [Matrix.sub_apply, density, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.diagonal_apply_eq]
    ring
  rw [h, pulledBack_mul, pulledBack_diag, pulledBack_diag]
  have e : ∑ f, transition U i f * (E₁ f - E₀ i) ^ 2 =
      ∑ f, transition U i f * (E₁ f * E₁ f) - 2 * E₀ i * ∑ f, transition U i f * E₁ f +
        E₀ i ^ 2 * ∑ f, transition U i f := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ by ring
  rw [e, sum_transition]
  push_cast
  ring

/-- **Third moment.** For every protocol, the diagonal of `(K - H₀)³` minus the third moment of the
two-point law is `-∑_j |K i j|² (E₀ j - E₀ i)`. This is the first moment at which the energy change
as an operator and the energy change as two readings can differ for a start in one level. -/
theorem third_moment (i : n) :
    ((pulledBack U E₁ - density E₀) ^ 3) i i -
        ((∑ f, transition U i f * (E₁ f - E₀ i) ^ 3 : ℝ) : ℂ) =
      -((∑ j, Complex.normSq (pulledBack U E₁ i j) * (E₀ j - E₀ i) : ℝ) : ℂ) := by
  have hmid : (pulledBack U E₁ * density E₀ * pulledBack U E₁) i i =
      ((∑ j, Complex.normSq (pulledBack U E₁ i j) * E₀ j : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [density, Matrix.mul_diagonal, ← (pulledBack_hermitian U E₁).apply j i, Complex.star_def,
      Complex.ofReal_mul, ← Complex.mul_conj]
    ring
  have h : ((pulledBack U E₁ - density E₀) ^ 3) i i =
      (pulledBack U E₁ * pulledBack U E₁ * pulledBack U E₁) i i -
        2 * E₀ i * (pulledBack U E₁ * pulledBack U E₁) i i -
        (pulledBack U E₁ * density E₀ * pulledBack U E₁) i i +
        3 * (E₀ i : ℂ) ^ 2 * pulledBack U E₁ i i - (E₀ i : ℂ) ^ 3 := by
    have e : (pulledBack U E₁ - density E₀) ^ 3 =
        pulledBack U E₁ * pulledBack U E₁ * pulledBack U E₁ -
          pulledBack U E₁ * pulledBack U E₁ * density E₀ -
          pulledBack U E₁ * density E₀ * pulledBack U E₁ -
          density E₀ * (pulledBack U E₁ * pulledBack U E₁) +
          pulledBack U E₁ * density E₀ * density E₀ + density E₀ * pulledBack U E₁ * density E₀ +
          density E₀ * (density E₀ * pulledBack U E₁) - density E₀ * density E₀ * density E₀ := by
      noncomm_ring
    rw [e]
    simp only [Matrix.sub_apply, Matrix.add_apply, density, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
    ring
  rw [h, hmid]
  have hs : ∑ j, Complex.normSq (pulledBack U E₁ i j) * (E₀ j - E₀ i) =
      ∑ j, Complex.normSq (pulledBack U E₁ i j) * E₀ j -
        E₀ i * ∑ j, Complex.normSq (pulledBack U E₁ i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ by ring
  have h₂ := pulledBack_sq_diag U E₁ i
  have h₂' := h₂
  rw [pulledBack_mul, pulledBack_diag] at h₂'
  have h₂'' : ∑ f, transition U i f * (E₁ f * E₁ f) =
      ∑ j, Complex.normSq (pulledBack U E₁ i j) := by exact_mod_cast h₂'
  have e : ∑ f, transition U i f * (E₁ f - E₀ i) ^ 3 =
      ∑ f, transition U i f * (E₁ f * E₁ f * E₁ f) -
        3 * E₀ i * ∑ f, transition U i f * (E₁ f * E₁ f) +
        3 * E₀ i ^ 2 * ∑ f, transition U i f * E₁ f - E₀ i ^ 3 * ∑ f, transition U i f := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ by ring
  rw [h₂, hs, e, h₂'', sum_transition, pulledBack_mul, pulledBack_mul, pulledBack_diag,
    pulledBack_diag]
  push_cast
  ring

/-! ## States determine observables -/

omit [DecidableEq n] in
private theorem trace_pure (A : Matrix n n ℂ) (x : n → ℂ) :
    (A * vecMulVec x (star x)).trace = star x ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- Two Hermitian matrices with the same mean in every state are equal. -/
private theorem eq_of_trace_state {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ ρ : Matrix n n ℂ, IsDensityOperator ρ → (A * ρ).trace = (B * ρ).trace) : A = B := by
  have hq : ∀ x : n → ℂ, star x ⬝ᵥ ((A - B) *ᵥ x) = 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hc : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.mpr hx
    have hρ : IsDensityOperator ((star x ⬝ᵥ x)⁻¹ • vecMulVec x (star x)) := by
      refine ⟨(posSemidef_vecMulVec_self_star x).smul (inv_nonneg.mpr hc.le), ?_⟩
      rw [trace_smul, trace_vecMulVec, dotProduct_comm x, smul_eq_mul, inv_mul_cancel₀ hc.ne']
    have h₁ := h _ hρ
    rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at h₁
    have h₂ := mul_left_cancel₀ (inv_ne_zero hc.ne') h₁
    rw [trace_pure, trace_pure] at h₂
    rw [sub_mulVec, dotProduct_sub, h₂, sub_self]
  have hp : (A - B).PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg (hA.sub hB) fun x ↦ (hq x).ge
  refine sub_eq_zero.mp (hp.trace_eq_zero_iff.mp (Finset.sum_eq_zero fun i _ ↦ ?_))
  have := hq (Pi.single i 1)
  simpa using this

private theorem meanChange_eq (ρ : Matrix n n ℂ) :
    meanChange U E₀ E₁ ρ = ((pulledBack U E₁ - density E₀) * ρ).trace := by
  rw [meanChange, sub_mul, trace_sub, pulledBack]
  congr 1
  rw [show U.valᴴ * density E₁ * U.val * ρ = U.valᴴ * (density E₁ * U.val * ρ) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm U.valᴴ]
  simp only [Matrix.mul_assoc]

private theorem single_state (i : n) :
    IsDensityOperator (Matrix.diagonal (Pi.single i 1) : Matrix n n ℂ) := by
  refine ⟨PosSemidef.diagonal fun j ↦ ?_, by simp [Matrix.trace]⟩
  by_cases h : j = i
  · subst h; simp
  · simp [h]

variable {U E₀ E₁}

private theorem effect_diag {M : WorkPOVM n} (h : AgreesTwoPoint U E₀ E₁ M) (i : n) (W : ℝ) :
    M.effect W i i = (workLaw U E₀ E₁ i W : ℂ) := by
  have := h _ (single_state i) (isDiag_diagonal _) W
  simpa [Matrix.trace, Matrix.mul_diagonal, Pi.single_apply] using this

private theorem sum_effect {M : WorkPOVM n} (h : HasRightMean U E₀ E₁ M) :
    ∑ W ∈ M.support, (W : ℂ) • M.effect W = pulledBack U E₁ - density E₀ := by
  refine eq_of_trace_state ?_ ((pulledBack_hermitian U E₁).sub (density_hermitian E₀))
    fun ρ hρ ↦ ?_
  · unfold IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [conjTranspose_smul, (M.posSemidef W).1.eq, Complex.star_def, Complex.conj_ofReal]
  · rw [← meanChange_eq, ← h ρ hρ, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul]

/-- Moments of the two-point law, summed over the outcomes of the measurement. -/
private theorem sum_workLaw {M : WorkPOVM n} (h : AgreesTwoPoint U E₀ E₁ M) (i : n) (g : ℝ → ℝ) :
    ∑ W ∈ M.support, g W * workLaw U E₀ E₁ i W =
      ∑ f, transition U i f * g (E₁ f - E₀ i) := by
  have h₀ : ∀ f, E₁ f - E₀ i ∉ M.support → transition U i f = 0 := by
    intro f hf
    have h₁ := effect_diag h i (E₁ f - E₀ i)
    rw [M.zero_outside _ hf, Matrix.zero_apply] at h₁
    have h₂ : workLaw U E₀ E₁ i (E₁ f - E₀ i) = 0 := by exact_mod_cast h₁.symm
    have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun f' _ ↦
      ite_nonneg (Complex.normSq_nonneg (U.val f' i)) le_rfl).mp h₂ f (Finset.mem_univ f)
    simpa [transition] using h₃
  simp only [workLaw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hf
  · ring
  · rw [h₀ f hf, zero_mul]

/-- The effects are supported on the eigenspaces of `K - H₀`. -/
private theorem effect_mul {M : WorkPOVM n} (h : AgreesTwoPoint U E₀ E₁ M)
    (h' : HasRightMean U E₀ E₁ M) {W : ℝ} (hW : W ∈ M.support) :
    M.effect W * (pulledBack U E₁ - density E₀) = (W : ℂ) • M.effect W := by
  set X := pulledBack U E₁ - density E₀ with hX
  have hXh : Xᴴ = X := ((pulledBack_hermitian U E₁).sub (density_hermitian E₀)).eq
  let Y : ℝ → Matrix n n ℂ := fun W ↦ (W : ℂ) • 1 - X
  have hY : ∀ W, (Y W)ᴴ = Y W := fun W ↦ by
    simp only [Y, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hXh, Complex.star_def,
      Complex.conj_ofReal]
  have hp : ∀ W, (Y W * M.effect W * Y W).PosSemidef := fun W ↦ by
    have := (M.posSemidef W).conjTranspose_mul_mul_same (Y W)
    rwa [hY] at this
  have hsum : ∑ W ∈ M.support, Y W * M.effect W * Y W =
      ∑ W ∈ M.support, ((W ^ 2 : ℝ) : ℂ) • M.effect W - X * X := by
    have e : ∀ W, Y W * M.effect W * Y W = ((W ^ 2 : ℝ) : ℂ) • M.effect W -
        ((W : ℂ) • M.effect W) * X - X * ((W : ℂ) • M.effect W) + X * M.effect W * X := fun W ↦ by
      simp only [Y, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul, pow_two, Complex.ofReal_mul]
      abel
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, M.sum_eq_one, sum_effect h', ← hX, Matrix.mul_one]
    abel
  have hd : ∀ i, ∑ W ∈ M.support, (Y W * M.effect W * Y W) i i = 0 := fun i ↦ by
    rw [← Matrix.sum_apply, hsum, Matrix.sub_apply, second_moment, Matrix.sum_apply, sub_eq_zero]
    simp only [Matrix.smul_apply, effect_diag h, smul_eq_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum]
    rw [sum_workLaw h i fun W ↦ W ^ 2]
  have hz : Y W * M.effect W * Y W = 0 := by
    refine (hp W).trace_eq_zero_iff.mp (Finset.sum_eq_zero fun i _ ↦ ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun W _ ↦ (hp W).diag_nonneg).mp (hd i) W hW
  have hm : M.effect W * Y W = 0 := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec,
      ← (M.posSemidef W).dotProduct_mulVec_zero_iff, star_mulVec, hY, ← dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec, dotProduct_zero]
  have : M.effect W * Y W = (W : ℂ) • M.effect W - M.effect W * X := by
    simp only [Y, mul_sub, Matrix.mul_smul, Matrix.mul_one]
  rw [this] at hm
  exact (sub_eq_zero.mp hm).symm

/-- A measurement with the two properties forces `K` to commute with `H₀`. -/
private theorem commute_of_exists {M : WorkPOVM n} (h : AgreesTwoPoint U E₀ E₁ M)
    (h' : HasRightMean U E₀ E₁ M) : Commute (pulledBack U E₁) (density E₀) := by
  have h₃ : (pulledBack U E₁ - density E₀) ^ 3 =
      ∑ W ∈ M.support, ((W ^ 3 : ℝ) : ℂ) • M.effect W := by
    rw [← Matrix.one_mul ((pulledBack U E₁ - density E₀) ^ 3), ← M.sum_eq_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun W hW ↦ ?_
    have e := effect_mul h h' hW
    rw [pow_three, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.smul_mul, e, Matrix.smul_mul,
      Matrix.smul_mul, e, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  -- the third moment gives one equation per level
  have hz : ∀ i, ∑ j, Complex.normSq (pulledBack U E₁ i j) * (E₀ j - E₀ i) = 0 := fun i ↦ by
    have e := third_moment U E₀ E₁ i
    rw [h₃, Matrix.sum_apply] at e
    simp only [Matrix.smul_apply, effect_diag h, smul_eq_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum] at e
    rw [sum_workLaw h i fun W ↦ W ^ 3, sub_self, zero_eq_neg] at e
    exact_mod_cast e
  -- weighted with `E₀ i` and antisymmetrized they give a sum of squares
  have hsymm : ∀ i j, Complex.normSq (pulledBack U E₁ i j) =
      Complex.normSq (pulledBack U E₁ j i) := fun i j ↦ by
    rw [← (pulledBack_hermitian U E₁).apply i j, Complex.star_def, Complex.normSq_conj]
  have h₁ : ∑ i, ∑ j, Complex.normSq (pulledBack U E₁ i j) * (E₀ j - E₀ i) * E₀ i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.sum_mul, hz, zero_mul]
  have h₂ : ∑ i, ∑ j, Complex.normSq (pulledBack U E₁ i j) * (E₀ i - E₀ j) * E₀ j = 0 := by
    rw [Finset.sum_comm, ← h₁]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm]
  have hsq : ∑ i, ∑ j, Complex.normSq (pulledBack U E₁ i j) * (E₀ i - E₀ j) ^ 2 = 0 := by
    have e : ∑ i, ∑ j, Complex.normSq (pulledBack U E₁ i j) * (E₀ i - E₀ j) ^ 2 =
        -(∑ i, ∑ j, Complex.normSq (pulledBack U E₁ i j) * (E₀ j - E₀ i) * E₀ i) -
          ∑ i, ∑ j, Complex.normSq (pulledBack U E₁ i j) * (E₀ i - E₀ j) * E₀ j := by
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e, h₁, h₂, neg_zero, sub_zero]
  have hnn : ∀ i j, 0 ≤ Complex.normSq (pulledBack U E₁ i j) * (E₀ i - E₀ j) ^ 2 := fun i j ↦
    mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  ext i j
  have h₄ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hnn i j).mp hsq i (Finset.mem_univ i)
  have h₅ := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn i j).mp h₄ j (Finset.mem_univ j)
  rw [density, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases mul_eq_zero.mp h₅ with h₆ | h₆
  · rw [Complex.normSq_eq_zero.mp h₆, zero_mul, mul_zero]
  · rw [sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h₆), mul_comm]

/-! ## The measurement when `K` commutes with `H₀` -/

variable (U E₀ E₁) in
/-- The candidate: `(M_W) i j = ∑_f [E₁ f - E₀ i = W] conj (U f i) U f j`. -/
private def candidate (W : ℝ) : Matrix n n ℂ := fun i j ↦
  ∑ f, if E₁ f - E₀ i = W then star (U.val f i) * U.val f j else 0

/-- If `K` commutes with `H₀`, so does every function of `K`. -/
private theorem pulledBack_commute (h : Commute (pulledBack U E₁) (density E₀)) (g : ℝ → ℝ)
    {i j : n} (hij : E₀ i ≠ E₀ j) : pulledBack U (fun f ↦ g (E₁ f)) i j = 0 := by
  -- in the basis of the final energies
  let V := U.val * density E₀ * U.valᴴ
  have hV : density E₁ * V = V * density E₁ := by
    have h₁ := congrArg (fun A ↦ U.val * A * U.valᴴ) h.eq
    simp only [pulledBack] at h₁
    calc density E₁ * V
        = (U.val * U.valᴴ) * density E₁ * (U.val * density E₀ * U.valᴴ) := by
          rw [unitary_mul, Matrix.one_mul]
      _ = U.val * (U.valᴴ * density E₁ * U.val * density E₀) * U.valᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U.val * (density E₀ * (U.valᴴ * density E₁ * U.val)) * U.valᴴ := h₁
      _ = (U.val * density E₀ * U.valᴴ) * density E₁ * (U.val * U.valᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = V * density E₁ := by rw [unitary_mul, Matrix.mul_one]
  have hV' : density (fun f ↦ g (E₁ f)) * V = V * density fun f ↦ g (E₁ f) := by
    ext a b
    have h₂ := congrFun (congrFun hV a) b
    rw [density, Matrix.mul_diagonal, Matrix.diagonal_mul] at h₂ ⊢
    by_cases hab : E₁ a = E₁ b
    · rw [hab, mul_comm]
    · have h₃ : ((E₁ a : ℂ) - E₁ b) * V a b = 0 := by linear_combination h₂
      have h₄ : (E₁ a : ℂ) - E₁ b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
      rw [(mul_eq_zero.mp h₃).resolve_left h₄, mul_zero, zero_mul]
  have hc : pulledBack U (fun f ↦ g (E₁ f)) * density E₀ =
      density E₀ * pulledBack U fun f ↦ g (E₁ f) := by
    have h₁ := congrArg (fun A ↦ U.valᴴ * A * U.val) hV'
    simp only [V] at h₁
    unfold pulledBack
    calc U.valᴴ * density (fun f ↦ g (E₁ f)) * U.val * density E₀
        = U.valᴴ * (density (fun f ↦ g (E₁ f)) * (U.val * density E₀ * U.valᴴ)) * U.val := by
          simp only [Matrix.mul_assoc, unitary_mul', Matrix.mul_one]
      _ = U.valᴴ * (U.val * density E₀ * U.valᴴ * density fun f ↦ g (E₁ f)) * U.val := h₁
      _ = (U.valᴴ * U.val) * density E₀ * (U.valᴴ * density (fun f ↦ g (E₁ f)) * U.val) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [unitary_mul', Matrix.one_mul]
  have h₂ := congrFun (congrFun hc i) j
  rw [density, Matrix.mul_diagonal, Matrix.diagonal_mul] at h₂
  have h₃ : ((E₀ j : ℂ) - E₀ i) * pulledBack U (fun f ↦ g (E₁ f)) i j = 0 := by
    linear_combination h₂
  exact (mul_eq_zero.mp h₃).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hij.symm))

private theorem candidate_posSemidef (h : Commute (pulledBack U E₁) (density E₀)) (W : ℝ) :
    (candidate U E₀ E₁ W).PosSemidef := by
  let q : ℝ → ℝ → ℝ := fun k x ↦ if x = k then 1 else 0
  have hq : ∀ k x, 0 ≤ q k x := fun k x ↦ ite_nonneg zero_le_one le_rfl
  have hd : ∀ E : n → ℝ, (∀ f, 0 ≤ E f) → (density E).PosSemidef := fun E hE ↦
    PosSemidef.diagonal fun f ↦ Complex.zero_le_real.mpr (hE f)
  have e : candidate U E₀ E₁ W = ∑ k ∈ Finset.univ.image E₀,
      (density fun i ↦ q k (E₀ i))ᴴ * pulledBack U (fun f ↦ q (W + k) (E₁ f)) *
        density fun i ↦ q k (E₀ i) := by
    ext i j
    rw [Matrix.sum_apply]
    have h₁ : ∀ k, ((density fun i ↦ q k (E₀ i))ᴴ * pulledBack U (fun f ↦ q (W + k) (E₁ f)) *
        density fun i ↦ q k (E₀ i)) i j =
        if E₀ i = k then (if E₀ j = k then pulledBack U (fun f ↦ q (W + k) (E₁ f)) i j else 0)
          else 0 := fun k ↦ by
      rw [(density_hermitian _).eq, density, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [q]
      split_ifs <;> simp
    simp only [h₁]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    have h₂ : candidate U E₀ E₁ W i j = pulledBack U (fun f ↦ q (W + E₀ i) (E₁ f)) i j := by
      rw [pulledBack_apply]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp only [q, sub_eq_iff_eq_add]
      split_ifs <;> simp
    split_ifs with hij
    · exact h₂
    · rw [h₂]
      exact pulledBack_commute h (q (W + E₀ i)) fun h₃ ↦ hij h₃.symm
  rw [e]
  exact posSemidef_sum _ fun k _ ↦ ((hd _ fun f ↦ hq _ _).conjTranspose_mul_mul_same
    U.val).conjTranspose_mul_mul_same _

private theorem sum_candidate (g : ℝ → ℂ) (i j : n) :
    ∑ W ∈ gaps E₀ E₁, g W * candidate U E₀ E₁ W i j =
      ∑ f, g (E₁ f - E₀ i) * (star (U.val f i) * U.val f j) := by
  simp only [candidate, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left]
  exact Finset.mem_image.mpr ⟨(i, f), Finset.mem_univ _, rfl⟩

/-- The measurement of a commuting protocol. -/
private def commutingPOVM (h : Commute (pulledBack U E₁) (density E₀)) : WorkPOVM n where
  support := gaps E₀ E₁
  effect := candidate U E₀ E₁
  posSemidef := candidate_posSemidef h
  zero_outside W hW := by
    ext i j
    refine Finset.sum_eq_zero fun f _ ↦ ite_eq_right fun hf ↦ hW ?_
    exact Finset.mem_image.mpr ⟨(i, f), Finset.mem_univ _, hf⟩
  sum_eq_one := by
    ext i j
    have h₁ := sum_candidate (U := U) (E₀ := E₀) (E₁ := E₁) (fun _ ↦ 1) i j
    simp only [one_mul] at h₁
    rw [Matrix.sum_apply, h₁, ← unitary_mul' U, Matrix.mul_apply]
    rfl

/-- **Exact criterion for a state-independent measurement of work.** Let `H₀ = diag E₀`, let `U` be
unitary and let `K = Uᴴ diag(E₁) U` be the final Hamiltonian seen at the start. A measurement with
effects that do not depend on the state, with the two-point law on all states diagonal in the basis
of `H₀`, and with the right mean energy change on all states, exists if and only if `K` commutes
with `H₀`. The levels may be degenerate. `qubit_noGo` and `swap_exists` are examples of the two
cases. -/
theorem exists_iff_commute :
    (∃ M : WorkPOVM n, AgreesTwoPoint U E₀ E₁ M ∧ HasRightMean U E₀ E₁ M) ↔
      Commute (pulledBack U E₁) (density E₀) := by
  refine ⟨fun ⟨M, h, h'⟩ ↦ commute_of_exists h h', fun h ↦ ⟨commutingPOVM h, ?_, ?_⟩⟩
  · intro ρ _ hd W
    have hdiag : ∀ i, candidate U E₀ E₁ W i i = (workLaw U E₀ E₁ i W : ℂ) := fun i ↦ by
      rw [candidate, workLaw, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs
      · rw [transition, Complex.normSq_eq_conj_mul_self, Complex.star_def]
      · rfl
    rw [← hd.diagonal_diag]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hdiag i, mul_comm]; rfl
  · intro ρ _
    have hX : ∑ W ∈ gaps E₀ E₁, (W : ℂ) • candidate U E₀ E₁ W = pulledBack U E₁ - density E₀ := by
      ext i j
      have h₁ := sum_candidate (U := U) (E₀ := E₀) (E₁ := E₁) (fun W ↦ (W : ℂ)) i j
      have h₂ : ∑ f, star (U.val f i) * U.val f j = (1 : Matrix n n ℂ) i j := by
        rw [← unitary_mul' U, Matrix.mul_apply]
        rfl
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, h₁]
      have h₃ : density E₀ i j = E₀ i * (1 : Matrix n n ℂ) i j := by
        by_cases hij : i = j
        · subst hij; simp [density]
        · simp [density, hij]
      rw [Matrix.sub_apply, pulledBack_apply, h₃, ← h₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun f _ ↦ by push_cast; ring
    rw [meanChange_eq, ← hX, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
    rfl

/-- **Uniqueness.** Two measurements with the two-point law on diagonal states and the right mean on
all states have the same effects. Such measurements exist only for commuting protocols. -/
theorem effect_unique {M M' : WorkPOVM n} (h₁ : AgreesTwoPoint U E₀ E₁ M)
    (h₂ : HasRightMean U E₀ E₁ M) (h₁' : AgreesTwoPoint U E₀ E₁ M')
    (h₂' : HasRightMean U E₀ E₁ M') : M.effect = M'.effect := by
  set X := pulledBack U E₁ - density E₀ with hX
  have hXh : Xᴴ = X := ((pulledBack_hermitian U E₁).sub (density_hermitian E₀)).eq
  have e₁ : ∀ W, M.effect W * X = (W : ℂ) • M.effect W := fun W ↦ by
    by_cases hW : W ∈ M.support
    · exact effect_mul h₁ h₂ hW
    · rw [M.zero_outside W hW, Matrix.zero_mul, smul_zero]
  have e₂ : ∀ V, X * M'.effect V = (V : ℂ) • M'.effect V := fun V ↦ by
    have h₃ : M'.effect V * X = (V : ℂ) • M'.effect V := by
      by_cases hV : V ∈ M'.support
      · exact effect_mul h₁' h₂' hV
      · rw [M'.zero_outside V hV, Matrix.zero_mul, smul_zero]
    have h₄ := congrArg conjTranspose h₃
    rwa [conjTranspose_mul, conjTranspose_smul, hXh, (M'.posSemidef V).1.eq, Complex.star_def,
      Complex.conj_ofReal] at h₄
  have hz : ∀ W V, W ≠ V → M.effect W * M'.effect V = 0 := fun W V hWV ↦ by
    have h₃ : (W : ℂ) • (M.effect W * M'.effect V) = (V : ℂ) • (M.effect W * M'.effect V) := by
      rw [← Matrix.smul_mul, ← e₁, Matrix.mul_assoc, e₂, Matrix.mul_smul]
    have h₄ : ((W : ℂ) - V) • (M.effect W * M'.effect V) = 0 := by rw [sub_smul, h₃, sub_self]
    exact (smul_eq_zero.mp h₄).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hWV))
  funext W
  have a : M.effect W = M.effect W * M'.effect W := by
    conv_lhs => rw [← Matrix.mul_one (M.effect W), ← M'.sum_eq_one, Finset.mul_sum]
    by_cases hW : W ∈ M'.support
    · exact Finset.sum_eq_single_of_mem W hW fun V _ hV ↦ hz W V hV.symm
    · rw [M'.zero_outside W hW, Matrix.mul_zero]
      exact Finset.sum_eq_zero fun V hV ↦ hz W V fun h ↦ hW (h ▸ hV)
  have b : M'.effect W = M.effect W * M'.effect W := by
    conv_lhs => rw [← Matrix.one_mul (M'.effect W), ← M.sum_eq_one, Finset.sum_mul]
    by_cases hW : W ∈ M.support
    · exact Finset.sum_eq_single_of_mem W hW fun V _ hV ↦ hz V W hV
    · rw [M.zero_outside W hW, Matrix.zero_mul]
      exact Finset.sum_eq_zero fun V hV ↦ hz V W fun h ↦ hW (h ▸ hV)
  exact a.trans b.symm

/-! ## The mean -/

variable (U E₀ E₁)

/-- **Size of the gap.** The true mean energy change minus the mean of the two-point measurement is
`Tr (K (ρ - diag ρ))`, for every matrix `ρ`. -/
theorem mean_gap (ρ : Matrix n n ℂ) :
    meanChange U E₀ E₁ ρ - twoPointMean U E₀ E₁ ρ =
      (pulledBack U E₁ * (ρ - diagonal fun i ↦ ρ i i)).trace := by
  have h₀ : twoPointMean U E₀ E₁ ρ =
      ∑ i, ρ i i * pulledBack U E₁ i i - ∑ i, ρ i i * density E₀ i i := by
    rw [twoPointMean, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← first_moment, Matrix.sub_apply, mul_sub]
  rw [meanChange_eq, sub_mul, trace_sub, mul_sub, trace_sub, h₀]
  have h₁ : (density E₀ * ρ).trace = ∑ i, ρ i i * density E₀ i i := by
    simp [Matrix.trace, density, Matrix.diagonal_mul, mul_comm]
  have h₂ : (pulledBack U E₁ * diagonal fun i ↦ ρ i i).trace =
      ∑ i, ρ i i * pulledBack U E₁ i i := by
    simp [Matrix.trace, Matrix.mul_diagonal, mul_comm]
  rw [h₁, h₂]
  ring

/-- For a state that is diagonal in the basis of `H₀`, for instance a Gibbs state, the two means
agree. -/
theorem mean_agree_of_diag {ρ : Matrix n n ℂ} (hρ : ρ.IsDiag) :
    meanChange U E₀ E₁ ρ = twoPointMean U E₀ E₁ ρ := by
  rw [← sub_eq_zero, mean_gap, show (diagonal fun i ↦ ρ i i) = ρ from hρ.diagonal_diag, sub_self,
    Matrix.mul_zero, trace_zero]

/-- The two means agree for every state exactly when `K` is diagonal in the basis of the first
measurement. For degenerate `H₀` this is more than commuting with `H₀`; see `degenerate_exists`. -/
theorem mean_agree_iff :
    (∀ ρ : Matrix n n ℂ, IsDensityOperator ρ →
      meanChange U E₀ E₁ ρ = twoPointMean U E₀ E₁ ρ) ↔ (pulledBack U E₁).IsDiag := by
  have hK := pulledBack_hermitian U E₁
  have e (ρ : Matrix n n ℂ) : meanChange U E₀ E₁ ρ - twoPointMean U E₀ E₁ ρ =
      (pulledBack U E₁ * ρ).trace -
        ((diagonal fun i ↦ pulledBack U E₁ i i) * ρ).trace := by
    rw [mean_gap, mul_sub, trace_sub]
    congr 1
    simp [Matrix.trace, Matrix.mul_diagonal, Matrix.diagonal_mul]
  constructor
  · intro h
    have h₁ : pulledBack U E₁ = diagonal fun i ↦ pulledBack U E₁ i i := by
      refine eq_of_trace_state hK ?_ fun ρ hρ ↦ ?_
      · rw [Matrix.isHermitian_diagonal_iff]
        exact fun i ↦ hK.apply i i
      · rw [← sub_eq_zero, ← e, h ρ hρ, sub_self]
    rw [h₁]
    exact isDiag_diagonal _
  · intro h ρ _
    rw [← sub_eq_zero, e, show (diagonal fun i ↦ pulledBack U E₁ i i) = pulledBack U E₁ from
      h.diagonal_diag, sub_self]

/-! ## The Jarzynski equality and the second law -/

section Gibbs

variable [Nonempty n] (β : ℝ)

/-- **Jarzynski equality.** For a Gibbs start and a unitary protocol, the grouped work law of
`FiniteWork` has `∑_W P(W) exp (-β W) = exp (-β ΔF)`, at every real `β`. It is the sum rule
`Noisy.sum_joint_exp` for one unitary, grouped by the work. -/
theorem jarzynski : ∑ W ∈ gaps E₀ E₁, (forward U E₀ E₁ β).P W * Real.exp (-β * W) =
    Real.exp (-β * deltaF E₀ E₁ β) := by
  have h₁ : ∑ W ∈ gaps E₀ E₁, (forward U E₀ E₁ β).P W * Real.exp (-β * W) =
      ∑ i, ∑ f, joint U E₀ β i f * Real.exp (-β * (E₁ f - E₀ i)) := by
    simp only [forward, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left]
    exact Finset.mem_image.mpr ⟨(i, f), Finset.mem_univ _, rfl⟩
  have h₂ := Noisy.sum_joint_exp (Noisy.unitaryFamily U) E₀ E₁ β
  rw [Noisy.efficacy_eq_one_of_unital E₁ β (Noisy.krausMap_unitaryFamily_one U)] at h₂
  simp only [Noisy.joint_unitaryFamily] at h₂
  have h₃ : ∀ i f, joint U E₀ β i f * Real.exp (-β * (E₁ f - E₀ i - deltaF E₀ E₁ β)) =
      joint U E₀ β i f * Real.exp (-β * (E₁ f - E₀ i)) * Real.exp (β * deltaF E₀ E₁ β) := by
    intro i f
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [h₃, ← Finset.sum_mul] at h₂
  rw [h₁, neg_mul, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left h₂

omit [Nonempty n] in
/-- For a Gibbs start the true mean energy change is the mean of the two-point law. -/
theorem meanChange_gibbs : meanChange U E₀ E₁ (density (gibbsWeights E₀ β)) =
    (Noisy.average (Noisy.unitaryFamily U) E₀ E₁ β : ℂ) := by
  have hd : (density (gibbsWeights E₀ β)).IsDiag := isDiag_diagonal _
  rw [mean_agree_of_diag U E₀ E₁ hd, twoPointMean, Noisy.average]
  simp only [Noisy.joint_unitaryFamily, joint, density, Matrix.diagonal_apply_eq]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.ofReal_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun f _ ↦ by ring

/-- **Second law for the true mean.** For `β > 0` and a Gibbs start, the change of the mean energy
under a unitary protocol is at least the free-energy difference. -/
theorem second_law (hβ : 0 < β) :
    deltaF E₀ E₁ β ≤ (meanChange U E₀ E₁ (density (gibbsWeights E₀ β))).re := by
  rw [meanChange_gibbs, Complex.ofReal_re]
  exact Noisy.average_ge_of_unital E₀ E₁ β (Noisy.isKrausChannel_unitaryFamily U)
    (Noisy.krausMap_unitaryFamily_one U) hβ

end Gibbs

/-! ## Examples -/

/-- The unitary that takes the eigenbasis of `σx` to the computational basis. -/
def hadamard : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨((Real.sqrt (1 / 2) : ℝ) : ℂ) • !![1, 1; 1, -1], by
    have hs : ((Real.sqrt (1 / 2) : ℝ) : ℂ) * (Real.sqrt (1 / 2) : ℝ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [Matrix.mem_unitaryGroup_iff, star_smul, Complex.star_def, Complex.conj_ofReal,
      smul_mul_smul_comm, hs]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]⟩

private theorem pulledBack_hadamard : pulledBack hadamard ![1, -1] = H_f_perarnau_ℂ := by
  have hs : ((Real.sqrt (1 / 2) : ℝ) : ℂ) * (Real.sqrt (1 / 2) : ℝ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [pulledBack, hadamard, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, smul_mul_smul_comm, hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [density, H_f_perarnau_ℂ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]

/-- **The qubit protocol of `ConcreteComplex` has no state-independent measurement of work.** Its
Hamiltonians `H_i_perarnau_ℂ = diag (0, 1)` and `H_f_perarnau_ℂ = σx` are the ones of the protocol
with the levels `0, 1` before, `1, -1` after, and the unitary `hadamard`. They do not commute. -/
theorem qubit_noGo :
    density ![0, 1] = H_i_perarnau_ℂ ∧ pulledBack hadamard ![1, -1] = H_f_perarnau_ℂ ∧
      ¬ ∃ M : WorkPOVM (Fin 2),
        AgreesTwoPoint hadamard ![0, 1] ![1, -1] M ∧ HasRightMean hadamard ![0, 1] ![1, -1] M := by
  have h₀ : density ![0, 1] = H_i_perarnau_ℂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [density, H_i_perarnau_ℂ]
  refine ⟨h₀, pulledBack_hadamard, ?_⟩
  rw [exists_iff_commute, h₀, pulledBack_hadamard]
  intro h
  have := congrFun (congrFun h.eq 0) 1
  simp [H_i_perarnau_ℂ, H_f_perarnau_ℂ, Matrix.mul_apply, Fin.sum_univ_two] at this

/-- In the qubit protocol the coherent state `ρ_plus_ℂ` has a true mean energy change that is larger
by `1` than the two-point mean: `1 / 2` against `-1 / 2`, the values of `ConcreteComplex`. -/
theorem qubit_gap :
    meanChange hadamard ![0, 1] ![1, -1] ρ_plus_ℂ -
      twoPointMean hadamard ![0, 1] ![1, -1] ρ_plus_ℂ = 1 := by
  rw [mean_gap, pulledBack_hadamard, ρ_plus_diag_projection_ℂ]
  norm_num [H_f_perarnau_ℂ, ρ_plus_ℂ, ρ_diag_ℂ, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- The unitary that exchanges the two levels. -/
def swap : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]⟩

/-- A protocol with `U ≠ 1` and distinct initial levels that has the measurement, for all final
levels: the unitary exchanges the two levels, and `K` is diagonal. -/
theorem swap_exists (E₁ : Fin 2 → ℝ) : swap ≠ 1 ∧
    ∃ M : WorkPOVM (Fin 2), AgreesTwoPoint swap ![0, 1] E₁ M ∧ HasRightMean swap ![0, 1] E₁ M := by
  constructor
  · intro h
    have := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    simp [swap] at this
  · rw [exists_iff_commute]
    have h : pulledBack swap E₁ = density ![E₁ 1, E₁ 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pulledBack, swap, density, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
    rw [h, commute_iff_eq, density, density, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]

/-- A degenerate protocol that has the measurement although `K = σx` is not diagonal: both initial
levels are `0`. Here the two means differ for some states (`mean_agree_iff`), and the two-point law
depends on the basis chosen in the degenerate level. -/
theorem degenerate_exists : ¬ (pulledBack hadamard ![1, -1]).IsDiag ∧
    ∃ M : WorkPOVM (Fin 2),
      AgreesTwoPoint hadamard 0 ![1, -1] M ∧ HasRightMean hadamard 0 ![1, -1] M := by
  constructor
  · rw [pulledBack_hadamard]
    intro h
    have := h (show (0 : Fin 2) ≠ 1 by decide)
    simp [H_f_perarnau_ℂ] at this
  · rw [exists_iff_commute]
    have h : density (0 : Fin 2 → ℝ) = 0 := by simp [density]
    rw [h]
    exact Commute.zero_right _

end SKEFTHawking.QuantumCrooks.WorkMeasurement

end
