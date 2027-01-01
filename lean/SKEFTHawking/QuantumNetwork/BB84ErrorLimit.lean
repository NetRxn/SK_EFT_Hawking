import Mathlib
import SKEFTHawking.QuantumNetwork.EntanglementEntropyCeiling
import SKEFTHawking.QuantumNetwork.SecretKeyRate

/-!
# The error rates at which BB84 data stop proving entanglement

In the entanglement based form of BB84 two parties share a two-qubit state `ρ` and compare outcomes
in the `Z` basis and in the `X` basis. The target state is `Φ⁺`, for which equal outcomes are
expected in both. The error rates are `bb84Error pauliZ ρ` and `bb84Error pauliX ρ`.

* `exists_isSeparableState_bb84Error_iff`: a pair `(e_Z, e_X)` is produced by some separable state
  if and only if `|1 - 2 e_Z| + |1 - 2 e_X| ≤ 1`. All two-qubit states are covered.
* `exists_isSeparableState_bb84Error_iff_half_le`: for error rates of at most `1/2` the condition is
  `1/2 ≤ e_Z + e_X`. For larger rates this form is wrong: the singlet has `e_Z = e_X = 1` and is
  entangled (`singlet_bb84Error`). Exchanging the two outcomes of one party in a basis replaces `e`
  by `1 - e`, which is why the absolute values appear.
* `isSeparableState_bellDiagState_bb84Weights`: the separable state is Bell-diagonal and is given as
  a mixture of products of eigenstates of `Z` and of `X`. For equal rates it exists for every
  `1/4 ≤ e ≤ 3/4` (`isSeparableState_bb84_symmetric`). This is the value 25% of the attack that
  measures each qubit in a random basis and sends on the result.
* `two_mul_le_traceNorm_ptB`: every state has `2 (1 - e_Z - e_X) ≤ ‖ρ^Γ‖₁`. So a sum of error rates
  below `1/2` forces a partial transpose that is not positive
  (`not_posSemidef_ptB_of_bb84Error_lt`).
* `bb84_crossover_lt_quarter`: the zero of the rate formula `1 - 2 h₂(e)` lies strictly below `1/4`.

**What is cited, not proved.** That a state without entanglement gives no secret key is a theorem
of M. Curty, M. Lewenstein and N. Lütkenhaus, Phys. Rev. Lett. 92, 217903 (2004). Between the zero
of `1 - 2 h₂(e)` near 11% and the value 25% other protocols do give a key, in part of the range:
D. Gottesman and H.-K. Lo, quant-ph/0105121, with messages in both directions (up to 18.9%), and
B. Kraus, N. Gisin and R. Renner, quant-ph/0410215, with noise added before one-way processing.
These references and numbers are from memory and were not checked against the papers here. Nothing
in this file says that a key exists at a given error rate. No novelty is claimed.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker

/-! ## Error rates -/

/-- The BB84 error rate of a two-qubit state in the eigenbasis of `σ`: the probability
`tr ((1 - σ ⊗ σ)/2 ρ)` that the two outcomes differ. The target state is `Φ⁺`. -/
noncomputable def bb84Error (σ : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  (((2⁻¹ : ℂ) • (1 - σ ⊗ₖ σ)) * ρ).trace.re

/-- In the `Z` basis the error rate is the weight of `01` and `10`. -/
theorem bb84Error_pauliZ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    bb84Error pauliZ ρ = (ρ (0, 1) (0, 1)).re + (ρ (1, 0) (1, 0)).re := by
  simp [bb84Error, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.one_apply, pauliZ, Matrix.kroneckerMap_apply]
  ring

/-- In the `X` basis the error rate is read off the trace and the antidiagonal of the matrix. -/
theorem bb84Error_pauliX (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    bb84Error pauliX ρ = (ρ.trace.re - ((ρ (0, 0) (1, 1)).re + (ρ (1, 1) (0, 0)).re +
      (ρ (0, 1) (1, 0)).re + (ρ (1, 0) (0, 1)).re)) / 2 := by
  simp [bb84Error, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.one_apply, pauliX, Matrix.kroneckerMap_apply]
  ring

/-- Error rates of the Bell-diagonal state with weights `p` on `Φ⁺, Ψ⁺, Ψ⁻, Φ⁻`. The state `Ψ⁻`
counts in both. -/
theorem bb84Error_bellDiagState (p : Fin 4 → ℝ) :
    bb84Error pauliZ (bellDiagState p) = p 1 + p 2 ∧
      bb84Error pauliX (bellDiagState p) = p 2 + p 3 := by
  rw [bb84Error_pauliZ, bb84Error_pauliX]
  constructor <;>
    simp [bellDiagState, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, bellBlock_apply, pauliOp, pauliX, pauliY, pauliZ, Matrix.one_apply] <;> ring

/-! ## Necessity: states with a positive partial transpose -/

private theorem quad_nonneg {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hM : M.PosSemidef)
    (i j : Fin 2 × Fin 2) {s : ℝ} (hs : s * s = 1) :
    0 ≤ (M i i).re + (M j j).re + s * ((M i j).re + (M j i).re) := by
  have h := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg
    (Pi.single i (1 : ℂ) + Pi.single j (s : ℂ)))).1
  have hsc : (s : ℂ) * s = 1 := by exact_mod_cast hs
  have h2 : star (Pi.single i (1 : ℂ) + Pi.single j (s : ℂ)) ⬝ᵥ
      M *ᵥ (Pi.single i (1 : ℂ) + Pi.single j (s : ℂ)) =
        M i i + M j j + s * (M i j + M j i) := by
    have hst : star (Pi.single i (1 : ℂ) + Pi.single j (s : ℂ) : Fin 2 × Fin 2 → ℂ) =
        Pi.single i (1 : ℂ) + Pi.single j (s : ℂ) := by
      rw [star_add, Pi.star_single, Pi.star_single, star_one, Complex.star_def, Complex.conj_ofReal]
    rw [hst, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [single_dotProduct, Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one, one_mul]
    linear_combination (M j j) * hsc
  rw [h2] at h
  simpa using h

/-- **States with a positive partial transpose.** If a two-qubit state and its partial transpose are
both positive, then `|1 - 2 e_Z| + |1 - 2 e_X| ≤ 1`. -/
theorem abs_add_abs_le_of_ptB_posSemidef {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : IsDensityOperator ρ) (hpt : (ptB ρ).PosSemidef) :
    |1 - 2 * bb84Error pauliZ ρ| + |1 - 2 * bb84Error pauliX ρ| ≤ 1 := by
  have h1 := quad_nonneg hρ.1 (0, 0) (1, 1) (s := 1) (by norm_num)
  have h2 := quad_nonneg hρ.1 (0, 0) (1, 1) (s := -1) (by norm_num)
  have h3 := quad_nonneg hρ.1 (0, 1) (1, 0) (s := 1) (by norm_num)
  have h4 := quad_nonneg hρ.1 (0, 1) (1, 0) (s := -1) (by norm_num)
  have h5 := quad_nonneg hpt (0, 0) (1, 1) (s := 1) (by norm_num)
  have h6 := quad_nonneg hpt (0, 0) (1, 1) (s := -1) (by norm_num)
  have h7 := quad_nonneg hpt (0, 1) (1, 0) (s := 1) (by norm_num)
  have h8 := quad_nonneg hpt (0, 1) (1, 0) (s := -1) (by norm_num)
  have ht := congrArg Complex.re hρ.2
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.add_re, Complex.one_re] at ht
  simp only [ptB, Matrix.of_apply] at h5 h6 h7 h8
  rw [bb84Error_pauliZ, bb84Error_pauliX, hρ.2, Complex.one_re]
  rcases abs_cases (1 - 2 * ((ρ (0, 1) (0, 1)).re + (ρ (1, 0) (1, 0)).re)) with h | h <;>
  rcases abs_cases (1 - 2 * ((1 - ((ρ (0, 0) (1, 1)).re + (ρ (1, 1) (0, 0)).re +
      (ρ (0, 1) (1, 0)).re + (ρ (1, 0) (0, 1)).re)) / 2)) with h' | h' <;>
  rw [h.1, h'.1] <;> linarith

/-- The partial transpose of a separable state is positive (A. Peres, 1996, from memory).
`LossyPairWarm.lean` has a private copy of this statement. -/
theorem IsSeparableState.ptB_posSemidef {d : ℕ} {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (h : IsSeparableState ρ) : (ptB ρ).PosSemidef := by
  obtain ⟨n, p, α, β, hp, -, hα, hβ, rfl⟩ := h
  have h1 : ptB (∑ i, (p i : ℂ) • (α i ⊗ₖ β i)) = ∑ i, (p i : ℂ) • (α i ⊗ₖ (β i)ᵀ) := by
    rw [ptB_sum]; rfl
  rw [h1]
  exact Matrix.posSemidef_sum _ fun i _ =>
    ((hα i).1.kronecker (hβ i).1.transpose).smul (Complex.zero_le_real.mpr (hp i))

/-- **BB84 data bound the partial transpose from below:** `2 (1 - e_Z - e_X) ≤ ‖ρ^Γ‖₁` for every
two-qubit state. The negativity `(‖ρ^Γ‖₁ - 1)/2` is at least `1/2 - e_Z - e_X`. -/
theorem two_mul_le_traceNorm_ptB {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : IsDensityOperator ρ) :
    2 * (1 - bb84Error pauliZ ρ - bb84Error pauliX ρ) ≤ traceNorm (ptB ρ) := by
  have h := overlap_maxEntState_le hρ.1.isHermitian
  have h1 := quad_nonneg hρ.1 (0, 1) (1, 0) (s := -1) (by norm_num)
  have ht := congrArg Complex.re hρ.2
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.add_re, Complex.one_re] at ht
  have h2 : (maxEntState 2 * ρ).trace.re = ((ρ (0, 0) (0, 0)).re + (ρ (1, 1) (1, 1)).re +
      (ρ (0, 0) (1, 1)).re + (ρ (1, 1) (0, 0)).re) / 2 := by
    simp [maxEntState, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  rw [h2] at h
  rw [bb84Error_pauliZ, bb84Error_pauliX, hρ.2, Complex.one_re]
  push_cast at h
  linarith

/-- **Below `e_Z + e_X = 1/2` the data prove entanglement:** the partial transpose is not positive,
so the state is not separable. Both error rates below `1/4` is a special case. -/
theorem not_posSemidef_ptB_of_bb84Error_lt {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : IsDensityOperator ρ) (h : bb84Error pauliZ ρ + bb84Error pauliX ρ < 1 / 2) :
    ¬ (ptB ρ).PosSemidef ∧ ¬ IsSeparableState ρ := by
  have h1 : ¬ (ptB ρ).PosSemidef := fun hpt => by
    have h2 := two_mul_le_traceNorm_ptB hρ
    have h3 : (ptB ρ).trace = ρ.trace := rfl
    rw [traceNorm_posSemidef hpt, h3, hρ.2, Complex.one_re] at h2
    linarith
  exact ⟨h1, fun hs => h1 hs.ptB_posSemidef⟩

/-- The eigenvalue of the partial transpose of a Bell-diagonal state that turns negative for a large
weight of `Φ⁺` is `1/2 - p_{Φ⁺}`. -/
theorem bellPTeig_two_eq_half_sub {p : Fin 4 → ℝ} (h1 : ∑ i, p i = 1) :
    bellPTeig p 2 = 1 / 2 - p 0 := by
  rw [Fin.sum_univ_four] at h1
  simp [bellPTeig, bellY, Fin.sum_univ_four]
  linarith

/-- For Bell-diagonal states the negativity is at least `1/2 - e_Z - e_X`. -/
theorem half_sub_le_negativityBellDiag {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    1 / 2 - bb84Error pauliZ (bellDiagState p) - bb84Error pauliX (bellDiagState p) ≤
      negativityBellDiag p := by
  have h2 := two_mul_le_traceNorm_ptB (isDensityOperator_bellDiagState h0 h1)
  rw [traceNorm_ptB_bellDiagState] at h2
  rw [negativityBellDiag_eq]
  linarith

/-! ## Sufficiency: an explicit mixture of products -/

/-- The Bell weights, in the order `Φ⁺, Ψ⁺, Ψ⁻, Φ⁻`, of the state
`(1 + (1 - 2 e_Z) Z ⊗ Z + (1 - 2 e_X) X ⊗ X)/4`. For `e_Z = e_X = 1/4` they are
`1/2, 1/4, 0, 1/4`. -/
noncomputable def bb84Weights (eZ eX : ℝ) : Fin 4 → ℝ :=
  ![(3 - 2 * eZ - 2 * eX) / 4, (1 + 2 * eZ - 2 * eX) / 4, (2 * eZ + 2 * eX - 1) / 4,
    (1 - 2 * eZ + 2 * eX) / 4]

/-- The state with the weights `bb84Weights e_Z e_X` has the error rates `e_Z` and `e_X`. -/
theorem bb84Error_bb84Weights (eZ eX : ℝ) :
    bb84Error pauliZ (bellDiagState (bb84Weights eZ eX)) = eZ ∧
      bb84Error pauliX (bellDiagState (bb84Weights eZ eX)) = eX := by
  obtain ⟨h1, h2⟩ := bb84Error_bellDiagState (bb84Weights eZ eX)
  rw [h1, h2]
  constructor <;> simp [bb84Weights] <;> ring

/-- The eigenprojector `(1 + ε σ)/2`. -/
private noncomputable def halfProj (σ : Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • (1 + (ε : ℂ) • σ)

private theorem halfProj_density {σ : Matrix (Fin 2) (Fin 2) ℂ} (h1 : σᴴ = σ) (h2 : σ * σ = 1)
    (h3 : σ.trace = 0) {ε : ℝ} (hε : ε * ε = 1) : IsDensityOperator (halfProj σ ε) := by
  have hεc : (ε : ℂ) * ε = 1 := by exact_mod_cast hε
  have hH : (halfProj σ ε)ᴴ = halfProj σ ε := by
    simp [halfProj, Matrix.conjTranspose_smul, h1]
  have hP : (halfProj σ ε)ᴴ * halfProj σ ε = halfProj σ ε := by
    have h4 : (1 + (ε : ℂ) • σ) * (1 + (ε : ℂ) • σ) = (2 : ℂ) • (1 + (ε : ℂ) • σ) := by
      have h5 : ((ε : ℂ) • σ) * ((ε : ℂ) • σ) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul, hεc, one_smul]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h5, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one]
      module
    rw [hH, halfProj, Matrix.smul_mul, Matrix.mul_smul, h4]
    module
  refine ⟨hP ▸ Matrix.posSemidef_conjTranspose_mul_self _, ?_⟩
  simp [halfProj, Matrix.trace_smul, Matrix.trace_add, h3]

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- The eight products: a basis, the outcome of the first party, and whether the second outcome is
equal to it. -/
private theorem bb84_mixture (a b s t : ℝ) (hab : a + b = 1) :
    bellDiagState (bb84Weights ((1 - s) / 2) ((1 - t) / 2)) =
      ∑ i : Bool × Bool × Bool,
        (((if i.1 then a + sgn i.2.2 * s else b + sgn i.2.2 * t) / 4 : ℝ) : ℂ) •
          (halfProj (if i.1 then pauliZ else pauliX) (sgn i.2.1) ⊗ₖ
            halfProj (if i.1 then pauliZ else pauliX) (sgn i.2.1 * sgn i.2.2)) := by
  have hb : b = 1 - a := by linarith
  subst hb
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [bellDiagState, bb84Weights, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, bellBlock_apply, Matrix.kroneckerMap_apply,
    halfProj, sgn, ite_true, Bool.false_eq_true, ite_false]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [pauliOp, pauliX, pauliY, pauliZ] <;> ring

private theorem isSeparableState_of_fintype {ι : Type*} [Fintype ι] {p : ι → ℝ}
    {α β : ι → Matrix (Fin 2) (Fin 2) ℂ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hα : ∀ i, IsDensityOperator (α i)) (hβ : ∀ i, IsDensityOperator (β i)) :
    IsSeparableState (∑ i, (p i : ℂ) • (α i ⊗ₖ β i)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => p (e i), fun i => α (e i), fun i => β (e i), fun i => hp _, ?_,
    fun i => hα _, fun i => hβ _, ?_⟩
  · rw [Equiv.sum_comp e p, hs]
  · rw [Equiv.sum_comp e fun i => (p i : ℂ) • (α i ⊗ₖ β i)]

/-- **The separable state.** For `|1 - 2 e_Z| + |1 - 2 e_X| ≤ 1` the Bell-diagonal state with error
rates `e_Z` and `e_X` is a mixture of products of eigenstates of `Z ⊗ Z` and of `X ⊗ X`. The proof
writes the mixture down; the criterion of the positive partial transpose is not used. -/
theorem isSeparableState_bellDiagState_bb84Weights {eZ eX : ℝ}
    (h : |1 - 2 * eZ| + |1 - 2 * eX| ≤ 1) :
    IsSeparableState (bellDiagState (bb84Weights eZ eX)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - 2 * eZ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - 2 * eX := ⟨_, rfl⟩
  rw [← hs, ← ht] at h
  rw [show eZ = (1 - s) / 2 by rw [hs]; ring, show eX = (1 - t) / 2 by rw [ht]; ring,
    bb84_mixture |s| (1 - |s|) s t (by ring)]
  have hs1 := neg_abs_le s
  have hs2 := le_abs_self s
  have ht1 := neg_abs_le t
  have ht2 := le_abs_self t
  have hden : ∀ (c : Bool) {ε : ℝ}, ε * ε = 1 →
      IsDensityOperator (halfProj (if c then pauliZ else pauliX) ε) := by
    intro c ε hε
    cases c
    · exact halfProj_density pauliX_conjTranspose pauliX_mul_self
        (by simp [pauliX, Matrix.trace_fin_two]) hε
    · exact halfProj_density pauliZ_conjTranspose pauliZ_mul_self
        (by simp [pauliZ, Matrix.trace_fin_two]) hε
  refine isSeparableState_of_fintype ?_ ?_ (fun i => hden _ (sgn_mul_self _)) (fun i => hden _ ?_)
  · rintro ⟨c, -, r⟩
    cases c <;> cases r <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;> linarith
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, sgn, ite_true, Bool.false_eq_true,
      ite_false]
    ring
  · rw [mul_mul_mul_comm, sgn_mul_self, sgn_mul_self, one_mul]

/-- **Error rate `e` in both bases without entanglement,** for every `1/4 ≤ e ≤ 3/4`. The range
`1/4 ≤ e ≤ 1/2` is the one of interest for BB84. -/
theorem isSeparableState_bb84_symmetric {e : ℝ} (h1 : 1 / 4 ≤ e) (h2 : e ≤ 3 / 4) :
    IsSeparableState (bellDiagState (bb84Weights e e)) ∧
      bb84Error pauliZ (bellDiagState (bb84Weights e e)) = e ∧
      bb84Error pauliX (bellDiagState (bb84Weights e e)) = e := by
  refine ⟨isSeparableState_bellDiagState_bb84Weights ?_, bb84Error_bb84Weights e e⟩
  have h : |1 - 2 * e| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-! ## The exact range -/

/-- **Which BB84 error rates a separable state can produce.** Over all two-qubit states the pair
`(e_Z, e_X)` is compatible with separability if and only if `|1 - 2 e_Z| + |1 - 2 e_X| ≤ 1`. -/
theorem exists_isSeparableState_bb84Error_iff (eZ eX : ℝ) :
    (∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsSeparableState ρ ∧
      bb84Error pauliZ ρ = eZ ∧ bb84Error pauliX ρ = eX) ↔
      |1 - 2 * eZ| + |1 - 2 * eX| ≤ 1 := by
  constructor
  · rintro ⟨ρ, hρ, rfl, rfl⟩
    exact abs_add_abs_le_of_ptB_posSemidef hρ.isDensityOperator hρ.ptB_posSemidef
  · exact fun h => ⟨_, isSeparableState_bellDiagState_bb84Weights h, bb84Error_bb84Weights eZ eX⟩

/-- **The criterion for error rates up to `1/2`:** they are compatible with a separable state if and
only if `1/2 ≤ e_Z + e_X`. -/
theorem exists_isSeparableState_bb84Error_iff_half_le {eZ eX : ℝ} (hZ : eZ ≤ 1 / 2)
    (hX : eX ≤ 1 / 2) :
    (∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsSeparableState ρ ∧
      bb84Error pauliZ ρ = eZ ∧ bb84Error pauliX ρ = eX) ↔ 1 / 2 ≤ eZ + eX := by
  rw [exists_isSeparableState_bb84Error_iff, abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith)]
  constructor <;> intro h <;> linarith

/-- **The bound on the sum alone is not sufficient.** The singlet is a state with both error rates
equal to one, so `1/2 ≤ e_Z + e_X`, and no separable state has these rates. -/
theorem singlet_bb84Error :
    IsDensityOperator (bellDiagState ![0, 0, 1, 0]) ∧
      bb84Error pauliZ (bellDiagState ![0, 0, 1, 0]) = 1 ∧
      bb84Error pauliX (bellDiagState ![0, 0, 1, 0]) = 1 ∧
      ¬ ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsSeparableState ρ ∧
        bb84Error pauliZ ρ = 1 ∧ bb84Error pauliX ρ = 1 := by
  obtain ⟨h1, h2⟩ := bb84Error_bellDiagState ![0, 0, 1, 0]
  refine ⟨isDensityOperator_bellDiagState ?_ ?_, by rw [h1]; simp, by rw [h2]; simp, ?_⟩
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_four]
  · rw [exists_isSeparableState_bb84Error_iff]
    norm_num

/-! ## The zero of the one-way rate formula is a different number -/

/-- **The zero of `1 - 2 h₂(e)` lies strictly below `1/4`.** It marks where one rate formula stops
being positive. It is not the error rate at which the data stop proving entanglement. -/
theorem bb84_crossover_lt_quarter {eStar : ℝ} (hes : eStar ∈ Set.Icc (0 : ℝ) 2⁻¹)
    (hStar : bb84KeyRate eStar = 0) : eStar < 1 / 4 := by
  by_contra hc
  have hq : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ := by constructor <;> norm_num
  have h1 := bb84KeyRate_strictAntiOn.antitoneOn hq hes (not_lt.1 hc)
  rw [hStar] at h1
  have h2 : Real.log 2 / 2 < Real.binEntropy (1 / 4) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h3 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have h5 : Real.binEntropy (1 / 4) = 1 / 4 * Real.log 4 + 3 / 4 * Real.log (4 / 3) := by
      rw [Real.binEntropy]; norm_num
    rw [h5, h4]
    linarith
  have h3 : bb84KeyRate (1 / 4) < 0 := by
    have hl := log_two_pos
    unfold bb84KeyRate binEntropyBit
    rw [sub_neg, ← mul_div_assoc, lt_div_iff₀ hl]
    linarith
  linarith

end SKEFTHawking.QuantumNetwork
