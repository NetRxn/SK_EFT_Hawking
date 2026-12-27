import SKEFTHawking.QuantumNetwork.DiamondNormAttainment
import SKEFTHawking.QuantumNetwork.DiamondNormChoiUpper
import SKEFTHawking.QuantumNetwork.NegativityGeneral

/-!
# The diamond distance is attained on a pure input

`exists_diamondDist_eq` gives an optimal input density operator. Here the optimum is moved to a
pure state: there is a unit vector `ψ` on system ⊗ ancilla with

`diamondDist Φ₁ Φ₂ = D((Φ₁ ⊗ id)|ψ⟩⟨ψ|, (Φ₂ ⊗ id)|ψ⟩⟨ψ|)`.

The argument is convexity: the output trace distance is a convex function of the input, a density
operator is a convex combination of the rank-one projectors on its eigenvectors, so one of them
does at least as well as the mixture.

* `eq_sum_eigenvalue_smul_proj` : `ρ = ∑ᵢ λᵢ |vᵢ⟩⟨vᵢ|` for Hermitian `ρ`, with unit vectors `vᵢ`.
* `exists_pure_traceDist_ge` : some eigenprojector of `ρ` gives an output trace distance at least
  that of `ρ`.
* `exists_pure_diamondDist_eq` : the diamond distance is attained on a pure input.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `i`-th eigenvector of a Hermitian matrix, as a column. -/
noncomputable def eigenColumn {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    Matrix ι (Fin 1) ℂ :=
  fun a _ => (hA.eigenvectorUnitary : Matrix ι ι ℂ) a i

/-- The eigenvector columns are unit vectors. -/
theorem eigenColumn_unit {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    (eigenColumn hA i)ᴴ * eigenColumn hA i = 1 := by
  have hU : (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using this
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  have h := congrFun (congrFun hU i) i
  simpa [Matrix.mul_apply, eigenColumn] using h

/-- **Spectral decomposition into rank-one projectors:** `A = ∑ᵢ λᵢ |vᵢ⟩⟨vᵢ|`. -/
theorem eq_sum_eigenvalue_smul_proj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = ∑ i, ((hA.eigenvalues i : ℝ) : ℂ) • (eigenColumn hA i * (eigenColumn hA i)ᴴ) := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, Matrix.sum_apply,
    Matrix.smul_apply, eigenColumn, Matrix.conjTranspose_apply, Finset.univ_unique,
    Finset.sum_singleton, smul_eq_mul, Function.comp_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => (mul_right_comm _ _ _).trans (mul_comm _ _)

/-- `krausMap` commutes with finite weighted sums. -/
theorem krausMap_sum_smul {m : ℕ} {κ : Type*} (K : Fin m → Matrix ι ι ℂ) (s : Finset κ)
    (c : κ → ℂ) (P : κ → Matrix ι ι ℂ) :
    krausMap K (∑ i ∈ s, c i • P i) = ∑ i ∈ s, c i • krausMap K (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [krausMap]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, krausMap_add, krausMap_smul, ih]

/-- **Some eigenprojector does at least as well as the mixture.** For a density operator `ρ` and
two Kraus families, there is a unit vector `ψ` whose pure state gives an output trace distance at
least that of `ρ`. -/
theorem exists_pure_traceDist_ge {m : ℕ} (K₁ K₂ : Fin m → Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityOperator ρ) :
    ∃ ψ : Matrix ι (Fin 1) ℂ, ψᴴ * ψ = 1 ∧
      traceDist (krausMap K₁ ρ) (krausMap K₂ ρ)
        ≤ traceDist (krausMap K₁ (ψ * ψᴴ)) (krausMap K₂ (ψ * ψᴴ)) := by
  set hA := hρ.1.isHermitian
  set lam := hA.eigenvalues with hlam
  set P : ι → Matrix ι ι ℂ := fun i => eigenColumn hA i * (eigenColumn hA i)ᴴ with hP
  have hdec : ρ = ∑ i, ((lam i : ℝ) : ℂ) • P i := eq_sum_eigenvalue_smul_proj hA
  have hnn : ∀ i, 0 ≤ lam i := fun i => hρ.1.eigenvalues_nonneg i
  have hsum : ∑ i, lam i = 1 := by
    have h := hA.trace_eq_sum_eigenvalues
    rw [hρ.2] at h
    have h2 : ((∑ i, lam i : ℝ) : ℂ) = 1 := by rw [h]; push_cast; rfl
    exact_mod_cast h2
  set f : Matrix ι ι ℂ → ℝ := fun σ => traceNorm (krausMap K₁ σ - krausMap K₂ σ) with hf
  have hconv : f ρ ≤ ∑ i, lam i * f (P i) := by
    have h1 : krausMap K₁ ρ - krausMap K₂ ρ
        = ∑ i, ((lam i : ℝ) : ℂ) • (krausMap K₁ (P i) - krausMap K₂ (P i)) := by
      conv_lhs => rw [hdec]
      rw [krausMap_sum_smul, krausMap_sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
    simp only [hf]
    rw [h1]
    refine (traceNorm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => traceNorm_smul_nonneg (hnn i) _
  -- some index does at least as well
  have hex : ∃ i, f ρ ≤ f (P i) := by
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    have hlt : ∑ i, lam i * f (P i) < ∑ i, lam i * f ρ := by
      obtain ⟨j, hj⟩ : ∃ j, 0 < lam j := by
        by_contra hall
        simp only [not_exists, not_lt] at hall
        have : ∑ i, lam i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith
      exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hcon i).le (hnn i))
        ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hcon j) hj⟩
    rw [← Finset.sum_mul, hsum, one_mul] at hlt
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨eigenColumn hA i, eigenColumn_unit hA i, ?_⟩
  unfold traceDist
  have : f ρ ≤ f (P i) := hi
  simp only [hf, hP] at this
  linarith

/-- The set defining `diamondDist` is bounded above for arbitrary Kraus families (the density
operators are compact and the output trace distance is continuous). -/
theorem diamondDist_bddAbove_of_kraus {m n : ℕ} (K₁ K₂ : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    BddAbove {d | ∃ ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator ρ ∧
      d = traceDist (krausMap (tensorKraus K₁) ρ) (krausMap (tensorKraus K₂) ρ)} := by
  have hcont : Continuous (fun ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ => (1 / 2 : ℝ) *
        traceNorm (krausMap (tensorKraus K₁) ρ - krausMap (tensorKraus K₂) ρ)) :=
    continuous_const.mul (continuous_traceNorm.comp
      ((continuous_krausMap _).sub (continuous_krausMap _)))
  obtain ⟨B, hB⟩ := (isCompact_isDensityOperator.image hcont).bddAbove
  refine ⟨B, ?_⟩
  rintro d ⟨σ, hσ, rfl⟩
  exact hB ⟨σ, hσ, rfl⟩

omit [DecidableEq ι] in
/-- A unit vector gives a pure density operator. -/
theorem isDensityOperator_pure {ψ : Matrix ι (Fin 1) ℂ} (hψ : ψᴴ * ψ = 1) :
    IsDensityOperator (ψ * ψᴴ) :=
  ⟨Matrix.posSemidef_self_mul_conjTranspose ψ, by rw [Matrix.trace_mul_comm, hψ]; simp⟩

/-- **The diamond distance is attained on a pure input.** There is a unit vector `ψ` on
system ⊗ ancilla with `diamondDist Φ₁ Φ₂ = D((Φ₁ ⊗ id)|ψ⟩⟨ψ|, (Φ₂ ⊗ id)|ψ⟩⟨ψ|)`. Holds for
arbitrary Kraus families; trace preservation is not needed. -/
theorem exists_pure_diamondDist_eq {m n : ℕ} [NeZero n]
    (K₁ K₂ : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    ∃ ψ : Matrix (Fin n × Fin n) (Fin 1) ℂ, ψᴴ * ψ = 1 ∧
      diamondDist K₁ K₂
        = traceDist (krausMap (tensorKraus K₁) (ψ * ψᴴ)) (krausMap (tensorKraus K₂) (ψ * ψᴴ)) := by
  obtain ⟨ρ, hρ, hval⟩ := exists_diamondDist_eq (K₁ := K₁) (K₂ := K₂)
  obtain ⟨ψ, hψ, hge⟩ := exists_pure_traceDist_ge (tensorKraus K₁) (tensorKraus K₂) hρ
  refine ⟨ψ, hψ, le_antisymm ?_
    (le_csSup (diamondDist_bddAbove_of_kraus K₁ K₂) ⟨_, isDensityOperator_pure hψ, rfl⟩)⟩
  rw [hval]
  exact hge

end SKEFTHawking.QuantumNetwork
