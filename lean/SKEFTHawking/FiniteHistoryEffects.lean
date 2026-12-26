import SKEFTHawking.FiniteKMSClasses
import SKEFTHawking.QuantumNetwork.FiniteInterventionProcess
import SKEFTHawking.QuantumNetwork.FidelityBounds

/-! History effects of a repeated instrument at a faithful state. A history lists the
outcomes of successive interventions in time order. Its effect is obtained in the
Heisenberg picture: the branch of the first outcome, applied to the first gap map, applied
to the effect of the remaining history. When the branches of the identity sum to the
identity and the gaps are unital, the effects of every depth sum to the identity, and they
span all observables as soon as the single-intervention effects do; the reconstructed
space of their images under a surjective map then has the full dimension, and that of
their fully reset images has dimension one. The measure-and-prepare instrument of a family
of self-adjoint effects of nonzero weight in the state, reversed at the state, has those
effects as its single-intervention effects; each branch forms a reversible pair with its
state map and preserves positivity for a positive effect. -/

noncomputable section
open Matrix
open scoped ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteHistoryEffects
open FinitePositiveKernel FiniteKMSGeometry FiniteKMSSectors FiniteDephasingSchedule
open QuantumNetwork.FiniteInterventionProcess

/-- A surjective linear map sends a spanning family to a spanning family. -/
theorem span_range_comp_eq_top {ι V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {Ψ : V →ₗ[ℂ] W} (hΨ : Function.Surjective Ψ)
    {M : ι → V} (hM : Submodule.span ℂ (Set.range M) = ⊤) :
    Submodule.span ℂ (Set.range fun u => Ψ (M u)) = ⊤ := by
  have h : (Set.range fun u => Ψ (M u)) = Ψ '' Set.range M := Set.range_comp Ψ M
  rw [h, ← Submodule.map_span, hM, Submodule.map_top, LinearMap.range_eq_top]
  exact hΨ

section Effects
variable {n : Type*} [DecidableEq n] {o : ℕ}
variable (J : Fin o → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)

/-- The effect of a history of outcomes in time order: the branch of the first outcome,
applied to the first gap map, applied to the effect of the remaining history. The head of
the list of gaps is the gap after the first intervention. -/
def effect : (gs : List (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) →
    History o (gs.length + 1) → Matrix n n ℂ
  | [], u => J u.1 1
  | g :: gs, u => J u.1 (g (effect gs u.2))

theorem effect_nil (u : History o 1) : effect J [] u = J u.1 1 := rfl

theorem effect_cons (g : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (gs : List (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) (u : History o (gs.length + 2)) :
    effect J (g :: gs) u = J u.1 (g (effect J gs u.2)) := rfl

/-- When the branches of the identity sum to the identity and the gaps are unital, the
effects of every depth sum to the identity. -/
theorem sum_effect (gs : List (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (hJ : ∑ k, J k 1 = 1) (hg : ∀ g ∈ gs, g 1 = 1) : ∑ u, effect J gs u = 1 := by
  induction gs with
  | nil =>
    change ∑ u : Fin o × Unit, J u.1 1 = 1
    rw [Fintype.sum_prod_type]
    simpa using hJ
  | cons g gs ih =>
    change ∑ u : Fin o × History o (gs.length + 1), J u.1 (g (effect J gs u.2)) = 1
    rw [Fintype.sum_prod_type]
    simp only [← map_sum]
    rw [ih fun g' h => hg g' (List.mem_cons_of_mem _ h), hg g List.mem_cons_self, hJ]

/-- When the branches of the identity sum to the identity and the gaps are unital, summing
a history effect over all outcomes after the first leaves the single-intervention effect
of the first outcome. -/
theorem sum_effect_cons (g : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (gs : List (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (hJ : ∑ k, J k 1 = 1) (hg : ∀ g' ∈ g :: gs, g' 1 = 1) (k : Fin o) :
    ∑ u : History o (gs.length + 1), effect J (g :: gs) (k, u) = J k 1 := by
  change ∑ u : History o (gs.length + 1), J k (g (effect J gs u)) = J k 1
  rw [← map_sum, ← map_sum, sum_effect J gs hJ fun g' h => hg g' (List.mem_cons_of_mem _ h),
    hg g List.mem_cons_self]

/-- History effects are self-adjoint when the branches and the gaps preserve adjoints. -/
theorem effect_conjTranspose (gs : List (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (hJ : ∀ k A, (J k A)ᴴ = J k Aᴴ) (hg : ∀ g ∈ gs, ∀ A, (g A)ᴴ = g Aᴴ)
    (u : History o (gs.length + 1)) : (effect J gs u)ᴴ = effect J gs u := by
  induction gs with
  | nil => rw [effect_nil, hJ, conjTranspose_one]
  | cons g gs ih =>
    rw [effect_cons, hJ, hg g List.mem_cons_self,
      ih (fun g' h => hg g' (List.mem_cons_of_mem _ h))]

/-- History effects are positive semidefinite when the branches and the gaps preserve
positivity. -/
theorem effect_posSemidef (gs : List (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (hJ : ∀ k A, A.PosSemidef → (J k A).PosSemidef)
    (hg : ∀ g ∈ gs, ∀ A : Matrix n n ℂ, A.PosSemidef → (g A).PosSemidef)
    (u : History o (gs.length + 1)) : (effect J gs u).PosSemidef := by
  induction gs with
  | nil => exact hJ _ _ PosSemidef.one
  | cons g gs ih =>
    exact hJ _ _ (hg g List.mem_cons_self _
      (ih (fun g' h => hg g' (List.mem_cons_of_mem _ h)) u.2))

/-- When the branches of the identity sum to the identity and the gaps are unital, every
single-intervention effect lies in the span of the history effects of any depth. -/
theorem single_mem_span_effect (gs : List (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (hJ : ∑ k, J k 1 = 1) (hg : ∀ g ∈ gs, g 1 = 1) (k : Fin o) :
    J k 1 ∈ Submodule.span ℂ (Set.range (effect J gs)) := by
  cases gs with
  | nil => exact Submodule.subset_span ⟨(k, ()), rfl⟩
  | cons g gs =>
    rw [← sum_effect_cons J g gs hJ hg k]
    exact Submodule.sum_mem _ fun u _ => Submodule.subset_span ⟨(k, u), rfl⟩

/-- When the branches of the identity sum to the identity, the gaps are unital and the
single-intervention effects span all observables, the history effects of every depth span
all observables. -/
theorem span_effect_eq_top (gs : List (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (hJ : ∑ k, J k 1 = 1) (hg : ∀ g ∈ gs, g 1 = 1)
    (hspan : Submodule.span ℂ (Set.range fun k => J k 1) = ⊤) :
    Submodule.span ℂ (Set.range (effect J gs)) = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact single_mem_span_effect J gs hJ hg k

end Effects

section History
variable {n : Type*} [Fintype n] [DecidableEq n] (S : Root n) {o : ℕ}
variable (J : Fin o → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
variable (gs : List (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
variable {K : Matrix (History o (gs.length + 1)) (History o (gs.length + 1)) ℂ}
variable (hK : K.PosSemidef)

omit [Fintype n] in
/-- When the branches of the identity sum to the identity and the gaps are unital, the
identity lies in the span of the images of the history effects under a unital map. -/
theorem one_mem_span_effect (hJ : ∑ k, J k 1 = 1) (hg : ∀ g ∈ gs, g 1 = 1)
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hΨ : Ψ 1 = 1) :
    (1 : Matrix n n ℂ) ∈ Submodule.span ℂ (Set.range fun u => Ψ (effect J gs u)) := by
  have h : (1 : Matrix n n ℂ) = ∑ u, Ψ (effect J gs u) := by
    rw [← map_sum, sum_effect J gs hJ hg, hΨ]
  rw [h]
  exact Submodule.sum_mem _ fun u _ => Submodule.subset_span ⟨u, rfl⟩

include S in
/-- When the branches of the identity sum to the identity, the gaps are unital and the
single-intervention effects span all observables, the images of the history effects of any
depth under a surjective map reconstruct a space of full dimension. -/
theorem finrank_history (hJ : ∑ k, J k 1 = 1) (hg : ∀ g ∈ gs, g 1 = 1)
    (hspan : Submodule.span ℂ (Set.range fun k => J k 1) = ⊤)
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hΨ : Function.Surjective Ψ)
    (hKM : K = S.formKernel fun u => Ψ (effect J gs u)) :
    Module.finrank ℂ (Space K hK) = Fintype.card n * Fintype.card n :=
  (S.finrank_form_eq_iff hK hKM).mpr
    (span_range_comp_eq_top hΨ (span_effect_eq_top J gs hJ hg hspan))

/-- When the branches of the identity sum to the identity and the gaps are unital, the
fully reset history effects of any depth reconstruct a space of dimension one. -/
theorem finrank_history_reset (hJ : ∑ k, J k 1 = 1) (hg : ∀ g ∈ gs, g 1 = 1)
    (hKM : K = S.formKernel fun u => expectation S (effect J gs u)) :
    Module.finrank ℂ (Space K hK) = 1 :=
  S.finrank_space_of_scalar hK hKM
    (fun _ => expectation_mem_span_one _)
    (one_mem_span_effect J gs hJ hg (expectation_one S))

end History

section MeasurePrepare
variable {n : Type*} [Fintype n] [DecidableEq n] (S : Root n) {o : ℕ}
variable (E : Fin o → Matrix n n ℂ)

/-- The Heisenberg branch of the measure-and-prepare instrument of a family of effects,
reversed at the state: an observable goes to the multiple of the effect whose coefficient
is its reversed pairing with the effect, relative to the weight of the effect. -/
def measurePrepare (k : Fin o) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := ((S.Gamma A * E k).trace / (S.rho * E k).trace) • E k
  map_add' A B := by
    rw [map_add, Matrix.add_mul, Matrix.trace_add, add_div, add_smul]
  map_smul' c A := by
    rw [map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul]
    rfl

omit [DecidableEq n] in
theorem measurePrepare_apply (k : Fin o) (A : Matrix n n ℂ) :
    measurePrepare S E k A = ((S.Gamma A * E k).trace / (S.rho * E k).trace) • E k := rfl

/-- The state branch of the instrument: a state is measured by the effect and the
reversed image of the effect is prepared, relative to the weight of the effect. -/
def measurePrepareState (k : Fin o) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := ((E k * X).trace / (S.rho * E k).trace) • S.Gamma (E k)
  map_add' X Y := by rw [Matrix.mul_add, Matrix.trace_add, add_div, add_smul]
  map_smul' c X := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul]
    rfl

omit [DecidableEq n] in
theorem measurePrepareState_apply (k : Fin o) (X : Matrix n n ℂ) :
    measurePrepareState S E k X =
      ((E k * X).trace / (S.rho * E k).trace) • S.Gamma (E k) := rfl

/-- The single-intervention effect of a branch is its effect, when the effect has nonzero
weight in the state. -/
theorem measurePrepare_one (k : Fin o) (h : (S.rho * E k).trace ≠ 0) :
    measurePrepare S E k 1 = E k := by
  rw [measurePrepare_apply, S.Gamma_one, div_self h, one_smul]

/-- Effects of nonzero weight that sum to the identity give branches of the identity that
sum to the identity. -/
theorem sum_measurePrepare_one (h : ∀ k, (S.rho * E k).trace ≠ 0) (hE : ∑ k, E k = 1) :
    ∑ k, measurePrepare S E k 1 = 1 := by
  rw [Finset.sum_congr rfl fun k _ => measurePrepare_one S E k (h k), hE]

omit [DecidableEq n] in
/-- The branch of a self-adjoint effect preserves adjoints. -/
theorem measurePrepare_conjTranspose (k : Fin o) (hE : (E k)ᴴ = E k) (A : Matrix n n ℂ) :
    (measurePrepare S E k A)ᴴ = measurePrepare S E k Aᴴ := by
  have h1 : star (S.Gamma A * E k).trace = (S.Gamma Aᴴ * E k).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hE, S.Gamma_adjoint,
      Matrix.trace_mul_comm]
  have h2 : star (S.rho * E k).trace = (S.rho * E k).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hE, S.rho_adjoint,
      Matrix.trace_mul_comm]
  rw [measurePrepare_apply, measurePrepare_apply, conjTranspose_smul, hE, star_div₀, h1, h2]

omit [DecidableEq n] in
/-- The branch of a self-adjoint effect and its state branch are a reversible pair. -/
theorem measurePrepare_pair (k : Fin o) (hE : (E k)ᴴ = E k) :
    S.ReversiblePair (measurePrepareState S E k) (measurePrepare S E k) := by
  refine ⟨fun A X => ?_, fun A => ?_, fun A => measurePrepare_conjTranspose S E k hE A⟩
  · rw [measurePrepareState_apply, measurePrepare_apply, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have h : (A * S.Gamma (E k)).trace = (S.Gamma A * E k).trace := by
      rw [S.Gamma_apply, S.Gamma_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [h]
    ring
  · rw [measurePrepareState_apply, measurePrepare_apply, map_smul, Matrix.trace_mul_comm]

omit [DecidableEq n] in
/-- The branch of a self-adjoint effect is symmetric for the form of the state. -/
theorem form_measurePrepare (k : Fin o) (hE : (E k)ᴴ = E k) (A B : Matrix n n ℂ) :
    S.form (measurePrepare S E k A) B = S.form A (measurePrepare S E k B) :=
  (measurePrepare_pair S E k hE).form_symm A B

omit [DecidableEq n] in
/-- The branch of a positive effect preserves positivity. -/
theorem measurePrepare_posSemidef (k : Fin o) (hE : (E k).PosSemidef) {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : (measurePrepare S E k A).PosSemidef := by
  classical
  rw [measurePrepare_apply]
  have hΓ : (S.Gamma A).PosSemidef := by
    have := hA.conjTranspose_mul_mul_same S.R
    rwa [S.R_adjoint] at this
  exact hE.smul (div_nonneg (QuantumNetwork.trace_mul_nonneg hΓ hE)
    (QuantumNetwork.trace_mul_nonneg S.rho_posDef.posSemidef hE))

omit [DecidableEq n] in
/-- The state branch of a positive effect preserves positivity. -/
theorem measurePrepareState_posSemidef (k : Fin o) (hE : (E k).PosSemidef)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) : (measurePrepareState S E k X).PosSemidef := by
  classical
  rw [measurePrepareState_apply]
  have hΓ : (S.Gamma (E k)).PosSemidef := by
    have := hE.conjTranspose_mul_mul_same S.R
    rwa [S.R_adjoint] at this
  exact hΓ.smul (div_nonneg (QuantumNetwork.trace_mul_nonneg hE hX)
    (QuantumNetwork.trace_mul_nonneg S.rho_posDef.posSemidef hE))

/-- Every history effect of the measure-and-prepare instrument is a multiple of the
effect of its first outcome. -/
theorem effect_measurePrepare_mem (gs : List (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (u : History o (gs.length + 1)) :
    effect (measurePrepare S E) gs u ∈ Submodule.span ℂ {E u.1} := by
  cases gs with
  | nil =>
    rw [effect_nil, measurePrepare_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  | cons g gs =>
    rw [effect_cons, measurePrepare_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end MeasurePrepare

end SKEFTHawking.FiniteHistoryEffects
