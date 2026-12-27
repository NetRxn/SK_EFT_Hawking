import SKEFTHawking.FiniteKMSComparison
import SKEFTHawking.FiniteReflectedSchedule

/-! Averages of products of outcome functions over a history of interventions, interior
marginals, and phases that an intervention does not see.

For functions of the single outcomes the sum of the history effects weighted with the product
of the functions follows from a backward recursion: one intervention and one gap at a time,
with the outcome function as the weight of the branches. The pairing of two such products in
the kernel of the reflected process is the form of the two recursions with the central gap
between them. Summing an interior outcome removes its intervention when, on the effects of
the later history, the unread intervention between its two gaps acts as a single gap. The
measurement in the basis of a diagonal state, with reset and block-dephasing slices as gaps,
is an example: the two slices merge. The branches of an instrument do not change when a
matrix that multiplies each of its operators by a phase acts first. -/

noncomputable section
open Matrix
open scoped ComplexOrder ComplexConjugate

namespace SKEFTHawking.FiniteDephasingSchedule
open FiniteKMSGeometry

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] (ell : κ → n → ℝ)
variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)

/-- A schedule keeps diagonal observables diagonal. -/
theorem observable_diagonal (s : Schedule) (d : n → ℂ) :
    ∃ d', observable (diagonalBlockDephasing ell w hw hsum) s (diagonal d) = diagonal d' := by
  have hD : (diagonalBlockDephasing ell w hw hsum).D (diagonal d) = diagonal d := by
    rw [diagonalBlockDephasing, blockDephasing_D]
    exact FinitePositiveKernel.GibbsBlockRelaxation.block_diagonal ell d
  rw [observable, Dephasing.heisenberg_apply, hD, expectation_apply]
  generalize ((Root.ofWeights w hw hsum).rho * diagonal d).trace = t
  refine ⟨fun i => t + (alpha s : ℂ) * (d i - t), ?_⟩
  ext i j
  by_cases h : i = j <;> simp [h]

end SKEFTHawking.FiniteDephasingSchedule

namespace SKEFTHawking.FiniteReflectedProcess
open FinitePositiveKernel FiniteKMSGeometry
open QuantumNetwork QuantumNetwork.FiniteInterventionProcess

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The product of outcome functions along a history: the function `f i` is read at the
intervention `i`. -/
def productScore {o : ℕ} : (f : ℕ → Fin o → ℂ) → (k : ℕ) → History o k → ℂ
  | _, 0, _ => 1
  | f, k + 1, u => f 0 u.1 * productScore (fun i => f (i + 1)) k u.2

namespace Realization
variable {S : Root n} {o : ℕ} {α : Type*} (P : Realization S o α)

/-- The backward recursion for the average of a product of outcome functions. -/
def momentEffect : (f : ℕ → Fin o → ℂ) → List α → Matrix n n ℂ
  | f, [] => ∑ a, f 0 a • P.branch a 1
  | f, r :: rs => ∑ a, f 0 a • P.branch a (P.gap r (momentEffect (fun i => f (i + 1)) rs))

/-- The history effects weighted with a product of outcome functions sum to the backward
recursion. -/
theorem sum_productScore_smul_effect (f : ℕ → Fin o → ℂ) (rs : List α) :
    ∑ u, productScore f (rs.length + 1) u • P.effect rs u = P.momentEffect f rs := by
  induction rs generalizing f with
  | nil =>
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun a _ => ?_)
    refine (Fintype.sum_unique (ι := Unit) _).trans ?_
    change (f 0 a * 1) • P.branch a 1 = _
    rw [mul_one]
  | cons r rs ih =>
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [← ih, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, map_smul, smul_smul]
    rfl

/-- The average of a product of outcome functions over the traces of the history effects
against a matrix is the trace of the backward recursion against it. -/
theorem sum_productScore_mul_trace (f : ℕ → Fin o → ℂ) (rs : List α) (X : Matrix n n ℂ) :
    ∑ u, productScore f (rs.length + 1) u * (P.effect rs u * X).trace =
      (P.momentEffect f rs * X).trace := by
  rw [← P.sum_productScore_smul_effect, Finset.sum_mul, trace_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [smul_mul_assoc, trace_smul, smul_eq_mul]

/-- The pairing of two products of outcome functions in the kernel of the reflected process
is the form of their backward recursions with the central gap applied to the second. -/
theorem pairing_kernel_productScore (c : α) (rs : List α) (f g : ℕ → Fin o → ℂ) :
    pairing (P.kernel c rs) (productScore f _) (productScore g _) =
      S.form (P.momentEffect f rs) (P.gap c (P.momentEffect g rs)) := by
  rw [P.kernel_eq_insertedKernel, S.pairing_insertedKernel_eq_form,
    P.sum_productScore_smul_effect, P.sum_productScore_smul_effect]

/-- A history with one more outcome after the first `ps.length + 1` ones. -/
def interior (r r' r'' : α) (rs : List α) : (ps : List α) →
    History o ((ps ++ r'' :: rs).length + 1) → Fin o →
      History o ((ps ++ r :: r' :: rs).length + 1)
  | [], u, a => (u.1, a, u.2)
  | _ :: ps, u, a => (u.1, interior r r' r'' rs ps u.2 a)

variable {r r' r'' : α}

/-- Suppose that on the effects of the later history the unread intervention between two gaps
acts as a third gap. Then summing an interior outcome between the two gaps gives the effect
of the history with that single gap in their place. -/
theorem sum_effect_interior {rs : List α}
    (h : ∀ v, P.gap r (∑ a, P.branch a (P.gap r' (P.effect rs v))) = P.gap r'' (P.effect rs v))
    (ps : List α) (u : History o ((ps ++ r'' :: rs).length + 1)) :
    ∑ a, P.effect (ps ++ r :: r' :: rs) (interior r r' r'' rs ps u a) =
      P.effect (ps ++ r'' :: rs) u := by
  induction ps with
  | nil =>
    change ∑ a, P.branch u.1 (P.gap r (P.branch a (P.gap r' (P.effect rs u.2)))) =
      P.branch u.1 (P.gap r'' (P.effect rs u.2))
    rw [← map_sum, ← map_sum, h]
  | cons q ps ih =>
    change ∑ a, P.branch u.1 (P.gap q (P.effect (ps ++ r :: r' :: rs)
      (interior r r' r'' rs ps u.2 a))) = P.branch u.1 (P.gap q (P.effect (ps ++ r'' :: rs) u.2))
    rw [← map_sum, ← map_sum, ih]

/-- The interior marginal of the reflected process: summing the same interior outcome of
both halves gives the kernel of the process without that intervention. -/
theorem kernel_interior_marginal {rs : List α}
    (h : ∀ v, P.gap r (∑ a, P.branch a (P.gap r' (P.effect rs v))) = P.gap r'' (P.effect rs v))
    (c : α) (ps : List α) (u v : History o ((ps ++ r'' :: rs).length + 1)) :
    ∑ a, ∑ b, P.kernel c (ps ++ r :: r' :: rs) (interior r r' r'' rs ps u a)
        (interior r r' r'' rs ps v b) = P.kernel c (ps ++ r'' :: rs) u v := by
  simp_rw [kernel_apply, S.form_eq_trace_Gamma, effect_conjTranspose]
  simp_rw [← trace_sum, ← Finset.sum_mul, ← map_sum, P.sum_effect_interior h, ← Finset.mul_sum,
    ← map_sum, P.sum_effect_interior h]

end Realization

section Slice
open FiniteDephasingSchedule

variable {κ : Type*} [Fintype κ] (ell : κ → n → ℝ)
variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) {o : ℕ}
variable (I : FiniteInstrument n o) (Φ J : Fin o → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
variable (hJ : ∀ k, (Root.ofWeights w hw hsum).ReversiblePair (Φ k) (J k))
variable (hI : ∀ a X, I.branch a X = Φ a X)

/-- With reset and block-dephasing slices as gaps, suppose that the unread intervention
fixes the effects of the later history carried back through the slice after it. Then summing
the same interior outcome of both halves gives the kernel of the process in which the two
slices around it are merged into one. -/
theorem sliceRealization_interior_marginal (r r' : Slice) (rs : List Slice)
    (hfix : ∀ v, ∑ a, J a (observable (diagonalBlockDephasing ell w hw hsum) [r']
        ((sliceRealization ell w hw hsum I Φ J hJ hI).effect rs v)) =
      observable (diagonalBlockDephasing ell w hw hsum) [r']
        ((sliceRealization ell w hw hsum I Φ J hJ hI).effect rs v))
    (c : Slice) (ps : List Slice)
    (u v : History o ((ps ++ mergedSlice [r, r'] :: rs).length + 1)) :
    ∑ a, ∑ b, (sliceRealization ell w hw hsum I Φ J hJ hI).kernel c (ps ++ r :: r' :: rs)
        (Realization.interior r r' (mergedSlice [r, r']) rs ps u a)
        (Realization.interior r r' (mergedSlice [r, r']) rs ps v b) =
      (sliceRealization ell w hw hsum I Φ J hJ hI).kernel c
        (ps ++ mergedSlice [r, r'] :: rs) u v := by
  refine Realization.kernel_interior_marginal _ (fun x => ?_) c ps u v
  simp only [sliceRealization_gap, sliceRealization_branch]
  rw [hfix, observable_mergedSlice]
  exact (observable_append _ [r] [r'] _).symm

end Slice

section Basis
open FiniteDephasingSchedule

variable {o : ℕ} {κ : Type*} [Fintype κ] (ell : κ → Fin o → ℝ)
variable (w : Fin o → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)

/-- The projective measurement in the basis, one outcome per level. -/
def basisMeasurement (o : ℕ) : FiniteInstrument (Fin o) o where
  count := 1
  operators a _ := single a a 1
  normalized := by
    simp only [Finset.univ_unique, Finset.sum_singleton, conjTranspose_single, star_one,
      single_mul_single_same, mul_one]
    exact sum_single_one

/-- For two levels the measurement in the basis is the computational instrument. -/
theorem basisMeasurement_two : basisMeasurement 2 = FiniteInstrument.computational := by
  unfold basisMeasurement FiniteInstrument.computational
  congr 1
  funext a _
  ext i j
  simp [FiniteMemoryProcess.basisState, single_apply, eq_comm]

/-- A branch of the measurement in the basis: the projection of a matrix onto one diagonal
entry, as a linear map. -/
def basisBranch (a : Fin o) : Matrix (Fin o) (Fin o) ℂ →ₗ[ℂ] Matrix (Fin o) (Fin o) ℂ where
  toFun A := single a a 1 * A * single a a 1
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

/-- A branch projects onto its level on both sides. -/
theorem basisBranch_apply (a : Fin o) (A) : basisBranch a A = single a a 1 * A * single a a 1 := rfl

/-- A branch keeps the diagonal entry of its level. -/
theorem basisBranch_eq (a : Fin o) (A : Matrix (Fin o) (Fin o) ℂ) :
    basisBranch a A = single a a (A a a) := by
  rw [basisBranch_apply, single_mul_mul_single]; simp

/-- The branches of the measurement in the basis are reversible at every diagonal state. -/
theorem basisBranch_reversiblePair (a : Fin o) :
    (Root.ofWeights w hw hsum).ReversiblePair (basisBranch a) (basisBranch a) where
  dual A X := by
    rw [basisBranch_apply, basisBranch_apply, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  reverse A := by
    rw [Root.Gamma_apply, Root.Gamma_apply, Root.ofWeights_R, basisBranch_eq, basisBranch_eq]
    ext i j
    simp only [mul_diagonal, diagonal_mul, single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · simp
  adjoint A := by
    simp [basisBranch_apply, Matrix.mul_assoc]

/-- The branch of the measurement in the basis at an outcome is `basisBranch`. -/
theorem basisMeasurement_branch (a : Fin o) (X : Matrix (Fin o) (Fin o) ℂ) :
    (basisMeasurement o).branch a X = basisBranch a X := by
  change ∑ _k : Fin 1, single a a 1 * X * (single a a 1)ᴴ = _
  rw [Fin.sum_univ_one, conjTranspose_single, star_one, basisBranch_apply]

/-- The unread measurement in the basis keeps the diagonal. -/
theorem sum_basisBranch (A : Matrix (Fin o) (Fin o) ℂ) : ∑ a, basisBranch a A = diagonalPart A := by
  simp only [basisBranch_eq, diagonalPart_apply]
  ext i j
  rw [Matrix.sum_apply, diagonal_apply]
  simp only [single_apply]
  split_ifs with h
  · subst h; simp
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => h (hk.1.symm.trans hk.2)

/-- The unread measurement in the basis fixes every branch carried back through a slice. -/
theorem sum_basisBranch_observable (r' : Slice) (b : Fin o) (A : Matrix (Fin o) (Fin o) ℂ) :
    ∑ a, basisBranch a (observable (diagonalBlockDephasing ell w hw hsum) [r'] (basisBranch b A)) =
      observable (diagonalBlockDephasing ell w hw hsum) [r'] (basisBranch b A) := by
  have e : basisBranch b A = diagonal (Pi.single b (A b b)) := by
    rw [basisBranch_eq, diagonal_single]
  obtain ⟨d', h⟩ := observable_diagonal ell w hw hsum [r'] (Pi.single b (A b b))
  rw [sum_basisBranch, e, h, diagonalPart_apply]
  simp

/-- For the measurement in the basis of a diagonal state with reset and block-dephasing
slices as gaps, summing the same interior outcome of both halves removes that measurement
and merges the two slices around it. -/
theorem basisMeasurement_interior_marginal (r r' c : Slice) (ps rs : List Slice)
    (u v : History o ((ps ++ mergedSlice [r, r'] :: rs).length + 1)) :
    ∑ a, ∑ b, (sliceRealization ell w hw hsum (basisMeasurement o) basisBranch basisBranch
        (basisBranch_reversiblePair w hw hsum) basisMeasurement_branch).kernel c
        (ps ++ r :: r' :: rs)
        (Realization.interior r r' (mergedSlice [r, r']) rs ps u a)
        (Realization.interior r r' (mergedSlice [r, r']) rs ps v b) =
      (sliceRealization ell w hw hsum (basisMeasurement o) basisBranch basisBranch
        (basisBranch_reversiblePair w hw hsum) basisMeasurement_branch).kernel c
        (ps ++ mergedSlice [r, r'] :: rs) u v := by
  refine sliceRealization_interior_marginal ell w hw hsum _ _ _ _ _ r r' rs (fun x => ?_) c ps u v
  cases rs with
  | nil => exact sum_basisBranch_observable ell w hw hsum r' _ _
  | cons q rs => exact sum_basisBranch_observable ell w hw hsum r' _ _

end Basis
end SKEFTHawking.FiniteReflectedProcess

namespace SKEFTHawking.QuantumNetwork.FiniteInstrument
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {o : ℕ} (I : FiniteInstrument ι o)

/-- An outcome whose operators are multiplied by phases when a matrix acts first has the same
branch with and without that matrix. -/
theorem branch_conj_of_phase {a : Fin o} {U : Matrix ι ι ℂ} {c : Fin I.count → ℂ}
    (hU : ∀ k, I.operators a k * U = c k • I.operators a k) (hc : ∀ k, ‖c k‖ = 1)
    (X : Matrix ι ι ℂ) : I.branch a (U * X * Uᴴ) = I.branch a X := by
  change ∑ k, I.operators a k * (U * X * Uᴴ) * (I.operators a k)ᴴ =
    ∑ k, I.operators a k * X * (I.operators a k)ᴴ
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (I.operators a k * U) * X * (I.operators a k * U)ᴴ =
      I.operators a k * X * (I.operators a k)ᴴ := by
    rw [hU, conjTranspose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  rw [← h1, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- An outcome whose operators each read a single basis level does not see a diagonal matrix
that acts first and whose entries at those levels are phases. -/
theorem branch_conj_diagonal {a : Fin o} (l : Fin I.count → ι)
    (hl : ∀ k, I.operators a k * single (l k) (l k) 1 = I.operators a k)
    {d : ι → ℂ} (hd : ∀ k, ‖d (l k)‖ = 1) (X : Matrix ι ι ℂ) :
    I.branch a (diagonal d * X * (diagonal d)ᴴ) = I.branch a X := by
  refine I.branch_conj_of_phase (c := fun k => d (l k)) (fun k => ?_) hd X
  conv_lhs => rw [← hl k, Matrix.mul_assoc]
  conv_rhs => rw [← hl k]
  rw [← mul_smul_comm]
  congr 1
  ext i j
  rw [mul_diagonal, Matrix.smul_apply, smul_eq_mul, single_apply]
  split_ifs with h
  · rw [← h.2]
    ring
  · ring

end SKEFTHawking.QuantumNetwork.FiniteInstrument
