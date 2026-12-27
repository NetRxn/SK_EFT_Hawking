import SKEFTHawking.FiniteStrategyAppended

/-! The reflected strategy run from an approximate preparation. The reflected process of a
tree that is stationary at a faithful state is a process tree, so it can be run from any
state of the system. The kernel of its chronological weights is then a table of
probabilities. Two preparations at trace distance `d` give tables whose entries differ by at
most `d`, whose total variation is at most `d`, and whose pairings with functions bounded by
`C` and `C'` differ by at most `2 d C C'`, whatever the depth of the tree and the number of
unread steps in the gap. Run from the stationary state the table is the reflected kernel.
When that kernel is positive semidefinite, the pairing of a function bounded by `C` with
itself in the table of a preparation `σ` has real part at least `-2 d C ^ 2` and imaginary
part at most `2 d C ^ 2` in absolute value, with `d` the trace distance of `σ` from the
stationary state. -/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace SKEFTHawking.FiniteStrategyReflection
open FinitePositiveKernel FiniteKMSGeometry
open QuantumNetwork QuantumNetwork.FiniteInterventionProcess
open QuantumNetwork.FiniteAdaptiveKrausRealization
open QuantumNetwork.FiniteAdaptiveProcessRobustness
  (totalVariation totalVariation_bound event_difference_bound eventProbability
    traceDist_tensor_right)
open FiniteReflectedProcess (joint_posSemidef weight_eq_trace)

section Law
variable {H : Type*} [Fintype H]

/-- The sums of a function bounded by `C` under two real weights differ by at most `C` times
the summed distance of the weights. -/
theorem norm_sum_sub_mul_le (p q : H → ℝ) (f : H → ℂ) {C : ℝ} (hf : ∀ h, ‖f h‖ ≤ C) :
    ‖∑ h, ((p h : ℂ) - q h) * f h‖ ≤ (∑ h, |p h - q h|) * C := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf h) (abs_nonneg _)

end Law

variable {n : Type*} [Fintype n] [DecidableEq n] {o k : ℕ}

omit [DecidableEq n] in
/-- The trivial environment keeps density operators. -/
theorem isDensityOperator_joint {X : Matrix n n ℂ} (hX : IsDensityOperator X) :
    IsDensityOperator (joint X) :=
  ⟨joint_posSemidef hX.1, by rw [joint_trace, hX.2]⟩

/-- The trivial environment keeps the trace distance. -/
theorem traceDist_joint (X Y : Matrix n n ℂ) : traceDist (joint X) (joint Y) = traceDist X Y :=
  traceDist_tensor_right (A := (1 : Matrix Unit Unit ℂ)) ⟨PosSemidef.one, by simp⟩ X Y

/-- With at least one outcome a complete history exists at every depth. -/
theorem history_nonempty (ho : 0 < o) : ∀ k, Nonempty (History o k)
  | 0 => ⟨()⟩
  | k + 1 => ⟨(⟨0, ho⟩, (history_nonempty ho k).some)⟩

variable (S : Root n) (T : Tree n Unit o k) (ho : 0 < o) (hT : Stationary S T)
variable (Gs : List (Unread n))

/-- The table of chronological weights of the reflected process, with a list of unread
steps in the gap, run from the matrix `σ`. The row is the reversed history and the column
the history of the tree. -/
def preparedKernel (σ : Matrix n n ℂ) : Matrix (History o k) (History o k) ℂ :=
  Matrix.of fun u v =>
    ((weight n Unit _ (appendedTree S T ho hT Gs) (appendedHistory Gs u v) (joint σ) : ℝ) : ℂ)

/-- Run from the stationary state the table is the kernel of the reflected process. -/
theorem preparedKernel_rho :
    preparedKernel S T ho hT Gs S.rho = appendedKernel S T ho hT Gs := rfl

/-- An entry of the table is the pairing of the effect of the history of the tree with the
state action of the unread steps on the reversed branch of the preparation. -/
theorem preparedKernel_eq_trace {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (u v : History o k) :
    preparedKernel S T ho hT Gs σ u v =
      (effect T v * gapState Gs (reverseBranch S T u σ)).trace := by
  change ((weight n Unit _ (appendedTree S T ho hT Gs) (appendedHistory Gs u v)
    (joint σ) : ℝ) : ℂ) = _
  rw [weight_eq_trace _ _ (joint_posSemidef hσ), ← unJoint_trace, appended_run, trace_branch]

/-- The entries of the table of a positive semidefinite preparation are nonnegative. -/
theorem preparedKernel_nonneg {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (u v : History o k) :
    0 ≤ preparedKernel S T ho hT Gs σ u v :=
  Complex.zero_le_real.mpr (weight_nonneg n Unit _ _ _ (joint_posSemidef hσ))

/-- The entries of the table of a positive semidefinite preparation sum to its trace. -/
theorem preparedKernel_sum {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    ∑ u, ∑ v, preparedKernel S T ho hT Gs σ u v = σ.trace := by
  have e : ∀ u v, preparedKernel S T ho hT Gs σ u v =
      (run n Unit _ (appendedTree S T ho hT Gs) (appendedHistory Gs u v) (joint σ)).trace :=
    fun u v => weight_eq_trace _ _ (joint_posSemidef hσ)
  simp only [e]
  have he := congrArg Matrix.trace (appended_encoded_sum S T ho hT Gs (joint σ))
  rw [Matrix.trace_sum, Matrix.trace_sum, Fintype.sum_prod_type] at he
  rw [he, FiniteInterventionProcess.sum_trace, joint_trace]

variable {σ τ : Matrix n n ℂ}

/-- An entry of the table changes by at most the trace distance of the preparations. -/
theorem norm_preparedKernel_sub_le (hσ : IsDensityOperator σ) (hτ : IsDensityOperator τ)
    (u v : History o k) :
    ‖preparedKernel S T ho hT Gs σ u v - preparedKernel S T ho hT Gs τ u v‖ ≤
      traceDist σ τ := by
  have h := event_difference_bound (appendedTree S T ho hT Gs) {appendedHistory Gs u v}
    (isDensityOperator_joint hσ) (isDensityOperator_joint hτ)
  rw [traceDist_joint, eventProbability, eventProbability, Finset.sum_singleton,
    Finset.sum_singleton] at h
  change ‖((_ : ℝ) : ℂ) - ((_ : ℝ) : ℂ)‖ ≤ _
  rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The total variation of the tables of two preparations is at most their trace
distance. -/
theorem sum_norm_preparedKernel_sub_le (hσ : IsDensityOperator σ) (hτ : IsDensityOperator τ) :
    (∑ u, ∑ v, ‖preparedKernel S T ho hT Gs σ u v - preparedKernel S T ho hT Gs τ u v‖) / 2 ≤
      traceDist σ τ := by
  have h := totalVariation_bound (appendedTree S T ho hT Gs)
    (isDensityOperator_joint hσ) (isDensityOperator_joint hτ)
  rw [traceDist_joint] at h
  refine le_trans (div_le_div_of_nonneg_right ?_ zero_le_two) h
  let d (h : History (pairedArity o k) (k + Gs.length + 1)) : ℝ :=
    |weight n Unit _ (appendedTree S T ho hT Gs) h (joint σ) -
      weight n Unit _ (appendedTree S T ho hT Gs) h (joint τ)|
  have e (u v : History o k) :
      ‖preparedKernel S T ho hT Gs σ u v - preparedKernel S T ho hT Gs τ u v‖ =
        d (appendedHistory Gs u v) := by
    change ‖((_ : ℝ) : ℂ) - ((_ : ℝ) : ℂ)‖ = _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp only [e]
  rw [← Fintype.sum_prod_type' fun u v => d (appendedHistory Gs u v)]
  refine (Fintype.sum_of_injective _ (appendedHistory_injective Gs) _ d (fun h hh => ?_)
    fun _ => rfl).le
  simp only [d, weight, appended_invalid_zero S T ho hT Gs h hh, sub_self, abs_zero]

/-- Two preparations give pairings of functions bounded by `C` and `C'` that differ by at
most `2 C C'` times their trace distance. -/
theorem norm_pairing_preparedKernel_sub_le (hσ : IsDensityOperator σ) (hτ : IsDensityOperator τ)
    {f g : History o k → ℂ} {C C' : ℝ} (hf : ∀ u, ‖f u‖ ≤ C)
    (hg : ∀ v, ‖g v‖ ≤ C') :
    ‖pairing (preparedKernel S T ho hT Gs σ) f g - pairing (preparedKernel S T ho hT Gs τ) f g‖ ≤
      2 * traceDist σ τ * (C * C') := by
  obtain ⟨h₀⟩ := history_nonempty ho k
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf h₀)
  have hC' : 0 ≤ C' := (norm_nonneg _).trans (hg h₀)
  let p (ω : Matrix n n ℂ) (uv : History o k × History o k) : ℝ :=
    weight n Unit _ (appendedTree S T ho hT Gs) (appendedHistory Gs uv.1 uv.2) (joint ω)
  have e : pairing (preparedKernel S T ho hT Gs σ) f g -
      pairing (preparedKernel S T ho hT Gs τ) f g =
      ∑ uv, ((p σ uv : ℂ) - p τ uv) * (star (f uv.1) * g uv.2) := by
    rw [Fintype.sum_prod_type]
    simp only [pairing, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    change star (f u) * ((p σ (u, v) : ℂ) * g v) - star (f u) * ((p τ (u, v) : ℂ) * g v) = _
    ring
  have hs : ∑ uv, |p σ uv - p τ uv| ≤ 2 * traceDist σ τ := by
    have h := sum_norm_preparedKernel_sub_le S T ho hT Gs hσ hτ
    have e' (u v : History o k) :
        ‖preparedKernel S T ho hT Gs σ u v - preparedKernel S T ho hT Gs τ u v‖ =
          |p σ (u, v) - p τ (u, v)| := by
      change ‖((_ : ℝ) : ℂ) - ((_ : ℝ) : ℂ)‖ = _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp only [e'] at h
    rw [Fintype.sum_prod_type]
    linarith
  rw [e]
  refine (norm_sum_sub_mul_le _ _ _ fun uv => ?_).trans
    (mul_le_mul_of_nonneg_right hs (mul_nonneg hC hC'))
  rw [norm_mul, norm_star]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hC

/-- Reflection positivity up to the error of the preparation. When the kernel at the
stationary state is positive semidefinite, the pairing of a function bounded by `C` with
itself in the table of a preparation has real part at least `-2 C ^ 2` times the trace
distance of the preparation from the stationary state. -/
theorem re_pairing_preparedKernel_self_ge (hσ : IsDensityOperator σ)
    (hpos : (appendedKernel S T ho hT Gs).PosSemidef) {f : History o k → ℂ} {C : ℝ}
    (hf : ∀ u, ‖f u‖ ≤ C) :
    -(2 * traceDist σ S.rho * C ^ 2) ≤ (pairing (preparedKernel S T ho hT Gs σ) f f).re := by
  have h := norm_pairing_preparedKernel_sub_le S T ho hT Gs hσ
    ⟨S.rho_posDef.posSemidef, S.rho_trace⟩ hf hf
  have h0 : 0 ≤ (pairing (preparedKernel S T ho hT Gs S.rho) f f).re :=
    (Complex.le_def.mp (hpos.dotProduct_mulVec_nonneg f)).1
  have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  rw [Complex.sub_re] at h1
  nlinarith

/-- When the kernel at the stationary state is positive semidefinite, the pairing of a
function bounded by `C` with itself in the table of a preparation has imaginary part at
most, in absolute value, `2 C ^ 2` times the trace distance of the preparation from the
stationary state. -/
theorem abs_im_pairing_preparedKernel_self_le (hσ : IsDensityOperator σ)
    (hpos : (appendedKernel S T ho hT Gs).PosSemidef) {f : History o k → ℂ} {C : ℝ}
    (hf : ∀ u, ‖f u‖ ≤ C) :
    |(pairing (preparedKernel S T ho hT Gs σ) f f).im| ≤ 2 * traceDist σ S.rho * C ^ 2 := by
  have h := (Complex.abs_im_le_norm _).trans (norm_pairing_preparedKernel_sub_le S T ho hT Gs hσ
    ⟨S.rho_posDef.posSemidef, S.rho_trace⟩ hf hf)
  have h0 : (pairing (preparedKernel S T ho hT Gs S.rho) f f).im = 0 :=
    (Complex.le_def.mp (hpos.dotProduct_mulVec_nonneg f)).2.symm
  rwa [Complex.sub_im, h0, sub_zero, ← sq] at h

end SKEFTHawking.FiniteStrategyReflection
