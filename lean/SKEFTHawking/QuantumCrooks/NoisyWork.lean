import SKEFTHawking.QuantumCrooks.FiniteWork
import SKEFTHawking.QuantumNetwork.PauliChannel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two energy measurements around a noisy channel

A system with energies `E₀` starts in its Gibbs state, its energy is measured, a channel
`Φ(X) = ∑ₖ Kₖ X Kₖᴴ` with `∑ₖ Kₖᴴ Kₖ = 1` acts, and the energy is measured again with
energies `E₁`. Both measurements are in the basis in which the matrices are written. The
transition probability is `T(f|i) = ∑ₖ |Kₖ(f,i)|²` and the recorded value is `W = E₁ f - E₀ i`.

**What `W` means.** For a channel that is not unitary, `W` is the total change of the measured
energy, heat included. It is work only when the noise exchanges no energy with the system, for
instance when it dephases in the energy basis (`transition_dephasingKraus`).

* `joint_pair`: the forward and backward weights of a pair of outcomes differ by the factor
  `exp(β(W - ΔF))`, for every channel. The backward transition matrix is that of the adjoint
  family `Kₖᴴ`. That family preserves the trace only if `Φ(1) = 1` (`isKrausChannel_adjoint_iff`),
  so the backward weights need not sum to one.
* `sum_joint_exp`: the average of `exp(-β(W - ΔF))` is `g = tr[ρ₁ Φ(1)]` (`efficacy`), with `ρ₁`
  the Gibbs state at the final energies.
* `average_ge`, `average_le`: `⟨W⟩ ≥ ΔF - β⁻¹ log g` for `β > 0`, with the inequality reversed for
  `β < 0`. Both follow from `neg_mul_average_sub_le`, which holds at every real `β`.
* `efficacy_eq_one_of_diag`, `efficacy_eq_one_iff_diag`: `g = 1` if the diagonal of `Φ(1)` is one,
  and, at a fixed `β ≠ 0`, `g = 1` for all final energies only then. This is weaker than
  `Φ(1) = 1` (`plusReset_control`). Unital channels are the special case
  `efficacy_eq_one_of_unital`.
* `efficacy_ampDampKraus`, `average_ge_ampDampKraus`: amplitude damping has
  `g = 1 + γ tanh(βΔ/2)`, and the corresponding bound on the average.
* `crooks_shifted_of_unitary`: one unitary Kraus operator returns the relations of `FiniteWork`.

These relations are known: D. Kafri and S. Deffner, Phys. Rev. A 86, 044302 (2012);
A. E. Rastegin, J. Stat. Mech. (2013) P06016; T. Albash, D. A. Lidar, M. Marvian and P. Zanardi,
Phys. Rev. E 88, 032146 (2013). No novelty is claimed. The predicate in `KafriDeffner.lean` is
not changed or derived here.
-/

noncomputable section

namespace SKEFTHawking.QuantumCrooks.FiniteTPM.Noisy

open Matrix FinitePositiveKernel.GibbsReset FinitePositiveKernel.DiagonalLindblad
open QuantumNetwork
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
variable (K : Fin m → Matrix n n ℂ) (E₀ E₁ : n → ℝ) (β : ℝ)

/-! ## Transition probabilities -/

omit [Fintype n] [DecidableEq n] in
/-- Probability of the final outcome `f` after the initial outcome `i`. -/
def transition (i f : n) : ℝ := ∑ k, Complex.normSq (K k f i)

/-- The adjoint family `Kₖᴴ`. -/
def adjointKraus : Fin m → Matrix n n ℂ := fun k => (K k)ᴴ

omit [Fintype n] [DecidableEq n] in
theorem transition_nonneg (i f : n) : 0 ≤ transition K i f :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- `T(f|i)` is the population of `f` in the image under the channel of the pure state `i`. -/
theorem krausMap_single_apply (i f : n) :
    krausMap K (Matrix.single i i 1) f f = (transition K i f : ℂ) := by
  simp [krausMap, transition, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, ite_and,
    Complex.mul_conj]

omit [Fintype n] [DecidableEq n] in
/-- The adjoint family has the transposed transition matrix. -/
theorem transition_adjoint (i f : n) : transition (adjointKraus K) f i = transition K i f :=
  Finset.sum_congr rfl fun k _ => Complex.normSq_conj (K k f i)

/-- Trace preservation normalizes the transition probabilities. -/
theorem sum_transition {K : Fin m → Matrix n n ℂ} (hK : IsKrausChannel K) (i : n) :
    ∑ f, transition K i f = 1 := by
  have h := congrFun (congrFun hK i) i
  apply Complex.ofReal_injective
  rw [Matrix.one_apply_eq] at h
  rw [Complex.ofReal_one, ← h]
  simp only [transition, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  exact Finset.sum_comm

/-- The adjoint family preserves the trace exactly when the channel is unital. -/
theorem isKrausChannel_adjoint_iff : IsKrausChannel (adjointKraus K) ↔ krausMap K 1 = 1 := by
  simp [IsKrausChannel, adjointKraus, krausMap]

/-- The diagonal of `Φ(1)` holds the row sums of the transition matrix. -/
theorem krausMap_one_diag (f : n) :
    krausMap K 1 f f = ((∑ i, transition K i f : ℝ) : ℂ) := by
  simp only [krausMap, transition, Matrix.mul_one, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.ofReal_sum, Complex.star_def, Complex.mul_conj]
  exact Finset.sum_comm

/-- `tr[ρ₁ Φ(1)]` for a diagonal `ρ₁` with entries `w`. -/
theorem trace_density_mul_krausMap_one (w : n → ℝ) :
    (density w * krausMap K 1).trace = ((∑ f, w f * ∑ i, transition K i f : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, density, Matrix.diagonal_mul, krausMap_one_diag]
  push_cast
  rfl

/-! ## The pair relation -/

/-- Joint probability of the two outcomes. -/
def joint (i f : n) : ℝ := gibbsWeights E₀ β i * transition K i f

/-- The correction factor `g = tr[ρ₁ Φ(1)]`, as a real number (`trace_gibbs_mul_krausMap_one`). -/
def efficacy : ℝ := ∑ f, gibbsWeights E₁ β f * ∑ i, transition K i f

/-- `g = tr[ρ₁ Φ(1)]`, with `ρ₁` the Gibbs state at the final energies. -/
theorem trace_gibbs_mul_krausMap_one :
    (density (gibbsWeights E₁ β) * krausMap K 1).trace = (efficacy K E₁ β : ℂ) :=
  trace_density_mul_krausMap_one K _

variable [Nonempty n]

theorem Z_eq_sum (E : n → ℝ) : Z E β = ∑ i, Real.exp (-β * E i) := by
  have h := gibbsWeights_normalized E β
  simp only [gibbsWeights, ← Finset.mul_sum] at h
  exact (inv_mul_eq_one₀ (Z_pos E β).ne').mp h

/-- The exponential of the free-energy difference, at every real `β`. At `β = 0` both sides are
one, because both partition functions equal the dimension. At `β = 0`, `deltaF` is zero by the
convention for division by zero, and its value does not matter because it is multiplied by `β`. -/
theorem exp_shift (W : ℝ) :
    Real.exp (β * (W - deltaF E₀ E₁ β)) = Real.exp (β * W) * Z E₁ β / Z E₀ β := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp [Z_eq_sum]
  · rw [deltaF, mul_sub, mul_div_cancel₀ _ hβ, sub_sub_eq_add_sub, Real.exp_sub, Real.exp_add,
      Real.exp_log (Z_pos E₁ β), Real.exp_log (Z_pos E₀ β)]

/-- Ratio of the two Gibbs weights at the ends of a transition. -/
theorem gibbsWeights_pair (i f : n) :
    gibbsWeights E₀ β i =
      Real.exp (β * (E₁ f - E₀ i - deltaF E₀ E₁ β)) * gibbsWeights E₁ β f := by
  have h₀ := (Z_pos E₀ β).ne'
  have h₁ := (Z_pos E₁ β).ne'
  rw [exp_shift]
  change (Z E₀ β)⁻¹ * Real.exp (-β * E₀ i) = _ * ((Z E₁ β)⁻¹ * Real.exp (-β * E₁ f))
  rw [show -β * E₀ i = β * (E₁ f - E₀ i) + -β * E₁ f by ring, Real.exp_add]
  field_simp

/-- **Pair relation for every channel.** The weight of the outcomes `(i, f)` is
`exp(β(W - ΔF))` times the weight of `(f, i)` for the adjoint family started from the Gibbs
weights at the final energies, with `W = E₁ f - E₀ i` the change of the measured energy. The
trace condition is not used. -/
theorem joint_pair (i f : n) :
    joint K E₀ β i f =
      Real.exp (β * (E₁ f - E₀ i - deltaF E₀ E₁ β)) * joint (adjointKraus K) E₁ β f i := by
  rw [joint, joint, transition_adjoint, gibbsWeights_pair E₀ E₁ β i f, mul_assoc]

theorem joint_nonneg (i f : n) : 0 ≤ joint K E₀ β i f :=
  mul_nonneg (gibbsWeights_pos E₀ β i).le (transition_nonneg K i f)

theorem sum_joint {K : Fin m → Matrix n n ℂ} (hK : IsKrausChannel K) :
    ∑ i, ∑ f, joint K E₀ β i f = 1 := by
  simp only [joint, ← Finset.mul_sum, sum_transition hK, mul_one, gibbsWeights_normalized]

omit [Nonempty n] in
/-- The backward weights sum to `g`, which need not be one. -/
theorem sum_joint_adjoint :
    ∑ f, ∑ i, joint (adjointKraus K) E₁ β f i = efficacy K E₁ β := by
  simp only [joint, efficacy, transition_adjoint, Finset.mul_sum]

/-! ## Grouping by the energy change -/

/-- Forward mass at `W`: all pairs of outcomes with that energy change. -/
def forward : WorkDistribution where
  P W := ∑ i, ∑ f, if E₁ f - E₀ i = W then joint K E₀ β i f else 0
  nonneg _ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun f _ ↦
    ite_nonneg (joint_nonneg K E₀ β i f) le_rfl

/-- The pair relation grouped by the energy change. The backward weights are those of the adjoint
family, with total mass `g` and not one in general (`sum_joint_adjoint`). -/
theorem crooks_shifted (W : ℝ) :
    (forward K E₀ E₁ β).P W =
      Real.exp (β * (W - deltaF E₀ E₁ β)) * (forward (adjointKraus K) E₁ E₀ β).P (-W) := by
  simp only [forward, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ => ?_
  have he : E₀ i - E₁ f = -W ↔ E₁ f - E₀ i = W := by
    rw [← neg_sub (E₁ f) (E₀ i), neg_inj]
  by_cases h : E₁ f - E₀ i = W
  · simp only [he, h, ↓reduceIte]
    rw [joint_pair K E₀ E₁ β i f, h]
  · simp [he, h]

/-! ## The sum rule and the bound on the average -/

/-- **Sum rule for every channel.** The average of `exp(-β(W - ΔF))` is `g = tr[ρ₁ Φ(1)]`. -/
theorem sum_joint_exp :
    ∑ i, ∑ f, joint K E₀ β i f * Real.exp (-β * (E₁ f - E₀ i - deltaF E₀ E₁ β)) =
      efficacy K E₁ β := by
  rw [← sum_joint_adjoint, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ => ?_
  rw [joint_pair K E₀ E₁ β i f, mul_right_comm, ← Real.exp_add]
  simp

/-- `g` is positive for every trace-preserving channel. -/
theorem efficacy_pos {K : Fin m → Matrix n n ℂ} (hK : IsKrausChannel K) :
    0 < efficacy K E₁ β := by
  have hrow : ∀ f, 0 ≤ ∑ i, transition K i f := fun f =>
    Finset.sum_nonneg fun i _ => transition_nonneg K i f
  have htot : 0 < ∑ f, ∑ i, transition K i f := by
    rw [Finset.sum_comm]
    simp [sum_transition hK, Fintype.card_pos]
  obtain ⟨f, -, hf⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : n => (0 : ℝ))
    (by simpa using htot)
  exact Finset.sum_pos' (fun f _ => mul_nonneg (gibbsWeights_pos E₁ β f).le (hrow f))
    ⟨f, Finset.mem_univ f, mul_pos (gibbsWeights_pos E₁ β f) hf⟩

/-- Average change of the measured energy. -/
def average : ℝ := ∑ i, ∑ f, joint K E₀ β i f * (E₁ f - E₀ i)

/-- **Convexity bound at every real `β`.** `-β (⟨W⟩ - ΔF) ≤ log g`, by convexity of the
exponential. `W` includes any heat exchanged by the noise. -/
theorem neg_mul_average_sub_le {K : Fin m → Matrix n n ℂ} (hK : IsKrausChannel K) :
    -β * (average K E₀ E₁ β - deltaF E₀ E₁ β) ≤ Real.log (efficacy K E₁ β) := by
  have hsum : ∑ p : n × n, joint K E₀ β p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_joint E₀ β hK
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun p : n × n => joint K E₀ β p.1 p.2)
    (p := fun p => -β * (E₁ p.2 - E₀ p.1 - deltaF E₀ E₁ β))
    (fun p _ => joint_nonneg K E₀ β p.1 p.2) hsum (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have hL : ∑ p : n × n, joint K E₀ β p.1 p.2 * (-β * (E₁ p.2 - E₀ p.1 - deltaF E₀ E₁ β)) =
      -β * (average K E₀ E₁ β - deltaF E₀ E₁ β) := by
    have e : ∀ p : n × n, joint K E₀ β p.1 p.2 * (-β * (E₁ p.2 - E₀ p.1 - deltaF E₀ E₁ β)) =
        -β * (joint K E₀ β p.1 p.2 * (E₁ p.2 - E₀ p.1)) +
          β * deltaF E₀ E₁ β * joint K E₀ β p.1 p.2 := fun p => by ring
    rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum, Fintype.sum_prod_type, average]
    ring
  rwa [hL, Fintype.sum_prod_type, sum_joint_exp K E₀ E₁ β,
    ← Real.le_log_iff_exp_le (efficacy_pos E₁ β hK)] at hJ

/-- **Bound on the average.** `⟨W⟩ ≥ ΔF - β⁻¹ log g` for `β > 0`. `W` includes any heat exchanged
by the noise. -/
theorem average_ge {K : Fin m → Matrix n n ℂ} (hK : IsKrausChannel K) (hβ : 0 < β) :
    deltaF E₀ E₁ β - β⁻¹ * Real.log (efficacy K E₁ β) ≤ average K E₀ E₁ β := by
  have h := mul_le_mul_of_nonneg_left (neg_mul_average_sub_le E₀ E₁ β hK) (inv_pos.mpr hβ).le
  rw [← mul_assoc, mul_neg, inv_mul_cancel₀ hβ.ne'] at h
  linarith

/-- **At negative `β` the bound is reversed.** `⟨W⟩ ≤ ΔF - β⁻¹ log g` for `β < 0`. -/
theorem average_le {K : Fin m → Matrix n n ℂ} (hK : IsKrausChannel K) (hβ : β < 0) :
    average K E₀ E₁ β ≤ deltaF E₀ E₁ β - β⁻¹ * Real.log (efficacy K E₁ β) := by
  have h := mul_le_mul_of_nonpos_left (neg_mul_average_sub_le E₀ E₁ β hK)
    (inv_lt_zero.mpr hβ).le
  rw [← mul_assoc, mul_neg, inv_mul_cancel₀ hβ.ne] at h
  linarith

/-! ## Channels for which the diagonal of `Φ(1)` is one -/

/-- If the diagonal of `Φ(1)` is one, then `g = 1` at all final energies and every `β`. -/
theorem efficacy_eq_one_of_diag {K : Fin m → Matrix n n ℂ} (h : ∀ f, krausMap K 1 f f = 1) :
    efficacy K E₁ β = 1 := by
  have hr : ∀ f, ∑ i, transition K i f = 1 := fun f => by
    apply Complex.ofReal_injective
    rw [← krausMap_one_diag, h, Complex.ofReal_one]
  simp only [efficacy, hr, mul_one, gibbsWeights_normalized]

/-- If the diagonal of `Φ(1)` is one and `β > 0`, the average obeys the bound of the unitary
case. -/
theorem average_ge_of_diag {K : Fin m → Matrix n n ℂ} (hK : IsKrausChannel K)
    (h : ∀ f, krausMap K 1 f f = 1) (hβ : 0 < β) :
    deltaF E₀ E₁ β ≤ average K E₀ E₁ β := by
  simpa [efficacy_eq_one_of_diag E₁ β h] using average_ge E₀ E₁ β hK hβ

/-- If the diagonal of `Φ(1)` is one and `β < 0`, the bound of the unitary case is reversed. -/
theorem average_le_of_diag {K : Fin m → Matrix n n ℂ} (hK : IsKrausChannel K)
    (h : ∀ f, krausMap K 1 f f = 1) (hβ : β < 0) :
    average K E₀ E₁ β ≤ deltaF E₀ E₁ β := by
  simpa [efficacy_eq_one_of_diag E₁ β h] using average_le E₀ E₁ β hK hβ

/-- For a unital channel `g = 1` at all final energies and every `β`. -/
theorem efficacy_eq_one_of_unital {K : Fin m → Matrix n n ℂ} (h : krausMap K 1 = 1) :
    efficacy K E₁ β = 1 :=
  efficacy_eq_one_of_diag E₁ β fun f => by rw [h, Matrix.one_apply_eq]

/-- For a unital channel and `β > 0` the average obeys the bound of the unitary case. -/
theorem average_ge_of_unital {K : Fin m → Matrix n n ℂ} (hK : IsKrausChannel K)
    (h : krausMap K 1 = 1) (hβ : 0 < β) : deltaF E₀ E₁ β ≤ average K E₀ E₁ β :=
  average_ge_of_diag E₀ E₁ β hK (fun f => by rw [h, Matrix.one_apply_eq]) hβ

omit [Nonempty n] in
/-- `tr[ρ₁ Φ(1)] = 1` for every diagonal density matrix `ρ₁` exactly when the diagonal of `Φ(1)`
is one. Nothing is said about the entries off the diagonal. -/
theorem trace_eq_one_iff_diag :
    (∀ ρ : Matrix n n ℂ, IsDensityOperator ρ → ρ.IsDiag → (ρ * krausMap K 1).trace = 1) ↔
      ∀ f, krausMap K 1 f f = 1 := by
  constructor
  · intro h f
    have := h (Matrix.diagonal (Pi.single f 1)) ⟨Matrix.PosSemidef.diagonal fun i => by
      by_cases hi : i = f
      · subst hi; simp
      · simp [hi], by simp [Matrix.trace]⟩ (Matrix.isDiag_diagonal _)
    simpa [Matrix.trace, Matrix.diagonal_mul, Pi.single_apply] using this
  · intro h ρ hρ hd
    rw [← hd.diagonal_diag]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, h, mul_one]
    exact hρ.2

/-- The same with Gibbs states only: at a fixed `β ≠ 0`, `g = 1` for all final energies exactly
when the diagonal of `Φ(1)` is one. -/
theorem efficacy_eq_one_iff_diag (hβ : β ≠ 0) :
    (∀ E : n → ℝ, efficacy K E β = 1) ↔ ∀ f, krausMap K 1 f f = 1 := by
  constructor
  · intro h f
    have key : ∀ E : n → ℝ, ∑ j, Real.exp (-β * E j) * ∑ i, transition K i j =
        ∑ j, Real.exp (-β * E j) := by
      intro E
      have hE := h E
      have hZ := (Z_pos E β).ne'
      change ∑ j, (Z E β)⁻¹ * Real.exp (-β * E j) * ∑ i, transition K i j = 1 at hE
      simp only [mul_assoc, ← Finset.mul_sum] at hE
      rw [← Z_eq_sum]
      exact ((inv_mul_eq_one₀ hZ).mp hE).symm
    have h0 := key 0
    have h1 := key (Pi.single f (-β⁻¹ * Real.log 2))
    have e : ∀ j, Real.exp (-β * (Pi.single f (-β⁻¹ * Real.log 2) : n → ℝ) j) =
        1 + if j = f then 1 else 0 := by
      intro j
      by_cases hj : j = f
      · subst hj
        rw [Pi.single_eq_same, show -β * (-β⁻¹ * Real.log 2) = Real.log 2 by field_simp,
          Real.exp_log two_pos]
        norm_num
      · simp [hj]
    simp only [e, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    simp only [Pi.zero_apply, mul_zero, Real.exp_zero, one_mul] at h0
    rw [krausMap_one_diag, show ∑ i, transition K i f = 1 by linarith, Complex.ofReal_one]
  · exact fun h E => efficacy_eq_one_of_diag E β h

omit [Nonempty n] in
/-- A channel with Hermitian Kraus operators is unital. -/
theorem krausMap_one_of_hermitian {K : Fin m → Matrix n n ℂ} (hK : IsKrausChannel K)
    (h : ∀ k, (K k)ᴴ = K k) : krausMap K 1 = 1 := by
  simpa only [IsKrausChannel, krausMap, Matrix.mul_one, h] using hK

/-- Every single-qubit Pauli channel is unital. -/
theorem krausMap_pauliKraus_one {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    krausMap (pauliKraus p) 1 = 1 :=
  krausMap_one_of_hermitian (isKrausChannel_pauliKraus h0 hsum) fun k => by
    simp [pauliKraus, Matrix.conjTranspose_smul, pauliOp_conjTranspose]

/-- Dephasing is unital. -/
theorem krausMap_dephasingKraus_one {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    krausMap (dephasingKraus γ) 1 = 1 :=
  krausMap_one_of_hermitian (isKrausChannel_dephasingKraus h0 h1) fun k => by
    fin_cases k <;> simp [dephasingKraus, Matrix.conjTranspose_smul, pauliZ_conjTranspose]

/-- Depolarizing noise is unital. -/
theorem krausMap_depolarizingKraus_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    krausMap (depolarizingKraus p) 1 = 1 :=
  krausMap_one_of_hermitian (isKrausChannel_depolarizingKraus h0 h1) fun k => by
    fin_cases k <;> simp [depolarizingKraus, Matrix.conjTranspose_smul, pauliX_conjTranspose,
      pauliY_conjTranspose, pauliZ_conjTranspose]

/-- Dephasing in the energy basis never changes the level, so it exchanges no energy and `W` is
the change of the energy of a fixed level. -/
theorem transition_dephasingKraus {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (i f : Fin 2) :
    transition (dephasingKraus γ) i f = if i = f then 1 else 0 := by
  have h1' : 0 ≤ 1 - γ := by linarith
  fin_cases i <;> fin_cases f <;>
    simp [transition, dephasingKraus, pauliZ, Fin.sum_univ_two, Complex.normSq_ofReal,
      Real.mul_self_sqrt h0, Real.mul_self_sqrt h1']

/-- The channel that measures the level and then prepares `(|0⟩ + |1⟩)/√2`. -/
def plusResetKraus : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (Real.sqrt (1 / 2) : ℂ) • !![1, 0; 1, 0]
  | 1 => (Real.sqrt (1 / 2) : ℂ) • !![0, 1; 0, 1]

/-- Control: a trace-preserving channel with `Φ(1) = [[1, 1], [1, 1]]`. It has `g = 1` at all
final energies and every `β`, and it is not unital. -/
theorem plusReset_control :
    IsKrausChannel plusResetKraus ∧ krausMap plusResetKraus 1 = !![1, 1; 1, 1] ∧
      krausMap plusResetKraus 1 ≠ 1 ∧
      ∀ (E : Fin 2 → ℝ) (b : ℝ), efficacy plusResetKraus E b = 1 := by
  have hs : (Real.sqrt (1 / 2) : ℂ) * (Real.sqrt (1 / 2) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hl : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, ((Real.sqrt (1 / 2) : ℂ) • A) *
      ((Real.sqrt (1 / 2) : ℂ) • A)ᴴ = (1 / 2 : ℂ) • (A * Aᴴ) := fun A => by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, hs]
  have hr : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, ((Real.sqrt (1 / 2) : ℂ) • A)ᴴ *
      ((Real.sqrt (1 / 2) : ℂ) • A) = (1 / 2 : ℂ) • (Aᴴ * A) := fun A => by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, hs]
  have hΦ : krausMap plusResetKraus 1 = !![1, 1; 1, 1] := by
    simp only [krausMap, plusResetKraus, Fin.sum_univ_two, Matrix.mul_one, hl]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, hΦ, ?_, fun E b => efficacy_eq_one_of_diag E b fun f => ?_⟩
  · simp only [IsKrausChannel, plusResetKraus, Fin.sum_univ_two, hr]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun (hΦ.symm.trans h) 0) 1
    simp at this
  · rw [hΦ]
    fin_cases f <;> rfl

/-- `average_ge_of_diag` covers a channel that is not unital. -/
example (E₀ E₁ : Fin 2 → ℝ) (hβ : 0 < β) :
    deltaF E₀ E₁ β ≤ average plusResetKraus E₀ E₁ β :=
  average_ge_of_diag E₀ E₁ β plusReset_control.1
    (fun f => by rw [plusReset_control.2.1]; fin_cases f <;> rfl) hβ

/-- `average_le_of_diag` covers the same channel at `β = -1`. -/
example (E₀ E₁ : Fin 2 → ℝ) : average plusResetKraus E₀ E₁ (-1) ≤ deltaF E₀ E₁ (-1) :=
  average_le_of_diag E₀ E₁ (-1) plusReset_control.1
    (fun f => by rw [plusReset_control.2.1]; fin_cases f <;> rfl) (by norm_num)

/-! ## Amplitude damping -/

/-- Amplitude damping, which moves population from level `1` to level `0`, is not unital:
`Φ(1) = diag(1 + γ, 1 - γ)`. -/
theorem krausMap_ampDampKraus_one {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    krausMap (ampDampKraus γ) 1 = !![((1 + γ : ℝ) : ℂ), 0; 0, ((1 - γ : ℝ) : ℂ)] := by
  have h1' : 0 ≤ 1 - γ := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [krausMap, ampDampKraus, Fin.sum_univ_two, Matrix.mul_apply, ← Complex.ofReal_mul,
      Real.mul_self_sqrt h0, Real.mul_self_sqrt h1']

/-- Population difference of a two-level Gibbs state. -/
theorem gibbsWeights_two_level (E : Fin 2 → ℝ) :
    gibbsWeights E β 0 - gibbsWeights E β 1 = Real.tanh (β * (E 1 - E 0) / 2) := by
  set x := β * (E 1 - E 0) / 2 with hx
  set a := Real.exp (-β * (E 0 + E 1) / 2) with ha
  have e0 : Real.exp (-β * E 0) = a * Real.exp x := by
    rw [ha, ← Real.exp_add]; congr 1; rw [hx]; ring
  have e1 : Real.exp (-β * E 1) = a * Real.exp (-x) := by
    rw [ha, ← Real.exp_add]; congr 1; rw [hx]; ring
  have ha0 : 0 < a := Real.exp_pos _
  have hp := Real.exp_pos x
  have hq := Real.exp_pos (-x)
  change (Z E β)⁻¹ * _ - (Z E β)⁻¹ * _ = _
  rw [Z_eq_sum, Fin.sum_univ_two, e0, e1, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp

/-- **Amplitude damping.** With `Δ = E₁ 1 - E₁ 0` the final energy of level `1`, the one that
decays, above level `0`, `g = 1 + γ tanh(βΔ/2)`. The initial energies do not enter. -/
theorem efficacy_ampDampKraus {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (E : Fin 2 → ℝ) :
    efficacy (ampDampKraus γ) E β = 1 + γ * Real.tanh (β * (E 1 - E 0) / 2) := by
  have hn : (gibbsWeights E β 0 : ℂ) + gibbsWeights E β 1 = 1 := by
    have h := gibbsWeights_normalized E β
    rw [Fin.sum_univ_two] at h
    exact_mod_cast h
  have ht : (density (gibbsWeights E β) *
      !![((1 + γ : ℝ) : ℂ), 0; 0, ((1 - γ : ℝ) : ℂ)]).trace =
        gibbsWeights E β 0 * ((1 + γ : ℝ) : ℂ) + gibbsWeights E β 1 * ((1 - γ : ℝ) : ℂ) := by
    simp [Matrix.trace, density, Matrix.diagonal_mul, Fin.sum_univ_two]
  apply Complex.ofReal_injective
  rw [← trace_gibbs_mul_krausMap_one, krausMap_ampDampKraus_one h0 h1, ← gibbsWeights_two_level,
    ht]
  push_cast
  linear_combination hn

/-- **Bound on the average for amplitude damping.** With `Δ = E₁ 1 - E₁ 0` and `β > 0`,
`⟨W⟩ ≥ ΔF - β⁻¹ log (1 + γ tanh(βΔ/2))`. For `Δ > 0` and `γ > 0` this is below `ΔF`, because `W`
includes the heat that leaves the system. -/
theorem average_ge_ampDampKraus {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (E₀ E₁ : Fin 2 → ℝ)
    (hβ : 0 < β) :
    deltaF E₀ E₁ β - β⁻¹ * Real.log (1 + γ * Real.tanh (β * (E₁ 1 - E₁ 0) / 2)) ≤
      average (ampDampKraus γ) E₀ E₁ β := by
  rw [← efficacy_ampDampKraus β h0 h1]
  exact average_ge E₀ E₁ β (isKrausChannel_ampDampKraus h0 h1) hβ

/-- For amplitude damping `g = 1` only without damping or when `βΔ = 0`. -/
theorem efficacy_ampDampKraus_eq_one_iff {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (E : Fin 2 → ℝ) :
    efficacy (ampDampKraus γ) E β = 1 ↔ γ = 0 ∨ β * (E 1 - E 0) = 0 := by
  rw [efficacy_ampDampKraus β h0 h1, add_eq_left, mul_eq_zero, Real.tanh_eq_sinh_div_cosh,
    div_eq_zero_iff, Real.sinh_eq_zero, or_iff_left (Real.cosh_pos _).ne',
    div_eq_zero_iff, or_iff_left (two_ne_zero (α := ℝ))]

/-- **Control: the correction is needed.** Full amplitude damping (`γ = 1`) at `β = 1` with the
energies `0, 1` before and after has `ΔF = 0` and `⟨W⟩ = -1 / (1 + e) < 0`. So
`average_ge_of_diag` is false without the hypothesis on the diagonal of `Φ(1)`. -/
theorem ampDamp_control :
    deltaF ![0, 1] ![0, 1] 1 = 0 ∧
      average (ampDampKraus 1) ![0, 1] ![0, 1] 1 = -1 / (1 + Real.exp 1) := by
  refine ⟨by simp [deltaF], ?_⟩
  have hZ : Z (![0, 1] : Fin 2 → ℝ) 1 = 1 + Real.exp (-1) := by
    rw [Z_eq_sum, Fin.sum_univ_two]; simp
  have hw : gibbsWeights (![0, 1] : Fin 2 → ℝ) 1 1 = (1 + Real.exp (-1))⁻¹ * Real.exp (-1) := by
    change (Z ![0, 1] 1)⁻¹ * Real.exp (-1 * 1) = _
    rw [hZ]; norm_num
  have ha : average (ampDampKraus 1) ![0, 1] ![0, 1] 1 =
      -gibbsWeights (![0, 1] : Fin 2 → ℝ) 1 1 := by
    simp [average, joint, transition, ampDampKraus, Fin.sum_univ_two]
  have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have h0 := Real.exp_pos 1
  have h1 := Real.exp_pos (-1)
  rw [ha, hw]
  field_simp
  linear_combination -he

/-- Trace preservation and `β > 0` alone do not give `ΔF ≤ ⟨W⟩`. -/
example : ¬ ∀ K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, IsKrausChannel K →
    deltaF ![0, 1] ![0, 1] 1 ≤ average K ![0, 1] ![0, 1] 1 := fun h => by
  have h1 := h _ (isKrausChannel_ampDampKraus zero_le_one le_rfl)
  rw [ampDamp_control.1, ampDamp_control.2] at h1
  exact absurd h1 (not_le.2 (div_neg_of_neg_of_pos (by norm_num) (by positivity)))

/-! ## One unitary -/

/-- The family with the single Kraus operator `U`. -/
def unitaryFamily (U : Matrix.unitaryGroup n ℂ) : Fin 1 → Matrix n n ℂ := fun _ => U.val

omit [Nonempty n] in
theorem isKrausChannel_unitaryFamily (U : Matrix.unitaryGroup n ℂ) :
    IsKrausChannel (unitaryFamily U) := by
  rw [IsKrausChannel, Fin.sum_univ_one]
  exact UnitaryGroup.star_mul_self U

omit [Nonempty n] in
theorem krausMap_unitaryFamily_one (U : Matrix.unitaryGroup n ℂ) :
    krausMap (unitaryFamily U) 1 = 1 := by
  rw [krausMap, Fin.sum_univ_one, Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp U.prop

omit [Nonempty n] in
theorem joint_unitaryFamily (U : Matrix.unitaryGroup n ℂ) (E : n → ℝ) (i f : n) :
    joint (unitaryFamily U) E β i f = FiniteTPM.joint U E β i f := by
  simp [joint, FiniteTPM.joint, transition, FiniteTPM.transition, unitaryFamily]

omit [Nonempty n] in
theorem adjointKraus_unitaryFamily (U : Matrix.unitaryGroup n ℂ) :
    adjointKraus (unitaryFamily U) = unitaryFamily U⁻¹ := rfl

/-- The statement of `FiniteTPM.joint_crooks`, obtained from `joint_pair`. -/
example (U : Matrix.unitaryGroup n ℂ) (i f : n) (W : ℝ)
    (h : E₁ f - E₀ i = W) :
    FiniteTPM.joint U E₀ β i f =
      Real.exp (β * W) * Z E₁ β / Z E₀ β * FiniteTPM.joint U⁻¹ E₁ β f i := by
  rw [← joint_unitaryFamily, ← joint_unitaryFamily, ← adjointKraus_unitaryFamily, ← exp_shift, ← h]
  exact joint_pair (unitaryFamily U) E₀ E₁ β i f

/-- The statement of `FiniteTPM.crooks_shifted`, obtained from `crooks_shifted`, and without the
hypothesis `β ≠ 0`. -/
theorem crooks_shifted_of_unitary (U : Matrix.unitaryGroup n ℂ) (W : ℝ) :
    (FiniteTPM.forward U E₀ E₁ β).P W =
      Real.exp (β * (W - deltaF E₀ E₁ β)) * (FiniteTPM.reverse U E₀ E₁ β).P (-W) := by
  have h := crooks_shifted (unitaryFamily U) E₀ E₁ β W
  simp only [adjointKraus_unitaryFamily, forward, joint_unitaryFamily] at h
  exact h

end SKEFTHawking.QuantumCrooks.FiniteTPM.Noisy

end
