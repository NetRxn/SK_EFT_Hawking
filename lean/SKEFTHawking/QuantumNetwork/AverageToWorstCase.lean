import SKEFTHawking.QuantumNetwork.RBCertificate
import SKEFTHawking.QuantumNetwork.UnitaryDiamondExact
import SKEFTHawking.QuantumNetwork.DiamondPureAttainment
import SKEFTHawking.QuantumNetwork.BinaryMemoryRobustness

/-!
# From an average fidelity to a worst-case error, in both directions

For a channel `Φ` on an `n`-dimensional system with entanglement fidelity `F_e` and average gate
fidelity `F_avg`,

`1 − F_e ≤ diamondDist Φ id ≤ √(n (1 − F_e))`,

that is `(n+1)(1 − F_avg)/n ≤ diamondDist Φ id ≤ √((n+1)(1 − F_avg))`.

The upper bound usually quoted is `√(n(n+1)(1 − F_avg))` (Wallman and Flammia, arXiv:1404.6025,
Proposition 9), and Sanders, Wallman and Sanders (arXiv:1501.04932) conjecture that no smaller
function of `n` and `F_avg` bounds every channel. The bound here is smaller by the factor `√n`, for
every `n ≥ 2`, so that conjecture does not hold. The same paper argues that at fixed fidelity the
least bound grows like `n`. Its example mixes two channels with a weight proportional to
`n (1 − F_avg)`, which exceeds one when `n` is large, and the bound here grows only like `√n`. The
first version of that paper doubted that the usual bound is the smallest.

The step behind the bound here is known: the infidelity of the worst input is at most `n` times the
entanglement infidelity (stated as elementary in arXiv:2007.09154, eq. (A60); without an ancilla it
is in Wallman, arXiv:1511.00727, which still calls the larger diamond-distance bound the best known).
For unitary channels Haah, Kothari, O'Donnell and Tang (arXiv:2302.14066, Proposition 1.9) have the
sharp form `√(n (1 − F_e) / 2)`.
The usual derivation pays the factor `n` between the Choi state and the worst input on the trace
distance; here it is paid on the infidelity, inside the root.

Proof of the step. For a pure input `ψ` the infidelity of the output is a sum of variances of the
Kraus operators,

`1 − ⟨ψ|(Φ ⊗ id)(ψ)|ψ⟩ = ∑ₖ (‖(Kₖ ⊗ 1)ψ‖² − |⟨ψ, (Kₖ ⊗ 1)ψ⟩|²) ≤ ∑ₖ ‖((Kₖ − cₖ) ⊗ 1)ψ‖²`

for every choice of numbers `cₖ`. The operator norm is at most the Hilbert–Schmidt norm, and for
`cₖ = tr Kₖ / n` the squared Hilbert–Schmidt norms add up to `n (1 − F_e)`.

* `sum_normSq_kronecker_mulVec_le` : `‖(M ⊗ 1)ψ‖² ≤ ‖M‖²_HS ‖ψ‖²`.
* `one_sub_overlap_le` : the output infidelity of a pure input is at most `n (1 − F_e)`.
* `diamondDist_le_sqrt_entanglementFidelity`, `diamondDist_le_sqrt_avgGateFidelity` : the upper bound.
* `one_sub_entanglementFidelity_le_diamondDist` : the lower bound.
* `avgGateFidelity_diamondDist_bracket` : both bounds together.
* `diamondDist_phaseGate_eq_sqrt` : for the phase gate `diag(1, w)` the distance equals
  `√(1 − F_e)`, so the square root cannot be removed.
* `exists_channel_sqrt_half_lt_diamondDist` : in every dimension `n ≥ 2` some channel exceeds
  `√(n (1 − F_e) / 2)`, so the factor `√n` is at most `√2` too large.
* `exists_diamondDist_gt_mul_infidelity` : no bound proportional to the infidelity holds.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped Kronecker ComplexOrder

/-! ## Vectors -/

/-- For a unit vector `φ` and any `c`, `‖v‖² − |⟨φ, v⟩|² ≤ ‖v − c φ‖²`. -/
theorem norm_sq_sub_inner_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : E} (hφ : ‖φ‖ = 1) (v : E) (c : ℂ) :
    ‖v‖ ^ 2 - ‖inner ℂ φ v‖ ^ 2 ≤ ‖v - c • φ‖ ^ 2 := by
  have h1 : ‖v - c • φ‖ ^ 2 = ‖v‖ ^ 2 - 2 * (c * inner ℂ v φ).re + ‖c‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, hφ, mul_one]; rfl
  have h2 : (0 : ℝ) ≤ ‖inner ℂ φ v - c‖ ^ 2 := sq_nonneg _
  have h3 : ‖inner ℂ φ v - c‖ ^ 2
      = ‖inner ℂ φ v‖ ^ 2 - 2 * (c * inner ℂ v φ).re + ‖c‖ ^ 2 := by
    rw [← inner_conj_symm v φ]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  linarith

variable {n : ℕ}

/-- `‖(M ⊗ 1)ψ‖² ≤ ‖M‖²_HS ‖ψ‖²`, with norms written as sums. -/
theorem sum_normSq_kronecker_mulVec_le (M : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n × Fin n → ℂ) :
    ∑ p, ‖((M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ψ) p‖ ^ 2
      ≤ (∑ i, ∑ j, ‖M i j‖ ^ 2) * ∑ p, ‖ψ p‖ ^ 2 := by
  have hentry : ∀ a b, ((M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ψ) (a, b)
      = ∑ j, M a j * ψ (j, b) := by
    intro a b
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hcs : ∀ a b, ‖∑ j, M a j * ψ (j, b)‖ ^ 2 ≤ (∑ j, ‖M a j‖ ^ 2) * ∑ j, ‖ψ (j, b)‖ ^ 2 := by
    intro a b
    have h1 : ‖∑ j, M a j * ψ (j, b)‖ ≤ ∑ j, ‖M a j‖ * ‖ψ (j, b)‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  calc ∑ p, ‖((M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ψ) p‖ ^ 2
      = ∑ a, ∑ b, ‖∑ j, M a j * ψ (j, b)‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hentry]
    _ ≤ ∑ a, ∑ b, (∑ j, ‖M a j‖ ^ 2) * ∑ j, ‖ψ (j, b)‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hcs a b
    _ = _ := by
        rw [Fintype.sum_prod_type_right, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

/-- The Hilbert–Schmidt distance of `M` from its scalar part `tr M / n`. -/
theorem sum_normSq_sub_scalar [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, ‖(M - (M.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ)) i j‖ ^ 2
      = (Mᴴ * M).trace.re - ‖M.trace‖ ^ 2 / n := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hHS : ∀ A : Matrix (Fin n) (Fin n) ℂ, ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace := by
    intro A
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm,
      Complex.mul_conj]
  have h : ((∑ i, ∑ j, ‖(M - (M.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ)) i j‖ ^ 2 : ℝ) : ℂ)
      = (Mᴴ * M).trace - ((‖M.trace‖ ^ 2 / n : ℝ) : ℂ) := by
    rw [hHS]
    have hsq : ((‖M.trace‖ ^ 2 / n : ℝ) : ℂ) = star M.trace * M.trace / n := by
      push_cast
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm,
        Complex.mul_conj]
    rw [hsq]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_conjTranspose,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, star_div₀, Complex.star_def,
      Complex.conj_natCast]
    field_simp
    ring
  have := congrArg Complex.re h
  simpa only [Complex.ofReal_re, Complex.sub_re] using this

/-! ## The infidelity of a pure input -/

variable {m : ℕ}

/-- The overlap `⟨ψ|(Φ ⊗ id)(|ψ⟩⟨ψ|)|ψ⟩` of the output on a pure input with that input. -/
noncomputable def pureOverlap (K : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (ψ : Matrix (Fin n × Fin n) (Fin 1) ℂ) : ℝ :=
  ((ψᴴ * krausMap (tensorKraus K) (ψ * ψᴴ) * ψ) 0 0).re

theorem pureOverlap_eq_sum (K : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (ψ : Matrix (Fin n × Fin n) (Fin 1) ℂ) :
    pureOverlap K ψ = ∑ k, ‖(ψᴴ * (tensorKraus K k * ψ)) 0 0‖ ^ 2 := by
  unfold pureOverlap krausMap
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ψᴴ * (tensorKraus K k * (ψ * ψᴴ) * (tensorKraus K k)ᴴ) * ψ
      = (ψᴴ * (tensorKraus K k * ψ)) * (ψᴴ * (tensorKraus K k * ψ))ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **The output infidelity of every pure input is at most `n (1 − F_e)`.** -/
theorem one_sub_overlap_le [NeZero n] {K : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hK : IsKrausChannel K) {ψ : Matrix (Fin n × Fin n) (Fin 1) ℂ} (hψ : ψᴴ * ψ = 1) :
    1 - pureOverlap K ψ ≤ n * (1 - entanglementFidelity K) := by
  set φ : EuclideanSpace ℂ (Fin n × Fin n) := WithLp.toLp 2 (fun p => ψ p 0) with hφ
  set v : Fin m → EuclideanSpace ℂ (Fin n × Fin n) :=
    fun k => WithLp.toLp 2 (fun p => (tensorKraus K k * ψ) p 0) with hv
  have hinner : ∀ A B : Matrix (Fin n × Fin n) (Fin 1) ℂ,
      inner ℂ (WithLp.toLp 2 (fun p => A p 0) : EuclideanSpace ℂ (Fin n × Fin n))
        (WithLp.toLp 2 (fun p => B p 0)) = (Aᴴ * B) 0 0 := by
    intro A B
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hφsq : ‖φ‖ ^ 2 = 1 := by
    have h := hinner ψ ψ
    rw [hψ, Matrix.one_apply_eq, inner_self_eq_norm_sq_to_K] at h
    have h' : ((‖φ‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact h
    exact_mod_cast h'
  have hφ1 : ‖φ‖ = 1 := by
    nlinarith [norm_nonneg φ, hφsq]
  -- the output vectors have total squared norm one
  have hsum : ∑ k, ‖v k‖ ^ 2 = 1 := by
    have h1 : ∀ k, ((‖v k‖ ^ 2 : ℝ) : ℂ) = (ψᴴ * ((tensorKraus K k)ᴴ * tensorKraus K k) * ψ) 0 0 := by
      intro k
      have h := hinner (tensorKraus K k * ψ) (tensorKraus K k * ψ)
      rw [inner_self_eq_norm_sq_to_K] at h
      push_cast
      refine Eq.trans h ?_
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have h2 : ((∑ k, ‖v k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum, Finset.sum_congr rfl fun k _ => h1 k, ← Matrix.sum_apply,
        ← Matrix.sum_mul, ← Matrix.mul_sum, isKrausChannel_tensorKraus hK, Matrix.mul_one, hψ,
        Matrix.one_apply_eq]
    exact_mod_cast h2
  have hov : pureOverlap K ψ = ∑ k, ‖inner ℂ φ (v k)‖ ^ 2 := by
    rw [pureOverlap_eq_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hinner ψ (tensorKraus K k * ψ)]
  -- each term: subtract the scalar part and use the Hilbert–Schmidt norm
  have hterm : ∀ k, ‖v k‖ ^ 2 - ‖inner ℂ φ (v k)‖ ^ 2
      ≤ ((K k)ᴴ * K k).trace.re - ‖(K k).trace‖ ^ 2 / n := by
    intro k
    refine (norm_sq_sub_inner_sq_le hφ1 (v k) ((K k).trace / n)).trans ?_
    have hvec : ‖v k - ((K k).trace / n) • φ‖ ^ 2
        = ∑ p, ‖(((K k - ((K k).trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ))
            ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ fun p => ψ p 0) p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 2
      have hsub : ∀ A B : Matrix (Fin n) (Fin n) ℂ, (A - B) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
          = A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - B ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
        intro A B; ext i j; simp [Matrix.kroneckerMap_apply, sub_mul]
      rw [hsub, Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    have hψsum : ∑ p, ‖ψ p 0‖ ^ 2 = 1 := by
      rw [← hφsq, EuclideanSpace.norm_sq_eq]
    rw [hvec]
    refine (sum_normSq_kronecker_mulVec_le _ _).trans (le_of_eq ?_)
    rw [hψsum, mul_one, sum_normSq_sub_scalar]
  have htr : ∑ k, ((K k)ᴴ * K k).trace.re = n := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, show ∑ k, (K k)ᴴ * K k = 1 from hK, Matrix.trace_one]
    simp
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  calc 1 - pureOverlap K ψ = ∑ k, (‖v k‖ ^ 2 - ‖inner ℂ φ (v k)‖ ^ 2) := by
        rw [Finset.sum_sub_distrib, hsum, hov]
    _ ≤ ∑ k, (((K k)ᴴ * K k).trace.re - ‖(K k).trace‖ ^ 2 / n) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = n * (1 - entanglementFidelity K) := by
        rw [Finset.sum_sub_distrib, htr, ← Finset.sum_div, entanglementFidelity]
        simp only [Complex.normSq_eq_norm_sq]
        field_simp

/-! ## Fidelity with a pure state -/

/-- The square of the root fidelity with a pure state is the overlap. -/
theorem sqrtFidelity_pure_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) {ψ : Matrix ι (Fin 1) ℂ} (hψ : ψᴴ * ψ = 1) :
    sqrtFidelity hρ (isDensityOperator_pure hψ).1 ^ 2 = ((ψᴴ * ρ * ψ) 0 0).re := by
  have hproj : ψ * ψᴴ * (ψ * ψᴴ) = ψ * ψᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψᴴ, hψ, Matrix.one_mul]
  have hroot : psdSqrt (isDensityOperator_pure hψ).1 = ψ * ψᴴ :=
    posSemidef_eq_of_mul_self_eq (psdSqrt_posSemidef _) (isDensityOperator_pure hψ).1
      (by rw [psdSqrt_mul_self, hproj])
  have hvec : ψ * ψᴴ * psdSqrt hρ = ψ * (psdSqrt hρ * ψ)ᴴ := by
    rw [Matrix.conjTranspose_mul, (psdSqrt_isHermitian hρ).eq, Matrix.mul_assoc]
  have hin : (psdSqrt hρ * ψ)ᴴ * (psdSqrt hρ * ψ) = ψᴴ * ρ * ψ := by
    rw [Matrix.conjTranspose_mul, (psdSqrt_isHermitian hρ).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (psdSqrt hρ), psdSqrt_mul_self, Matrix.mul_assoc]
  have h0 : (0 : ℝ) ≤ ((ψᴴ * ρ * ψ) 0 0).re := by
    rw [← hin]; exact self_inner_nonneg _
  rw [sqrtFidelity, hroot, hvec, traceNorm_outer, hψ, hin, Matrix.one_apply_eq, Complex.one_re,
    Real.sqrt_one, one_mul, Real.sq_sqrt h0]

/-! ## The two bounds -/

/-- **Upper bound.** `diamondDist Φ id ≤ √(n (1 − F_e))`. -/
theorem diamondDist_le_sqrt_entanglementFidelity [NeZero n]
    {K : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ} (hK : IsKrausChannel K) :
    diamondDist K (idKrausPad m n) ≤ Real.sqrt (n * (1 - entanglementFidelity K)) := by
  obtain ⟨ψ, hψ, hval⟩ := exists_pure_diamondDist_eq K (idKrausPad m n)
  have hout := krausMap_isDensityOperator (isKrausChannel_tensorKraus hK) (isDensityOperator_pure hψ)
  rw [hval, krausMap_tensorKraus_idKrausPad]
  refine (traceDist_le_sqrt_one_sub_sqrtFidelity_sq hout.1 (isDensityOperator_pure hψ).1 hout.2
    (isDensityOperator_pure hψ).2).trans (Real.sqrt_le_sqrt ?_)
  rw [sqrtFidelity_pure_sq hout.1 hψ]
  exact one_sub_overlap_le hK hψ

/-- The entanglement infidelity in terms of the average gate infidelity. -/
theorem mul_one_sub_entanglementFidelity [NeZero n] {K : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hK : IsKrausChannel K) :
    (n : ℝ) * (1 - entanglementFidelity K) = (n + 1) * (1 - avgGateFidelity K) := by
  have he := avgGateFidelity_eq K hK
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [he]; field_simp; ring

/-- **Upper bound from the average gate fidelity.** `diamondDist Φ id ≤ √((n+1)(1 − F_avg))`. -/
theorem diamondDist_le_sqrt_avgGateFidelity [NeZero n]
    {K : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ} (hK : IsKrausChannel K) :
    diamondDist K (idKrausPad m n) ≤ Real.sqrt ((n + 1) * (1 - avgGateFidelity K)) := by
  rw [← mul_one_sub_entanglementFidelity hK]
  exact diamondDist_le_sqrt_entanglementFidelity hK

/-! ## Lower bound -/

/-- The entanglement fidelity is the weight of the output Choi state on the Choi state. -/
theorem trace_maxEntangled_mul_output [NeZero n] (K : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    (maxEntangled n * krausMap (tensorKraus K) (maxEntangled n)).trace.re
      = entanglementFidelity K := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h : (maxEntangled n * krausMap (tensorKraus K) (maxEntangled n)).trace
      = (n : ℂ)⁻¹ * ((omegaVec n)ᴴ * krausMap (tensorKraus K) (maxEntangled n) * omegaVec n) 0 0 := by
    conv_lhs => rw [show maxEntangled n = (n : ℂ)⁻¹ • (omegaVec n * (omegaVec n)ᴴ) from rfl]
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm, smul_eq_mul,
      Matrix.trace_fin_one]
    rfl
  rw [h, omega_overlap_scalar, entanglementFidelity]
  have hre : (n : ℂ)⁻¹ * ((n : ℂ)⁻¹ * ∑ k, ((Complex.normSq ((K k).trace) : ℝ) : ℂ))
      = (((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ k, Complex.normSq ((K k).trace)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hre, Complex.ofReal_re]
  field_simp

/-- **Lower bound.** `1 − F_e ≤ diamondDist Φ id`: measure whether the output is still the
maximally entangled state. This is sharper than `1 − √F_e` (`avgGateFidelity_diamondDist_bound`),
by a factor that tends to two at high fidelity. -/
theorem one_sub_entanglementFidelity_le_diamondDist [NeZero n]
    {K : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ} (hK : IsKrausChannel K) :
    1 - entanglementFidelity K ≤ diamondDist K (idKrausPad m n) := by
  have hΩ := isDensityOperator_maxEntangled (n := n)
  have hout := krausMap_isDensityOperator (isKrausChannel_tensorKraus hK) hΩ
  have hE : IsBinaryPOVM (maxEntangled n) :=
    isBinaryPOVM_of_projection hΩ.1.isHermitian (maxEntangled_projector n)
  have h1 := abs_binaryOutcomeProb_sub_le_traceDist hE hΩ hout
  have h2 := le_diamondDist hK (isKrausChannel_idKrausPad m n) hΩ
  rw [krausMap_tensorKraus_idKrausPad m n] at h2
  unfold binaryOutcomeProb at h1
  rw [trace_maxEntangled_mul_output, maxEntangled_projector, hΩ.2, Complex.one_re,
    traceDist_comm] at h1
  exact ((le_abs_self _).trans h1).trans h2

/-- **The average gate infidelity fixes the worst case up to a square root**, in both directions:
`(n+1)(1 − F_avg)/n ≤ diamondDist Φ id ≤ √((n+1)(1 − F_avg))`. -/
theorem avgGateFidelity_diamondDist_bracket [NeZero n]
    {K : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ} (hK : IsKrausChannel K) :
    (n + 1) * (1 - avgGateFidelity K) / n ≤ diamondDist K (idKrausPad m n) ∧
      diamondDist K (idKrausPad m n) ≤ Real.sqrt ((n + 1) * (1 - avgGateFidelity K)) := by
  refine ⟨?_, diamondDist_le_sqrt_avgGateFidelity hK⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [← mul_one_sub_entanglementFidelity hK, mul_div_cancel_left₀ _ hn]
  exact one_sub_entanglementFidelity_le_diamondDist hK

/-! ## The square root is needed -/

/-- For the phase gate `diag(1, w)`, `|w| = 1`, the distance to the identity equals `√(1 − F_e)`. -/
theorem diamondDist_phaseGate_eq_sqrt {w : ℂ} (hw : ‖w‖ = 1) :
    diamondDist (unitaryKraus (phaseGate w)) (unitaryKraus (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = Real.sqrt (1 - entanglementFidelity (unitaryKraus (phaseGate w))) := by
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h
    nlinarith [h]
  rw [diamondDist_phaseGate_id hw]
  congr 1
  simp only [entanglementFidelity, unitaryKraus, phaseGate, Matrix.trace_diagonal,
    Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im]
  norm_num
  nlinarith [hsq]

/-- **No linear bound.** For every constant `C` some qubit channel has
`diamondDist Φ id > C (1 − F_e)`. -/
theorem exists_diamondDist_gt_mul_infidelity (C : ℝ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      C * (1 - entanglementFidelity (unitaryKraus U))
        < diamondDist (unitaryKraus U) (unitaryKraus (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  -- the phase gate with `1 - F_e = t²`, `t = 1/(|C|+1)`
  set t : ℝ := 1 / (|C| + 1) with ht
  have hC : (0 : ℝ) < |C| + 1 := by positivity
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hC]; linarith [abs_nonneg C]
  have hCt : C * t < 1 := by
    rw [ht, mul_one_div, div_lt_one hC]; linarith [le_abs_self C]
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht1
  set w : ℂ := ⟨1 - 2 * t ^ 2, 2 * t * Real.sqrt (1 - t ^ 2)⟩ with hw
  have hnorm : ‖w‖ = 1 := by
    have h : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw]
      have hs := Real.mul_self_sqrt (sub_nonneg.2 ht2)
      simp only
      nlinarith [hs]
    nlinarith [norm_nonneg w]
  have hval : Real.sqrt ((1 - w.re) / 2) = t := by
    rw [hw]; simp only
    rw [show (1 - (1 - 2 * t ^ 2)) / 2 = t ^ 2 by ring, Real.sqrt_sq ht0.le]
  have hd := diamondDist_phaseGate_id hnorm
  have hs := diamondDist_phaseGate_eq_sqrt hnorm
  rw [hval] at hd
  refine ⟨phaseGate w, phaseGate_mem_unitaryGroup hnorm, ?_⟩
  have hpos : 0 < 1 - entanglementFidelity (unitaryKraus (phaseGate w)) := by
    rw [← Real.sqrt_pos, ← hs, hd]; exact ht0
  have hinf : 1 - entanglementFidelity (unitaryKraus (phaseGate w)) = t ^ 2 := by
    rw [← hd, hs, Real.sq_sqrt hpos.le]
  rw [hd, hinf]
  nlinarith [hCt, ht0]

/-! ## The dimension factor is right up to `√2` -/

/-- A measurement of the projector on a pure input: its infidelity is a lower bound. -/
theorem one_sub_pureOverlap_le_diamondDist [NeZero n]
    {K : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ} (hK : IsKrausChannel K)
    {ψ : Matrix (Fin n × Fin n) (Fin 1) ℂ} (hψ : ψᴴ * ψ = 1) :
    1 - pureOverlap K ψ ≤ diamondDist K (idKrausPad m n) := by
  have hρ := isDensityOperator_pure hψ
  have hproj : ψ * ψᴴ * (ψ * ψᴴ) = ψ * ψᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψᴴ, hψ, Matrix.one_mul]
  have hout := krausMap_isDensityOperator (isKrausChannel_tensorKraus hK) hρ
  have h1 := abs_binaryOutcomeProb_sub_le_traceDist
    (isBinaryPOVM_of_projection hρ.1.isHermitian hproj) hρ hout
  have h2 := le_diamondDist hK (isKrausChannel_idKrausPad m n) hρ
  rw [krausMap_tensorKraus_idKrausPad m n] at h2
  have h3 : (ψ * ψᴴ * krausMap (tensorKraus K) (ψ * ψᴴ)).trace.re = pureOverlap K ψ := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace_fin_one]; rfl
  unfold binaryOutcomeProb at h1
  rw [h3, hproj, hρ.2, Complex.one_re, traceDist_comm] at h1
  exact ((le_abs_self _).trans h1).trans h2

/-- The channel that moves the state `i` to `j` and leaves the other basis states alone. -/
noncomputable def moveKraus (i j : Fin n) : Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
  ![1 - Matrix.single i i 1, Matrix.single j i 1]

theorem isKrausChannel_moveKraus (i j : Fin n) : IsKrausChannel (moveKraus i j) := by
  unfold IsKrausChannel moveKraus
  rw [Fin.sum_univ_two]
  simp [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]

theorem mul_one_sub_entanglementFidelity_moveKraus [NeZero n] {i j : Fin n} (hij : i ≠ j) :
    (n : ℝ) * (1 - entanglementFidelity (moveKraus i j)) = 2 - 1 / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h0 : (moveKraus i j 0).trace = ((n - 1 : ℝ) : ℂ) := by
    simp [moveKraus, Matrix.trace_sub]
  have h1 : (moveKraus i j 1).trace = 0 := by
    simp [moveKraus, Matrix.trace_single_eq_of_ne _ _ _ hij.symm]
  rw [entanglementFidelity, Fin.sum_univ_two, h0, h1, Complex.normSq_ofReal, map_zero]
  field_simp
  ring

/-- **The factor `√n` cannot be lowered by more than `√2`, in any dimension `n ≥ 2`.** Some channel
has `diamondDist Φ id > √(n (1 − F_e) / 2)`. -/
theorem exists_channel_sqrt_half_lt_diamondDist (hn : 2 ≤ n) :
    ∃ K : Fin 2 → Matrix (Fin n) (Fin n) ℂ, IsKrausChannel K ∧
      Real.sqrt (n * (1 - entanglementFidelity K) / 2) < diamondDist K (idKrausPad 1 n) := by
  have : NeZero n := ⟨by omega⟩
  set i : Fin n := ⟨0, by omega⟩ with hi
  set j : Fin n := ⟨1, by omega⟩ with hj
  have hij : i ≠ j := by rw [hi, hj]; simp [Fin.ext_iff]
  refine ⟨moveKraus i j, isKrausChannel_moveKraus i j, ?_⟩
  have hlt : Real.sqrt (n * (1 - entanglementFidelity (moveKraus i j)) / 2) < 1 := by
    rw [mul_one_sub_entanglementFidelity_moveKraus hij, Real.sqrt_lt' one_pos]
    have : (0 : ℝ) < 1 / n := by positivity
    linarith
  set ψ : Matrix (Fin n × Fin n) (Fin 1) ℂ := Matrix.single (i, i) 0 1 with hψdef
  have hψ : ψᴴ * ψ = 1 := by
    rw [hψdef]
    ext a b
    fin_cases a; fin_cases b
    simp [Matrix.conjTranspose_single]
  have hov : pureOverlap (moveKraus i j) ψ = 0 := by
    rw [pureOverlap_eq_sum, Fin.sum_univ_two]
    have hentry : ∀ M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ,
        (ψᴴ * (M * ψ)) 0 0 = M (i, i) (i, i) := by
      intro M; simp [hψdef, Matrix.conjTranspose_single, Matrix.single_mul_apply_same]
    rw [hentry, hentry]
    simp [tensorKraus, moveKraus, Matrix.kroneckerMap_apply, hij.symm]
  have h := one_sub_pureOverlap_le_diamondDist (isKrausChannel_moveKraus i j) hψ
  rw [hov, sub_zero] at h
  exact hlt.trans_le h

end SKEFTHawking.QuantumNetwork
