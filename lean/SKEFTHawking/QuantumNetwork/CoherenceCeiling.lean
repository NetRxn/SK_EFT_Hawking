import SKEFTHawking.QuantumNetwork.RecoveryCeiling
import SKEFTHawking.QuantumNetwork.CoherenceFidelity

/-!
# The coherence-limited fidelity is a ceiling for every channel before and after the decoherence

`CoherenceFidelity` computes the entanglement fidelity and the average gate fidelity of the model
channel `Φ_t = 𝒜_γ ∘ 𝒟_p` (pure dephasing, then relaxation). This file proves that no further
channel can raise them. With `s = √(1 − γ)` and `λ = 1 − 2p`, the output certificate is
`σ = diag(1 + sλ, s² + sλ)`, which satisfies `J ≤ 1 ⊗ σ` for the unnormalised Choi matrix `J` and
has `tr σ / 4 = (1 + 2sλ + s²)/4 = F_e(Φ)`.

* `entanglementFidelity_coherenceKraus_sandwich_le` : for `0 ≤ γ ≤ 1`, `0 ≤ p ≤ 1/2`, and all
  channels `A` (before) and `B` (after), `F_e(B ∘ Φ ∘ A) ≤ F_e(Φ)`.
* `entanglementFidelity_coherenceKraus_lt_phaseFlip` : the range `p ≤ 1/2` is sharp. For
  `1/2 < p ≤ 1` and `γ < 1` a phase flip after `Φ` gives a strictly larger fidelity.
* `entanglementFidelity_coherenceChannel_target_le`, `avgGateFidelity_coherenceChannel_target_le` :
  the ceiling in time parameters, for the fidelity to any target unitary. Every `t ≥ 0`, `T₁ > 0`,
  `T₂ > 0` is allowed, because then `1 − 2p = e^{−t/T₂} > 0`.
* `isGreatest_entanglementFidelity_coherenceChannel` : the ceiling is attained, so it is the exact
  optimum over pairs of channels.
* `entanglementFidelity_independentCoherence_target_le`,
  `avgGateFidelity_independentCoherence_target_le`,
  `isGreatest_entanglementFidelity_independentCoherence` : the same for `N` qubits that decohere
  independently, with their own parameters, and joint channels on all of them.
* `isGreatest_avgGateFidelity_coherenceChannel`, `isGreatest_avgGateFidelity_independentCoherence` :
  the exact optimum for the average gate fidelity.

**Channels before the decoherence.** They obey the same ceiling as channels after it, for all
parameters. The reason is that `F_e(Φ ∘ A) = F_e(A ∘ Φ)`. In particular preparing `|0⟩` before a
strongly damped period does not help: the fidelity is then `1/4`, which is at most `F_e(Φ)`.

**Scope.** The theorems concern channels composed before or after `Φ_t`, each trace preserving.
* Decoherence during a driven gate is not such a composition unless the evolution can be moved past
  the noise; if it cannot, reading `Φ_t` as the noise of the gate stays a modelling assumption.
  For two periods `Φ_{t'} ∘ C ∘ Φ_t` the theorems give the ceiling of each period separately, not
  the ceiling for the time `t + t'`.
* `T₂` is the pure dephasing time, as in `CoherenceFidelity`, not the total transverse time.
* Post-selected data are not covered: post-selection is not trace preserving.
* The fidelity is that of the whole register of decohering qubits. Encoding a smaller logical system
  into the register, or using an extra system that does not decohere, is not covered; error
  correction can raise a logical fidelity above the single-qubit value.

The optimal-recovery program and its dual are standard; no priority is claimed.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker

variable {a b : ℕ}

/-! ## The certificate -/

/-- The output certificate `diag(1 + sλ, s² + sλ)` of the coherence channel, with `s = √(1 − γ)`
and `λ = 1 − 2p`. -/
noncomputable def coherenceCertificate (γ p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((1 + Real.sqrt (1 - γ) * (1 - 2 * p) : ℝ) : ℂ),
    (((1 - γ) + Real.sqrt (1 - γ) * (1 - 2 * p) : ℝ) : ℂ)]

/-- **The coherence channel is dominated by its certificate:** `J(Φ) ≤ 1 ⊗ σ`. -/
theorem coherenceCertificate_sub_choi_posSemidef {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ coherenceCertificate γ p
      - choiMatrix (krausMap (coherenceKraus γ p))).PosSemidef := by
  set s := Real.sqrt (1 - γ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : ((s : ℝ) : ℂ) * s = 1 - γ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  have hg : ((Real.sqrt γ : ℝ) : ℂ) * Real.sqrt γ = γ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ0]
  have hq : ((Real.sqrt (1 - p) : ℝ) : ℂ) * Real.sqrt (1 - p) = 1 - p := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  have hpp : ((Real.sqrt p : ℝ) : ℂ) * Real.sqrt p = p := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have hsl : 0 ≤ s * (1 - 2 * p) := mul_nonneg hs0 (by linarith)
  have hdiag : 0 ≤ (1 - γ) + s * (1 - 2 * p) := by linarith
  let w : Fin 2 × Fin 2 → ℂ := fun q => if q = (0, 0) then 1 else if q = (1, 1) then -1 else 0
  let D : Fin 2 × Fin 2 → ℂ := fun q =>
    if q = (0, 1) ∨ q = (1, 0) then (((1 - γ) + s * (1 - 2 * p) : ℝ) : ℂ) else 0
  have hD : (Matrix.diagonal D).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun q => ?_
    simp only [D, Pi.zero_apply]
    split_ifs
    exacts [Complex.zero_le_real.mpr hdiag, le_rfl]
  have hW : ((s * (1 - 2 * p)) • vecMulVec w (star w)).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star w).smul hsl
  -- the two dephasing operators are diagonal
  let c : Fin 2 → ℂ := ![(Real.sqrt p : ℂ), -(Real.sqrt p : ℂ)]
  have hD0 : dephasingKraus p 0 = Matrix.diagonal fun _ => (Real.sqrt (1 - p) : ℂ) := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [dephasingKraus]
  have hD1 : dephasingKraus p 1 = Matrix.diagonal c := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [dephasingKraus, pauliZ, c]
  -- dephasing multiplies the entries between different input states by `1 - 2p`
  have hc : ∀ x y : Fin 2, (Real.sqrt (1 - p) : ℂ) * (starRingEnd ℂ) (Real.sqrt (1 - p) : ℂ)
      + c x * (starRingEnd ℂ) (c y) = if x = y then 1 else 1 - 2 * (p : ℂ) := by
    have h0 : c 0 = (Real.sqrt p : ℂ) := rfl
    have h1 : c 1 = -(Real.sqrt p : ℂ) := rfl
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
      simp only [h0, h1, map_neg, Complex.conj_ofReal, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
      first
        | linear_combination hq + hpp
        | linear_combination hq - hpp
  have hdeph (A : Matrix (Fin 2) (Fin 2) ℂ) (x x' y y' : Fin 2) :
      ∑ j, (A * dephasingKraus p j) x' x * (starRingEnd ℂ) ((A * dephasingKraus p j) y' y)
        = A x' x * (starRingEnd ℂ) (A y' y) * if x = y then 1 else 1 - 2 * (p : ℂ) := by
    rw [Fin.sum_univ_two, hD0, hD1]
    simp only [Matrix.mul_diagonal, map_mul]
    linear_combination (A x' x * (starRingEnd ℂ) (A y' y)) * hc x y
  convert hD.add hW using 1
  ext ⟨x, x'⟩ ⟨y, y'⟩
  rw [Matrix.sub_apply, choiMatrix_krausMap_apply]
  simp only [coherenceKraus, composeKraus]
  rw [finProdFinEquiv.symm.sum_comp (fun q : Fin 2 × Fin 2 =>
    (ampDampKraus γ q.1 * dephasingKraus p q.2) x' x
      * (starRingEnd ℂ) ((ampDampKraus γ q.1 * dephasingKraus p q.2) y' y)),
    Fintype.sum_prod_type]
  simp only [hdeph, Fin.sum_univ_two]
  have hr : 1 + (s : ℂ) * (1 - 2 * (p : ℂ)) - γ = 1 - γ + (s : ℂ) * (1 - 2 * (p : ℂ)) := by ring
  fin_cases x <;> fin_cases x' <;> fin_cases y <;> fin_cases y' <;>
    simp [ampDampKraus, coherenceCertificate, D, w, Matrix.vecMulVec_apply, Complex.conj_ofReal,
      hss, hg, hr, ← hs]

/-- The trace of the certificate gives the entanglement fidelity of the channel itself, so the
ceiling is attained without any recovery. -/
theorem trace_coherenceCertificate {γ p : ℝ} (hγ1 : γ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (coherenceCertificate γ p).trace.re / ((2 : ℕ) : ℝ) ^ 2
      = entanglementFidelity (coherenceKraus γ p) := by
  have hss : Real.sqrt (1 - γ) * Real.sqrt (1 - γ) = 1 - γ := Real.mul_self_sqrt (by linarith)
  have htr : (coherenceCertificate γ p).trace.re
      = (1 + Real.sqrt (1 - γ) * (1 - 2 * p)) + ((1 - γ) + Real.sqrt (1 - γ) * (1 - 2 * p)) := by
    rw [coherenceCertificate, Matrix.trace_diagonal, Fin.sum_univ_two, Complex.add_re]
    exact congrArg₂ (· + ·) (Complex.ofReal_re _) (Complex.ofReal_re _)
  rw [entanglementFidelity_coherenceKraus hp0 hp1, htr]
  push_cast
  linear_combination -(1 / 4 : ℝ) * hss

/-! ## The ceiling in the parameters `γ`, `p` -/

/-- **Coherence ceiling.** For `0 ≤ γ ≤ 1` and `0 ≤ p ≤ 1/2`, no channels `A` before and `B` after
the coherence channel raise its entanglement fidelity. The endpoint `p = 0` is pure relaxation
(total transverse time `2T₁`). -/
theorem entanglementFidelity_coherenceKraus_sandwich_le {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) {A : Fin a → Matrix (Fin 2) (Fin 2) ℂ} (hA : IsKrausChannel A)
    {B : Fin b → Matrix (Fin 2) (Fin 2) ℂ} (hB : IsKrausChannel B) :
    entanglementFidelity (composeKraus B (composeKraus (coherenceKraus γ p) A))
      ≤ entanglementFidelity (coherenceKraus γ p) := by
  rw [← trace_coherenceCertificate hγ1 hp0 (by linarith)]
  exact entanglementFidelity_sandwich_le
    (coherenceCertificate_sub_choi_posSemidef hγ0 hγ1 hp0 hp) hA hB

/-- **The range `p ≤ 1/2` is sharp.** If `1/2 < p ≤ 1` and `γ < 1`, then a phase flip after the
coherence channel gives a strictly larger entanglement fidelity: the flip is then the more likely
error and undoing it helps. -/
theorem entanglementFidelity_coherenceKraus_lt_phaseFlip {γ p : ℝ} (hγ1 : γ < 1)
    (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    entanglementFidelity (coherenceKraus γ p)
      < entanglementFidelity (composeKraus (unitaryKraus pauliZ) (coherenceKraus γ p)) := by
  have hs : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr (by linarith)
  have e1 : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt (by linarith)
  have e2 : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by linarith)
  have h : entanglementFidelity (composeKraus (unitaryKraus pauliZ) (coherenceKraus γ p))
      = ((1 - p) * (1 - Real.sqrt (1 - γ)) ^ 2 + p * (1 + Real.sqrt (1 - γ)) ^ 2) / 4 := by
    rw [entanglementFidelity_composeKraus, Fin.sum_univ_one]
    simp only [coherenceKraus, composeKraus, unitaryKraus]
    rw [finProdFinEquiv.symm.sum_comp (fun q : Fin 2 × Fin 2 =>
        Complex.normSq (pauliZ * (ampDampKraus γ q.1 * dephasingKraus p q.2)).trace),
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    have h00 : (pauliZ * (ampDampKraus γ 0 * dephasingKraus p 0)).trace
        = ((Real.sqrt (1 - p) * (1 - Real.sqrt (1 - γ)) : ℝ) : ℂ) := by
      simp [Matrix.trace_fin_two, ampDampKraus, dephasingKraus, pauliZ]
      ring
    have h01 : (pauliZ * (ampDampKraus γ 0 * dephasingKraus p 1)).trace
        = ((Real.sqrt p * (1 + Real.sqrt (1 - γ)) : ℝ) : ℂ) := by
      simp [Matrix.trace_fin_two, ampDampKraus, dephasingKraus, pauliZ]
      ring
    have h10 : (pauliZ * (ampDampKraus γ 1 * dephasingKraus p 0)).trace = 0 := by
      simp [Matrix.trace_fin_two, ampDampKraus, dephasingKraus, pauliZ]
    have h11 : (pauliZ * (ampDampKraus γ 1 * dephasingKraus p 1)).trace = 0 := by
      simp [Matrix.trace_fin_two, ampDampKraus, dephasingKraus, pauliZ]
    rw [h00, h01, h10, h11]
    simp only [map_zero, Complex.normSq_ofReal]
    push_cast
    linear_combination ((1 - Real.sqrt (1 - γ)) ^ 2 / 4) * e1
      + ((1 + Real.sqrt (1 - γ)) ^ 2 / 4) * e2
  rw [h, entanglementFidelity_coherenceKraus (by linarith) hp1]
  nlinarith [mul_pos hs (sub_pos.mpr hp)]

/-! ## The ceiling in time parameters -/

/-- In time parameters the dephasing weight is at most `1/2`: `1 − 2p = e^{−t/T₂} > 0`. -/
theorem cohP_le_half (t T2 : ℝ) : cohP t T2 ≤ 1 / 2 := by
  have := (Real.exp_pos (-t / T2)).le
  unfold cohP
  linarith

/-- The output certificate for the coherence channel at duration `t`. -/
theorem coherenceChannel_certificate {t T1 T2 : ℝ} (ht : 0 ≤ t) (hT1 : 0 < T1) (hT2 : 0 < T2) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ coherenceCertificate (cohGamma t T1) (cohP t T2)
      - choiMatrix (krausMap (coherenceChannel t T1 T2))).PosSemidef :=
  coherenceCertificate_sub_choi_posSemidef (cohGamma_nonneg ht hT1) cohGamma_le_one
    (cohP_nonneg ht hT2) (cohP_le_half t T2)

/-- The adjoint of a unitary, as a one-element Kraus family, is a channel. -/
theorem isKrausChannel_unitaryKraus_conjTranspose {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : IsKrausChannel (unitaryKraus Uᴴ) :=
  isKrausChannel_unitaryKraus (Unitary.star_mem hU)

/-- **Coherence ceiling with a target gate.** Let the realised gate be `B ∘ Φ_t ∘ A` with arbitrary
channels `A`, `B`. Its entanglement fidelity to any target unitary `U`, that is the entanglement
fidelity of `Uᴴ ∘ B ∘ Φ_t ∘ A`, is at most that of the coherence channel `Φ_t`. -/
theorem entanglementFidelity_coherenceChannel_target_le {t T1 T2 : ℝ} (ht : 0 ≤ t) (hT1 : 0 < T1)
    (hT2 : 0 < T2) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {A : Fin a → Matrix (Fin 2) (Fin 2) ℂ} (hA : IsKrausChannel A)
    {B : Fin b → Matrix (Fin 2) (Fin 2) ℂ} (hB : IsKrausChannel B) :
    entanglementFidelity (composeKraus (unitaryKraus Uᴴ)
        (composeKraus B (composeKraus (coherenceChannel t T1 T2) A)))
      ≤ entanglementFidelity (coherenceChannel t T1 T2) := by
  rw [entanglementFidelity_composeKraus_assoc]
  exact entanglementFidelity_coherenceKraus_sandwich_le (cohGamma_nonneg ht hT1) cohGamma_le_one
    (cohP_nonneg ht hT2) (cohP_le_half t T2) hA
    (isKrausChannel_composeKraus (isKrausChannel_unitaryKraus_conjTranspose hU) hB)

/-- **Average gate fidelity ceiling with a target gate.** The average gate fidelity of
`B ∘ Φ_t ∘ A` to any target unitary `U` is at most the coherence-limited value
`½ + ⅙ e^{−t/T₁} + ⅓ e^{−t/(2T₁) − t/T₂}` of `avgGateFidelity_coherenceChannel`. -/
theorem avgGateFidelity_coherenceChannel_target_le {t T1 T2 : ℝ} (ht : 0 ≤ t) (hT1 : 0 < T1)
    (hT2 : 0 < T2) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {A : Fin a → Matrix (Fin 2) (Fin 2) ℂ} (hA : IsKrausChannel A)
    {B : Fin b → Matrix (Fin 2) (Fin 2) ℂ} (hB : IsKrausChannel B) :
    avgGateFidelity (composeKraus (unitaryKraus Uᴴ)
        (composeKraus B (composeKraus (coherenceChannel t T1 T2) A)))
      ≤ 1 / 2 + (1 / 6) * Real.exp (-t / T1) + (1 / 3) * Real.exp (-t / (2 * T1) - t / T2) := by
  have hΦ := isKrausChannel_coherenceChannel ht hT1 hT2
  rw [← avgGateFidelity_coherenceChannel ht hT1 hT2, avgGateFidelity_eq _ hΦ,
    avgGateFidelity_eq _ (isKrausChannel_composeKraus
      (isKrausChannel_unitaryKraus_conjTranspose hU)
      (isKrausChannel_composeKraus hB (isKrausChannel_composeKraus hΦ hA)))]
  have h := entanglementFidelity_coherenceChannel_target_le ht hT1 hT2 hU hA hB
  gcongr

/-- Channels applied only after the decoherence: `F_e(R ∘ Φ_t) ≤ F_e(Φ_t)`. -/
theorem entanglementFidelity_coherenceChannel_after_le {t T1 T2 : ℝ} (ht : 0 ≤ t) (hT1 : 0 < T1)
    (hT2 : 0 < T2) {R : Fin b → Matrix (Fin 2) (Fin 2) ℂ} (hR : IsKrausChannel R) :
    entanglementFidelity (composeKraus R (coherenceChannel t T1 T2))
      ≤ entanglementFidelity (coherenceChannel t T1 T2) := by
  refine (entanglementFidelity_recovery_le
    (coherenceChannel_certificate ht hT1 hT2) hR).trans_eq ?_
  exact trace_coherenceCertificate cohGamma_le_one (cohP_nonneg ht hT2) cohP_le_one

/-- Channels applied only before the decoherence: `F_e(Φ_t ∘ R) ≤ F_e(Φ_t)`, with no restriction on
the strength of the relaxation, because `F_e(Φ_t ∘ R) = F_e(R ∘ Φ_t)`. -/
theorem entanglementFidelity_coherenceChannel_before_le {t T1 T2 : ℝ} (ht : 0 ≤ t) (hT1 : 0 < T1)
    (hT2 : 0 < T2) {R : Fin b → Matrix (Fin 2) (Fin 2) ℂ} (hR : IsKrausChannel R) :
    entanglementFidelity (composeKraus (coherenceChannel t T1 T2) R)
      ≤ entanglementFidelity (coherenceChannel t T1 T2) := by
  rw [entanglementFidelity_composeKraus_comm]
  exact entanglementFidelity_coherenceChannel_after_le ht hT1 hT2 hR

/-- **The coherence-limited value is the exact optimum:** over all channels `A` before and `B` after
the decoherence, the largest entanglement fidelity is `¼(1 + e^{−t/T₁} + 2 e^{−t/(2T₁) − t/T₂})`,
attained with `A` and `B` the identity. -/
theorem isGreatest_entanglementFidelity_coherenceChannel {t T1 T2 : ℝ} (ht : 0 ≤ t)
    (hT1 : 0 < T1) (hT2 : 0 < T2) :
    IsGreatest {f : ℝ | ∃ (a b : ℕ) (A : Fin a → Matrix (Fin 2) (Fin 2) ℂ)
        (B : Fin b → Matrix (Fin 2) (Fin 2) ℂ), IsKrausChannel A ∧ IsKrausChannel B ∧
        f = entanglementFidelity (composeKraus B (composeKraus (coherenceChannel t T1 T2) A))}
      ((1 + Real.exp (-t / T1) + 2 * Real.exp (-t / (2 * T1) - t / T2)) / 4) := by
  rw [← entanglementFidelity_coherenceChannel ht hT2]
  refine ⟨⟨1, 1, unitaryKraus 1, unitaryKraus 1, isKrausChannel_unitaryKraus (one_mem _),
    isKrausChannel_unitaryKraus (one_mem _), ?_⟩, ?_⟩
  · rw [entanglementFidelity_one_composeKraus, entanglementFidelity_composeKraus_comm,
      entanglementFidelity_one_composeKraus]
  · rintro f ⟨a, b, A, B, hA, hB, rfl⟩
    exact entanglementFidelity_coherenceKraus_sandwich_le (cohGamma_nonneg ht hT1)
      cohGamma_le_one (cohP_nonneg ht hT2) (cohP_le_half t T2) hA hB

/-- An exact optimum of the entanglement fidelity over channels before and after a channel `K` gives
the exact optimum of the average gate fidelity, because the latter is strictly increasing in the
former. -/
theorem isGreatest_avgGateFidelity_of_entanglementFidelity {d m : ℕ} [NeZero d]
    {K : Fin m → Matrix (Fin d) (Fin d) ℂ} (hK : IsKrausChannel K) {F : ℝ}
    (h : IsGreatest {f : ℝ | ∃ (a b : ℕ) (A : Fin a → Matrix (Fin d) (Fin d) ℂ)
        (B : Fin b → Matrix (Fin d) (Fin d) ℂ), IsKrausChannel A ∧ IsKrausChannel B ∧
        f = entanglementFidelity (composeKraus B (composeKraus K A))} F) :
    IsGreatest {f : ℝ | ∃ (a b : ℕ) (A : Fin a → Matrix (Fin d) (Fin d) ℂ)
        (B : Fin b → Matrix (Fin d) (Fin d) ℂ), IsKrausChannel A ∧ IsKrausChannel B ∧
        f = avgGateFidelity (composeKraus B (composeKraus K A))}
      (((d : ℝ) * F + 1) / ((d : ℝ) + 1)) := by
  obtain ⟨⟨a, b, A, B, hA, hB, rfl⟩, hmax⟩ := h
  refine ⟨⟨a, b, A, B, hA, hB, ?_⟩, ?_⟩
  · exact (avgGateFidelity_eq _
      (isKrausChannel_composeKraus hB (isKrausChannel_composeKraus hK hA))).symm
  · rintro f ⟨a', b', A', B', hA', hB', rfl⟩
    rw [avgGateFidelity_eq _
      (isKrausChannel_composeKraus hB' (isKrausChannel_composeKraus hK hA'))]
    have h' := hmax ⟨a', b', A', B', hA', hB', rfl⟩
    gcongr

/-- **The coherence-limited average gate fidelity is the exact optimum** over all channels before
and after the decoherence. -/
theorem isGreatest_avgGateFidelity_coherenceChannel {t T1 T2 : ℝ} (ht : 0 ≤ t)
    (hT1 : 0 < T1) (hT2 : 0 < T2) :
    IsGreatest {f : ℝ | ∃ (a b : ℕ) (A : Fin a → Matrix (Fin 2) (Fin 2) ℂ)
        (B : Fin b → Matrix (Fin 2) (Fin 2) ℂ), IsKrausChannel A ∧ IsKrausChannel B ∧
        f = avgGateFidelity (composeKraus B (composeKraus (coherenceChannel t T1 T2) A))}
      (1 / 2 + (1 / 6) * Real.exp (-t / T1) + (1 / 3) * Real.exp (-t / (2 * T1) - t / T2)) := by
  have h := isGreatest_avgGateFidelity_of_entanglementFidelity
    (isKrausChannel_coherenceChannel ht hT1 hT2)
    (isGreatest_entanglementFidelity_coherenceChannel ht hT1 hT2)
  convert h using 1
  push_cast
  ring

/-! ## Independently decohering qubits -/

variable {N : ℕ}

/-- Independent decoherence of `N` qubits, qubit `q` with duration `t q`, relaxation time `T1 q`
and pure dephasing time `T2 q`. -/
noncomputable def independentCoherence (t T1 T2 : Fin N → ℝ) :
    Fin (Fintype.card (Fin N → Fin (2 * 2))) → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  independentKraus fun q => coherenceChannel (t q) (T1 q) (T2 q)

/-- Independent decoherence is a channel on the `N`-qubit register. -/
theorem isKrausChannel_independentCoherence {t T1 T2 : Fin N → ℝ} (ht : ∀ q, 0 ≤ t q)
    (hT1 : ∀ q, 0 < T1 q) (hT2 : ∀ q, 0 < T2 q) :
    IsKrausChannel (independentCoherence t T1 T2) :=
  isKrausChannel_independentKraus fun q =>
    isKrausChannel_coherenceChannel (ht q) (hT1 q) (hT2 q)

/-- The entanglement fidelity of independent decoherence is the product of the single-qubit
values. -/
theorem entanglementFidelity_independentCoherence {t T1 T2 : Fin N → ℝ} (ht : ∀ q, 0 ≤ t q)
    (hT2 : ∀ q, 0 < T2 q) :
    entanglementFidelity (independentCoherence t T1 T2)
      = ∏ q, (1 + Real.exp (-t q / T1 q)
          + 2 * Real.exp (-t q / (2 * T1 q) - t q / T2 q)) / 4 := by
  rw [independentCoherence, entanglementFidelity_independentKraus]
  exact Finset.prod_congr rfl fun q _ => entanglementFidelity_coherenceChannel (ht q) (hT2 q)

/-- **Ceiling for `N` independently decohering qubits.** For any channels `A`, `B` on the whole
register, which may entangle the qubits, and any `N`-qubit target unitary `U`, the entanglement
fidelity of `B ∘ (⨂ Φ_q) ∘ A` to `U` is at most the product of the single-qubit values. -/
theorem entanglementFidelity_independentCoherence_target_le {t T1 T2 : Fin N → ℝ}
    (ht : ∀ q, 0 ≤ t q) (hT1 : ∀ q, 0 < T1 q) (hT2 : ∀ q, 0 < T2 q)
    {U : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ N)) ℂ)
    {A : Fin a → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hA : IsKrausChannel A)
    {B : Fin b → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hB : IsKrausChannel B) :
    entanglementFidelity (composeKraus (unitaryKraus Uᴴ)
        (composeKraus B (composeKraus (independentCoherence t T1 T2) A)))
      ≤ ∏ q, (1 + Real.exp (-t q / T1 q)
          + 2 * Real.exp (-t q / (2 * T1 q) - t q / T2 q)) / 4 := by
  rw [entanglementFidelity_composeKraus_assoc]
  refine (entanglementFidelity_independent_sandwich_le
    (fun q => coherenceChannel_certificate (ht q) (hT1 q) (hT2 q)) hA
    (isKrausChannel_composeKraus (isKrausChannel_unitaryKraus_conjTranspose hU) hB)).trans_eq ?_
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← entanglementFidelity_coherenceChannel (ht q) (hT2 q)]
  exact trace_coherenceCertificate cohGamma_le_one (cohP_nonneg (ht q) (hT2 q)) cohP_le_one

/-- **Average gate fidelity ceiling for `N` qubits**, with `d = 2ᴺ`: for any target unitary and any
joint channels before and after the decoherence, `F_avg ≤ (d ∏ F_e,q + 1) / (d + 1)`. -/
theorem avgGateFidelity_independentCoherence_target_le {t T1 T2 : Fin N → ℝ}
    (ht : ∀ q, 0 ≤ t q) (hT1 : ∀ q, 0 < T1 q) (hT2 : ∀ q, 0 < T2 q)
    {U : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ N)) ℂ)
    {A : Fin a → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hA : IsKrausChannel A)
    {B : Fin b → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hB : IsKrausChannel B) :
    avgGateFidelity (composeKraus (unitaryKraus Uᴴ)
        (composeKraus B (composeKraus (independentCoherence t T1 T2) A)))
      ≤ ((2 : ℝ) ^ N * ∏ q, (1 + Real.exp (-t q / T1 q)
          + 2 * Real.exp (-t q / (2 * T1 q) - t q / T2 q)) / 4 + 1) / ((2 : ℝ) ^ N + 1) := by
  rw [avgGateFidelity_eq _ (isKrausChannel_composeKraus
    (isKrausChannel_unitaryKraus_conjTranspose hU) (isKrausChannel_composeKraus hB
      (isKrausChannel_composeKraus (isKrausChannel_independentCoherence ht hT1 hT2) hA)))]
  have h := entanglementFidelity_independentCoherence_target_le ht hT1 hT2 hU hA hB
  push_cast
  gcongr

/-- **The `N`-qubit value is the exact optimum** over all pairs of joint channels before and after
independent decoherence. In particular joint channels, entangling ones included, do not raise the
fidelity of the full `N`-qubit register. -/
theorem isGreatest_entanglementFidelity_independentCoherence {t T1 T2 : Fin N → ℝ}
    (ht : ∀ q, 0 ≤ t q) (hT1 : ∀ q, 0 < T1 q) (hT2 : ∀ q, 0 < T2 q) :
    IsGreatest {f : ℝ | ∃ (a b : ℕ) (A : Fin a → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)
        (B : Fin b → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ), IsKrausChannel A ∧ IsKrausChannel B ∧
        f = entanglementFidelity
          (composeKraus B (composeKraus (independentCoherence t T1 T2) A))}
      (∏ q, (1 + Real.exp (-t q / T1 q)
        + 2 * Real.exp (-t q / (2 * T1 q) - t q / T2 q)) / 4) := by
  refine ⟨⟨1, 1, unitaryKraus 1, unitaryKraus 1, isKrausChannel_unitaryKraus (one_mem _),
    isKrausChannel_unitaryKraus (one_mem _), ?_⟩, ?_⟩
  · rw [entanglementFidelity_one_composeKraus, entanglementFidelity_composeKraus_comm,
      entanglementFidelity_one_composeKraus, entanglementFidelity_independentCoherence ht hT2]
  · rintro f ⟨a, b, A, B, hA, hB, rfl⟩
    have h := entanglementFidelity_independentCoherence_target_le ht hT1 hT2
      (one_mem (Matrix.unitaryGroup (Fin (2 ^ N)) ℂ)) hA hB
    rwa [Matrix.conjTranspose_one, entanglementFidelity_one_composeKraus] at h

/-- The average gate fidelity of independent decoherence, with `d = 2ᴺ`, is
`(d ∏ F_e,q + 1) / (d + 1)`. -/
theorem avgGateFidelity_independentCoherence {t T1 T2 : Fin N → ℝ} (ht : ∀ q, 0 ≤ t q)
    (hT1 : ∀ q, 0 < T1 q) (hT2 : ∀ q, 0 < T2 q) :
    avgGateFidelity (independentCoherence t T1 T2)
      = ((2 : ℝ) ^ N * ∏ q, (1 + Real.exp (-t q / T1 q)
          + 2 * Real.exp (-t q / (2 * T1 q) - t q / T2 q)) / 4 + 1) / ((2 : ℝ) ^ N + 1) := by
  rw [avgGateFidelity_eq _ (isKrausChannel_independentCoherence ht hT1 hT2),
    entanglementFidelity_independentCoherence ht hT2]
  push_cast
  rfl

/-- **The `N`-qubit average gate fidelity is the exact optimum** over all pairs of joint channels
before and after independent decoherence. It is the fidelity of the full register. -/
theorem isGreatest_avgGateFidelity_independentCoherence {t T1 T2 : Fin N → ℝ}
    (ht : ∀ q, 0 ≤ t q) (hT1 : ∀ q, 0 < T1 q) (hT2 : ∀ q, 0 < T2 q) :
    IsGreatest {f : ℝ | ∃ (a b : ℕ) (A : Fin a → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)
        (B : Fin b → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ), IsKrausChannel A ∧ IsKrausChannel B ∧
        f = avgGateFidelity (composeKraus B (composeKraus (independentCoherence t T1 T2) A))}
      (((2 : ℝ) ^ N * ∏ q, (1 + Real.exp (-t q / T1 q)
        + 2 * Real.exp (-t q / (2 * T1 q) - t q / T2 q)) / 4 + 1) / ((2 : ℝ) ^ N + 1)) := by
  have h := isGreatest_avgGateFidelity_of_entanglementFidelity
    (isKrausChannel_independentCoherence ht hT1 hT2)
    (isGreatest_entanglementFidelity_independentCoherence ht hT1 hT2)
  push_cast at h
  exact h

end SKEFTHawking.QuantumNetwork
