import SKEFTHawking.QuantumNetwork.DiamondRectangular
import SKEFTHawking.QuantumNetwork.UnitaryDiamondExact
import SKEFTHawking.FKLW.RossSelinger.KMMOperational

/-!
# Error of a compiled z-rotation whose ancillas are discarded

A compiled rotation that uses ancillas is a unitary on system and ancillas. This file computes the
distance between the target rotation and the channel obtained by preparing the ancillas in `|00⟩`,
applying the word, and discarding (or resetting) the ancillas. All distances are `rectDiamondDist`,
the stabilized distance in the normalization `½‖·‖_◇`, which is at most `1` between channels.

* `rectDiamondDist_phaseDampKraus` : for `Φ_z`, which keeps the populations of a qubit and
  multiplies the coherence `ρ₁₀` by `z`, the distance between `Φ_z` and `Φ_w` is `|z - w|/2`, for
  `z, w` in the closed unit disc.
  `rectDiamondDist_phaseDampKraus_phaseGate` is the case of a unitary second channel.
* `stabOut_compiledKraus_eq_phaseDampKraus` : if a three-qubit word fixes `|0,00⟩` and maps
  `|1,00⟩` to `|1⟩ ⊗ |v⟩`, then discarding the ancillas leaves exactly `Φ_{v₀₀}`.
* `exists_word_rectDiamondDist_le` : there is a word (the proof uses that of
  `Gate3.kmm_z_rotation_word`) for which the distance is
  `|v₀₀ - e^{iφ}|/2`, at most `1/(√2 2ᵏ)`, at length at most `16800 k + 270`.
  `exists_word_rectDiamondDist_le_eps` is the same in terms of the target error `ε`.
* `rectDiamondDist_discardKraus_le` : for any isometry into system and ancilla with block `A` on
  ancilla `0` and leakage `L` on the other ancilla states, the distance after discarding from a
  unitary `U` is at most `‖A - U‖ + ‖L‖²/2`.

Scope. The statements are for a compiler that discards or resets its ancillas after each rotation.
Applying a word means applying its matrix.
If the ancillas must come back clean, the relevant statement is the coherent one,
`Gate3.kmm_z_rotation_operational`, which bounds the squared vector error by order `2⁻ᵏ`, hence the
error by order `2^(-k/2)`. That is a separate existence statement about its own word, and it is not
connected to the statements here. The results are for one rotation, not for a circuit.
That an incoherent error enters quadratically in the leakage amplitude is well known.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker

/-! ## Diagonal Kraus operators act entrywise -/

/-- A family of diagonal Kraus operators multiplies each system block of the input by a number. -/
theorem stabOut_diagonal {n m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (d : Fin m → Fin n → ℂ) (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) (p q : Fin n × α) :
    stabOut (fun j => Matrix.diagonal (d j)) ρ p q
      = (∑ j, d j p.1 * star (d j q.1)) * ρ p q := by
  unfold stabOut
  rw [Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Matrix.diagonal (d j) ⊗ₖ (1 : Matrix α α ℂ)
      = Matrix.diagonal fun r : Fin n × α => d j r.1 := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp
  rw [h, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Pi.star_apply]
  ring

/-! ## The phase-damping channel -/

/-- The factors by which `Φ_z` multiplies the entries of a qubit density matrix: `1` on the
populations, `z` on `ρ₁₀`, and its conjugate on `ρ₀₁`. -/
def coherenceMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, star z; z, 1]

/-- Kraus operators `diag(1, z)` and `diag(0, √(1 - |z|²))` of the channel `Φ_z`. For `|z| ≤ 1`
it is trace preserving (`isKrausChannel_phaseDampKraus`) and keeps the populations while
multiplying `ρ₁₀` by `z` (`stabOut_phaseDampKraus`). -/
noncomputable def phaseDampKraus (z : ℂ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun j => Matrix.diagonal
    ((![![1, z], ![0, (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ)]] : Fin 2 → Fin 2 → ℂ) j)

private theorem mul_star_add_sqrt {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z * star z + (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ) * star (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ) = 1 := by
  have h0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [Complex.star_def, Complex.mul_conj, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Real.mul_self_sqrt h0, Complex.normSq_eq_norm_sq, ← Complex.ofReal_add]
  norm_num

/-- `Φ_z` is a channel for `|z| ≤ 1`. -/
theorem isKrausChannel_phaseDampKraus {z : ℂ} (hz : ‖z‖ ≤ 1) :
    IsKrausChannel (phaseDampKraus z) := by
  have h := mul_star_add_sqrt hz
  unfold IsKrausChannel phaseDampKraus
  rw [Fin.sum_univ_two]
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · simp
  · simpa [mul_comm] using h

/-- **Action of `Φ_z`**, with any ancilla: populations are kept, `ρ₁₀` is multiplied by `z` and
`ρ₀₁` by its conjugate. -/
theorem stabOut_phaseDampKraus {α : Type*} [Fintype α] [DecidableEq α] {z : ℂ} (hz : ‖z‖ ≤ 1)
    (ρ : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) (p q : Fin 2 × α) :
    stabOut (phaseDampKraus z) ρ p q = coherenceMatrix z p.1 q.1 * ρ p q := by
  have h := mul_star_add_sqrt hz
  unfold phaseDampKraus
  rw [stabOut_diagonal, Fin.sum_univ_two]
  congr 1
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  fin_cases i <;> fin_cases j
  · simp [coherenceMatrix]
  · simp [coherenceMatrix]
  · simp [coherenceMatrix]
  · simpa [coherenceMatrix] using h

/-- The phase gate `diag(1, u)` with `|u| = 1` multiplies `ρ₁₀` by `u`. -/
theorem stabOut_unitaryKraus_phaseGate {α : Type*} [Fintype α] [DecidableEq α] {u : ℂ}
    (hu : ‖u‖ = 1) (ρ : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) (p q : Fin 2 × α) :
    stabOut (unitaryKraus (phaseGate u)) ρ p q = coherenceMatrix u p.1 q.1 * ρ p q := by
  have h : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have h' : unitaryKraus (phaseGate u) = fun _ : Fin 1 => Matrix.diagonal ![1, u] := rfl
  rw [h', stabOut_diagonal, Fin.sum_univ_one]
  congr 1
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  fin_cases i <;> fin_cases j
  · simp [coherenceMatrix]
  · simp [coherenceMatrix]
  · simp [coherenceMatrix]
  · simpa [coherenceMatrix] using h

/-- Two maps that act by coherence factors `z` and `w` are at stabilized distance `|z - w|/2`.
Their difference is `|z - w|/2` times the difference of two phase gates with opposite phases, and
those two gates are perfectly distinguishable. -/
private theorem rectDiamondDist_of_coherence {m₁ m₂ : ℕ}
    {K₁ : Fin m₁ → Matrix (Fin 2) (Fin 2) ℂ} {K₂ : Fin m₂ → Matrix (Fin 2) (Fin 2) ℂ} {z w : ℂ}
    (h₁ : ∀ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) p q,
      stabOut K₁ ρ p q = coherenceMatrix z p.1 q.1 * ρ p q)
    (h₂ : ∀ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) p q,
      stabOut K₂ ρ p q = coherenceMatrix w p.1 q.1 * ρ p q) :
    rectDiamondDist K₁ K₂ = ‖z - w‖ / 2 := by
  obtain ⟨e, he, hc⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ z - w = (‖z - w‖ : ℂ) * e := by
    by_cases h : z - w = 0
    · exact ⟨1, norm_one, by simp [h]⟩
    · have hn : (‖z - w‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr h).ne'
      refine ⟨(z - w) / (‖z - w‖ : ℂ), ?_, by field_simp⟩
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]
  have hne : ‖-e‖ = 1 := by rw [norm_neg, he]
  set c : ℝ := ‖z - w‖ with hcdef
  have hc0 : 0 ≤ c / 2 := by positivity
  have hstar : star z - star w = (c : ℂ) * star e := by
    rw [← star_sub, hc, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hdiff : ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      traceDist (stabOut K₁ ρ) (stabOut K₂ ρ)
        = c / 2 * traceDist (stabOut (unitaryKraus (phaseGate e)) ρ)
            (stabOut (unitaryKraus (phaseGate (-e))) ρ) := by
    intro ρ
    have hm : stabOut K₁ ρ - stabOut K₂ ρ
        = ((c / 2 : ℝ) : ℂ) • (stabOut (unitaryKraus (phaseGate e)) ρ
            - stabOut (unitaryKraus (phaseGate (-e))) ρ) := by
      ext p q
      rw [Matrix.sub_apply, h₁, h₂, Matrix.smul_apply, Matrix.sub_apply,
        stabOut_unitaryKraus_phaseGate he, stabOut_unitaryKraus_phaseGate hne, smul_eq_mul]
      obtain ⟨i, x⟩ := p
      obtain ⟨j, y⟩ := q
      push_cast
      fin_cases i <;> fin_cases j
      · simp [coherenceMatrix]
      · simp only [coherenceMatrix, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_neg]
        linear_combination ρ (0, x) (1, y) * hstar
      · simp only [coherenceMatrix, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination ρ (1, x) (0, y) * hc
      · simp [coherenceMatrix]
    unfold traceDist
    rw [hm, traceNorm_smul_nonneg hc0]
    ring
  have hU := phaseGate_mem_unitaryGroup he
  have hV := phaseGate_mem_unitaryGroup hne
  have hU' : (phaseGate e)ᴴ * phaseGate e = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hV' : (phaseGate (-e))ᴴ * phaseGate (-e) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  apply le_antisymm
  · refine Real.sSup_le ?_ hc0
    rintro d ⟨ρ, hρ, rfl⟩
    rw [hdiff]
    refine mul_le_of_le_one_right hc0 ?_
    have hcU := isKrausChannel_unitaryKraus hU
    have hcV := isKrausChannel_unitaryKraus hV
    exact (le_diamondDist hcU hcV hρ).trans (diamondDist_le_one hcU hcV)
  · have hσ : IsDensityOperator (Matrix.diagonal fun i => ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i : ℂ)) :=
      isDensityOperator_diagonal (by intro i; fin_cases i <;> simp) (by simp; norm_num)
    obtain ⟨ρ, hρ, h⟩ := exists_input_traceDist_unitary_eq hU' hV' hσ
    have hee : (starRingEnd ℂ) e * e = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; simp
    have htr : ((Matrix.diagonal fun i => ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i : ℂ))
        * ((phaseGate (-e))ᴴ * phaseGate e)).trace = 0 := by
      simp [phaseGate, Matrix.diagonal_conjTranspose, Matrix.trace_diagonal, Fin.sum_univ_two, hee]
    rw [htr, norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one] at h
    have hle := le_ancillaDiamondDist K₁ K₂ hρ
    rw [hdiff] at hle
    have hone : traceDist (stabOut (unitaryKraus (phaseGate e)) ρ)
        (stabOut (unitaryKraus (phaseGate (-e))) ρ) = 1 := by
      rw [stabOut_eq_krausMap_tensorKraus, stabOut_eq_krausMap_tensorKraus,
        krausMap_tensorKraus_unitaryKraus, krausMap_tensorKraus_unitaryKraus]
      exact h
    rwa [hone, mul_one] at hle

/-- **Exact distance between two phase-damping channels:** `|z - w|/2` in the normalization
`½‖·‖_◇`, for all `z, w` in the closed unit disc. The channel `dephasingKraus γ` is
`Φ_{1 - 2γ}`, and `diamondDist_dephasing_eq` is the case `w = 1`. -/
theorem rectDiamondDist_phaseDampKraus {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    rectDiamondDist (phaseDampKraus z) (phaseDampKraus w) = ‖z - w‖ / 2 :=
  rectDiamondDist_of_coherence (stabOut_phaseDampKraus hz) (stabOut_phaseDampKraus hw)

/-- **Exact distance between `Φ_z` and the phase gate `diag(1, u)`:** `|z - u|/2`. -/
theorem rectDiamondDist_phaseDampKraus_phaseGate {z u : ℂ} (hz : ‖z‖ ≤ 1) (hu : ‖u‖ = 1) :
    rectDiamondDist (phaseDampKraus z) (unitaryKraus (phaseGate u)) = ‖z - u‖ / 2 :=
  rectDiamondDist_of_coherence (stabOut_phaseDampKraus hz) (stabOut_unitaryKraus_phaseGate hu)

/-! ## Discarding the ancilla of an isometry -/

/-- The Kraus operators of `ρ ↦ Tr_anc (V ρ Vᴴ)`: the blocks of `V` at the ancilla basis
states. -/
def discardKraus {k a n : ℕ} (V : Matrix (Fin k × Fin a) (Fin n) ℂ) :
    Fin a → Matrix (Fin k) (Fin n) ℂ :=
  fun j => Matrix.of fun s t => V (s, j) t

/-- The Kraus sum of `discardKraus V` is the partial trace of `V ρ Vᴴ` over the ancilla. -/
theorem sum_discardKraus {k a n : ℕ} (V : Matrix (Fin k × Fin a) (Fin n) ℂ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    ∑ j, discardKraus V j * ρ * (discardKraus V j)ᴴ = partialTrace (V * ρ * Vᴴ) := by
  ext s t
  simp [discardKraus, partialTrace, Matrix.sum_apply, Matrix.mul_apply]

/-- `Vᴴ V` is the sum of the squares of the blocks of `V`. -/
theorem sum_discardKraus_conjTranspose_mul {k a n : ℕ} (V : Matrix (Fin k × Fin a) (Fin n) ℂ) :
    ∑ j, (discardKraus V j)ᴴ * discardKraus V j = Vᴴ * V := by
  ext s t
  simp only [discardKraus, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The part of `V` outside ancilla state `0`. -/
def leakageBlock {k a n : ℕ} (V : Matrix (Fin k × Fin (a + 1)) (Fin n) ℂ) :
    Matrix (Fin k × Fin a) (Fin n) ℂ :=
  Matrix.of fun p t => V (p.1, p.2.succ) t

/-- The trace of a stabilized output, `tr((∑ⱼ Aⱼᴴ Aⱼ ⊗ 1) ρ)`. -/
theorem trace_stabOut {n k m : ℕ} (A : Fin m → Matrix (Fin k) (Fin n) ℂ)
    (ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    (stabOut A ρ).trace
      = (((∑ j, (A j)ᴴ * A j) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ρ).trace := by
  unfold stabOut
  rw [← sum_kronecker_left, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

open scoped Matrix.Norms.L2Operator in
/-- **Leakage enters quadratically when the ancilla is discarded.** Let `V` be an isometry from
`ℂⁿ` to `ℂⁿ ⊗ anc`, with block `A = discardKraus V 0` on ancilla state `0` and leakage
`L = leakageBlock V` on the others. The channel after discarding the ancilla is
`ρ ↦ A ρ Aᴴ + ∑ⱼ Lⱼ ρ Lⱼᴴ`, and its distance from conjugation by a unitary `U` is at most
`‖A - U‖ + ‖L‖²/2`, in the operator norm and the normalization `½‖·‖_◇`. This is for a compiler
that discards or resets the ancilla; it is not a bound on the coherent error. For a compiled
`z`-rotation the exact value above is smaller by a factor between 2 and 4. -/
theorem rectDiamondDist_discardKraus_le {n a : ℕ} {V : Matrix (Fin n × Fin (a + 1)) (Fin n) ℂ}
    (hV : Vᴴ * V = 1) {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    rectDiamondDist (discardKraus V) (unitaryKraus U)
      ≤ ‖discardKraus V 0 - U‖ + ‖leakageBlock V‖ ^ 2 / 2 := by
  refine Real.sSup_le ?_ (by positivity)
  rintro d ⟨ρ, hρ, rfl⟩
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := hρ.2
    simp [Matrix.trace] at h1
  set A := discardKraus V 0 with hA
  set L := leakageBlock V with hL
  have hsplit : Aᴴ * A + Lᴴ * L = 1 := by
    rw [← hV, ← sum_discardKraus_conjTranspose_mul V, Fin.sum_univ_succ,
      ← sum_discardKraus_conjTranspose_mul L]
    rfl
  have hA1 : ‖A‖ ≤ 1 := by
    have h : ((1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * Aᴴᴴ).PosSemidef := by
      rw [Matrix.conjTranspose_conjTranspose, ← hsplit, add_sub_cancel_left]
      exact Matrix.posSemidef_conjTranspose_mul_self L
    have h' := opNorm_le_one_of_mul_conjTranspose_le_one h
    rwa [← Matrix.star_eq_conjTranspose, norm_star] at h'
  have hout : stabOut (discardKraus V) ρ
      = (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ρ * (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ
        + stabOut (discardKraus L) ρ := by
    unfold stabOut
    rw [Fin.sum_univ_succ]
    rfl
  have hLout : traceNorm (stabOut (discardKraus L) ρ) ≤ ‖L‖ ^ 2 := by
    have hpsd : (stabOut (discardKraus L) ρ).PosSemidef :=
      Matrix.posSemidef_sum _ fun j _ => hρ.1.mul_mul_conjTranspose_same _
    rw [traceNorm_posSemidef hpsd, trace_stabOut, sum_discardKraus_conjTranspose_mul]
    refine (re_trace_mul_le_opNorm_mul_trace hρ.1).trans ?_
    rw [hρ.2, Complex.one_re, mul_one, pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    exact KroneckerOpNorm.l2_opNorm_kronecker_one_le _
  have htele := traceNorm_conj_diff_le
    ((KroneckerOpNorm.l2_opNorm_kronecker_one_le (p := Fin n) A).trans hA1)
    ((KroneckerOpNorm.l2_opNorm_kronecker_one_le (p := Fin n) U).trans
      (l2_opNorm_le_one_of_unitary hU)) ρ
  have hsub : ‖A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)‖
      ≤ ‖A - U‖ := by
    have h : A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
        = (A - U) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext p q
      simp [sub_mul]
    rw [h]
    exact KroneckerOpNorm.l2_opNorm_kronecker_one_le _
  rw [traceNorm_density_eq_one hρ, mul_one] at htele
  have htri := traceNorm_add_le
    ((A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ρ * (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ
      - (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ρ * (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ)
    (stabOut (discardKraus L) ρ)
  unfold traceDist
  rw [stabOut_eq_krausMap_tensorKraus (unitaryKraus U), krausMap_tensorKraus_unitaryKraus, hout,
    add_sub_right_comm]
  linarith

/-! ## The compiled z-rotation -/

open SKEFTHawking.RossSelinger SKEFTHawking.RossSelinger.Gate3

/-- The isometry "prepare the two ancillas in `|00⟩`, then apply the word": the two columns of the
word at ancilla input `00`. The ancilla pair is numbered by `finProdFinEquiv`. -/
noncomputable def preparedWord (W : List Gate3) : Matrix (Fin 2 × Fin (2 * 2)) (Fin 2) ℂ :=
  Matrix.of fun p t => toComplexMat8 (interp3 W) (p.1, finProdFinEquiv.symm p.2) (t, 0, 0)

/-- Kraus operators of the compiled rotation with discarded ancillas: prepare `|00⟩`, apply the
word, trace out the ancillas. `krausMap_compiledKraus_apply` is that description in terms of the
full eight-dimensional unitary. -/
noncomputable def compiledKraus (W : List Gate3) :
    Fin (2 * 2) → Matrix (Fin 2) (Fin 2) ℂ :=
  discardKraus (preparedWord W)

/-- The channel `compiledKraus W` is `ρ ↦ Tr_anc (U (ρ ⊗ |00⟩⟨00|) Uᴴ)`, with `U` the unitary of
the word. -/
theorem krausMap_compiledKraus_apply (W : List Gate3) (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (s t : Fin 2) :
    krausMap (compiledKraus W) ρ s t
      = ∑ b : Fin 2 × Fin 2, (toComplexMat8 (interp3 W)
          * (ρ ⊗ₖ Matrix.single ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ))
          * (toComplexMat8 (interp3 W))ᴴ) (s, b) (t, b) := by
  have h : krausMap (compiledKraus W) ρ = partialTrace (preparedWord W * ρ * (preparedWord W)ᴴ) :=
    sum_discardKraus _ _
  rw [h]
  unfold partialTrace
  rw [← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [preparedWord, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.single_apply]

/-- `compiledKraus W` is a channel, for every word. -/
theorem isKrausChannel_compiledKraus (W : List Gate3) : IsKrausChannel (compiledKraus W) := by
  have h := toComplexMat8_interp3_unitary W
  unfold IsKrausChannel compiledKraus
  rw [sum_discardKraus_conjTranspose_mul]
  ext s t
  have hst := congrFun (congrFun h (s, 0, 0)) (t, 0, 0)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hst ⊢
  simp only [← finProdFinEquiv.sum_comp, preparedWord, Matrix.conjTranspose_apply,
    Matrix.of_apply, Equiv.symm_apply_apply] at hst ⊢
  rw [hst]
  simp [Matrix.one_apply]

section Word

variable {W : List Gate3}
  (h0 : ∀ i, interp3 W i (0, 0, 0) = if i = (0, 0, 0) then 1 else 0)
  (h1 : ∀ j, interp3 W (0, j) (1, 0, 0) = 0)
include h0 h1

private theorem stabOut_compiledKraus {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) (p q : Fin 2 × α) :
    stabOut (compiledKraus W) ρ p q
      = coherenceMatrix (toComplexMat8 (interp3 W) (1, 0, 0) (1, 0, 0)) p.1 q.1 * ρ p q := by
  have e0 : ∀ i, toComplexMat8 (interp3 W) i (0, 0, 0) = if i = (0, 0, 0) then 1 else 0 :=
    fun i => by
      show ZOmegaSqrt2.toComplex (interp3 W i (0, 0, 0)) = _
      rw [h0 i, apply_ite ZOmegaSqrt2.toComplex, map_one, map_zero]
  have e1 : ∀ j, toComplexMat8 (interp3 W) (0, j) (1, 0, 0) = 0 := fun j => by
    show ZOmegaSqrt2.toComplex (interp3 W (0, j) (1, 0, 0)) = 0
    rw [h1 j, map_zero]
  have hK : compiledKraus W = fun j => Matrix.diagonal
      ![if finProdFinEquiv.symm j = ((0 : Fin 2), (0 : Fin 2)) then (1 : ℂ) else 0,
        toComplexMat8 (interp3 W) (1, finProdFinEquiv.symm j) (1, 0, 0)] := by
    funext j
    ext s t
    fin_cases s <;> fin_cases t <;>
      simp [compiledKraus, discardKraus, preparedWord, e0, e1]
  have hunit : ∑ b : Fin 2 × Fin 2, toComplexMat8 (interp3 W) (1, b) (1, 0, 0)
      * star (toComplexMat8 (interp3 W) (1, b) (1, 0, 0)) = 1 := by
    have h := congrFun (congrFun (toComplexMat8_interp3_unitary W) (1, 0, 0)) (1, 0, 0)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h
    simp only [Matrix.conjTranspose_apply, e1, mul_zero, Finset.sum_const_zero, zero_add,
      Matrix.one_apply_eq] at h
    rw [← h]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [hK, stabOut_diagonal, ← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  congr 1
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  fin_cases i <;> fin_cases j
  · simp [coherenceMatrix]
  · simp [coherenceMatrix]
  · simp [coherenceMatrix]
  · simpa [coherenceMatrix] using hunit

/-- **Discarding the ancillas of a controlled word leaves a phase-damping channel.** If the word
fixes `|0,00⟩` and maps `|1,00⟩` into `|1⟩ ⊗ anc`, then preparing `|00⟩`, applying the word and
discarding the ancillas is exactly `Φ_z`, where `z` is the amplitude of `|1,00⟩` in the image of
`|1,00⟩`. The equality holds with any finite reference system `α` attached. -/
theorem stabOut_compiledKraus_eq_phaseDampKraus {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) :
    stabOut (compiledKraus W) ρ
      = stabOut (phaseDampKraus (toComplexMat8 (interp3 W) (1, 0, 0) (1, 0, 0))) ρ := by
  have hU : toComplexMat8 (interp3 W) ∈ Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (toComplexMat8_interp3_unitary W)
  ext p q
  rw [stabOut_compiledKraus h0 h1, stabOut_phaseDampKraus (entry_norm_bound_of_unitary hU _ _)]

/-- **Exact error of such a word** against the rotation `diag(1, u)`, with discarded ancillas:
half the distance between the amplitude of `|1,00⟩` and `u`. -/
theorem rectDiamondDist_compiledKraus_phaseGate {u : ℂ} (hu : ‖u‖ = 1) :
    rectDiamondDist (compiledKraus W) (unitaryKraus (phaseGate u))
      = ‖toComplexMat8 (interp3 W) (1, 0, 0) (1, 0, 0) - u‖ / 2 :=
  rectDiamondDist_of_coherence (stabOut_compiledKraus h0 h1) (stabOut_unitaryKraus_phaseGate hu)

end Word

/-- **Error of the compiled z-rotation with discarded ancillas.** For every angle `φ` and every `k`
there is a three-qubit Clifford+T word of length at most `16800 k + 270` (the proof uses the word of
`Gate3.kmm_z_rotation_word`) such that preparing the two ancillas in `|00⟩`, applying the word and
discarding the ancillas is at stabilized distance exactly `|z - e^{iφ}|/2` from the rotation
`diag(1, e^{iφ})`, with `z` the amplitude of `|1,00⟩` in the image of `|1,00⟩`, and this is at most
`1/(√2 2ᵏ)`. The target is the z-rotation by `φ` up to a global phase, which does not change the
channel. One rotation, for a compiler that discards or resets its ancillas; if they must come back
clean, the statement is the coherent bound of order `2^(-k/2)`
(`Gate3.kmm_z_rotation_operational`). -/
theorem exists_word_rectDiamondDist_le (φ : ℝ) (k : ℕ) :
    ∃ W : List Gate3, W.length ≤ 16800 * k + 270 ∧
      rectDiamondDist (compiledKraus W) (unitaryKraus (phaseGate (Complex.exp (φ * Complex.I))))
        = ‖toComplexMat8 (interp3 W) (1, 0, 0) (1, 0, 0) - Complex.exp (φ * Complex.I)‖ / 2 ∧
      rectDiamondDist (compiledKraus W) (unitaryKraus (phaseGate (Complex.exp (φ * Complex.I))))
        ≤ 1 / (Real.sqrt 2 * 2 ^ k) := by
  obtain ⟨W, v, hlen, h0, h1, hv, -, -, hamp, -⟩ := kmm_z_rotation_word φ k
  have heq := rectDiamondDist_compiledKraus_phaseGate h0 h1 (Complex.norm_exp_ofReal_mul_I φ)
  refine ⟨W, hlen, heq, ?_⟩
  have hz : toComplexMat8 (interp3 W) (1, 0, 0) (1, 0, 0) = ZOmegaSqrt2.toComplex (v (0, 0)) := by
    show ZOmegaSqrt2.toComplex (interp3 W (1, 0, 0) (1, 0, 0)) = _
    rw [hv (0, 0)]
  have hs : Real.sqrt 2 / 2 ^ k / 2 = 1 / (Real.sqrt 2 * 2 ^ k) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 : ℝ) ^ k * h2
  rw [heq, hz, ← hs]
  exact div_le_div_of_nonneg_right hamp (by norm_num)

/-- **Length of one compiled rotation at error `ε`, ancillas discarded.** For every `ε > 0` there is
a Clifford+T word of length at most `16800 ⌈log₂(1/ε) - 1/2⌉ + 270` whose channel, after discarding
the two ancillas, is within stabilized distance `ε` of `diag(1, e^{iφ})`. The `- 1/2` is the factor
`1/√2` of `exists_word_rectDiamondDist_le`; the ceiling is a natural number, `0` for large `ε`. One
rotation, for a compiler that discards or resets its ancillas. -/
theorem exists_word_rectDiamondDist_le_eps (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : List Gate3, W.length ≤ 16800 * ⌈Real.logb 2 (1 / ε) - 1 / 2⌉₊ + 270 ∧
      rectDiamondDist (compiledKraus W) (unitaryKraus (phaseGate (Complex.exp (φ * Complex.I))))
        ≤ ε := by
  set k := ⌈Real.logb 2 (1 / ε) - 1 / 2⌉₊ with hk
  obtain ⟨W, hlen, -, hle⟩ := exists_word_rectDiamondDist_le φ k
  refine ⟨W, hlen, hle.trans ?_⟩
  have hlog : Real.logb 2 (1 / ε) ≤ 1 / 2 + (k : ℝ) := by
    have := Nat.le_ceil (Real.logb 2 (1 / ε) - 1 / 2)
    rw [← hk] at this
    linarith
  have hpow : 1 / ε ≤ Real.sqrt 2 * 2 ^ k := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_add (by norm_num),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow] at hlog
    exact hlog
  rw [div_le_iff₀ (by positivity)]
  rwa [div_le_iff₀ hε, mul_comm] at hpow

end SKEFTHawking.QuantumNetwork
