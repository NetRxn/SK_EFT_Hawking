import SKEFTHawking.QuantumNetwork.ErrorBasisDiamondPair

/-!
# A pair of channels that an ancilla distinguishes better

The stabilized (diamond) distance is needed: there are channels whose distinguishability on the
system alone is strictly below their diamond distance. The pair is that of Benenti and Strini,
arXiv:1004.4110, Eq. (30), a special case of the Pauli channels treated by Sacchi:

`E₁(ρ) = ½ ρ + ¼ X ρ X + ¼ Y ρ Y`,  `E₂(ρ) = Z ρ Z`.

In the convention `½‖·‖`: on one qubit without an ancilla the trace distance of the outputs is
at most `3/4` for every input and equals `3/4` on `|+⟩⟨+|`; with an ancilla the channels are
perfectly distinguishable, `diamondDist = 1`. (The source states the norms `3/2` and `2`.)

* `diamondDist_benentiStrini` : `diamondDist E₁ E₂ = 1`.
* `traceDist_benentiStrini` : the output trace distance on a one-qubit state, in closed form.
* `traceDist_benentiStrini_le` : it is at most `3/4`.
* `traceDist_benentiStrini_plus` : it equals `3/4` on `|+⟩⟨+|`.
* `benentiStrini_ancilla_gap` : every unassisted input falls short of the diamond distance by at
  least `1/4`.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder

/-- The action of an error-basis channel: `ρ ↦ ∑ᵢ pᵢ Uᵢ ρ Uᵢᴴ`. -/
theorem krausMap_errorBasisKraus {n M : ℕ} (E : UnitaryErrorBasis n M) {p : Fin (M + 1) → ℝ}
    (hp : ∀ i, 0 ≤ p i) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    krausMap (errorBasisKraus E p) ρ = ∑ i, (p i : ℂ) • (E.op i * ρ * (E.op i)ᴴ) := by
  unfold krausMap errorBasisKraus
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]

/-- If `Aᴴ A = c² • 1` with `c ≥ 0`, every singular value of `A` is `c`, so `‖A‖₁ = card · c`. -/
theorem traceNorm_of_conjTranspose_mul_self_eq_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : Aᴴ * A = ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) :
    traceNorm A = Fintype.card ι * c := by
  have hQ : ((c : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hc)
  have habs : absOp A = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
    refine posSemidef_eq_of_mul_self_eq (absOp_posSemidef A) hQ ?_
    rw [absOp_mul_self, h, smul_mul_smul_comm, Matrix.one_mul]
    congr 1
    push_cast; ring
  rw [traceNorm_eq_trace_absOp, habs, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  simp [mul_comm]

/-- Weights of `E₁ = ½ ρ + ¼ X ρ X + ¼ Y ρ Y`. -/
noncomputable def benentiStriniP : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 4, 0]

/-- Weights of `E₂ = Z ρ Z`. -/
noncomputable def benentiStriniQ : Fin 4 → ℝ := ![0, 0, 0, 1]

theorem benentiStriniP_nonneg : ∀ i, 0 ≤ benentiStriniP i := by
  intro i; fin_cases i <;> simp [benentiStriniP]

theorem benentiStriniQ_nonneg : ∀ i, 0 ≤ benentiStriniQ i := by
  intro i; fin_cases i <;> simp [benentiStriniQ]

/-- **With an ancilla the two channels are perfectly distinguishable:** `diamondDist = 1`. -/
theorem diamondDist_benentiStrini :
    diamondDist (pauliKraus benentiStriniP) (pauliKraus benentiStriniQ) = 1 := by
  have h := diamondDist_errorBasisKraus_pair pauliUEB benentiStriniP_nonneg
    benentiStriniQ_nonneg (by simp [benentiStriniP, Fin.sum_univ_four]; norm_num)
    (by simp [benentiStriniQ, Fin.sum_univ_four])
  have hval : (1 / 2 : ℝ) * ∑ i, |benentiStriniP i - benentiStriniQ i| = 1 := by
    simp [benentiStriniP, benentiStriniQ, Fin.sum_univ_four]
    norm_num [abs_of_pos]
  rw [hval] at h
  exact h

/-- The output difference on a one-qubit input, entry by entry. -/
theorem benentiStrini_out_diff (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    krausMap (pauliKraus benentiStriniP) ρ - krausMap (pauliKraus benentiStriniQ) ρ
      = !![(ρ 1 1 - ρ 0 0) / 2, 3 / 2 * ρ 0 1; 3 / 2 * ρ 1 0, (ρ 0 0 - ρ 1 1) / 2] := by
  have h₁ := krausMap_errorBasisKraus pauliUEB benentiStriniP_nonneg ρ
  have h₂ := krausMap_errorBasisKraus pauliUEB benentiStriniQ_nonneg ρ
  rw [show pauliKraus benentiStriniP = errorBasisKraus pauliUEB benentiStriniP from rfl,
    show pauliKraus benentiStriniQ = errorBasisKraus pauliUEB benentiStriniQ from rfl, h₁, h₂]
  simp only [show ∀ i, (pauliUEB.op i)ᴴ = pauliUEB.op i from fun i => pauliOp_conjTranspose i]
  obtain ⟨r, rfl⟩ : ∃ r : Fin 2 → Fin 2 → ℂ, ρ = !![r 0 0, r 0 1; r 1 0, r 1 1] :=
    ⟨ρ, Matrix.eta_fin_two ρ⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, pauliUEB, pauliOp, pauliX, pauliY, pauliZ, benentiStriniP,
      benentiStriniQ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **Unassisted distinguishability in closed form.** For a one-qubit density operator `ρ`, the
trace distance of the two outputs is `√((ρ₀₀ − ρ₁₁)²/4 + (9/4)|ρ₀₁|²)`. -/
theorem traceDist_benentiStrini {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : IsDensityOperator ρ) :
    traceDist (krausMap (pauliKraus benentiStriniP) ρ) (krausMap (pauliKraus benentiStriniQ) ρ)
      = Real.sqrt (((ρ 0 0).re - (ρ 1 1).re) ^ 2 / 4 + 9 / 4 * Complex.normSq (ρ 0 1)) := by
  have hH := hρ.1.isHermitian
  have h10 : ρ 1 0 = (starRingEnd ℂ) (ρ 0 1) := by
    have := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have h00 : ρ 0 0 = ((ρ 0 0).re : ℂ) := by
    have := congrFun (congrFun hH 0) 0
    rw [Matrix.conjTranspose_apply, Complex.star_def] at this
    exact (Complex.conj_eq_iff_real.mp this).choose_spec ▸ by simp
  have h11 : ρ 1 1 = ((ρ 1 1).re : ℂ) := by
    have := congrFun (congrFun hH 1) 1
    rw [Matrix.conjTranspose_apply, Complex.star_def] at this
    exact (Complex.conj_eq_iff_real.mp this).choose_spec ▸ by simp
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ρ 0 0 = (a : ℂ) := ⟨_, h00⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ρ 1 1 = (b : ℂ) := ⟨_, h11⟩
  have hare : (ρ 0 0).re = a := by rw [ha]; simp
  have hbre : (ρ 1 1).re = b := by rw [hb]; simp
  rw [hare, hbre]
  have hc2nn : 0 ≤ (a - b) ^ 2 / 4 + 9 / 4 * Complex.normSq (ρ 0 1) := by
    have := Complex.normSq_nonneg (ρ 0 1)
    positivity
  have hsq := Real.sq_sqrt hc2nn
  have hz : ρ 0 1 * (starRingEnd ℂ) (ρ 0 1) = (Complex.normSq (ρ 0 1) : ℂ) :=
    Complex.mul_conj (ρ 0 1)
  have h2 : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofNat 2
  have h3 : (starRingEnd ℂ) 3 = 3 := Complex.conj_ofNat 3
  have hkey : (krausMap (pauliKraus benentiStriniP) ρ - krausMap (pauliKraus benentiStriniQ) ρ)ᴴ
      * (krausMap (pauliKraus benentiStriniP) ρ - krausMap (pauliKraus benentiStriniQ) ρ)
      = (((Real.sqrt ((a - b) ^ 2 / 4 + 9 / 4 * Complex.normSq (ρ 0 1))) ^ 2 : ℝ) : ℂ)
        • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hsq, benentiStrini_out_diff, h10, ha, hb]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.conj_ofReal,
        h2, h3] <;>
      first
        | linear_combination (9 / 4 : ℂ) * hz
        | linear_combination (0 : ℂ) * hz
  unfold traceDist
  rw [traceNorm_of_conjTranspose_mul_self_eq_smul_one (Real.sqrt_nonneg _) hkey]
  simp

/-- **Without an ancilla no input distinguishes the channels better than `3/4`.** -/
theorem traceDist_benentiStrini_le {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : IsDensityOperator ρ) :
    traceDist (krausMap (pauliKraus benentiStriniP) ρ) (krausMap (pauliKraus benentiStriniQ) ρ)
      ≤ 3 / 4 := by
  rw [traceDist_benentiStrini hρ]
  have hH := hρ.1.isHermitian
  have h10 : ρ 1 0 = (starRingEnd ℂ) (ρ 0 1) := by
    have := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have htr : (ρ 0 0).re + (ρ 1 1).re = 1 := by
    have := congrArg Complex.re hρ.2
    simpa [Matrix.trace, Fin.sum_univ_two] using this
  have hdet : Complex.normSq (ρ 0 1) ≤ (ρ 0 0).re * (ρ 1 1).re := by
    have hd := hρ.1.det_nonneg
    rw [Matrix.det_fin_two, h10, Complex.mul_conj] at hd
    have hre := (Complex.le_def.mp hd).1
    have him00 : (ρ 0 0).im = 0 := by
      have := congrFun (congrFun hH 0) 0
      rw [Matrix.conjTranspose_apply, Complex.star_def] at this
      have := congrArg Complex.im this
      simp at this; linarith
    simp [Complex.mul_re, him00] at hre
    linarith
  have hbound : ((ρ 0 0).re - (ρ 1 1).re) ^ 2 / 4 + 9 / 4 * Complex.normSq (ρ 0 1)
      ≤ (3 / 4) ^ 2 := by
    nlinarith [sq_nonneg ((ρ 0 0).re - (ρ 1 1).re), Complex.normSq_nonneg (ρ 0 1)]
  calc Real.sqrt _ ≤ Real.sqrt ((3 / 4) ^ 2) := Real.sqrt_le_sqrt hbound
    _ = 3 / 4 := Real.sqrt_sq (by norm_num)

/-- The state `|+⟩⟨+|`. -/
noncomputable def plusState : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

theorem plusState_isDensityOperator : IsDensityOperator plusState := by
  refine ⟨?_, ?_⟩
  · have h2 : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofNat 2
    have h : plusState = plusStateᴴ * plusState := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [plusState, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h2] <;>
        norm_num
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · simp [plusState, Matrix.trace, Fin.sum_univ_two]; norm_num

/-- **The unassisted bound `3/4` is attained** on `|+⟩⟨+|`. -/
theorem traceDist_benentiStrini_plus :
    traceDist (krausMap (pauliKraus benentiStriniP) plusState)
      (krausMap (pauliKraus benentiStriniQ) plusState) = 3 / 4 := by
  rw [traceDist_benentiStrini plusState_isDensityOperator]
  have h : ((plusState 0 0).re - (plusState 1 1).re) ^ 2 / 4
      + 9 / 4 * Complex.normSq (plusState 0 1) = (3 / 4) ^ 2 := by
    simp [plusState]; norm_num
  rw [h]
  exact Real.sqrt_sq (by norm_num)

/-- **The ancilla is necessary.** Every one-qubit input, used without an ancilla, falls short of
the diamond distance by at least `1/4`. -/
theorem benentiStrini_ancilla_gap {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : IsDensityOperator ρ) :
    traceDist (krausMap (pauliKraus benentiStriniP) ρ) (krausMap (pauliKraus benentiStriniQ) ρ)
      + 1 / 4 ≤ diamondDist (pauliKraus benentiStriniP) (pauliKraus benentiStriniQ) := by
  rw [diamondDist_benentiStrini]
  linarith [traceDist_benentiStrini_le hρ]

end SKEFTHawking.QuantumNetwork
