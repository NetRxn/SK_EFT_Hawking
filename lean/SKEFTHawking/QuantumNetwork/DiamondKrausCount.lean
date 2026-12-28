import SKEFTHawking.QuantumNetwork.DiamondSDPDuality
import SKEFTHawking.QuantumNetwork.DiamondPureAttainment

/-!
# Diamond distance for channels given with different numbers of Kraus operators

`diamondDist K₁ K₂` is typed for two families with a common Kraus count. Here the distance is
defined for counts `m₁` and `m₂`, shown to depend only on the two maps and not on the Kraus
families chosen for them, and the results proved for a common count are transferred: the
semidefinite-program value and attainment on a pure input.

* `padKraus`, `padKrausLeft` : append zero operators; the map and trace preservation are unchanged.
* `diamondDistGen` : the supremum definition with counts `m₁`, `m₂`. It is `diamondDist` by
  definition when the counts agree (`diamondDistGen_eq_diamondDist`).
* `diamondDistGen_congr` : it depends only on the maps `krausMap K₁`, `krausMap K₂`.
* `diamondDistGen_eq_pad` : it is the common-count distance of the zero-padded families.
* `diamondDistGen_eq_choiSDP` : it equals `inf { ‖Tr₂ W‖ : W ⪰ 0, W ⪰ J(Φ₁) − J(Φ₂) }`.
* `exists_pure_diamondDistGen_eq` : it is attained on a pure input.
* `exists_primalSDP_optimum` : the primal program `sup { Re tr(C X) : 0 ⪯ X ⪯ σ ⊗ 1, σ a density }`
  is attained by a feasible pair `(X, σ)`, with value `diamondDist`. The pair is the one built
  inside `diamondDist_le_primalSDPValue`; here it is stated. Common Kraus count only;
  for counts `m₁`, `m₂` and dimensions `n`, `k` see `isGreatest_rectPrimal`
  (`DiamondRectangularSDP.lean`).

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Zero padding -/

section Pad

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- Append `m'` zero operators after a Kraus family. -/
def padKraus (K : Fin m → Matrix ι ι ℂ) (m' : ℕ) : Fin (m + m') → Matrix ι ι ℂ :=
  Fin.append K fun _ => 0

/-- Put `m'` zero operators before a Kraus family. -/
def padKrausLeft (m' : ℕ) (K : Fin m → Matrix ι ι ℂ) : Fin (m' + m) → Matrix ι ι ℂ :=
  Fin.append (fun _ => 0) K

theorem krausMap_padKraus (K : Fin m → Matrix ι ι ℂ) (m' : ℕ) :
    krausMap (padKraus K m') = krausMap K := by
  funext ρ
  simp [krausMap, padKraus, Fin.sum_univ_add]

theorem krausMap_padKrausLeft (m' : ℕ) (K : Fin m → Matrix ι ι ℂ) :
    krausMap (padKrausLeft m' K) = krausMap K := by
  funext ρ
  simp [krausMap, padKrausLeft, Fin.sum_univ_add]

theorem isKrausChannel_padKraus {K : Fin m → Matrix ι ι ℂ} (m' : ℕ) :
    IsKrausChannel (padKraus K m') ↔ IsKrausChannel K := by
  simp [IsKrausChannel, padKraus, Fin.sum_univ_add]

theorem isKrausChannel_padKrausLeft {K : Fin m → Matrix ι ι ℂ} (m' : ℕ) :
    IsKrausChannel (padKrausLeft m' K) ↔ IsKrausChannel K := by
  simp [IsKrausChannel, padKrausLeft, Fin.sum_univ_add]

end Pad

variable {n m m₁ m₂ m₁' m₂' : ℕ}

/-! ## The distance for two Kraus counts -/

/-- **Diamond distance for channels with Kraus counts `m₁` and `m₂`**: the supremum over input
density operators on system ⊗ ancilla of the trace distance of the stabilized outputs. -/
noncomputable def diamondDistGen (K₁ : Fin m₁ → Matrix (Fin n) (Fin n) ℂ)
    (K₂ : Fin m₂ → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {d | ∃ ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator ρ ∧
    d = traceDist (krausMap (tensorKraus K₁) ρ) (krausMap (tensorKraus K₂) ρ)}

/-- For a common Kraus count this is `diamondDist`. -/
theorem diamondDistGen_eq_diamondDist (K₁ K₂ : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    diamondDistGen K₁ K₂ = diamondDist K₁ K₂ := rfl

/-- The stabilized map is determined by the map: two Kraus families of the same map have the same
stabilized action. -/
theorem krausMap_tensorKraus_congr {K : Fin m₁ → Matrix (Fin n) (Fin n) ℂ}
    {K' : Fin m₂ → Matrix (Fin n) (Fin n) ℂ} (h : krausMap K = krausMap K') :
    krausMap (tensorKraus K) = krausMap (tensorKraus K') := by
  funext ρ
  ext ⟨y, α⟩ ⟨y', β⟩
  rw [krausMap_tensorKraus_apply, krausMap_tensorKraus_apply, h]

/-- The set defining `diamondDistGen` is bounded above, for arbitrary Kraus families. -/
theorem diamondDistGen_bddAbove (K₁ : Fin m₁ → Matrix (Fin n) (Fin n) ℂ)
    (K₂ : Fin m₂ → Matrix (Fin n) (Fin n) ℂ) :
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

/-- Every input gives a lower bound on `diamondDistGen`. -/
theorem le_diamondDistGen (K₁ : Fin m₁ → Matrix (Fin n) (Fin n) ℂ)
    (K₂ : Fin m₂ → Matrix (Fin n) (Fin n) ℂ)
    {ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} (hρ : IsDensityOperator ρ) :
    traceDist (krausMap (tensorKraus K₁) ρ) (krausMap (tensorKraus K₂) ρ)
      ≤ diamondDistGen K₁ K₂ :=
  le_csSup (diamondDistGen_bddAbove K₁ K₂) ⟨ρ, hρ, rfl⟩

/-- **The distance depends only on the two maps**, not on the Kraus families or their counts. -/
theorem diamondDistGen_congr {K₁ : Fin m₁ → Matrix (Fin n) (Fin n) ℂ}
    {K₂ : Fin m₂ → Matrix (Fin n) (Fin n) ℂ} {K₁' : Fin m₁' → Matrix (Fin n) (Fin n) ℂ}
    {K₂' : Fin m₂' → Matrix (Fin n) (Fin n) ℂ} (h₁ : krausMap K₁ = krausMap K₁')
    (h₂ : krausMap K₂ = krausMap K₂') :
    diamondDistGen K₁ K₂ = diamondDistGen K₁' K₂' := by
  unfold diamondDistGen
  rw [krausMap_tensorKraus_congr h₁, krausMap_tensorKraus_congr h₂]

/-- The distance is the common-count distance of the zero-padded families. -/
theorem diamondDistGen_eq_pad (K₁ : Fin m₁ → Matrix (Fin n) (Fin n) ℂ)
    (K₂ : Fin m₂ → Matrix (Fin n) (Fin n) ℂ) :
    diamondDistGen K₁ K₂ = diamondDist (padKraus K₁ m₂) (padKrausLeft m₁ K₂) := by
  rw [← diamondDistGen_eq_diamondDist]
  exact diamondDistGen_congr (krausMap_padKraus K₁ m₂).symm (krausMap_padKrausLeft m₁ K₂).symm

/-- **Semidefinite-program value for two Kraus counts:**
`diamondDistGen Φ₁ Φ₂ = inf { ‖Tr₂ W‖ : W ⪰ 0, W ⪰ J(Φ₁) − J(Φ₂) }`. -/
theorem diamondDistGen_eq_choiSDP [NeZero n] {K₁ : Fin m₁ → Matrix (Fin n) (Fin n) ℂ}
    {K₂ : Fin m₂ → Matrix (Fin n) (Fin n) ℂ} (hK₁ : IsKrausChannel K₁) (hK₂ : IsKrausChannel K₂) :
    diamondDistGen K₁ K₂
      = sInf {r | ∃ W : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, W.PosSemidef ∧
          (W - (choiMatrix (krausMap K₁) - choiMatrix (krausMap K₂))).PosSemidef ∧
          r = ‖ptrace2 W‖} := by
  rw [diamondDistGen_eq_pad,
    diamondDist_eq_choiSDP ((isKrausChannel_padKraus m₂).mpr hK₁)
      ((isKrausChannel_padKrausLeft m₁).mpr hK₂)]
  unfold choiDualValue
  rw [krausMap_padKraus, krausMap_padKrausLeft]

/-- **Attainment on a pure input for two Kraus counts.** Holds for arbitrary Kraus families. -/
theorem exists_pure_diamondDistGen_eq [NeZero n] (K₁ : Fin m₁ → Matrix (Fin n) (Fin n) ℂ)
    (K₂ : Fin m₂ → Matrix (Fin n) (Fin n) ℂ) :
    ∃ ψ : Matrix (Fin n × Fin n) (Fin 1) ℂ, ψᴴ * ψ = 1 ∧
      diamondDistGen K₁ K₂
        = traceDist (krausMap (tensorKraus K₁) (ψ * ψᴴ)) (krausMap (tensorKraus K₂) (ψ * ψᴴ)) := by
  obtain ⟨ψ, hψ, h⟩ := exists_pure_diamondDist_eq (padKraus K₁ m₂) (padKrausLeft m₁ K₂)
  refine ⟨ψ, hψ, ?_⟩
  rw [diamondDistGen_eq_pad, h,
    krausMap_tensorKraus_congr (krausMap_padKraus K₁ m₂),
    krausMap_tensorKraus_congr (krausMap_padKrausLeft m₁ K₂)]

/-! ## The primal program is attained -/

/-- **The primal optimum is attained.** There is a feasible pair `(X, σ)` (`X ⪰ 0`, `σ` a density
operator, `X ⪯ σ ⊗ 1`) whose objective `Re tr((J(Φ₁) − J(Φ₂)) X)` equals both `primalSDPValue` and
`diamondDist`. -/
theorem exists_primalSDP_optimum [NeZero n] {K₁ K₂ : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hK₁ : IsKrausChannel K₁) (hK₂ : IsKrausChannel K₂) :
    ∃ (X : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (σ : Matrix (Fin n) (Fin n) ℂ),
      X.PosSemidef ∧ IsDensityOperator σ ∧
      (σ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - X).PosSemidef ∧
      ((choiMatrix (krausMap K₁) - choiMatrix (krausMap K₂)) * X).trace.re = primalSDPValue K₁ K₂ ∧
      ((choiMatrix (krausMap K₁) - choiMatrix (krausMap K₂)) * X).trace.re = diamondDist K₁ K₂ := by
  obtain ⟨ρ, hρ, hdd⟩ := exists_diamondDist_eq (K₁ := K₁) (K₂ := K₂)
  have hTh : (krausMap (tensorKraus K₁) ρ - krausMap (tensorKraus K₂) ρ).IsHermitian :=
    (krausMap_isDensityOperator (isKrausChannel_tensorKraus hK₁) hρ).1.isHermitian.sub
      (krausMap_isDensityOperator (isKrausChannel_tensorKraus hK₂) hρ).1.isHermitian
  have hPpsd : (posProj hTh).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (posProj hTh)
    rwa [(posProj_isHermitian hTh).eq, posProj_idem hTh] at h
  have h1P : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - posProj hTh).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - posProj hTh)
    rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (posProj_isHermitian hTh).eq,
      one_sub_posProj_idem hTh] at h
  have hval : diamondDist K₁ K₂
      = ((choiMatrix (krausMap K₁) - choiMatrix (krausMap K₂))
          * choiContraction (posProj hTh) ρ).trace.re := by
    rw [hdd]; exact traceDist_eq_re_trace_choiContraction_posProj hK₁ hK₂ ρ hTh
  exact ⟨choiContraction (posProj hTh) ρ, inMarginal ρ, choiContraction_posSemidef hPpsd hρ.1,
    ⟨inMarginal_posSemidef hρ.1, by rw [trace_inMarginal, hρ.2]⟩,
    choiContraction_le_inMarginal_kron_one h1P hρ.1,
    hval.symm.trans (primalSDPValue_eq_diamondDist hK₁ hK₂).symm, hval.symm⟩

end SKEFTHawking.QuantumNetwork
