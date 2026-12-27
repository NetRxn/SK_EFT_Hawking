import SKEFTHawking.QuantumNetwork.DiamondRectangularSDP
import SKEFTHawking.QuantumNetwork.DiamondSDPChannelHypothesis

/-!
# The diamond program for a Hermiticity-preserving, trace-annihilating map

The programs for `rectDiamondDist` are stated for a difference of two channels. Here they are
stated for one linear map `Φ` from `n × n` to `k × k` matrices that preserves Hermiticity
(`Φ(Xᴴ) = Φ(X)ᴴ`) and annihilates the trace (`tr Φ(X) = 0`).

* `stabMap Φ ρ` : `(Φ ⊗ id_α)(ρ)`, by blocks.
* `halfDiamondNorm α Φ` : the supremum of `½ ‖(Φ ⊗ id_α)(ρ)‖₁` over density operators `ρ` on
  `ℂⁿ ⊗ ℂ^α`. For the maps considered here and an ancilla of dimension at least `n`, inputs of trace
  norm at most one, Hermitian or not, do no better, so this is then half the diamond norm in the
  usual definition (`half_traceNorm_stabMap_le`, `sSup_traceNorm_le_one_eq_halfDiamondNorm`). For a
  smaller ancilla neither claim is made.
* `exists_channels_of_traceAnnihilating` : such a `Φ` is `c • (Φ₁ − Φ₂)` for two channels and a
  real `c > 0`. Conversely a difference of channels has both properties
  (`rectKrausMap_conjTranspose`, `trace_rectKrausMap`), and its half norm is `rectDiamondDist`
  (`halfDiamondNorm_sub`).
* `isLeast_halfDiamondNorm_dual` : `halfDiamondNorm = min { ‖Tr_out W‖ : W ⪰ 0, W ⪰ J(Φ) }`.
* `isGreatest_halfDiamondNorm_primal` :
  `halfDiamondNorm = max { Re tr(J(Φ) X) : 0 ⪯ X ⪯ σ ⊗ 1, σ a density }`.
* `exists_pure_halfDiamondNorm_eq`, `halfDiamondNorm_eq_of_card_le` : a pure input attains it, and
  every ancilla of dimension at least `n` gives the same value.
* `halfDiamondNorm_id_and_dual` : trace annihilation cannot be dropped from the dual program. For the identity map, which
  preserves Hermiticity, the supremum is `1/2` and the dual program has value `1`.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {n k m m₁ m₂ : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-! ## The stabilized map and its norm -/

/-- `(Φ ⊗ id_α)(ρ)`: apply `Φ` to each `n × n` block of `ρ`. -/
noncomputable def stabMap (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin k) (Fin k) ℂ)
    (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) : Matrix (Fin k × α) (Fin k × α) ℂ :=
  fun p q => Φ (Matrix.of fun i j => ρ (i, p.2) (j, q.2)) p.1 q.1

/-- Half the stabilized trace norm of `Φ` over density-operator inputs with ancilla `α`. -/
noncomputable def halfDiamondNorm (α : Type*) [Fintype α] [DecidableEq α]
    (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin k) (Fin k) ℂ) : ℝ :=
  sSup {d | ∃ ρ : Matrix (Fin n × α) (Fin n × α) ℂ, IsDensityOperator ρ ∧
    d = 1 / 2 * traceNorm (stabMap Φ ρ)}

omit [Fintype α] [DecidableEq α] in
theorem stabMap_rectKrausMap_apply (A : Fin m → Matrix (Fin k) (Fin n) ℂ)
    (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) (p q : Fin k × α) :
    stabMap (rectKrausMap A) ρ p q
      = ∑ j, ∑ b, ∑ a, A j p.1 a * ρ (a, p.2) (b, q.2) * star (A j q.1 b) := by
  simp only [stabMap, rectKrausMap, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]

/-- For a Kraus family the blockwise map is `stabOut`. -/
theorem stabMap_rectKrausMap (A : Fin m → Matrix (Fin k) (Fin n) ℂ)
    (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) : stabMap (rectKrausMap A) ρ = stabOut A ρ := by
  ext ⟨y, s⟩ ⟨y', t⟩
  rw [stabMap_rectKrausMap_apply]
  simp [stabOut, Matrix.sum_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.sum_mul, apply_ite (star : ℂ → ℂ)]

theorem stabMap_eq_of_channels {Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin k) (Fin k) ℂ} {c : ℝ}
    {A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ} {A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ}
    (h : ∀ X, Φ X = (c : ℂ) • (rectKrausMap A₁ X - rectKrausMap A₂ X))
    (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    stabMap Φ ρ = (c : ℂ) • (stabOut A₁ ρ - stabOut A₂ ρ) := by
  rw [← stabMap_rectKrausMap, ← stabMap_rectKrausMap]
  ext p q
  simp only [stabMap, h, Matrix.smul_apply, Matrix.sub_apply]

/-- If `Φ = c (Φ₁ − Φ₂)` with `c ≥ 0` then each input gives `c` times the output trace distance. -/
theorem half_traceNorm_stabMap {Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin k) (Fin k) ℂ} {c : ℝ}
    (hc : 0 ≤ c) {A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ} {A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ}
    (h : ∀ X, Φ X = (c : ℂ) • (rectKrausMap A₁ X - rectKrausMap A₂ X))
    (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    1 / 2 * traceNorm (stabMap Φ ρ) = c * traceDist (stabOut A₁ ρ) (stabOut A₂ ρ) := by
  rw [stabMap_eq_of_channels h, traceNorm_smul_nonneg hc]
  unfold traceDist
  ring

/-- If `Φ = c (Φ₁ − Φ₂)` with `c ≥ 0` then its half norm is `c` times the distance. -/
theorem halfDiamondNorm_eq_mul {Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin k) (Fin k) ℂ} {c : ℝ}
    (hc : 0 ≤ c) {A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ} {A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ}
    (h : ∀ X, Φ X = (c : ℂ) • (rectKrausMap A₁ X - rectKrausMap A₂ X)) :
    halfDiamondNorm α Φ = c * ancillaDiamondDist α A₁ A₂ := by
  unfold halfDiamondNorm ancillaDiamondDist
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hc]
  congr 1
  ext d
  simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨_, ⟨ρ, hρ, rfl⟩, (half_traceNorm_stabMap hc h ρ).symm⟩
  · rintro ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
    exact ⟨ρ, hρ, (half_traceNorm_stabMap hc h ρ).symm⟩

/-- For a difference of two channels the half norm is the diamond distance. -/
theorem halfDiamondNorm_sub (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) :
    halfDiamondNorm (Fin n) (fun X => rectKrausMap A₁ X - rectKrausMap A₂ X)
      = rectDiamondDist A₁ A₂ := by
  rw [halfDiamondNorm_eq_mul zero_le_one (A₁ := A₁) (A₂ := A₂) (fun X => by simp), one_mul,
    ancillaDiamondDist_fin]

/-- **The rectangular distance depends only on the two maps**, not on their Kraus families. -/
theorem rectDiamondDist_congr {m₁' m₂' : ℕ} {A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ}
    {A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ} {B₁ : Fin m₁' → Matrix (Fin k) (Fin n) ℂ}
    {B₂ : Fin m₂' → Matrix (Fin k) (Fin n) ℂ} (h₁ : rectKrausMap A₁ = rectKrausMap B₁)
    (h₂ : rectKrausMap A₂ = rectKrausMap B₂) : rectDiamondDist A₁ A₂ = rectDiamondDist B₁ B₂ := by
  rw [← halfDiamondNorm_sub, ← halfDiamondNorm_sub, h₁, h₂]

/-- A Kraus map preserves Hermiticity. -/
theorem rectKrausMap_conjTranspose (A : Fin m → Matrix (Fin k) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) : rectKrausMap A Xᴴ = (rectKrausMap A X)ᴴ := by
  simp [rectKrausMap, Matrix.conjTranspose_sum, Matrix.mul_assoc]

/-- A channel preserves the trace. -/
theorem trace_rectKrausMap {A : Fin m → Matrix (Fin k) (Fin n) ℂ} (hA : IsRectKrausChannel A)
    (X : Matrix (Fin n) (Fin n) ℂ) : (rectKrausMap A X).trace = X.trace := by
  unfold rectKrausMap
  rw [Matrix.trace_sum, Finset.sum_congr rfl fun j _ => Matrix.trace_mul_cycle _ _ _,
    ← Matrix.trace_sum, ← Matrix.sum_mul, hA, Matrix.one_mul]

/-! ## A Hermiticity-preserving, trace-annihilating map is a scaled difference of channels -/

/-- A linear map is determined by its Choi matrix. -/
theorem linearMap_apply_eq_rectChoi (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (y y' : Fin k) :
    Φ X y y' = ∑ a, ∑ b, X a b * rectChoi Φ (a, y) (b, y') := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show Matrix.single a b (X a b) = X a b • Matrix.single a b (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem rectKrausMap_apply_eq_rectChoi (A : Fin m → Matrix (Fin k) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (y y' : Fin k) :
    rectKrausMap A X y y' = ∑ a, ∑ b, X a b * rectChoi (rectKrausMap A) (a, y) (b, y') := by
  simp only [rectChoi_rectKrausMap_apply, rectKrausMap, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun j _ => by ring

/-- **Kraus operators from a Choi matrix.** A positive semidefinite `J` on `ℂⁿ ⊗ ℂᵏ` with
`Tr_out J = 1` is the Choi matrix of a channel. -/
theorem exists_rectKraus_of_choi {J : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ} (hJ : J.PosSemidef)
    (hJ1 : ptraceOut J = 1) :
    ∃ A : Fin (n * k) → Matrix (Fin k) (Fin n) ℂ,
      IsRectKrausChannel A ∧ rectChoi (rectKrausMap A) = J := by
  set S := psdSqrt hJ with hS
  have hSS : ∀ p q, ∑ r, S p r * star (S q r) = J p q := fun p q => by
    have h := congrFun (congrFun (psdSqrt_mul_self hJ) p) q
    rw [Matrix.mul_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun r _ => ?_
    have := congrFun (congrFun (psdSqrt_isHermitian hJ).eq r) q
    rw [Matrix.conjTranspose_apply] at this
    rw [this]
  have hJA : ∀ p q, ∑ j : Fin (n * k), S p (finProdFinEquiv.symm j)
      * star (S q (finProdFinEquiv.symm j)) = J p q := fun p q => by
    rw [← hSS]
    exact Equiv.sum_comp finProdFinEquiv.symm fun r => S p r * star (S q r)
  refine ⟨fun j => Matrix.of fun y a => S (a, y) (finProdFinEquiv.symm j), ?_, ?_⟩
  · unfold IsRectKrausChannel
    ext a b
    have h := congrFun (congrFun hJ1 b) a
    simp only [ptraceOut, ← hJA] at h
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_comm, show (1 : Matrix (Fin n) (Fin n) ℂ) a b = (1 : Matrix _ _ ℂ) b a by
      simp only [Matrix.one_apply, eq_comm], ← h]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  · ext ⟨a, y⟩ ⟨b, y'⟩
    rw [rectChoi_rectKrausMap_apply]
    simp only [Matrix.of_apply]
    exact hJA _ _

/-- **A Hermiticity-preserving, trace-annihilating map is a positive multiple of a difference of
two channels.** -/
theorem exists_channels_of_traceAnnihilating [NeZero n] [NeZero k]
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (hΦ : ∀ X, Φ Xᴴ = (Φ X)ᴴ) (hΦ0 : ∀ X, (Φ X).trace = 0) :
    ∃ (c : ℝ) (A₁ A₂ : Fin (n * k) → Matrix (Fin k) (Fin n) ℂ), 0 < c ∧
      IsRectKrausChannel A₁ ∧ IsRectKrausChannel A₂ ∧
      ∀ X, Φ X = (c : ℂ) • (rectKrausMap A₁ X - rectKrausMap A₂ X) := by
  set C := rectChoi Φ with hC
  have hCh : C.IsHermitian := by
    ext ⟨a, y⟩ ⟨b, y'⟩
    have h := congrFun (congrFun (hΦ (Matrix.single b a 1)) y) y'
    rw [Matrix.conjTranspose_single, star_one] at h
    rw [Matrix.conjTranspose_apply, hC]
    simp only [rectChoi]
    rw [h, Matrix.conjTranspose_apply]
  have hC0 : ptraceOut C = 0 := by
    ext a b
    exact hΦ0 (Matrix.single a b 1)
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  set c : ℝ := k * (‖C‖ + 1) with hc
  have hcpos : 0 < c := mul_pos hk (by positivity)
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcpos.ne'
  obtain ⟨J₂, hJ₂⟩ : ∃ J : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ, J = ((k : ℝ)⁻¹ : ℂ) • 1 :=
    ⟨_, rfl⟩
  have hkinv : (0 : ℂ) ≤ ((k : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (inv_nonneg.mpr hk.le)
  have hcinv : (0 : ℂ) ≤ ((c : ℂ)⁻¹) := by
    rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (inv_nonneg.mpr hcpos.le)
  have hJ₂p : J₂.PosSemidef := by rw [hJ₂]; exact Matrix.PosSemidef.one.smul hkinv
  have hJ₂1 : ptraceOut J₂ = 1 := by
    ext a b
    have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    by_cases h : a = b <;> simp [hJ₂, ptraceOut, Matrix.one_apply, h, hk']
  have hJ₁p : (J₂ + (c : ℂ)⁻¹ • C).PosSemidef := by
    have h1 := norm_smul_one_sub_self_posSemidef hCh.neg
    rw [norm_neg, sub_neg_eq_add] at h1
    have h2 := (h1.add Matrix.PosSemidef.one).smul hcinv
    convert h2 using 1
    have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have hN : ((‖C‖ : ℂ) + 1) ≠ 0 := by
      have : (‖C‖ + 1 : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    have e : ((k : ℝ)⁻¹ : ℂ) = (c : ℂ)⁻¹ * ((‖C‖ : ℂ) + 1) := by
      rw [hc]; push_cast; field_simp
    rw [hJ₂, e, mul_smul, add_smul, one_smul, ← smul_add]
    congr 1
    abel
  have hJ₁1 : ptraceOut (J₂ + (c : ℂ)⁻¹ • C) = 1 := by
    rw [← hJ₂1]
    ext a b
    have h := congrFun (congrFun hC0 a) b
    simp only [ptraceOut, Matrix.zero_apply] at h
    simp only [ptraceOut, Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib,
      ← Finset.smul_sum, h, smul_zero, add_zero]
  obtain ⟨A₁, hA₁, h₁⟩ := exists_rectKraus_of_choi hJ₁p hJ₁1
  obtain ⟨A₂, hA₂, h₂⟩ := exists_rectKraus_of_choi hJ₂p hJ₂1
  refine ⟨c, A₁, A₂, hcpos, hA₁, hA₂, fun X => ?_⟩
  ext y y'
  rw [Matrix.smul_apply, Matrix.sub_apply, linearMap_apply_eq_rectChoi,
    rectKrausMap_apply_eq_rectChoi, rectKrausMap_apply_eq_rectChoi, h₁, h₂,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hC]
  field_simp
  ring

theorem rectChoi_eq_of_channels {Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin k) (Fin k) ℂ} {c : ℝ}
    {A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ} {A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ}
    (h : ∀ X, Φ X = (c : ℂ) • (rectKrausMap A₁ X - rectKrausMap A₂ X)) :
    rectChoi Φ = (c : ℂ) • (rectChoi (rectKrausMap A₁) - rectChoi (rectKrausMap A₂)) := by
  ext p q
  simp only [rectChoi, h, Matrix.smul_apply, Matrix.sub_apply]

theorem ptraceOut_smul (c : ℂ) (W : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) :
    ptraceOut (c • W) = c • ptraceOut W := by
  ext a b
  simp only [ptraceOut, Matrix.smul_apply, Finset.smul_sum]

/-! ## The programs -/

section Programs

variable [NeZero n] [NeZero k] (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
  (hΦ : ∀ X, Φ Xᴴ = (Φ X)ᴴ) (hΦ0 : ∀ X, (Φ X).trace = 0)

include hΦ hΦ0

/-- **Dual program for a Hermiticity-preserving, trace-annihilating map**, attained:
`halfDiamondNorm Φ = min { ‖Tr_out W‖ : W ⪰ 0, W ⪰ J(Φ) }`. -/
theorem isLeast_halfDiamondNorm_dual :
    IsLeast {r | ∃ W : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ, W.PosSemidef ∧
      (W - rectChoi Φ).PosSemidef ∧ r = ‖ptraceOut W‖} (halfDiamondNorm (Fin n) Φ) := by
  obtain ⟨c, A₁, A₂, hc, hA₁, hA₂, h⟩ := exists_channels_of_traceAnnihilating Φ hΦ hΦ0
  rw [halfDiamondNorm_eq_mul hc.le h, ancillaDiamondDist_fin, rectChoi_eq_of_channels h]
  have hc0 : (0 : ℂ) ≤ (c : ℂ) := Complex.zero_le_real.mpr hc.le
  have hci : (0 : ℂ) ≤ ((c⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr hc.le)
  have hcc : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one]
  obtain ⟨⟨W, hW, hWC, hval⟩, hlow⟩ := isLeast_rectDual hA₁ hA₂
  refine ⟨⟨(c : ℂ) • W, hW.smul hc0, by rw [← smul_sub]; exact hWC.smul hc0, ?_⟩, ?_⟩
  · rw [ptraceOut_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, hval]
  · rintro r ⟨W', hW', hWC', rfl⟩
    have h1 := hlow ⟨((c⁻¹ : ℝ) : ℂ) • W', hW'.smul hci, by
      have := hWC'.smul hci
      rwa [smul_sub, smul_smul, hcc, one_smul] at this, rfl⟩
    rw [ptraceOut_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_eq_div, le_div_iff₀ hc] at h1
    linarith

/-- **Primal program for a Hermiticity-preserving, trace-annihilating map**, attained:
`halfDiamondNorm Φ = max { Re tr(J(Φ) X) : 0 ⪯ X ⪯ σ ⊗ 1, σ a density operator }`. -/
theorem isGreatest_halfDiamondNorm_primal :
    IsGreatest {r | ∃ (X : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) (σ : Matrix (Fin n) (Fin n) ℂ),
      X.PosSemidef ∧ IsDensityOperator σ ∧ (σ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) - X).PosSemidef ∧
      r = (rectChoi Φ * X).trace.re} (halfDiamondNorm (Fin n) Φ) := by
  obtain ⟨c, A₁, A₂, hc, hA₁, hA₂, h⟩ := exists_channels_of_traceAnnihilating Φ hΦ hΦ0
  rw [halfDiamondNorm_eq_mul hc.le h, ancillaDiamondDist_fin, rectChoi_eq_of_channels h]
  have hs : ∀ X : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ,
      (((c : ℂ) • (rectChoi (rectKrausMap A₁) - rectChoi (rectKrausMap A₂))) * X).trace.re
        = c * ((rectChoi (rectKrausMap A₁) - rectChoi (rectKrausMap A₂)) * X).trace.re := fun X => by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  obtain ⟨⟨X, σ, hX, hσ, hle, hval⟩, hup⟩ := isGreatest_rectPrimal hA₁ hA₂
  refine ⟨⟨X, σ, hX, hσ, hle, by rw [hs, hval]⟩, ?_⟩
  rintro r ⟨X', σ', hX', hσ', hle', rfl⟩
  rw [hs]
  exact mul_le_mul_of_nonneg_left (hup ⟨X', σ', hX', hσ', hle', rfl⟩) hc.le

/-- The half norm is attained on a pure input. -/
theorem exists_pure_halfDiamondNorm_eq :
    ∃ ψ : Matrix (Fin n × Fin n) (Fin 1) ℂ, ψᴴ * ψ = 1 ∧
      halfDiamondNorm (Fin n) Φ = 1 / 2 * traceNorm (stabMap Φ (ψ * ψᴴ)) := by
  obtain ⟨c, A₁, A₂, hc, -, -, h⟩ := exists_channels_of_traceAnnihilating Φ hΦ hΦ0
  obtain ⟨ψ, hψ, hval⟩ := exists_pure_rectDiamondDist_eq A₁ A₂
  exact ⟨ψ, hψ, by
    rw [halfDiamondNorm_eq_mul hc.le h, ancillaDiamondDist_fin, half_traceNorm_stabMap hc.le h, hval]⟩

/-- Every ancilla of dimension at least `n` gives the same half norm. -/
theorem halfDiamondNorm_eq_of_card_le (hα : n ≤ Fintype.card α) :
    halfDiamondNorm α Φ = halfDiamondNorm (Fin n) Φ := by
  obtain ⟨c, A₁, A₂, hc, -, -, h⟩ := exists_channels_of_traceAnnihilating Φ hΦ hΦ0
  rw [halfDiamondNorm_eq_mul hc.le h, halfDiamondNorm_eq_mul hc.le h,
    ancillaDiamondDist_eq_rectDiamondDist hα, ancillaDiamondDist_fin]

/-- A positive semidefinite input, with any ancilla. -/
theorem half_traceNorm_stabMap_le_of_posSemidef {ρ : Matrix (Fin n × α) (Fin n × α) ℂ}
    (hρ : ρ.PosSemidef) :
    1 / 2 * traceNorm (stabMap Φ ρ) ≤ ρ.trace.re * halfDiamondNorm (Fin n) Φ := by
  obtain ⟨c, A₁, A₂, hc, -, -, h⟩ := exists_channels_of_traceAnnihilating Φ hΦ hΦ0
  rw [halfDiamondNorm_eq_mul hc.le h, ancillaDiamondDist_fin, half_traceNorm_stabMap hc.le h]
  calc c * traceDist (stabOut A₁ ρ) (stabOut A₂ ρ)
      ≤ c * (ρ.trace.re * rectDiamondDist A₁ A₂) :=
        mul_le_mul_of_nonneg_left (traceDist_stabOut_le A₁ A₂ hρ) hc.le
    _ = _ := by ring

/-- A Hermitian input, with any ancilla: split into positive and negative parts. -/
theorem half_traceNorm_stabMap_le_of_isHermitian {H : Matrix (Fin n × α) (Fin n × α) ℂ}
    (hH : H.IsHermitian) :
    1 / 2 * traceNorm (stabMap Φ H) ≤ traceNorm H * halfDiamondNorm (Fin n) Φ := by
  have hsub : stabMap Φ H = stabMap Φ (posPart hH) - stabMap Φ (negPart hH) := by
    ext p q
    rw [Matrix.sub_apply]
    simp only [stabMap]
    rw [← Matrix.sub_apply, ← map_sub]
    conv_lhs => rw [self_eq_posPart_sub_negPart hH]
    rfl
  have htn : traceNorm H = (posPart hH).trace.re + (negPart hH).trace.re := by
    have h1 := traceNorm_hermitian_eq hH
    rw [eigPosSum_eq_re_trace_posPart] at h1
    have h2 := congrArg (fun M => (Matrix.trace M).re) (self_eq_posPart_sub_negPart hH)
    simp only [Matrix.trace_sub, Complex.sub_re] at h2
    linarith
  have hp := half_traceNorm_stabMap_le_of_posSemidef Φ hΦ hΦ0 (posPart_posSemidef hH)
  have hn := half_traceNorm_stabMap_le_of_posSemidef Φ hΦ hΦ0 (negPart_posSemidef hH)
  have ht := traceNorm_triangle (stabMap Φ (posPart hH)) (-stabMap Φ (negPart hH))
  rw [traceNorm_neg, ← sub_eq_add_neg, ← hsub] at ht
  rw [htn, add_mul]
  linarith

/-- **Density operators suffice.** For every input `X` on `ℂⁿ ⊗ ℂ^α`, Hermitian or not,
`½ ‖(Φ ⊗ id)(X)‖₁ ≤ ‖X‖₁ · halfDiamondNorm Φ`. The proof applies
the Hermitian case to `[[0, X], [Xᴴ, 0]]` with the doubled ancilla `α ⊕ α`. -/
theorem half_traceNorm_stabMap_le (X : Matrix (Fin n × α) (Fin n × α) ℂ) :
    1 / 2 * traceNorm (stabMap Φ X) ≤ traceNorm X * halfDiamondNorm (Fin n) Φ := by
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin n × (α ⊕ α)) (Fin n × (α ⊕ α)) ℂ,
      Y = (dilate X).submatrix (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _) := ⟨_, rfl⟩
  have hYh : Y.IsHermitian := by rw [hY]; exact (dilate_isHermitian X).submatrix _
  have hst : stabMap Φ Y = (dilate (stabMap Φ X)).submatrix
      (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _) := by
    have h0 : (Matrix.of fun _ _ => 0 : Matrix (Fin n) (Fin n) ℂ) = 0 := rfl
    ext ⟨y, s⟩ ⟨y', t⟩
    rcases s with s | s <;> rcases t with t | t
    · simp [stabMap, hY, dilate, h0]
    · simp [stabMap, hY, dilate]
    · have h := congrFun (congrFun (hΦ (Matrix.of fun i j => X (i, t) (j, s))) y) y'
      simp only [stabMap, hY, dilate, Matrix.submatrix_apply, Equiv.prodSumDistrib_apply_left,
        Equiv.prodSumDistrib_apply_right, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply]
      exact h
    · simp [stabMap, hY, dilate, h0]
  have h := half_traceNorm_stabMap_le_of_isHermitian Φ hΦ hΦ0 hYh
  rw [hst, traceNorm_reindex_equiv, traceNorm_dilate, hY, traceNorm_reindex_equiv,
    traceNorm_dilate] at h
  linarith

/-- **The usual definition of the diamond norm.** For `Φ` preserving Hermiticity and
annihilating the trace, with an ancilla of dimension at least `n`, the supremum of
`½ ‖(Φ ⊗ id)(X)‖₁` over all `X` with `‖X‖₁ ≤ 1` equals `halfDiamondNorm (Fin n) Φ`. -/
theorem sSup_traceNorm_le_one_eq_halfDiamondNorm (hα : n ≤ Fintype.card α) :
    sSup {d | ∃ X : Matrix (Fin n × α) (Fin n × α) ℂ, traceNorm X ≤ 1 ∧
      d = 1 / 2 * traceNorm (stabMap Φ X)} = halfDiamondNorm (Fin n) Φ := by
  have h0 : 0 ≤ halfDiamondNorm (Fin n) Φ := Real.sSup_nonneg (by
    rintro d ⟨ρ, -, rfl⟩; exact mul_nonneg (by norm_num) (traceNorm_nonneg _))
  have hb : ∀ d ∈ {d | ∃ X : Matrix (Fin n × α) (Fin n × α) ℂ, traceNorm X ≤ 1 ∧
      d = 1 / 2 * traceNorm (stabMap Φ X)}, d ≤ halfDiamondNorm (Fin n) Φ := by
    rintro d ⟨X, hX, rfl⟩
    exact (half_traceNorm_stabMap_le Φ hΦ hΦ0 X).trans (mul_le_of_le_one_left h0 hX)
  refine le_antisymm (Real.sSup_le hb h0) ?_
  rw [← halfDiamondNorm_eq_of_card_le (α := α) Φ hΦ hΦ0 hα]
  refine Real.sSup_le ?_ (Real.sSup_nonneg (by
    rintro d ⟨ρ, -, rfl⟩; exact mul_nonneg (by norm_num) (traceNorm_nonneg _)))
  rintro d ⟨ρ, hρ, rfl⟩
  exact le_csSup ⟨_, hb⟩ ⟨ρ, (traceNorm_density_eq_one hρ).le, rfl⟩

end Programs

/-- **`rectDiamondDist` of two channels is half the diamond norm of their difference** in the usual
definition: the supremum over all inputs on `ℂⁿ ⊗ ℂⁿ` (ancilla of the input dimension), Hermitian
or not, of trace norm at most one. -/
theorem rectDiamondDist_eq_sSup_traceNorm_le_one [NeZero n]
    {A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ} {A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ}
    (hA₁ : IsRectKrausChannel A₁) (hA₂ : IsRectKrausChannel A₂) :
    rectDiamondDist A₁ A₂
      = sSup {d | ∃ X : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, traceNorm X ≤ 1 ∧
          d = 1 / 2 * traceNorm (stabOut A₁ X - stabOut A₂ X)} := by
  have : NeZero k := hA₁.neZero
  let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    { toFun := fun X => rectKrausMap A₁ X - rectKrausMap A₂ X
      map_add' := fun X Y => by
        simp only [rectKrausMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]; abel
      map_smul' := fun c X => by
        simp only [rectKrausMap, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_sub,
          RingHom.id_apply] }
  have hst : ∀ X : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ,
      stabMap Φ X = stabOut A₁ X - stabOut A₂ X := fun X => by
    rw [← stabMap_rectKrausMap, ← stabMap_rectKrausMap]; rfl
  have h := sSup_traceNorm_le_one_eq_halfDiamondNorm (α := Fin n) Φ
    (fun X => by
      change rectKrausMap A₁ Xᴴ - rectKrausMap A₂ Xᴴ = (rectKrausMap A₁ X - rectKrausMap A₂ X)ᴴ
      rw [rectKrausMap_conjTranspose, rectKrausMap_conjTranspose, Matrix.conjTranspose_sub])
    (fun X => by
      change (rectKrausMap A₁ X - rectKrausMap A₂ X).trace = 0
      rw [Matrix.trace_sub, trace_rectKrausMap hA₁, trace_rectKrausMap hA₂, sub_self])
    (by rw [Fintype.card_fin])
  simp only [hst] at h
  rw [h]
  exact (halfDiamondNorm_sub A₁ A₂).symm

/-- **Trace annihilation cannot be dropped from the dual program.** The identity map preserves Hermiticity; its half norm
is `1/2` and the dual program has value `1`, in every dimension `n ≥ 1`. -/
theorem halfDiamondNorm_id_and_dual [NeZero n] :
    halfDiamondNorm (Fin n) (LinearMap.id : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] _) = 1 / 2 ∧
      sInf {r | ∃ W : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, W.PosSemidef ∧
        (W - rectChoi (LinearMap.id : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] _)).PosSemidef ∧
        r = ‖ptraceOut W‖} = 1 := by
  have h : ∀ X, (LinearMap.id : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] _) X
      = ((1 : ℝ) : ℂ) • (rectKrausMap (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ)) X
          - rectKrausMap (zeroKraus n) X) := fun X => by
    simp [rectKrausMap, unitaryKraus, zeroKraus]
  constructor
  · rw [halfDiamondNorm_eq_mul zero_le_one h, one_mul, ancillaDiamondDist_fin]
    exact diamondDist_id_zero
  · rw [rectChoi_eq_of_channels h, Complex.ofReal_one, one_smul]
    exact choiDualValue_id_zero

end SKEFTHawking.QuantumNetwork
