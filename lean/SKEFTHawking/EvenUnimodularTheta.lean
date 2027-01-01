import Mathlib
import SKEFTHawking.EvenUnimodularRanks

/-!
# Theta functions of even unimodular forms as level-one modular forms

`A` is the Gram matrix of a positive-definite even unimodular form of rank `d`, and
`Θ_A(τ) = ∑_v exp(iπτ vᵀAv)` is the theta function `latticeTheta` of this library.

* `thetaForm`: `Θ_A` as an element of Mathlib's `ModularForm 𝒮ℒ w` with `d = 2 w`. Its `n`-th
  `q`-coefficient is the number of vectors with `vᵀAv = 2n` (`thetaForm_qExpansion_coeff`), and the
  constant coefficient is `1`.
* Rank 8: `Θ_A = E₄`, so there are `240 σ₃(n)` vectors of norm `2n`, and 240 of norm 2
  (`theta_rank_eight`, `vectorCount_rank_eight`, `vectorCount_two_rank_eight`).
* Rank 16: `Θ_A = E₄² = E₈`, so there are `480 σ₇(n)` vectors of norm `2n`, and 480 of norm 2. Any
  two forms have the same theta function (`theta_rank_sixteen`, `E₄sq_eq_E_eight`,
  `vectorCount_rank_sixteen`, `vectorCount_two_rank_sixteen`, `theta_rank_sixteen_unique`).
* Rank 24: `Θ_A = E₄³ + (N₂ - 720) Δ`, where `N₂` is the number of vectors of norm 2
  (`theta_rank_twentyfour`), so two forms have the same theta function exactly when they have the
  same `N₂` (`theta_rank_twentyfour_eq_iff`). The character `Θ_A / η²⁴` minus `q⁻¹` tends to
  `N₂ + 24` at the cusp (`latticeCharacter_rank_twentyfour_tendsto`).
* `N` copies of the `E₈` lattice have theta function `E₄^N` (`theta_e8Sum`). For three copies the
  character is `E₄³ / Δ`, with constant term `744` (`latticeCharacter_e8Sum_three`,
  `latticeCharacter_e8Sum_three_tendsto`).

In `Θ_A = E₄² = E₈` the symbol `E₈` is the Eisenstein series of weight 8, not the lattice.

All of this is classical (Hecke, Witt; see Serre, *A Course in Arithmetic*, Ch. VII, §6). No
novelty is claimed. Not new in Lean either: Tau Ceti
(`TauCeti/NumberTheory/ModularForms/ThetaSeries/`) has the level-one form, the rank 8, 16 and 24
identities and the vector counts on `ZLattice`. Tau Ceti is not a dependency; this is an independent
proof on this project's matrix carrier.

The statements concern theta functions of lattices, not Standard Model fermions. Equality of
the theta functions of two forms of rank 16 does not make the forms isometric: `D₁₆⁺` and `E₈ ⊕ E₈`
are a counterexample (`EvenUnimodularD16.lean`).
-/

namespace SKEFTHawking.EvenUnimodularTheta

open Matrix Complex UpperHalfPlane ModularForm EvenUnimodularRanks Filter
open scoped Real MatrixGroups Topology Manifold ArithmeticFunction.sigma

local notation "𝕢" => Function.Periodic.qParam

variable {d : ℕ}

/-! ## Counting vectors -/

/-- The number of integer vectors with `vᵀAv = m`. For a positive-definite even unimodular form the
set is finite (`finite_norm_eq`); for an infinite set `Nat.card` is 0. -/
noncomputable def vectorCount (A : Matrix (Fin d) (Fin d) ℤ) (m : ℤ) : ℕ :=
  Nat.card {v : Fin d → ℤ // v ⬝ᵥ A *ᵥ v = m}

/-- The real quadratic form of `latticeTheta` is the cast of the integer one. -/
theorem quad_cast (A : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℤ) :
    ((fun i => (v i : ℝ)) ⬝ᵥ (A.map (Int.cast : ℤ → ℝ)) *ᵥ fun i => (v i : ℝ)) =
      ((v ⬝ᵥ A *ᵥ v : ℤ) : ℝ) := by
  simp [dotProduct, mulVec]

/-- A positive-definite form is positive on nonzero integer vectors. -/
theorem quad_pos {A : Matrix (Fin d) (Fin d) ℤ} (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef)
    {v : Fin d → ℤ} (hv : v ≠ 0) : 0 < v ⬝ᵥ A *ᵥ v := by
  have hv' : (fun i => (v i : ℝ)) ≠ 0 := fun h => hv (funext fun i => by simpa using congrFun h i)
  have h := hpd.dotProduct_mulVec_pos hv'
  rw [star_trivial, quad_cast] at h
  exact_mod_cast h

/-- A positive-definite form is nonnegative on integer vectors. -/
theorem quad_nonneg {A : Matrix (Fin d) (Fin d) ℤ} (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef)
    (v : Fin d → ℤ) : 0 ≤ v ⬝ᵥ A *ᵥ v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (quad_pos hpd hv).le

/-- Half of `vᵀAv`, as a natural number. -/
def halfNorm (A : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℤ) : ℕ := (v ⬝ᵥ A *ᵥ v / 2).toNat

/-- For a positive-definite even unimodular form, `vᵀAv = 2 * halfNorm A v`. -/
theorem halfNorm_spec {A : Matrix (Fin d) (Fin d) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (v : Fin d → ℤ) :
    v ⬝ᵥ A *ᵥ v = 2 * (halfNorm A v : ℤ) := by
  obtain ⟨m, hm⟩ := even_lattice_heven A hA.1 hA.2.2 v
  rw [quad_cast] at hm
  have hm' : v ⬝ᵥ A *ᵥ v = 2 * m := by exact_mod_cast hm
  have := quad_nonneg hpd v
  unfold halfNorm
  omega

/-- The term of the theta series at `v` is `q ^ halfNorm A v`. -/
theorem theta_term {A : Matrix (Fin d) (Fin d) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℂ) (v : Fin d → ℤ) :
    cexp (π * I * τ * ((((fun i => (v i : ℝ)) ⬝ᵥ (A.map (Int.cast : ℤ → ℝ)) *ᵥ
      (fun i => (v i : ℝ))) : ℝ) : ℂ)) = 𝕢 1 τ ^ halfNorm A v := by
  rw [quad_cast, halfNorm_spec hA hpd, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- Finitely many vectors have a given half norm. -/
theorem finite_halfNorm_eq {A : Matrix (Fin d) (Fin d) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (n : ℕ) : Finite {v // halfNorm A v = n} := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  have h := ((summable_gram_gaussian _ hpd I (by simp)).congr (theta_term hA hpd I)).comp_injective
    (Subtype.val_injective (p := fun v => halfNorm A v = n))
  have h' : Summable fun _ : {v // halfNorm A v = n} => 𝕢 1 I ^ n :=
    h.congr fun v => by simp [v.2]
  exact pow_ne_zero n (Complex.exp_ne_zero _) ((summable_const_iff _).1 h')

/-- The vectors of half norm `n` are counted by `vectorCount A (2 * n)`. -/
theorem card_halfNorm_eq {A : Matrix (Fin d) (Fin d) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (n : ℕ) :
    Nat.card {v // halfNorm A v = n} = vectorCount A (2 * n) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun v => by
    have := halfNorm_spec hA hpd v
    omega)

/-- Every positive-definite even unimodular form has finitely many vectors of each norm. -/
theorem finite_norm_eq {A : Matrix (Fin d) (Fin d) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (m : ℤ) :
    Finite {v : Fin d → ℤ // v ⬝ᵥ A *ᵥ v = m} := by
  have := finite_halfNorm_eq hA hpd (m / 2).toNat
  refine Finite.of_injective (β := {v // halfNorm A v = (m / 2).toNat})
    (fun v => ⟨v.1, by rw [halfNorm, v.2]⟩) fun v w h => Subtype.ext ?_
  simpa using h

/-- **The theta function counts vectors**: `Θ_A(τ) = ∑ₙ #{v : vᵀAv = 2n} qⁿ` with `q = e^{2πiτ}`. -/
theorem hasSum_vectorCount {A : Matrix (Fin d) (Fin d) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) :
    HasSum (fun n : ℕ => (vectorCount A (2 * n) : ℂ) • 𝕢 1 τ ^ n)
      (latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ) := by
  have h := hasSum_latticeTheta _ hpd (τ : ℂ) τ.im_pos
  simp only [theta_term hA hpd] at h
  refine ((Equiv.sigmaFiberEquiv (halfNorm A)).hasSum_iff.2 h).sigma fun n => ?_
  have := finite_halfNorm_eq hA hpd n
  have := Fintype.ofFinite {v // halfNorm A v = n}
  have hs := hasSum_fintype fun _ : {v // halfNorm A v = n} => 𝕢 1 (τ : ℂ) ^ n
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_halfNorm_eq hA hpd,
    nsmul_eq_mul] at hs
  refine hs.congr_fun fun v => ?_
  simp [Equiv.sigmaFiberEquiv, v.2]

/-- The only vector of norm zero is zero. -/
theorem vectorCount_zero {A : Matrix (Fin d) (Fin d) ℤ}
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) : vectorCount A 0 = 1 := by
  have : Unique {v : Fin d → ℤ // v ⬝ᵥ A *ᵥ v = 0} :=
    { default := ⟨0, by simp⟩
      uniq := fun v => Subtype.ext <| by
        by_contra hv
        exact (quad_pos hpd hv).ne' v.2 }
  exact Nat.card_unique

/-! ## The theta function as a modular form -/

/-- The theta function of a positive-definite form is holomorphic on the upper half-plane. -/
theorem differentiableOn_latticeTheta {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    DifferentiableOn ℂ (latticeTheta G) {z | 0 < z.im} := by
  intro z hz
  have hz' : 0 < z.im / 2 := half_pos hz
  have hopen : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const continuous_im
  have hu := (summable_gram_gaussian G hG (I * (z.im / 2 : ℝ)) (by simpa using hz')).norm
  refine (DifferentiableOn.differentiableAt (s := {w : ℂ | z.im / 2 < w.im}) ?_
    (hopen.mem_nhds (show z.im / 2 < z.im from half_lt_self hz))).differentiableWithinAt
  refine differentiableOn_tsum_of_summable_norm hu (fun v => by fun_prop) hopen fun v w hw => ?_
  have hQ : 0 ≤ (fun i => (v i : ℝ)) ⬝ᵥ G *ᵥ fun i => (v i : ℝ) := by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg fun i => (v i : ℝ)
  generalize (fun i => (v i : ℝ)) ⬝ᵥ G *ᵥ (fun i => (v i : ℝ)) = Q at hQ
  rw [Complex.norm_exp, Complex.norm_exp, Real.exp_le_exp]
  have hw' : z.im / 2 < w.im := hw
  have := mul_le_mul_of_nonneg_left hw'.le (mul_nonneg Real.pi_pos.le hQ)
  have hl : ((π : ℂ) * I * w * Q).re = -(π * w.im * Q) := by
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hr : ((π : ℂ) * I * (I * ((z.im / 2 : ℝ) : ℂ)) * Q).re = -(π * (z.im / 2) * Q) := by
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hl, hr]
  linarith

/-- The theta function is invariant under the weight `w = d / 2` action of `S`. -/
theorem theta_slash_S {A : Matrix (Fin d) (Fin d) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) {w : ℤ} (hw : (d : ℤ) = 2 * w) :
    (fun τ : ℍ => latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ) ∣[w] ModularGroup.S =
      fun τ : ℍ => latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ := by
  obtain ⟨k, rfl⟩ := eight_dvd_rank A hA.1 hA.2.1 hpd hA.2.2
  obtain rfl : w = ((4 * k : ℕ) : ℤ) := by push_cast at hw ⊢; omega
  ext τ
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [SL_slash_apply, UpperHalfPlane.modular_S_smul, ModularGroup.denom_S]
  have hS := latticeTheta_S_self A hA.1 hA.2.1 hpd τ.im_pos
  have h1 : ((τ : ℂ) / I) ^ (((8 * k : ℕ) : ℂ) / 2) = (τ : ℂ) ^ (4 * k) := by
    rw [show (((8 * k : ℕ) : ℂ) / 2) = ((4 * k : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast,
      div_pow, pow_mul I, I_pow_four, one_pow, div_one]
  rw [h1] at hS
  have h2 : (-(τ : ℂ))⁻¹ = -1 / τ := by rw [neg_div, one_div, inv_neg]
  simp only [h2]
  rw [hS, _root_.zpow_neg, zpow_natCast]
  field_simp

/-- The theta function is invariant under the action of `T`, in every weight. -/
theorem theta_slash_T {A : Matrix (Fin d) (Fin d) ℤ} (hA : IsEvenUnimodular A) (w : ℤ) :
    (fun τ : ℍ => latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ) ∣[w] ModularGroup.T =
      fun τ : ℍ => latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ := by
  ext τ
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
  have h := latticeTheta_T_int A hA.1 hA.2.2 τ
  simp [denom, ModularGroup.T, add_comm (1 : ℂ), h]

/-- **The theta function of a positive-definite even unimodular form of rank `d = 2w` is a modular
form of weight `w` for `SL(2, ℤ)`.** (The rank is a multiple of 8, so `w` is a multiple of 4.) -/
noncomputable def thetaForm (A : Matrix (Fin d) (Fin d) ℤ) (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (w : ℤ) (hw : (d : ℤ) = 2 * w) :
    ModularForm 𝒮ℒ w where
  toFun τ := latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ
  slash_action_eq' γ hγ := by
    obtain ⟨γ, rfl⟩ := hγ
    exact SlashInvariantForm.slash_action_generators_SL2Z (theta_slash_S hA hpd hw)
      (theta_slash_T hA w) γ
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine (differentiableOn_latticeTheta hpd).congr fun z hz => ?_
    simp [ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z (theta_slash_S hA hpd hw)
      (theta_slash_T hA w)]
    exact isBoundedAtImInfty_of_hasSum_qExpansion one_pos (hasSum_vectorCount hA hpd)

/-- The values of `thetaForm` are those of `latticeTheta`. -/
theorem thetaForm_apply {A : Matrix (Fin d) (Fin d) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) {w : ℤ} (hw : (d : ℤ) = 2 * w) (τ : ℍ) :
    thetaForm A hA hpd w hw τ = latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ := rfl

/-- **The `n`-th `q`-coefficient is the number of vectors of norm `2n`.** -/
theorem thetaForm_qExpansion_coeff {A : Matrix (Fin d) (Fin d) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) {w : ℤ} (hw : (d : ℤ) = 2 * w) (n : ℕ) :
    (qExpansion 1 (thetaForm A hA hpd w hw)).coeff n = vectorCount A (2 * n) :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (f := thetaForm A hA hpd w hw) (hasSum_vectorCount hA hpd) n).symm

/-- The constant `q`-coefficient of `thetaForm` is `1`. -/
theorem thetaForm_qExpansion_coeff_zero {A : Matrix (Fin d) (Fin d) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) {w : ℤ} (hw : (d : ℤ) = 2 * w) :
    (qExpansion 1 (thetaForm A hA hpd w hw)).coeff 0 = 1 := by
  rw [thetaForm_qExpansion_coeff]
  simp [vectorCount_zero hpd]

/-- Two level-one forms of weight `k` agree if their `q`-coefficients agree up to `k / 12`. -/
theorem eq_of_coeff_eq {k : ℤ} {f g : ModularForm 𝒮ℒ k}
    (h : ∀ n < k.toNat / 12 + 1, (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) : f = g := by
  rw [← sub_eq_zero]
  refine sturm_bound_levelOne (lt_of_lt_of_le ?_ (PowerSeries.nat_le_order _ (k.toNat / 12 + 1)
    fun n hn => ?_))
  · exact_mod_cast Nat.lt_succ_self _
  · rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub,
      h n hn, sub_self]

/-! ## Powers of `E₄` -/

/-- The constant `q`-coefficient of `E₄` is `1`. -/
theorem E₄_coeff_zero : (qExpansion 1 E₄).coeff 0 = 1 :=
  EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩

/-- `E₄²` as a form of weight 8. -/
noncomputable def E₄sq : ModularForm 𝒮ℒ 8 := ModularForm.mcast (by norm_num) (E₄.pow 2)

/-- `E₄³` as a form of weight 12. -/
noncomputable def E₄cube : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₄.pow 3)

/-- The values of `E₄sq` are `E₄(τ)²`. -/
theorem E₄sq_apply (τ : ℍ) : E₄sq τ = E₄ τ ^ 2 := congrFun (ModularForm.coe_pow E₄ 2) τ

/-- The values of `E₄cube` are `E₄(τ)³`. -/
theorem E₄cube_apply (τ : ℍ) : E₄cube τ = E₄ τ ^ 3 :=
  congrFun (ModularForm.coe_pow E₄ 3) τ

/-- The `q`-expansion of `E₄sq` is the square of that of `E₄`. -/
theorem qExpansion_E₄sq : qExpansion 1 E₄sq = qExpansion 1 E₄ ^ 2 :=
  ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₄ 2

/-- The `q`-expansion of `E₄cube` is the cube of that of `E₄`. -/
theorem qExpansion_E₄cube : qExpansion 1 E₄cube = qExpansion 1 E₄ ^ 3 :=
  ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₄ 3

/-- The constant `q`-coefficient of `E₄²` is `1`. -/
theorem E₄sq_coeff_zero : (qExpansion 1 E₄sq).coeff 0 = 1 := by
  rw [qExpansion_E₄sq]
  simp [pow_two, PowerSeries.coeff_mul, E₄_coeff_zero, -PowerSeries.coeff_zero_eq_constantCoeff]

/-- The first `q`-coefficient of `E₄²` is `480`. -/
theorem E₄sq_coeff_one : (qExpansion 1 E₄sq).coeff 1 = 480 := by
  rw [qExpansion_E₄sq]
  norm_num [pow_two, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_coeff_zero,
    E₄_qExpansion_coeff_one, -PowerSeries.coeff_zero_eq_constantCoeff]

/-- The constant `q`-coefficient of `E₄³` is `1`. -/
theorem E₄cube_coeff_zero : (qExpansion 1 E₄cube).coeff 0 = 1 := by
  rw [qExpansion_E₄cube]
  simp [pow_succ, PowerSeries.coeff_mul, E₄_coeff_zero, -PowerSeries.coeff_zero_eq_constantCoeff]

/-- The first `q`-coefficient of `E₄³` is `720`. -/
theorem E₄cube_coeff_one : (qExpansion 1 E₄cube).coeff 1 = 720 := by
  rw [qExpansion_E₄cube]
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_coeff_zero,
    E₄_qExpansion_coeff_one, -PowerSeries.coeff_zero_eq_constantCoeff]

/-! ## Rank 8 -/

/-- **Rank 8**, as an equality of modular forms: `thetaForm = E₄`. -/
theorem thetaForm_rank_eight {A : Matrix (Fin 8) (Fin 8) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) : thetaForm A hA hpd 4 (by norm_num) = E₄ :=
  eq_of_coeff_eq fun n hn => by
    obtain rfl : n = 0 := by simpa using hn
    rw [thetaForm_qExpansion_coeff_zero, E₄_coeff_zero]

/-- **Rank 8**: the theta function of every positive-definite even unimodular form is `E₄`. -/
theorem theta_rank_eight {A : Matrix (Fin 8) (Fin 8) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) :
    latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ = E₄ τ := by
  rw [← thetaForm_rank_eight hA hpd, thetaForm_apply]

/-- **Rank 8**: there are `240 σ₃(n)` vectors of norm `2n`, for every `n ≥ 1`. -/
theorem vectorCount_rank_eight {A : Matrix (Fin 8) (Fin 8) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) {n : ℕ} (hn : n ≠ 0) :
    vectorCount A (2 * n) = 240 * σ 3 n := by
  have h := thetaForm_qExpansion_coeff hA hpd (w := 4) (by norm_num) n
  rw [thetaForm_rank_eight hA hpd, EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩, ite_eq_right hn,
    show bernoulli 4 = -1 / 30 by decide +kernel] at h
  norm_num at h
  exact_mod_cast h.symm

/-- **Rank 8**: every positive-definite even unimodular form has exactly 240 vectors of norm 2. -/
theorem vectorCount_two_rank_eight {A : Matrix (Fin 8) (Fin 8) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) : vectorCount A 2 = 240 := by
  simpa using vectorCount_rank_eight hA hpd one_ne_zero

/-! ## Rank 16 -/

/-- **Rank 16**, as an equality of modular forms: `thetaForm = E₄²`. -/
theorem thetaForm_rank_sixteen {A : Matrix (Fin 16) (Fin 16) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) : thetaForm A hA hpd 8 (by norm_num) = E₄sq :=
  eq_of_coeff_eq fun n hn => by
    obtain rfl : n = 0 := by simpa using hn
    rw [thetaForm_qExpansion_coeff_zero, E₄sq_coeff_zero]

/-- **Rank 16**: the theta function of every positive-definite even unimodular form is `E₄²`. -/
theorem theta_rank_sixteen {A : Matrix (Fin 16) (Fin 16) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) :
    latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ = E₄ τ ^ 2 := by
  rw [← E₄sq_apply, ← thetaForm_rank_sixteen hA hpd, thetaForm_apply]

/-- `E₄² = E₈`, where `E₈` is the normalized Eisenstein series of weight 8. -/
theorem E₄sq_eq_E_eight : E₄sq = ModularForm.E (k := 8) (by norm_num) :=
  eq_of_coeff_eq fun n hn => by
    obtain rfl : n = 0 := by simpa using hn
    rw [E₄sq_coeff_zero, EisensteinSeries.E_qExpansion_coeff_zero _ ⟨4, rfl⟩]

/-- **Rank 16**: there are `480 σ₇(n)` vectors of norm `2n`, for every `n ≥ 1`. -/
theorem vectorCount_rank_sixteen {A : Matrix (Fin 16) (Fin 16) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) {n : ℕ} (hn : n ≠ 0) :
    vectorCount A (2 * n) = 480 * σ 7 n := by
  have h := thetaForm_qExpansion_coeff hA hpd (w := 8) (by norm_num) n
  rw [thetaForm_rank_sixteen hA hpd, E₄sq_eq_E_eight,
    EisensteinSeries.E_qExpansion_coeff _ ⟨4, rfl⟩, ite_eq_right hn,
    show bernoulli 8 = -1 / 30 by decide +kernel] at h
  norm_num at h
  exact_mod_cast h.symm

/-- **Rank 16**: every positive-definite even unimodular form has exactly 480 vectors of norm 2. -/
theorem vectorCount_two_rank_sixteen {A : Matrix (Fin 16) (Fin 16) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) : vectorCount A 2 = 480 := by
  simpa using vectorCount_rank_sixteen hA hpd one_ne_zero

/-- **Rank 16**: any two positive-definite even unimodular forms have the same theta function.
They need not be isometric: see `EvenUnimodularD16.lean`. -/
theorem theta_rank_sixteen_unique {A B : Matrix (Fin 16) (Fin 16) ℤ} (hA : IsEvenUnimodular A)
    (hpdA : (A.map (Int.cast : ℤ → ℝ)).PosDef) (hB : IsEvenUnimodular B)
    (hpdB : (B.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) :
    latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ = latticeTheta (B.map (Int.cast : ℤ → ℝ)) τ := by
  rw [theta_rank_sixteen hA hpdA, theta_rank_sixteen hB hpdB]

/-! ## Rank 24 -/

/-- **Rank 24**: `Θ_A = E₄³ + (N₂ - 720) Δ`, where `N₂` is the number of vectors of norm 2. -/
theorem theta_rank_twentyfour {A : Matrix (Fin 24) (Fin 24) ℤ} (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) :
    latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ =
      E₄ τ ^ 3 + ((vectorCount A 2 : ℂ) - 720) * discriminant τ := by
  have key : thetaForm A hA hpd 12 (by norm_num) =
      E₄cube + ((vectorCount A 2 : ℂ) - 720) • (CuspForm.discriminant : ModularForm 𝒮ℒ 12) := by
    refine eq_of_coeff_eq fun n hn => ?_
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_add,
      PowerSeries.coeff_smul]
    have hΔ0 : (qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).coeff 0 = 0 :=
      CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
    have hΔ1 : (qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).coeff 1 = 1 :=
      discriminant_qExpansion_coeff_one
    have hn' : n < 2 := by simpa using hn
    interval_cases n
    · rw [thetaForm_qExpansion_coeff_zero, hΔ0, E₄cube_coeff_zero]; simp
    · rw [thetaForm_qExpansion_coeff, hΔ1, E₄cube_coeff_one]; simp
  have h := DFunLike.congr_fun key τ
  rw [thetaForm_apply] at h
  rw [h, ← E₄cube_apply]
  rfl

/-- **Rank 24: the number of vectors of norm 2 determines the theta function.** Two forms have the
same value of the theta function at a point `τ`, whichever it is, exactly when they have the same
number of vectors of norm 2. Nothing is said about whether the forms are isometric. -/
theorem theta_rank_twentyfour_eq_iff {A B : Matrix (Fin 24) (Fin 24) ℤ} (hA : IsEvenUnimodular A)
    (hpdA : (A.map (Int.cast : ℤ → ℝ)).PosDef) (hB : IsEvenUnimodular B)
    (hpdB : (B.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) :
    latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ = latticeTheta (B.map (Int.cast : ℤ → ℝ)) τ ↔
      vectorCount A 2 = vectorCount B 2 := by
  rw [theta_rank_twentyfour hA hpdA, theta_rank_twentyfour hB hpdB, add_right_inj,
    mul_left_inj' (discriminant_ne_zero τ), sub_left_inj, Nat.cast_inj]

/-- The second `q`-coefficient of `Δ` is `-24`. -/
theorem discriminant_coeff_two : (qExpansion 1 discriminant).coeff 2 = -24 := by
  have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
  have hb6 : bernoulli 6 = 1 / 42 := by decide +kernel
  have h4 : (qExpansion 1 E₄).coeff 2 = 2160 := by
    rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩, hb4,
      show σ (4 - 1) 2 = 9 by decide +kernel]
    norm_num
  have h6 : (qExpansion 1 E₆).coeff 2 = -16632 := by
    rw [EisensteinSeries.E_qExpansion_coeff _ ⟨3, rfl⟩, hb6,
      show σ (6 - 1) 2 = 33 by decide +kernel]
    norm_num
  have h60 : (qExpansion 1 E₆).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩
  let E₆sq : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₆.pow 2)
  have hq6 : qExpansion 1 E₆sq = qExpansion 1 E₆ ^ 2 :=
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₆ 2
  have hf : (discriminant : ℍ → ℂ) = (1 / 1728 : ℂ) • ⇑(E₄cube - E₆sq) := by
    ext τ
    have h6' : E₆sq τ = E₆ τ ^ 2 := congrFun (ModularForm.coe_pow E₆ 2) τ
    rw [discriminant_eq_E₄_cube_sub_E₆_sq, Pi.smul_apply, _root_.sub_apply, E₄cube_apply, h6',
      smul_eq_mul]
    ring
  rw [hf, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, hq6, qExpansion_E₄cube]
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_coeff_zero, h60, h4,
    h6, E₄_qExpansion_coeff_one, E₆_qExpansion_coeff_one, -PowerSeries.coeff_zero_eq_constantCoeff]

/-- Dividing a power series without constant term by `q`. -/
theorem hasSum_div_of_coeff_zero {c : ℕ → ℂ} {q S : ℂ} (hq : q ≠ 0) (h0 : c 0 = 0)
    (h : HasSum (fun n => c n • q ^ n) S) : HasSum (fun n => c (n + 1) • q ^ n) (S / q) := by
  have h1 := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one, h0, zero_smul, sub_zero] at h1
  refine (h1.div_const q).congr_fun fun n => ?_
  simp only [smul_eq_mul, pow_succ]
  field_simp

/-- **Rank 24, constant term of the character**: `Θ_A / η²⁴ - q⁻¹` tends to `N₂ + 24` at the
cusp. -/
theorem latticeCharacter_rank_twentyfour_tendsto {A : Matrix (Fin 24) (Fin 24) ℤ}
    (hA : IsEvenUnimodular A) (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) :
    Tendsto (fun τ : ℍ => latticeCharacter A τ - (𝕢 1 τ)⁻¹) atImInfty
      (𝓝 ((vectorCount A 2 : ℂ) + 24)) := by
  have hq : ∀ τ : ℍ, 𝕢 1 (τ : ℂ) ≠ 0 := fun τ => Complex.exp_ne_zero _
  set a : ℕ → ℂ := fun n => vectorCount A (2 * n) with ha
  set b : ℕ → ℂ := fun n => (qExpansion 1 discriminant).coeff n with hb
  have ha0 : a 0 = 1 := by simp [ha, vectorCount_zero hpd]
  have ha1 : a 1 = vectorCount A 2 := by simp [ha]
  have hb0 : b 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have hb1 : b 1 = 1 := discriminant_qExpansion_coeff_one
  have hb2 : b 2 = -24 := discriminant_coeff_two
  have hB : ∀ τ : ℍ, HasSum (fun n => b n • 𝕢 1 τ ^ n) (discriminant τ) := fun τ =>
    ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL τ
  have hB' := fun τ : ℍ => hasSum_div_of_coeff_zero (hq τ) hb0 (hB τ)
  have hC : ∀ τ : ℍ, HasSum (fun n => (a n - b (n + 1)) • 𝕢 1 τ ^ n)
      (latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ - discriminant τ / 𝕢 1 τ) := fun τ =>
    ((hasSum_vectorCount hA hpd τ).sub (hB' τ)).congr_fun fun n => by simp [ha, sub_mul]
  have hC' := fun τ : ℍ => hasSum_div_of_coeff_zero (c := fun n => a n - b (n + 1)) (hq τ)
    (by simp [ha0, hb1]) (hC τ)
  have hnum := tendsto_atImInfty_of_hasSum_qExpansion one_pos hC'
  have hden := tendsto_atImInfty_of_hasSum_qExpansion one_pos hB'
  have hlim := hnum.div hden (by simp [hb1])
  have hval : (a (0 + 1) - b (0 + 1 + 1)) / b (0 + 1) = (vectorCount A 2 : ℂ) + 24 := by
    simp [ha1, hb1, hb2]
  rw [hval] at hlim
  refine hlim.congr fun τ => ?_
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hc : latticeCharacter A τ =
    latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ / discriminant τ := rfl
  have := hq τ
  simp only [Pi.div_apply]
  rw [hc]
  field_simp

/-! ## Copies of `E₈` -/

/-- For an absolutely summable `F`, the product of `N` copies of `F` is absolutely summable over
`Fin N → β`, and its sum is `(∑ F)^N`. For `β = ℤ` see `summable_normprod_pi` and
`tsum_pi_eq_prod_tsum` in `LatticeTheta.lean`, which allow a different function in each
coordinate. -/
theorem summable_and_tsum_prod_pi {β : Type*} {F : β → ℂ} (hF : Summable fun b => ‖F b‖) (N : ℕ) :
    Summable (fun w : Fin N → β => ‖∏ i, F (w i)‖) ∧
      ∑' w : Fin N → β, ∏ i, F (w i) = (∑' b, F b) ^ N := by
  induction N with
  | zero => exact ⟨(hasSum_fintype _).summable, by simp⟩
  | succ N ih =>
    have hs : ∀ p : β × (Fin N → β), ∏ i, F (Fin.consEquiv (fun _ => β) p i) =
        F p.1 * ∏ i, F (p.2 i) := fun p => by simp [Fin.prod_univ_succ, Fin.consEquiv]
    constructor
    · rw [← (Fin.consEquiv fun _ : Fin (N + 1) => β).summable_iff]
      refine (hF.mul_norm ih.1).congr fun p => ?_
      simp only [Function.comp_apply, hs]
    · rw [← (Fin.consEquiv fun _ : Fin (N + 1) => β).tsum_eq]
      simp only [hs]
      rw [← tsum_mul_tsum_of_summable_norm hF ih.1, ih.2, pow_succ']

/-- The sum of `N` copies of `E₈` is even and unimodular. -/
theorem e8Sum_evenUnimodular (N : ℕ) : IsEvenUnimodular (e8Sum N) :=
  ⟨e8Sum_symm N, e8Sum_unimodular N, e8Sum_even N⟩

/-- Vectors of `ℤ^{8N}` as `N` vectors of `ℤ⁸`. -/
def blockEquiv (N : ℕ) : (Fin (8 * N) → ℤ) ≃ (Fin N → Fin 8 → ℤ) where
  toFun v k i := v (finProdFinEquiv (i, k))
  invFun w j := w (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1
  left_inv v := funext fun j => congrArg v (finProdFinEquiv.apply_symm_apply j)
  right_inv w := by ext k i; simp

/-- The form of `N` copies of `E₈` is the sum of the forms of the blocks. -/
theorem e8Sum_quad (N : ℕ) (v : Fin (8 * N) → ℤ) :
    v ⬝ᵥ e8Sum N *ᵥ v = ∑ k, blockEquiv N v k ⬝ᵥ E8lit *ᵥ blockEquiv N v k := by
  simp only [dotProduct, mulVec, blockEquiv, Equiv.coe_fn_mk]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [e8Sum, blockDiagonal_apply]

/-- **The theta function of `N` copies of `E₈` is `E₄^N`.** -/
theorem theta_e8Sum (N : ℕ) (τ : ℍ) :
    latticeTheta ((e8Sum N).map (Int.cast : ℤ → ℝ)) τ = E₄ τ ^ N := by
  have hs :=
    (summable_gram_gaussian (E8lit.map (Int.cast : ℤ → ℝ)) e8r_posDef (τ : ℂ) τ.im_pos).norm
  rw [← theta_rank_eight e8lit_even_unimodular e8r_posDef τ, latticeTheta, latticeTheta,
    ← (summable_and_tsum_prod_pi hs N).2, ← (blockEquiv N).tsum_eq]
  refine tsum_congr fun v => ?_
  rw [← Complex.exp_sum, quad_cast, e8Sum_quad]
  simp only [quad_cast]
  push_cast
  rw [Finset.mul_sum]

/-- Two copies of `E₈` have `480 σ₇(2) = 61920` vectors of norm 4. -/
theorem vectorCount_four_e8Sum_two : vectorCount (d := 16) (e8Sum 2) 4 = 61920 := by
  have h := vectorCount_rank_sixteen (A := e8Sum 2) (e8Sum_evenUnimodular 2) (e8Sum_posDef 2)
    two_ne_zero
  rw [show σ 7 2 = 129 by decide +kernel] at h
  exact h

/-- **The character of three copies of `E₈` is `E₄³ / Δ`.** -/
theorem latticeCharacter_e8Sum_three (τ : ℍ) :
    latticeCharacter (e8Sum 3) τ = E₄ τ ^ 3 / discriminant τ := by
  rw [latticeCharacter, theta_e8Sum]
  rfl

/-- Three copies of `E₈` have 720 vectors of norm 2. -/
theorem vectorCount_two_e8Sum_three : vectorCount (d := 24) (e8Sum 3) 2 = 720 := by
  have h := theta_rank_twentyfour (A := e8Sum 3) (e8Sum_evenUnimodular 3) (e8Sum_posDef 3) .I
  have h' : latticeTheta (d := 24) ((e8Sum 3).map (Int.cast : ℤ → ℝ)) (UpperHalfPlane.I : ℍ) =
    E₄ .I ^ 3 := theta_e8Sum 3 .I
  rw [h', left_eq_add, mul_eq_zero, or_iff_left (discriminant_ne_zero _), sub_eq_zero] at h
  exact_mod_cast h

/-- **The constant term is 744**: for three copies of `E₈`, `χ - q⁻¹` tends to `744` at the cusp. -/
theorem latticeCharacter_e8Sum_three_tendsto :
    Tendsto (fun τ : ℍ => latticeCharacter (e8Sum 3) τ - (𝕢 1 τ)⁻¹) atImInfty (𝓝 744) := by
  have h := latticeCharacter_rank_twentyfour_tendsto (A := e8Sum 3) (e8Sum_evenUnimodular 3)
    (e8Sum_posDef 3)
  rw [vectorCount_two_e8Sum_three] at h
  norm_num at h
  exact h

end SKEFTHawking.EvenUnimodularTheta
