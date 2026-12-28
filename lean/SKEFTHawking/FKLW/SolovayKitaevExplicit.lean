/-
Copyright (c) 2026 John Roehm. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Roehm

# Solovay-Kitaev recursion with explicit constants

Let `ρ : W →* SU(n)` and let `len` be a length on `W`, subadditive and invariant under inversion.
`Covers ρ len ε N` says that every `U ∈ SU(n)` is within `ε`, in the spectral norm, of `ρ w` for
some `w` with `len w ≤ N`.

* `Covers.step`: for `ε ≤ 1/10` and `n ε ≤ 6`, a cover of radius `ε` and length `N` gives one of
  radius `K ε^(3/2)` and length `5 N`, for any `K ≥ 6.06 c + 2 √ε`. Here `c` is the constant of the
  balanced decomposition: `2` for every `n` and `1/√2` for `n = 2`.
* `exists_word_of_covers`: from a base cover of radius `ε₀ < 1/K²` and length `N`, with
  `ε₀ ≤ 1/10`, `n ε₀ ≤ 6` and `K ≥ 6.06 c + 2 √ε₀`, every `U` and every `0 < ε ≤ ε₀` have a word within `ε` of length at most
  `5 N (log (1/(K² ε)) / log (1/(K² ε₀)))^(log 5 / log (3/2))`.

`K = 25/2` serves every base radius below `4/625` with `n ε₀ ≤ 6`, and `K = 5` every base radius
below `1/25` for `SU(2)`. The constant in the length bound is explicit in the base length `N`. The
hypothesis `n ε₀ ≤ 6` keeps the residual away from the nontrivial `n`-th roots of unity, which
lie in `SU(n)` and have no small traceless logarithm; it is implied by `ε₀ < 4/625` when `n ≤ 937`.

The base length `N` is an input. By a volume estimate not formalized here, a cover of radius
`4/625` has more than `10^37` elements for `n = 4`, so for `n ≥ 4` the result is about the existence of short words, not about a base net
that can be listed.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib
import SKEFTHawking.FKLW.UnitaryCommutatorBounds
import SKEFTHawking.FKLW.BalancedCommutatorUniform

set_option autoImplicit false

namespace SKEFTHawking.FKLW.SolovayKitaevExplicit

open Matrix NormedSpace
open UnitaryCommutatorBounds BalancedCommutatorUniform
open scoped Matrix.Norms.L2Operator

/-! ## Traceless logarithm of a matrix near the identity -/

/-- `det e^Z = e^{tr Z}` for skew-Hermitian `Z`. The same fact is in `GenericSUdDetExpSkewHerm`; it is
proved here from the diagonal form so that this file depends on Mathlib and two small modules. -/
theorem det_exp_skew {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : star Z = -Z) :
    (exp Z).det = Complex.exp Z.trace := by
  obtain ⟨U, v, hZv, -, htr⟩ := exists_diagonal_form hZ
  set u : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ) with hu
  have hUU : star u * u = 1 := Unitary.coe_star_mul_self U
  have hUU' : u * star u = 1 := Unitary.coe_mul_star_self U
  have h1 : Z = u * diagonal (fun i => Complex.I * (v i : ℂ)) * star u := by
    rw [hZv, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]; rfl
  let w : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨u, star u, hUU', hUU⟩
  have h2 : exp Z = u * exp (diagonal fun i => Complex.I * (v i : ℂ)) * star u := by
    rw [h1]; exact Matrix.exp_units_conj w _
  have h3 : u.det * (star u).det = 1 := by rw [← det_mul, hUU', det_one]
  rw [h2, det_mul, det_mul, mul_right_comm, h3, one_mul, Matrix.exp_diagonal, det_diagonal, htr]
  have h4 : ∀ i, exp (fun i => Complex.I * (v i : ℂ)) i = Complex.exp (Complex.I * (v i : ℂ)) :=
    fun i => by rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  simp only [h4]
  rw [← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]

/-- If `2 (1 - cos θ) = ε²` with `0 ≤ θ ≤ π` and `ε ≤ 1/10`, then `θ ≤ 1.01 ε`. -/
theorem angle_le_of_chord {θ ε : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 10) (h : 2 * (1 - Real.cos θ) = ε ^ 2) : θ ≤ 101 / 100 * ε := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq (x := θ) (by rwa [abs_of_nonneg h0])
  have hpi2 : Real.pi ^ 2 ≤ 10 := by
    have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
  have h2 : (1 : ℝ) / 5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have h3 : θ ^ 2 ≤ 5 / 2 * ε ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg θ)]
  have h4 : θ ^ 2 ≤ 1 / 40 := by nlinarith
  have h5 : θ ≤ 1 := by nlinarith
  have h6 := (abs_le.mp (Real.cos_bound (x := θ) (by rwa [abs_of_nonneg h0]))).2
  rw [abs_of_nonneg h0] at h6
  have h7 : θ ^ 4 ≤ 1 / 40 * θ ^ 2 := by nlinarith [sq_nonneg θ]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith

/-- A matrix in `SU(n)` within `ε ≤ 1/10` of the identity, with `n ε ≤ 6`, is the exponential of a
traceless skew-Hermitian matrix of norm at most `1.01 ε`. -/
theorem exists_traceless_log {n : ℕ} (M : specialUnitaryGroup (Fin n) ℂ) {ε : ℝ}
    (hM : ‖(M : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ ε) (hε : ε ≤ 1 / 10) (hn : n * ε ≤ 6) :
    ∃ Z : Matrix (Fin n) (Fin n) ℂ, star Z = -Z ∧ Z.trace = 0 ∧
      exp Z = (M : Matrix (Fin n) (Fin n) ℂ) ∧ ‖Z‖ ≤ 101 / 100 * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hM
  let u : unitary (Matrix (Fin n) (Fin n) ℂ) := ⟨M, specialUnitaryGroup_le_unitaryGroup M.2⟩
  have hu : ‖((u : Matrix (Fin n) (Fin n) ℂ) - 1)‖ < 2 := lt_of_le_of_lt hM (by linarith)
  let x := Unitary.argSelfAdjoint u
  have hx : star (x : Matrix (Fin n) (Fin n) ℂ) = x := x.2
  set Z : Matrix (Fin n) (Fin n) ℂ := Complex.I • (x : Matrix (Fin n) (Fin n) ℂ) with hZdef
  have hZ : star Z = -Z := by
    rw [hZdef, star_smul, hx, Complex.star_def, Complex.conj_I, neg_smul]
  have hexp : exp Z = (M : Matrix (Fin n) (Fin n) ℂ) := by
    have := congrArg Subtype.val (expUnitary_argSelfAdjoint hu)
    rwa [selfAdjoint.expUnitary_coe] at this
  have hnZ : ‖Z‖ = ‖x‖ := by rw [hZdef, norm_smul, Complex.norm_I, one_mul]; rfl
  have hbound : ‖Z‖ ≤ 101 / 100 * ε := by
    rw [hnZ]
    refine (angle_le_of_chord (norm_nonneg _) (Unitary.norm_argSelfAdjoint_le_pi u)
      (norm_nonneg _) (hM.trans hε) (Unitary.two_mul_one_sub_cos_norm_argSelfAdjoint hu)).trans ?_
    gcongr
  refine ⟨Z, hZ, ?_, hexp, hbound⟩
  obtain ⟨U, v, -, hv, htr⟩ := exists_diagonal_form hZ
  have hdet : Complex.exp Z.trace = 1 := by
    rw [← det_exp_skew hZ, hexp]; exact (mem_specialUnitaryGroup_iff.mp M.2).2
  rw [htr, Complex.exp_eq_one_iff] at hdet
  obtain ⟨k, hk⟩ := hdet
  have hk' : ∑ i, v i = k * (2 * Real.pi) := by
    have : Complex.I * ((∑ i, v i : ℝ) : ℂ) = Complex.I * ((k * (2 * Real.pi) : ℝ) : ℂ) := by
      rw [hk]; push_cast; ring
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero this
  have hsum : |∑ i, v i| ≤ 606 / 100 := by
    calc |∑ i, v i| ≤ ∑ i, |v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, 101 / 100 * ε := Finset.sum_le_sum fun i _ => (hv i).trans hbound
      _ = 101 / 100 * (n * ε) := by simp; ring
      _ ≤ _ := by linarith
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [hk', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hsum
    have := Real.pi_gt_d2
    nlinarith
  rw [htr, hk', hk0]; simp

/-! ## One step of the recursion -/

/-- Every traceless skew-Hermitian `n × n` matrix is a commutator of two of norm at most
`c √‖Z‖`. -/
def HasBalancedCommutators (n : ℕ) (c : ℝ) : Prop :=
  ∀ Z : Matrix (Fin n) (Fin n) ℂ, star Z = -Z → Z.trace = 0 →
    ∃ X Y : Matrix (Fin n) (Fin n) ℂ, star X = -X ∧ star Y = -Y ∧ X.trace = 0 ∧ Y.trace = 0 ∧
      X * Y - Y * X = Z ∧ ‖X‖ ≤ c * √‖Z‖ ∧ ‖Y‖ ≤ c * √‖Z‖

theorem hasBalancedCommutators (n : ℕ) : HasBalancedCommutators n 2 :=
  fun _ hZ htr => exists_balanced_commutator hZ htr

theorem hasBalancedCommutators_two : HasBalancedCommutators 2 √(1 / 2) := fun Z hZ htr => by
  have h : √(1 / 2) * √‖Z‖ = √(‖Z‖ / 2) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  rw [h]; exact exists_balanced_commutator_two hZ htr

/-- The exponential of a traceless skew-Hermitian matrix, as an element of `SU(n)`. -/
noncomputable def expSU {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : star X = -X)
    (htr : X.trace = 0) : specialUnitaryGroup (Fin n) ℂ :=
  ⟨exp X, mem_specialUnitaryGroup_iff.mpr
    ⟨exp_mem_unitary hX, by rw [det_exp_skew hX, htr, Complex.exp_zero]⟩⟩

/-- **One step.** If `V` is within `ε` of `U`, with `ε ≤ 1/10` and `n ε ≤ 6`, there are `P`, `Q ∈ SU(n)` such that for any `V'`,
`W'` within `ε` of `P`, `Q`, the product of `V` with the group commutator of `V'` and `W'` is within
`(6.06 c + 2 √ε) ε^(3/2)` of `U`. -/
theorem exists_commutator_targets {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hbal : HasBalancedCommutators n c)
    (U V : specialUnitaryGroup (Fin n) ℂ) {ε : ℝ}
    (hV : ‖(V : Matrix (Fin n) (Fin n) ℂ) - U‖ ≤ ε) (hε : ε ≤ 1 / 10) (hn : n * ε ≤ 6) :
    ∃ P Q : specialUnitaryGroup (Fin n) ℂ, ∀ V' W' : specialUnitaryGroup (Fin n) ℂ,
      ‖(V' : Matrix (Fin n) (Fin n) ℂ) - P‖ ≤ ε → ‖(W' : Matrix (Fin n) (Fin n) ℂ) - Q‖ ≤ ε →
      ‖((V * (V' * W' * V'⁻¹ * W'⁻¹) : specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - U‖ ≤ (606 / 100 * c + 2 * √ε) * (ε * √ε) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hV
  have hmem : ∀ T : specialUnitaryGroup (Fin n) ℂ,
      (T : Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
    fun T => specialUnitaryGroup_le_unitaryGroup T.2
  have hfactor : ∀ T : specialUnitaryGroup (Fin n) ℂ,
      ‖((V * T : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - U‖ =
        ‖(T : Matrix (Fin n) (Fin n) ℂ) -
          ((V⁻¹ * U : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ := fun T => by
    conv_rhs => rw [← CStarRing.norm_mem_unitary_mul _ (hmem V)]
    rw [mul_sub, ← Submonoid.coe_mul, ← Submonoid.coe_mul, mul_inv_cancel_left]
  have hres : ‖((V⁻¹ * U : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ ε := by
    have h := hfactor 1
    rw [mul_one] at h
    rw [norm_sub_rev, ← Submonoid.coe_one (specialUnitaryGroup (Fin n) ℂ), ← h]; exact hV
  obtain ⟨Z, hZ, hZtr, hZexp, hZn⟩ := exists_traceless_log _ hres hε hn
  obtain ⟨X, Y, hX, hY, hXtr, hYtr, hXY, hXn, hYn⟩ := hbal Z hZ hZtr
  refine ⟨expSU X hX hXtr, expSU Y hY hYtr, fun V' W' h1 h2 => ?_⟩
  rw [hfactor, ← hZexp]
  have hinv : ∀ T : specialUnitaryGroup (Fin n) ℂ,
      ((T⁻¹ : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        star (T : Matrix (Fin n) (Fin n) ℂ) := fun T => rfl
  have hstarX : star (exp X) = exp (-X) := by rw [← hX, ← star_exp]
  have hstarY : star (exp Y) = exp (-Y) := by rw [← hY, ← star_exp]
  have e1 := norm_groupCommutator_sub_le (hmem V') (hmem W') (exp_mem_unitary hX)
    (exp_mem_unitary hY) h1 h2
  have e2 := norm_commutator_exp_sub_exp_le hX hY
  rw [hXY, ← hstarX, ← hstarY] at e2
  have e3 := norm_exp_sub_one_le hX
  have e4 := norm_exp_sub_one_le hY
  have hs0 : 0 ≤ √ε := Real.sqrt_nonneg _
  have hsq : √ε * √ε = ε := Real.mul_self_sqrt hε0
  have hsZ : √‖Z‖ ≤ 1005 / 1000 * √ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hZn.trans ?_⟩
    nlinarith
  have hXn' : ‖X‖ ≤ 1005 / 1000 * c * √ε :=
    hXn.trans (by nlinarith [mul_le_mul_of_nonneg_left hsZ hc])
  have hYn' : ‖Y‖ ≤ 1005 / 1000 * c * √ε :=
    hYn.trans (by nlinarith [mul_le_mul_of_nonneg_left hsZ hc])
  have b1 : 2 * ε * (‖exp X - 1‖ + ‖exp Y - 1‖ + ε) ≤ 2 * ε * (2 * (1005 / 1000 * c * √ε) + ε) := by
    gcongr; linarith
  have b2 : (‖X‖ + ‖Y‖) * ‖Z‖ ≤ (2 * (1005 / 1000 * c * √ε)) * (101 / 100 * ε) := by
    gcongr; linarith
  simp only [Submonoid.coe_mul, hinv]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (exp X * exp Y * star (exp X) * star (exp Y)) _).trans ?_
  refine (add_le_add e1 e2).trans ((add_le_add b1 b2).trans ?_)
  have hce : 0 ≤ c * (ε * √ε) := by positivity
  have : ε * ε = √ε * (ε * √ε) := by calc ε * ε = ε * (√ε * √ε) := by rw [hsq]
      _ = _ := by ring
  nlinarith

/-! ## The recursion -/

section recursion

variable {n : ℕ} {W : Type*} [Group W]

/-- Every element of `SU(n)` is within `ε` (spectral norm) of the image of some `w` with
`len w ≤ N`. -/
def Covers (ρ : W →* specialUnitaryGroup (Fin n) ℂ) (len : W → ℕ) (ε : ℝ) (N : ℕ) : Prop :=
  ∀ U : specialUnitaryGroup (Fin n) ℂ, ∃ w : W,
    ‖((ρ w : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - U‖ ≤ ε ∧ len w ≤ N

variable {ρ : W →* specialUnitaryGroup (Fin n) ℂ} {len : W → ℕ}

/-- A cover of radius `ε` and length `N` gives a cover of radius `K ε^(3/2)` and length `5 N`, for
`ε ≤ 1/10`, `n ε ≤ 6` and `K ≥ 6.06 c + 2 √ε`. -/
theorem Covers.step (hmul : ∀ a b, len (a * b) ≤ len a + len b) (hinv : ∀ a, len a⁻¹ = len a)
    {c K : ℝ} (hc : 0 ≤ c) (hbal : HasBalancedCommutators n c) {ε : ℝ} {N : ℕ}
    (h : Covers ρ len ε N) (hε : ε ≤ 1 / 10) (hn : n * ε ≤ 6)
    (hK : 606 / 100 * c + 2 * √ε ≤ K) : Covers ρ len (K * (ε * √ε)) (5 * N) := by
  intro U
  obtain ⟨v, hv, hvN⟩ := h U
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hv
  obtain ⟨P, Q, hPQ⟩ := exists_commutator_targets hc hbal U (ρ v) hv hε hn
  obtain ⟨a, ha, haN⟩ := h P
  obtain ⟨b, hb, hbN⟩ := h Q
  refine ⟨v * (a * b * a⁻¹ * b⁻¹), ?_, ?_⟩
  · have h1 := hPQ (ρ a) (ρ b) ha hb
    simp only [map_mul, map_inv]
    exact h1.trans (by gcongr)
  · have h1 := hmul v (a * b * a⁻¹ * b⁻¹)
    have h2 := hmul (a * b * a⁻¹) b⁻¹
    have h3 := hmul (a * b) a⁻¹
    have h4 := hmul a b
    rw [hinv] at h2 h3
    omega

/-- After `m` steps the radius is `q^((3/2)^m) / K²` with `q = K² ε₀`, and the length `5^m N`. -/
theorem Covers.iterate (hmul : ∀ a b, len (a * b) ≤ len a + len b)
    (hinv : ∀ a, len a⁻¹ = len a) {c K : ℝ} (hc : 0 ≤ c) (hbal : HasBalancedCommutators n c)
    {ε₀ : ℝ} {N : ℕ} (h : Covers ρ len ε₀ N) (h0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 10) (hn : n * ε₀ ≤ 6)
    (hKpos : 0 < K) (hK : 606 / 100 * c + 2 * √ε₀ ≤ K) (hq : K ^ 2 * ε₀ < 1) (m : ℕ) :
    Covers ρ len ((K ^ 2 * ε₀) ^ ((3 / 2 : ℝ) ^ m) / K ^ 2) (5 ^ m * N) := by
  have hq0 : 0 < K ^ 2 * ε₀ := by positivity
  induction m with
  | zero =>
    have : (K ^ 2 * ε₀) ^ ((3 / 2 : ℝ) ^ 0) / K ^ 2 = ε₀ := by
      rw [pow_zero, Real.rpow_one]; field_simp
    rwa [this, pow_zero, one_mul]
  | succ m ih =>
    set x := (K ^ 2 * ε₀) ^ ((3 / 2 : ℝ) ^ m) with hx
    have hx0 : 0 < x := Real.rpow_pos_of_pos hq0 _
    have hle : x / K ^ 2 ≤ ε₀ := by
      rw [div_le_iff₀ (by positivity), mul_comm ε₀]
      calc x ≤ (K ^ 2 * ε₀) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hq0 hq.le (one_le_pow₀ (by norm_num))
        _ = _ := Real.rpow_one _
    have h1 := ih.step hmul hinv hc hbal (hle.trans hε)
      (le_trans (by gcongr) hn) (le_trans (by gcongr) hK)
    have e1 : K * (x / K ^ 2 * √(x / K ^ 2)) = (K ^ 2 * ε₀) ^ ((3 / 2 : ℝ) ^ (m + 1)) / K ^ 2 := by
      rw [pow_succ (3 / 2 : ℝ) m, Real.rpow_mul hq0.le, ← hx, Real.sqrt_div hx0.le, Real.sqrt_sq hKpos.le,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      field_simp
    rw [e1] at h1
    rwa [pow_succ (5 : ℕ) m, mul_comm (5 ^ m) 5, mul_assoc]

/-- **Solovay-Kitaev with explicit constants.** From a base cover of radius `ε₀ < 1/K²` by elements
of length at most `N`, with `ε₀ ≤ 1/10`, `n ε₀ ≤ 6` and `K ≥ 6.06 c + 2 √ε₀`, every target and every `0 < ε ≤ ε₀` have an element within `ε` whose length
is at most `5 N (log (1/(K² ε)) / log (1/(K² ε₀)))^(log 5 / log (3/2))`. -/
theorem exists_word_of_covers (hmul : ∀ a b, len (a * b) ≤ len a + len b)
    (hinv : ∀ a, len a⁻¹ = len a) {c K : ℝ} (hc : 0 ≤ c) (hbal : HasBalancedCommutators n c)
    {ε₀ : ℝ} {N : ℕ} (h : Covers ρ len ε₀ N) (h0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 10) (hn : n * ε₀ ≤ 6)
    (hKpos : 0 < K) (hK : 606 / 100 * c + 2 * √ε₀ ≤ K) (hq : K ^ 2 * ε₀ < 1)
    (U : specialUnitaryGroup (Fin n) ℂ) {ε : ℝ} (hεpos : 0 < ε) (hεle : ε ≤ ε₀) :
    ∃ w : W, ‖((ρ w : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - U‖ ≤ ε ∧
      (len w : ℝ) ≤ 5 * N * (Real.log (1 / (K ^ 2 * ε)) / Real.log (1 / (K ^ 2 * ε₀))) ^
        (Real.log 5 / Real.log (3 / 2)) := by
  have hq0 : 0 < K ^ 2 * ε₀ := by positivity
  have hqε : 0 < K ^ 2 * ε := by positivity
  set A := Real.log (1 / (K ^ 2 * ε₀)) with hA
  set B := Real.log (1 / (K ^ 2 * ε)) with hB
  have hApos : 0 < A := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  have hAB : A ≤ B := Real.log_le_log (by positivity) (by gcongr)
  have hL : 1 ≤ B / A := (one_le_div hApos).mpr hAB
  have hLpos : 0 < B / A := by linarith
  have h32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set r := Real.log (B / A) / Real.log (3 / 2) with hr
  have hr0 : 0 ≤ r := div_nonneg (Real.log_nonneg hL) h32.le
  obtain ⟨w, hw, hwN⟩ := h.iterate hmul hinv hc hbal h0 hε hn hKpos hK hq ⌈r⌉₊ U
  have hpow : B / A ≤ (3 / 2 : ℝ) ^ ⌈r⌉₊ := by
    rw [← Real.rpow_natCast]
    calc B / A = (3 / 2 : ℝ) ^ r := by
          rw [Real.rpow_def_of_pos (by norm_num), hr, mul_div_cancel₀ _ h32.ne',
            Real.exp_log hLpos]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil r)
  refine ⟨w, hw.trans ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity), mul_comm ε]
    calc (K ^ 2 * ε₀) ^ ((3 / 2 : ℝ) ^ ⌈r⌉₊) ≤ (K ^ 2 * ε₀) ^ (B / A) :=
          Real.rpow_le_rpow_of_exponent_ge hq0 hq.le hpow
      _ = K ^ 2 * ε := by
          have e1 : Real.log (K ^ 2 * ε₀) = -A := by rw [hA, one_div, Real.log_inv, neg_neg]
          have e2 : Real.log (K ^ 2 * ε) = -B := by rw [hB, one_div, Real.log_inv, neg_neg]
          rw [Real.rpow_def_of_pos hq0, e1, neg_mul, mul_div_cancel₀ _ hApos.ne', ← e2,
            Real.exp_log hqε]
  · have h1 : (len w : ℝ) ≤ 5 ^ ⌈r⌉₊ * N := by exact_mod_cast hwN
    have h2 : (5 : ℝ) ^ ⌈r⌉₊ ≤ 5 * (B / A) ^ (Real.log 5 / Real.log (3 / 2)) := by
      rw [← Real.rpow_natCast]
      calc (5 : ℝ) ^ ((⌈r⌉₊ : ℕ) : ℝ) ≤ 5 ^ (r + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hr0).le
        _ = 5 * 5 ^ r := by rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
        _ = _ := by
            congr 1
            rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hLpos, hr]
            congr 1; ring
    calc (len w : ℝ) ≤ 5 ^ ⌈r⌉₊ * N := h1
      _ ≤ 5 * (B / A) ^ (Real.log 5 / Real.log (3 / 2)) * N := by gcongr
      _ = _ := by ring

/-- **Every dimension**: `K = 25/2`, so any base radius `ε₀ < 4/625` with `n ε₀ ≤ 6` works. -/
theorem exists_word_of_covers_uniform (hmul : ∀ a b, len (a * b) ≤ len a + len b)
    (hinv : ∀ a, len a⁻¹ = len a) {ε₀ : ℝ} {N : ℕ} (h : Covers ρ len ε₀ N) (h0 : 0 < ε₀)
    (hε : ε₀ < 4 / 625) (hn : n * ε₀ ≤ 6) (U : specialUnitaryGroup (Fin n) ℂ) {ε : ℝ}
    (hεpos : 0 < ε) (hεle : ε ≤ ε₀) :
    ∃ w : W, ‖((ρ w : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - U‖ ≤ ε ∧
      (len w : ℝ) ≤ 5 * N * (Real.log (4 / (625 * ε)) / Real.log (4 / (625 * ε₀))) ^
        (Real.log 5 / Real.log (3 / 2)) := by
  have hs : √ε₀ ≤ 8 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have key := exists_word_of_covers hmul hinv (by norm_num) (hasBalancedCommutators n) h h0
    (by linarith) hn (K := 25 / 2) (by norm_num) (by linarith) (by linarith) U hεpos hεle
  have e : ∀ x : ℝ, 1 / ((25 / 2 : ℝ) ^ 2 * x) = 4 / (625 * x) := fun x => by
    rw [show (25 / 2 : ℝ) ^ 2 * x = 625 * x / 4 by ring, one_div_div]
  rwa [e, e] at key

end recursion

/-- **`SU(2)`**: `K = 5`, so any base radius `ε₀ < 1/25` works. -/
theorem exists_word_of_covers_two {W : Type*} [Group W]
    {ρ : W →* specialUnitaryGroup (Fin 2) ℂ} {len : W → ℕ}
    (hmul : ∀ a b, len (a * b) ≤ len a + len b) (hinv : ∀ a, len a⁻¹ = len a) {ε₀ : ℝ} {N : ℕ}
    (h : Covers ρ len ε₀ N) (h0 : 0 < ε₀) (hε : ε₀ < 1 / 25)
    (U : specialUnitaryGroup (Fin 2) ℂ) {ε : ℝ} (hεpos : 0 < ε) (hεle : ε ≤ ε₀) :
    ∃ w : W, ‖((ρ w : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - U‖ ≤ ε ∧
      (len w : ℝ) ≤ 5 * N * (Real.log (1 / (25 * ε)) / Real.log (1 / (25 * ε₀))) ^
        (Real.log 5 / Real.log (3 / 2)) := by
  have hs : √ε₀ ≤ 1 / 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hc : √(1 / 2 : ℝ) ≤ 708 / 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have key := exists_word_of_covers hmul hinv (Real.sqrt_nonneg _) hasBalancedCommutators_two h h0
    (by linarith) (by push_cast; linarith) (K := 5) (by norm_num) (by linarith) (by linarith)
    U hεpos hεle
  norm_num at key ⊢
  exact key

end SKEFTHawking.FKLW.SolovayKitaevExplicit
