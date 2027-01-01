/-
Copyright (c) 2026 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
-/
import SKEFTHawking.FrobeniusSchurIndicator
import SKEFTHawking.SU3k2ModularData
import SKEFTHawking.KitaevSixteenFold

/-!
# The sixteenfold way as a classification of modular data

Consider modular data with total dimension `∑ d² = 4`, positive dimensions, natural Verlinde numbers
and a fermion `f`, that is a label of dimension `1` and twist `-1`. Those that satisfy the
Frobenius-Schur condition are classified up to relabelling by one number: the phase `x` of
`(S T)³ = x S²`, which is also the normalised Gauss sum. It obeys `x¹⁶ = 1`, and each of the sixteen
values occurs once.

Without the Frobenius-Schur condition the phase is not enough. The Ising `S`-matrix with the twists
`(1, 1, -1)` and the toric code both have the phase `1`, and they have three and four labels
(`phase_one_not_complete`).

* *One further label*, of dimension `√2`. The `S`-matrix is that of Ising and the twists are
  `(1, x, -1)`. The modular relations allow every `|x| = 1`; the Frobenius-Schur condition gives
  `x⁸ = -1`.
* *Two further labels*, of dimension `1`. Both have the twist `x`, and `x⁸ = 1` follows from the
  modular relations alone. The fusion rules are those of `ℤ₂ × ℤ₂` if `x⁴ = 1` and of `ℤ₄` if
  `x⁴ = -1`. In both cases the `S`-matrix has the entries `1/2`, `-1/2` and `±x⁶/2`.

## Main statements

* `classification`: these are the only two cases. No fusion rule or `S`-matrix is assumed.
* `pow_eight_eq_neg_one`, `phase_pow_sixteen`: the values of `x`.
* `pointed_isFermionExtension`, `ising_isFermionExtension`: all of them occur.
* `gauss_sum`: `x = (1/2) ∑ d_a² θ_a`.
* `related_iff_phase_eq`, `card_classes`: two such data are equal up to relabelling if and only if
  their phases are equal, and there are exactly sixteen classes. Both assume the Frobenius-Schur
  condition.
* `existsUnique_kitaev_label`: `x = exp(2πi c/8)` with `c = ν/2` for exactly one `ν` in
  `0, …, 15`.

## Scope

This classifies modular data and not modular categories. That every datum of the list belongs to a
category is not proved here. It concerns the extensions of the theory `{1, f}`, and not those of a
general super-modular category. The central charges that occur are all the multiples of `1/2`
modulo `8`.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Phys. **321**, 2 (2006),
  appendix E.
* P. Bruillard et al., *Fermionic modular categories and the 16-fold way*, J. Math. Phys. **58**,
  041704 (2017).

Both are cited from memory.
-/

open Matrix Finset

namespace SKEFTHawking.SixteenfoldWay

/-! ## Consequences of the modular relations -/

section General

variable {m : Type*} [Fintype m] [DecidableEq m] {S : Matrix m m ℂ} {θ : m → ℂ} {v : m}
  {C : Equiv.Perm m} {z : ℂ}

/-- The matrix form `T S T S T = z S` of the modular relation. -/
theorem modular_matrix (h : IsModularData S θ v C z) :
    diagonal θ * (S * diagonal θ * S) * diagonal θ = z • S := by
  have hS : Sᴴ * S = 1 := mul_eq_one_comm.mp h.unitary
  calc diagonal θ * (S * diagonal θ * S) * diagonal θ
      = Sᴴ * S * (diagonal θ * (S * diagonal θ * S) * diagonal θ) := by rw [hS, one_mul]
    _ = Sᴴ * (S * diagonal θ) ^ 3 := by
        simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    _ = z • S := by
        rw [h.modular_rel, Matrix.mul_smul, pow_two, ← Matrix.mul_assoc, hS, one_mul]

/-- The modular relation `T S T S T = z S`, entry by entry. -/
theorem modular_entry (h : IsModularData S θ v C z) (i j : m) :
    θ i * (∑ l, S i l * θ l * S l j) * θ j = z * S i j := by
  have h2 := congrFun (congrFun (modular_matrix h) i) j
  rw [mul_diagonal, diagonal_mul, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h2
  simpa only [mul_diagonal] using h2

/-- The phase of the modular relation is not zero. -/
theorem phase_ne_zero (h : IsModularData S θ v C z) : z ≠ 0 := by
  rintro rfl
  simpa using h.norm_phase

/-- Conjugate labels have the same twist. -/
theorem twist_conj (h : IsModularData S θ v C z) (i : m) : θ (C i) = θ i := by
  have h1 : z • (diagonal θ * (S * S)) = z • (S * S * diagonal θ) := by
    calc z • (diagonal θ * (S * S)) = diagonal θ * S * (z • S) := by
          rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = z • S * (S * diagonal θ) := by
          rw [← modular_matrix h]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.smul_mul, Matrix.mul_assoc]
  have h2 := congrFun (congrFun (smul_right_injective _ (phase_ne_zero h) h1) i) (C i)
  rw [diagonal_mul, mul_diagonal, h.sq, ite_eq_left rfl, mul_one, one_mul] at h2
  exact h2.symm

/-- The vacuum row is real. -/
theorem star_vacuum (h : IsModularData S θ v C z) (l : m) : star (S v l) = S v l := by
  rw [h.star_apply, h.conj_vacuum]

/-- The columns of `S` are characters of the fusion rules. -/
theorem sum_verlinde_mul (h : IsModularData S θ v C z) (i j l : m) :
    ∑ k, verlindeSum S v i j k * S k l = S i l * S j l / S v l := by
  have hS : Sᴴ * S = 1 := mul_eq_one_comm.mp h.unitary
  have h1 : ∀ p, ∑ k, star (S k p) * S k l = if p = l then 1 else 0 := fun p => by
    have := congrFun (congrFun hS p) l
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  calc ∑ k, verlindeSum S v i j k * S k l
      = ∑ p, S i p * S j p / S v p * ∑ k, star (S k p) * S k l := by
        simp only [verlindeSum, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring
    _ = _ := by
        simp only [h1, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- Every row other than the vacuum row is orthogonal to it. -/
theorem row_orth_vacuum (h : IsModularData S θ v C z) {i : m} (hi : i ≠ v) :
    ∑ l, S i l * S v l = 0 := by
  have h1 := congrFun (congrFun h.unitary i) v
  rw [Matrix.mul_apply, Matrix.one_apply_ne hi] at h1
  simpa only [conjTranspose_apply, star_vacuum h] using h1

end General

/-! ## Extensions of the fermion -/

section Extension

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Modular data with a fermion and total dimension squared `4`.** The quantum dimensions are
`d_l = S_vl / S_vv`. The label `f` has dimension `1` and twist `-1`, and `S_vv = 1/2` says that
`∑ d² = 4`. Dimensions are positive and the Verlinde numbers are natural numbers. That `f` differs
from the vacuum `v` follows from the twists. Instances: `pointed_isFermionExtension` and
`ising_isFermionExtension`. -/
structure IsFermionExtension (S : Matrix m m ℂ) (θ : m → ℂ) (v : m) (C : Equiv.Perm m) (z : ℂ)
    (f : m) : Prop extends IsModularData S θ v C z where
  /-- The vacuum has twist `1`. -/
  twist_vacuum : θ v = 1
  /-- The fermion has twist `-1`. -/
  twist_fermion : θ f = -1
  /-- The fermion has dimension `1`. -/
  dim_fermion : S v f = S v v
  /-- The total dimension is `2`. -/
  total_dim : S v v = 1 / 2
  /-- All dimensions are positive. -/
  dim_pos : ∀ l, 0 < (S v l).re
  /-- The Verlinde numbers are natural numbers. -/
  fusion_nat : ∀ i j k, ∃ N : ℕ, verlindeSum S v i j k = N

/-- Bantay's formula for the second Frobenius-Schur indicator, for modular data with a charge
conjugation. For self-dual data it is `SelfDualModularData.fsIndicator`. -/
noncomputable def fsSum (S : Matrix m m ℂ) (θ : m → ℂ) (v k : m) : ℂ :=
  ∑ i, ∑ j, verlindeSum S v i j k * S v i * S v j * (θ i / θ j) ^ 2

/-- **The Frobenius-Schur condition**: the indicator of every self-dual label is `1` or `-1`. It
holds in every modular category and is not a consequence of the modular relations. -/
def IndicatorCondition (S : Matrix m m ℂ) (θ : m → ℂ) (v : m) (C : Equiv.Perm m) : Prop :=
  ∀ k, C k = k → fsSum S θ v k = 1 ∨ fsSum S θ v k = -1

omit [DecidableEq m] in
/-- The indicator sum after a relabelling. -/
theorem fsSum_submatrix {n : Type*} [Fintype n] (S : Matrix m m ℂ) (θ : m → ℂ) (e : n ≃ m)
    (w k : n) : fsSum (S.submatrix e e) (θ ∘ e) w k = fsSum S θ (e w) (e k) := by
  unfold fsSum
  simp only [verlindeSum_submatrix, submatrix_apply, Function.comp_apply]
  rw [← e.sum_comp]
  exact sum_congr rfl fun i _ => e.sum_comp fun j =>
    verlindeSum S (e w) (e i) j (e k) * S (e w) (e i) * S (e w) j * (θ (e i) / θ j) ^ 2

namespace IsFermionExtension

variable {S : Matrix m m ℂ} {θ : m → ℂ} {v f : m} {C : Equiv.Perm m} {z : ℂ}

/-- The fermion is not the vacuum. -/
theorem fermion_ne (h : IsFermionExtension S θ v C z f) : f ≠ v := by
  rintro rfl
  have h1 := h.twist_vacuum.symm.trans h.twist_fermion
  norm_num at h1

/-- A vacuum entry is its real part. -/
theorem vacuum_eq_re (h : IsFermionExtension S θ v C z f) (l : m) :
    S v l = ((S v l).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (star_vacuum h.toIsModularData l)).symm

/-- **The phase is the Gauss sum**: `z = (1/2) ∑ d_l² θ_l` with `d_l = S_vl / S_vv`. -/
theorem gauss_sum (h : IsFermionExtension S θ v C z f) :
    1 / 2 * ∑ l, (S v l / S v v) ^ 2 * θ l = z := by
  have h1 := modular_entry h.toIsModularData v v
  rw [h.twist_vacuum, h.total_dim, one_mul, mul_one] at h1
  have h2 : ∑ l, (S v l / S v v) ^ 2 * θ l = 4 * ∑ l, S v l * θ l * S l v := by
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [h.total_dim, h.apply_comm l v]
    ring
  rw [h2, h1]
  ring

/-- The squares of the vacuum row add up to one. -/
theorem sum_sq (h : IsFermionExtension S θ v C z f) : ∑ l, (S v l).re ^ 2 = 1 := by
  have h1 := congrFun (congrFun h.unitary v) v
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : ∑ l, S v l * Sᴴ l v = ((∑ l, (S v l).re ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [conjTranspose_apply, star_vacuum h.toIsModularData, h.vacuum_eq_re l]
    simp [pow_two]
  rw [h2] at h1
  exact_mod_cast h1

/-- The dimension of `i × C i`, in the normalisation of the vacuum row. The first summand of
the fusion is the vacuum. -/
theorem sum_fusion_conj (h : IsFermionExtension S θ v C z f) (i : m) :
    ∃ N : m → ℕ, (∀ k, verlindeSum S v i (C i) k = N k) ∧ N v = 1 ∧
      ∑ k, (N k : ℝ) * (S v k).re = 2 * (S v i).re ^ 2 := by
  choose N hN using h.fusion_nat i (C i)
  refine ⟨N, hN, ?_, ?_⟩
  · have h1 := h.verlindeSum_vacuum_right i (C i)
    rw [hN v, ite_eq_left rfl] at h1
    exact_mod_cast h1
  · have h1 := sum_verlinde_mul h.toIsModularData i (C i) v
    rw [← h.star_apply, h.total_dim, h.apply_comm i v, star_vacuum h.toIsModularData] at h1
    have h2 : ∑ k, verlindeSum S v i (C i) k * S k v
        = ((∑ k, (N k : ℝ) * (S v k).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [hN k, h.apply_comm k v, h.vacuum_eq_re k]
      simp
    rw [h2, h.vacuum_eq_re i] at h1
    have h3 : ((∑ k, (N k : ℝ) * (S v k).re : ℝ) : ℂ) = ((2 * (S v i).re ^ 2 : ℝ) : ℂ) := by
      rw [h1]
      push_cast
      ring
    exact_mod_cast h3

/-- The vacuum entry as a real number. -/
theorem re_vacuum (h : IsFermionExtension S θ v C z f) : (S v v).re = 1 / 2 := by
  rw [h.total_dim]; norm_num

/-- No dimension is smaller than one. -/
theorem half_le (h : IsFermionExtension S θ v C z f) (i : m) : 1 / 2 ≤ (S v i).re := by
  obtain ⟨N, -, hv, hsum⟩ := h.sum_fusion_conj i
  have h1 := single_le_sum (f := fun k => (N k : ℝ) * (S v k).re)
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (h.dim_pos k).le) (mem_univ v)
  simp only [hv, Nat.cast_one, one_mul, h.re_vacuum, hsum] at h1
  nlinarith [h.dim_pos i]

/-- **A label of dimension one is invertible**: its row has the absolute values of the vacuum
row. -/
theorem mul_star_of_dim_one (h : IsFermionExtension S θ v C z f) {i : m} (hi : S v i = 1 / 2)
    (l : m) : S i l * star (S i l) = S v l ^ 2 := by
  obtain ⟨N, hN, hv, hsum⟩ := h.sum_fusion_conj i
  have hz : ∀ k, k ≠ v → N k = 0 := by
    intro k hk
    by_contra hne
    have h1 : (1 : ℝ) ≤ N k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    have h2 := add_le_sum (f := fun k => (N k : ℝ) * (S v k).re)
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (h.dim_pos k).le) (mem_univ v) (mem_univ k) hk.symm
    simp only [hv, Nat.cast_one, one_mul, h.re_vacuum, hsum, hi] at h2
    norm_num at h2
    nlinarith [h.dim_pos k]
  have h3 := sum_verlinde_mul h.toIsModularData i (C i) l
  rw [Finset.sum_eq_single v (fun k _ hk => by rw [hN, hz k hk]; simp) (by simp), hN, hv,
    Nat.cast_one, one_mul, eq_div_iff (h.vacuum_ne l), ← h.star_apply] at h3
  rw [← h3, pow_two]

/-- **The labels.** Besides vacuum and fermion there is either one label of dimension `√2` or two
labels of dimension one. -/
theorem labels (h : IsFermionExtension S θ v C z f) :
    (∃ s, s ≠ v ∧ s ≠ f ∧ (∀ l, l = v ∨ l = s ∨ l = f) ∧ S v s = ((1 / √2 : ℝ) : ℂ)) ∨
      ∃ a b, a ≠ v ∧ a ≠ f ∧ b ≠ v ∧ b ≠ f ∧ a ≠ b ∧ (∀ l, l = v ∨ l = f ∨ l = a ∨ l = b) ∧
        S v a = 1 / 2 ∧ S v b = 1 / 2 := by
  obtain ⟨R, hR⟩ : ∃ R : Finset m, R = (univ.erase v).erase f := ⟨_, rfl⟩
  have hmem : ∀ l, l ∈ R ↔ l ≠ f ∧ l ≠ v := fun l => by simp [hR]
  have hf : (S v f).re = 1 / 2 := by rw [h.dim_fermion, h.re_vacuum]
  have hsum : ∑ l ∈ R, (S v l).re ^ 2 = 1 / 2 := by
    have h1 := add_sum_erase univ (fun l => (S v l).re ^ 2) (mem_univ v)
    have h2 := add_sum_erase (univ.erase v) (fun l => (S v l).re ^ 2)
      (mem_erase.mpr ⟨h.fermion_ne, mem_univ f⟩)
    simp only [hf, h.re_vacuum, h.sum_sq] at h1 h2
    rw [hR]
    linarith
  have hge : ∀ l, 1 / 4 ≤ (S v l).re ^ 2 := fun l => by nlinarith [h.half_le l]
  have hcard : (#R : ℝ) * (1 / 4) ≤ 1 / 2 := by
    rw [← hsum, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun l _ => hge l
  have hle : #R ≤ 2 := by
    have : (#R : ℝ) ≤ 2 := by linarith
    exact_mod_cast this
  interval_cases hc : #R
  · rw [card_eq_zero.mp hc, sum_empty] at hsum
    norm_num at hsum
  · left
    obtain ⟨s, hs⟩ := card_eq_one.mp hc
    have hsR : s ∈ R := by rw [hs]; exact mem_singleton_self s
    refine ⟨s, ((hmem s).mp hsR).2, ((hmem s).mp hsR).1, fun l => ?_, ?_⟩
    · by_cases h1 : l = v
      · exact Or.inl h1
      by_cases h2 : l = f
      · exact Or.inr (Or.inr h2)
      have : l ∈ R := (hmem l).mpr ⟨h2, h1⟩
      rw [hs, mem_singleton] at this
      exact Or.inr (Or.inl this)
    · rw [hs, sum_singleton] at hsum
      rw [h.vacuum_eq_re s]
      congr 1
      refine (pow_left_inj₀ (h.dim_pos s).le (by positivity) two_ne_zero).mp ?_
      rw [hsum, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
  · right
    obtain ⟨a, b, hab, hs⟩ := card_eq_two.mp hc
    have haR : a ∈ R := by rw [hs]; simp
    have hbR : b ∈ R := by rw [hs]; simp
    rw [hs, sum_pair hab] at hsum
    have ha := hge a
    have hb := hge b
    have key : ∀ l, (S v l).re ^ 2 = 1 / 4 → S v l = 1 / 2 := fun l hl => by
      have h1 : (S v l).re = 1 / 2 := by nlinarith [h.half_le l]
      rw [h.vacuum_eq_re l, h1]
      norm_num
    refine ⟨a, b, ((hmem a).mp haR).2, ((hmem a).mp haR).1, ((hmem b).mp hbR).2,
      ((hmem b).mp hbR).1, hab, fun l => ?_, key a (by linarith), key b (by linarith)⟩
    by_cases h1 : l = v
    · exact Or.inl h1
    by_cases h2 : l = f
    · exact Or.inr (Or.inl h2)
    have : l ∈ R := (hmem l).mpr ⟨h2, h1⟩
    rw [hs, mem_insert, mem_singleton] at this
    exact Or.inr (Or.inr this)

/-- A relabelling of an extension. -/
theorem relabel {n : Type*} [Fintype n] [DecidableEq n] (h : IsFermionExtension S θ v C z f)
    (e : n ≃ m) : IsFermionExtension (S.submatrix e e) (θ ∘ e) (e.symm v)
      ((e.trans C).trans e.symm) z (e.symm f) where
  toIsModularData := h.toIsModularData.submatrix
  twist_vacuum := by simp [h.twist_vacuum]
  twist_fermion := by simp [h.twist_fermion]
  dim_fermion := by simp [h.dim_fermion]
  total_dim := by simp [h.total_dim]
  dim_pos l := by simpa using h.dim_pos (e l)
  fusion_nat i j k := by
    rw [verlindeSum_submatrix, e.apply_symm_apply]
    exact h.fusion_nat _ _ _

end IsFermionExtension

end Extension

/-! ## One further label -/

/-- The Ising `S`-matrix as a complex matrix. -/
noncomputable def isingS : Matrix (Fin 3) (Fin 3) ℂ := S_k2.map fun x : ℝ => (x : ℂ)

private theorem inv_sqrt_two_sq : ((1 / √2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
  rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **Three labels**: the `S`-matrix is that of Ising and the twists are `(1, z, -1)`. -/
theorem rank_three {S : Matrix (Fin 3) (Fin 3) ℂ} {θ : Fin 3 → ℂ} {C : Equiv.Perm (Fin 3)} {z : ℂ}
    (h : IsFermionExtension S θ 0 C z 2) (hs : S 0 1 = ((1 / √2 : ℝ) : ℂ)) :
    S = isingS ∧ θ = ![1, z, -1] := by
  have hw := inv_sqrt_two_sq
  obtain ⟨w, hwd⟩ : ∃ w : ℂ, w = ((1 / √2 : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hwd] at hw hs
  have h00 := h.total_dim
  have h02 : S 0 2 = 1 / 2 := h.dim_fermion.trans h00
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have hC0 := h.conj_vacuum
  have hdim : ∀ l, S 0 (C l) = S 0 l := fun l => by
    rw [h.apply_comm 0 (C l), ← h.star_apply, h.apply_comm l 0, star_vacuum h.toIsModularData]
  have hC2 : C 2 = 2 := by
    have h3 : C 2 = 0 ∨ C 2 = 1 ∨ C 2 = 2 := by generalize C 2 = k; revert k; decide
    rcases h3 with h3 | h3 | h3
    · exact absurd (C.injective (h3.trans hC0.symm)) (by decide)
    · have h4 := hdim 2
      rw [h3, hs, h02] at h4
      rw [h4] at hw
      norm_num at hw
    · exact h3
  have hp := h.mul_star_of_dim_one h02 2
  have hq := h.mul_star_of_dim_one h02 1
  rw [h.star_apply, hC2, h02] at hp
  rw [h.star_apply, hC2, hs, hw] at hq
  have o2 := row_orth_vacuum h.toIsModularData (show (2 : Fin 3) ≠ 0 by decide)
  have o1 := row_orth_vacuum h.toIsModularData (show (1 : Fin 3) ≠ 0 by decide)
  rw [Fin.sum_univ_three, h00, hs, h02, h.apply_comm 2 0, h02] at o2
  rw [Fin.sum_univ_three, h00, hs, h02, h.apply_comm 1 0, hs, h.apply_comm 1 2] at o1
  have h22 : S 2 2 = 1 / 2 := by
    have h3 : (S 2 2 - 1 / 2) * (S 2 2 + 1 / 2) = 0 := by linear_combination hp
    refine (mul_eq_zero.mp h3).elim (fun h4 => by linear_combination h4) fun h4 => ?_
    have h5 : S 2 1 * w = 0 := by linear_combination o2 - 1 / 2 * h4
    rw [(mul_eq_zero.mp h5).resolve_right hw0] at hq
    norm_num at hq
  have h21 : S 2 1 = -w := by
    rw [h22] at o2
    refine mul_right_cancel₀ hw0 ?_
    linear_combination o2 + hw
  have h11 : S 1 1 = 0 := by
    rw [h21] at o1
    refine (mul_eq_zero.mp (?_ : S 1 1 * w = 0)).resolve_right hw0
    linear_combination o1
  have hS : S = isingS := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [isingS, S_k2] using h00
    · simpa [isingS, S_k2] using hs.trans hwd
    · simpa [isingS, S_k2] using h02
    · simpa [isingS, S_k2] using (h.apply_comm 1 0).trans (hs.trans hwd)
    · simpa [isingS, S_k2] using h11
    · have := (h.apply_comm 1 2).trans (h21.trans (congrArg Neg.neg hwd))
      simpa [isingS, S_k2, neg_div] using this
    · simpa [isingS, S_k2] using (h.apply_comm 2 0).trans h02
    · have := h21.trans (congrArg Neg.neg hwd)
      simpa [isingS, S_k2, neg_div] using this
    · simpa [isingS, S_k2] using h22
  refine ⟨hS, ising_twists_forced θ z h.twist_vacuum (fun h0 => ?_) fun i j => ?_⟩
  · have := h.twist_norm 1
    rw [h0] at this
    simp at this
  · have := modular_entry h.toIsModularData i j
    rw [hS] at this
    exact this

/-! ## Two further labels -/

/-- The symmetric matrix of the pointed data, with one free entry `w`. -/
noncomputable def charS (w : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 / 2, 1 / 2, 1 / 2, 1 / 2;
     1 / 2, 1 / 2, -1 / 2, -1 / 2;
     1 / 2, -1 / 2, w / 2, -w / 2;
     1 / 2, -1 / 2, -w / 2, w / 2]

/-- **The `S`-matrix of the pointed data with vortex twist `x`.** The labels are, in this order, the
vacuum, the fermion and the two vortices. -/
noncomputable def pointedS (x : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := charS (x ^ 6)

/-- The twists `(1, -1, x, x)` of the pointed data. -/
def pointedTheta (x : ℂ) : Fin 4 → ℂ := ![1, -1, x, x]

/-- The fermion is its own conjugate: the other case contradicts the modular relations. -/
private theorem no_conj {p q r y z : ℂ} (hq : star p = q) (hpq : p * q = 1 / 4)
    (hrr : r * r = 1 / 4) (hsum : 1 / 2 + p + q + r = 0) (hz : z = (y - 1) / 2)
    (hy : y * star y = 1) (hzz : z * star z = 1)
    (hE : 1 / 4 - p ^ 2 - q ^ 2 + y * r ^ 2 = z * p) : False := by
  have h2 : star (2 : ℂ) = 2 := Complex.conj_ofNat 2
  have h1 : star z = (star y - 1) / 2 := by rw [hz, star_div₀, star_sub, star_one, h2]
  rw [h1, hz] at hzz
  have h3 : y * (y + star y + 2) = 0 := by linear_combination -4 * y * hzz + y * hy
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have h4 : (y + 1) ^ 2 = 0 := by linear_combination h3 - hy
  have hy1 : y = -1 := by linear_combination pow_eq_zero_iff two_ne_zero |>.mp h4
  rw [hz, hy1] at hE
  have h5 : p ^ 2 + q ^ 2 = p := by linear_combination -hE - hrr
  have h6 : q ^ 2 + p ^ 2 = q := by
    have := congrArg star h5
    rwa [star_add, star_pow, star_pow, hq, ← hq, star_star, hq] at this
  have h7 : p = q := by linear_combination h6 - h5
  rw [← h7] at hpq h5 hsum
  have h8 : p = 1 / 2 := by linear_combination 2 * hpq - h5
  have h9 : r = -3 / 2 := by linear_combination hsum - 2 * h8
  rw [h9] at hrr
  norm_num at hrr

/-- **Four labels**: both vortices have the twist `z`, `z⁸ = 1`, and the `S`-matrix is
`pointedS z`. -/
theorem rank_four {S : Matrix (Fin 4) (Fin 4) ℂ} {θ : Fin 4 → ℂ} {C : Equiv.Perm (Fin 4)} {z : ℂ}
    (h : IsFermionExtension S θ 0 C z 1) (h02 : S 0 2 = 1 / 2) (h03 : S 0 3 = 1 / 2) :
    z ^ 8 = 1 ∧ S = pointedS z ∧ θ = pointedTheta z := by
  have hM := h.toIsModularData
  have h00 := h.total_dim
  have h01 : S 0 1 = 1 / 2 := h.dim_fermion.trans h00
  have hz0 := phase_ne_zero hM
  have t0 := h.twist_vacuum
  have t1 := h.twist_fermion
  have hC0 := h.conj_vacuum
  have h10 := (h.apply_comm 1 0).trans h01
  have h20 := (h.apply_comm 2 0).trans h02
  have h30 := (h.apply_comm 3 0).trans h03
  have h21 := h.apply_comm 2 1
  have h31 := h.apply_comm 3 1
  have h32 := h.apply_comm 3 2
  have hun : ∀ u : ℂ, ‖u‖ = 1 → u * star u = 1 := fun u hu => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hz : z = (θ 2 + θ 3) / 2 := by
    have := modular_entry hM 0 0
    rw [Fin.sum_univ_four, t0, t1, h00, h01, h02, h03, h10, h20, h30] at this
    linear_combination -2 * this
  have hE := modular_entry hM 1 1
  rw [Fin.sum_univ_four, t0, t1, h01, h10, h21, h31] at hE
  have o1 := row_orth_vacuum hM (show (1 : Fin 4) ≠ 0 by decide)
  rw [Fin.sum_univ_four, h00, h01, h02, h03, h10] at o1
  have n1 := h.mul_star_of_dim_one h01 1
  have n2 := h.mul_star_of_dim_one h01 2
  have n3 := h.mul_star_of_dim_one h01 3
  rw [h01] at n1
  rw [h02] at n2
  rw [h03] at n3
  have hC1 : C 1 = 1 := by
    have h3 : C 1 = 0 ∨ C 1 = 1 ∨ C 1 = 2 ∨ C 1 = 3 := by generalize C 1 = k; revert k; decide
    rcases h3 with h3 | h3 | h3 | h3
    · exact absurd (C.injective (h3.trans hC0.symm)) (by decide)
    · exact h3
    · exfalso
      have h4 : C 2 = 1 := by rw [← h3, h.conj_conj]
      have h5 : C 3 = 3 := by
        have h6 : C 3 = 0 ∨ C 3 = 1 ∨ C 3 = 2 ∨ C 3 = 3 := by
          generalize C 3 = k; revert k; decide
        rcases h6 with h6 | h6 | h6 | h6
        · exact absurd (C.injective (h6.trans hC0.symm)) (by decide)
        · exact absurd (C.injective (h6.trans h4.symm)) (by decide)
        · exact absurd (C.injective (h6.trans h3.symm)) (by decide)
        · exact h6
      have h7 : θ 2 = -1 := by rw [← h3, twist_conj hM, t1]
      have h8 : star (S 1 1) = S 1 2 := by rw [h.star_apply, h3, h21]
      have h9 : star (S 1 3) = S 1 3 := by rw [← h31, h.star_apply, h5]
      rw [h8] at n1
      rw [h9] at n3
      rw [h7] at hz hE
      exact no_conj h8 (by linear_combination n1) (by linear_combination n3)
        (by linear_combination 2 * o1) (by linear_combination hz) (hun _ (h.twist_norm 3))
        (hun _ h.norm_phase) (by linear_combination hE)
    · exfalso
      have h4 : C 3 = 1 := by rw [← h3, h.conj_conj]
      have h5 : C 2 = 2 := by
        have h6 : C 2 = 0 ∨ C 2 = 1 ∨ C 2 = 2 ∨ C 2 = 3 := by
          generalize C 2 = k; revert k; decide
        rcases h6 with h6 | h6 | h6 | h6
        · exact absurd (C.injective (h6.trans hC0.symm)) (by decide)
        · exact absurd (C.injective (h6.trans h4.symm)) (by decide)
        · exact h6
        · exact absurd (C.injective (h6.trans h3.symm)) (by decide)
      have h7 : θ 3 = -1 := by rw [← h3, twist_conj hM, t1]
      have h8 : star (S 1 1) = S 1 3 := by rw [h.star_apply, h3, h31]
      have h9 : star (S 1 2) = S 1 2 := by rw [← h21, h.star_apply, h5]
      rw [h8] at n1
      rw [h9] at n2
      rw [h7] at hz hE
      exact no_conj h8 (by linear_combination n1) (by linear_combination n2)
        (by linear_combination 2 * o1) (by linear_combination hz) (hun _ (h.twist_norm 2))
        (hun _ h.norm_phase) (by linear_combination hE)
  rw [h.star_apply, hC1] at n1 n2 n3
  have hpm : ∀ u : ℂ, u * u = (1 / 2) ^ 2 → u = 1 / 2 ∨ u = -1 / 2 := fun u hu => by
    have h3 : (u - 1 / 2) * (u + 1 / 2) = 0 := by linear_combination hu
    exact (mul_eq_zero.mp h3).imp (fun h4 => by linear_combination h4)
      fun h4 => by linear_combination h4
  have h11 : S 1 1 = 1 / 2 := by
    refine (hpm _ n1).resolve_right fun h3 => hz0 ?_
    have n2' : S 1 2 ^ 2 = 1 / 4 := by linear_combination n2
    have n3' : S 1 3 ^ 2 = 1 / 4 := by linear_combination n3
    rw [h3] at hE
    linear_combination hE - θ 2 * n2' - θ 3 * n3' + 1 / 2 * hz
  have h1213 : S 1 2 = -1 / 2 ∧ S 1 3 = -1 / 2 := by
    rw [h11] at o1
    rcases hpm _ n2 with h3 | h3 <;> rcases hpm _ n3 with h4 | h4 <;> rw [h3, h4] at o1 <;>
      first | exact ⟨h3, h4⟩ | (norm_num at o1)
  obtain ⟨h12, h13⟩ := h1213
  rw [h12] at h21
  rw [h13] at h31
  have o2 := row_orth_vacuum hM (show (2 : Fin 4) ≠ 0 by decide)
  have o3 := row_orth_vacuum hM (show (3 : Fin 4) ≠ 0 by decide)
  rw [Fin.sum_univ_four, h00, h01, h02, h03, h20, h21] at o2
  rw [Fin.sum_univ_four, h00, h01, h02, h03, h30, h31, h32] at o3
  have h23 : S 2 3 = -S 2 2 := by linear_combination 2 * o2
  have h33 : S 3 3 = S 2 2 := by linear_combination 2 * o3 - h23
  have hu0 : S 2 2 ≠ 0 := by
    intro h3
    have := h.mul_star_of_dim_one h02 2
    rw [h3, h02] at this
    norm_num at this
  have hsq : (S 2 2) ^ 4 = 1 / 16 := by
    have h3 := h.sq 2 2
    rw [Matrix.mul_apply, Fin.sum_univ_four, h20, h02, h21, h12, h32, h23] at h3
    split_ifs at h3
    · linear_combination (1 / 2 * S 2 2 ^ 2 + 1 / 8) * h3
    · linear_combination (1 / 2 * S 2 2 ^ 2 - 1 / 8) * h3
  have e22 := modular_entry hM 2 2
  have e23 := modular_entry hM 2 3
  rw [Fin.sum_univ_four, t0, t1, h20, h02, h21, h12, h32, h23] at e22
  rw [Fin.sum_univ_four, t0, t1, h20, h03, h21, h13, h33, h23] at e23
  have hzu : z * S 2 2 ≠ 0 := mul_ne_zero hz0 hu0
  have f22 : 2 * θ 2 ^ 2 * S 2 2 = 1 := by
    refine mul_left_cancel₀ hzu ?_
    linear_combination e22 + 2 * θ 2 ^ 2 * S 2 2 ^ 2 * hz
  have f23 : 2 * (θ 2 * θ 3) * S 2 2 = 1 := by
    refine mul_left_cancel₀ hzu ?_
    linear_combination -e23 + 2 * θ 2 * θ 3 * S 2 2 ^ 2 * hz
  have ht2 : θ 2 ≠ 0 := by
    intro h3
    rw [h3] at f22
    norm_num at f22
  have h32' : θ 3 = θ 2 := by
    refine mul_left_cancel₀ (mul_ne_zero ht2 hu0) ?_
    linear_combination 1 / 2 * f23 - 1 / 2 * f22
  have hz2 : z = θ 2 := by rw [hz, h32']; ring
  rw [← hz2] at f22
  have h8 : z ^ 8 = 1 := by
    have h3 : (2 * z ^ 2 * S 2 2) ^ 4 = 1 := by rw [f22, one_pow]
    linear_combination h3 - 16 * z ^ 8 * hsq
  have hu : S 2 2 = z ^ 6 / 2 := by linear_combination -S 2 2 * h8 + z ^ 6 / 2 * f22
  refine ⟨h8, ?_, ?_⟩
  · rw [hu] at h23 h33
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pointedS, charS] <;>
      simp only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, hu, h23, h30, h31, h32, h33] <;>
      ring
  · ext i
    fin_cases i
    · exact t0
    · exact t1
    · exact hz2.symm
    · exact h32'.trans hz2.symm

/-! ## The classification -/

section Classification

variable {m : Type*} [Fintype m] [DecidableEq m] {S : Matrix m m ℂ} {θ : m → ℂ} {v f : m}
  {C : Equiv.Perm m} {z : ℂ}

/-- **Classification.** Modular data with a fermion and total dimension squared `4` have either
three labels, with the Ising `S`-matrix and the twists `(1, z, -1)`, or four labels of dimension
one, with the twists `(1, -1, z, z)`, `z⁸ = 1` and the `S`-matrix `pointedS z`. -/
theorem classification (h : IsFermionExtension S θ v C z f) :
    (∃ e : Fin 3 ≃ m, e 0 = v ∧ e 2 = f ∧ S.submatrix e e = isingS ∧ θ ∘ e = ![1, z, -1]) ∨
      (z ^ 8 = 1 ∧ ∃ e : Fin 4 ≃ m, e 0 = v ∧ e 1 = f ∧ S.submatrix e e = pointedS z ∧
        θ ∘ e = pointedTheta z) := by
  have hfv := h.fermion_ne
  rcases h.labels with ⟨s, hsv, hsf, hall, hs⟩ | ⟨a, b, hav, haf, hbv, hbf, hab, hall, ha, hb⟩
  · left
    have hbij : Function.Bijective (![v, s, f] : Fin 3 → m) := by
      constructor
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
      · intro l
        rcases hall l with rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    obtain ⟨e, he⟩ : ∃ e : Fin 3 ≃ m, ⇑e = ![v, s, f] := ⟨Equiv.ofBijective _ hbij, rfl⟩
    have e0 : e 0 = v := by rw [he]; rfl
    have e1 : e 1 = s := by rw [he]; rfl
    have e2 : e 2 = f := by rw [he]; rfl
    have h' := h.relabel e
    rw [← e0, ← e2, e.symm_apply_apply, e.symm_apply_apply] at h'
    exact ⟨e, e0, e2, rank_three h' (by rw [submatrix_apply, e0, e1, hs])⟩
  · right
    have hbij : Function.Bijective (![v, f, a, b] : Fin 4 → m) := by
      constructor
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
      · intro l
        rcases hall l with rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    obtain ⟨e, he⟩ : ∃ e : Fin 4 ≃ m, ⇑e = ![v, f, a, b] := ⟨Equiv.ofBijective _ hbij, rfl⟩
    have e0 : e 0 = v := by rw [he]; rfl
    have e1 : e 1 = f := by rw [he]; rfl
    have e2 : e 2 = a := by rw [he]; rfl
    have e3 : e 3 = b := by rw [he]; rfl
    have h' := h.relabel e
    rw [← e0, ← e1, e.symm_apply_apply, e.symm_apply_apply] at h'
    obtain ⟨h1, h2, h3⟩ := rank_four h' (by rw [submatrix_apply, e0, e2, ha])
      (by rw [submatrix_apply, e0, e3, hb])
    exact ⟨h1, e, e0, e1, h2, h3⟩

/-- The square of the Ising `S`-matrix is one. -/
theorem isingS_mul_self : isingS * isingS = 1 := (isingAny 0).S_sq

/-- The Verlinde numbers of the Ising `S`-matrix. -/
theorem isingS_verlinde (i j k : Fin 3) : verlindeSum isingS 0 i j k = su2kFusion 2 i j k := by
  have h := (isingAny 0).verlinde_eq i j k
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun l _ => ?_
  have h1 : star (isingS k l) = isingS k l := (isingAny 0).S_real k l
  rw [h1]
  rfl

/-- The indicators of the Ising `S`-matrix with the twists `(1, x, -1)`. -/
theorem isingS_fsSum {x : ℂ} (hx : x ≠ 0) (k : Fin 3) :
    fsSum isingS ![1, x, -1] 0 k = ![1, (x ^ 2 + (x ^ 2)⁻¹) / (√2 : ℝ), 1] k := by
  rw [← ising_family_indicator x hx k]
  unfold fsSum
  simp only [isingS_verlinde]
  rfl

/-- **The value of the phase with three labels.** With the Frobenius-Schur condition, an extension
with three labels has `z⁸ = -1`. -/
theorem pow_eight_eq_neg_one (h : IsFermionExtension S θ v C z f) (hi : IndicatorCondition S θ v C)
    {e : Fin 3 ≃ m} (e0 : e 0 = v) (hS : S.submatrix e e = isingS) (hθ : θ ∘ e = ![1, z, -1]) :
    z ^ 8 = -1 := by
  have hz := phase_ne_zero h.toIsModularData
  have hC : C (e 1) = e 1 := by
    by_contra hne
    have h1 := h.sq (e 1) (e 1)
    rw [ite_eq_right hne] at h1
    have h2 : (S * S) (e 1) (e 1) = (S.submatrix e e * S.submatrix e e) 1 1 := by
      rw [submatrix_mul_equiv, submatrix_apply]
    rw [h2, hS, isingS_mul_self, Matrix.one_apply_eq] at h1
    exact one_ne_zero h1
  have h3 := hi (e 1) hC
  rw [← e0, ← fsSum_submatrix, hS, hθ, isingS_fsSum hz] at h3
  exact (indicator_sq_iff z hz).mp h3

/-- **`z¹⁶ = 1`** for every extension that satisfies the Frobenius-Schur condition. -/
theorem phase_pow_sixteen (h : IsFermionExtension S θ v C z f) (hi : IndicatorCondition S θ v C) :
    z ^ 16 = 1 := by
  rcases classification h with ⟨e, e0, -, hS, hθ⟩ | ⟨h8, -⟩
  · linear_combination (z ^ 8 - 1) * pow_eight_eq_neg_one h hi e0 hS hθ
  · linear_combination (z ^ 8 + 1) * h8

end Classification

/-! ## All sixteen occur -/

/-- **The Ising data with any vortex twist** of absolute value one form an extension. The
Frobenius-Schur condition is a further restriction (`ising_indicatorCondition`). -/
theorem ising_isFermionExtension {x : ℂ} (hx : ‖x‖ = 1) :
    IsFermionExtension isingS ![1, x, -1] 0 1 x 2 where
  symm := (isingAny 0).isModularData.symm
  unitary := (isingAny 0).isModularData.unitary
  sq := (isingAny 0).isModularData.sq
  conj_vacuum := rfl
  vacuum_ne := (isingAny 0).isModularData.vacuum_ne
  twist_norm i := by fin_cases i <;> simp [hx]
  modular_rel := SelfDualModularData.rel_of_entries _ _ _ (SelfDualModularData.ising_family_rel x)
  twist_vacuum := rfl
  twist_fermion := rfl
  dim_fermion := by simp [isingS, S_k2]
  total_dim := by simp [isingS, S_k2]
  dim_pos l := by fin_cases l <;> simp [isingS, S_k2]
  fusion_nat i j k := ⟨su2kFusion 2 i j k, isingS_verlinde i j k⟩

/-- The Ising data with `x⁸ = -1` satisfy the Frobenius-Schur condition. -/
theorem ising_indicatorCondition {x : ℂ} (hx : x ^ 8 = -1) :
    IndicatorCondition isingS ![1, x, -1] 0 1 := by
  have h0 : x ≠ 0 := by rintro rfl; norm_num at hx
  intro k _
  rw [isingS_fsSum h0]
  fin_cases k
  · exact Or.inl rfl
  · exact (indicator_sq_iff x h0).mpr hx
  · exact Or.inl rfl

/-- The product of two labels of the pointed data: `ℤ₂ × ℤ₂` for `true`, `ℤ₄` for `false`. In the
first case both vortices have order two, in the second they square to the fermion. -/
def pointedMul : Bool → Fin 4 → Fin 4 → Fin 4
  | true => ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]
  | false => ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]]

/-- The rows of `charS w` multiply according to the group: `ℤ₂ × ℤ₂` for `w² = 1`, `ℤ₄` for
`w² = -1`. -/
theorem charS_mul {w : ℂ} {b : Bool} (hw : w ^ 2 = if b then 1 else -1) (i j l : Fin 4) :
    charS w i l * charS w j l = 1 / 2 * charS w (pointedMul b i j) l := by
  cases b <;> [replace hw : w ^ 2 = -1 := hw; replace hw : w ^ 2 = 1 := hw] <;>
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [charS, pointedMul] <;>
    first
    | ring1
    | linear_combination (1 / 4 : ℂ) * hw
    | linear_combination (-1 / 4 : ℂ) * hw

/-- `charS w` is unitary for `|w| = 1`. -/
theorem charS_unitary {w : ℂ} (hw : w * star w = 1) : charS w * (charS w)ᴴ = 1 := by
  have h2 : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofNat 2
  have hw' : w * (starRingEnd ℂ) w = 1 := hw
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [charS, Matrix.mul_apply, Fin.sum_univ_four, h2] <;>
    first
    | ring1
    | linear_combination (1 / 2 : ℂ) * hw'
    | linear_combination (-1 / 2 : ℂ) * hw'

/-- **The Verlinde numbers of the pointed data are the group law.** -/
theorem charS_verlinde {w : ℂ} {b : Bool} (hw : w ^ 2 = if b then 1 else -1)
    (hn : w * star w = 1) (i j k : Fin 4) :
    verlindeSum (charS w) 0 i j k = if pointedMul b i j = k then 1 else 0 := by
  have h0 : ∀ l, charS w 0 l = 1 / 2 := fun l => by fin_cases l <;> rfl
  calc verlindeSum (charS w) 0 i j k
      = (charS w * (charS w)ᴴ) (pointedMul b i j) k := by
        rw [verlindeSum, Matrix.mul_apply]
        refine sum_congr rfl fun l _ => ?_
        rw [h0, charS_mul hw, conjTranspose_apply]
        ring
    _ = _ := by rw [charS_unitary hn, Matrix.one_apply]

/-- The charge conjugation of the pointed data: trivial for `ℤ₂ × ℤ₂`, the exchange of the two
vortices for `ℤ₄`. -/
def pointedConj : Bool → Equiv.Perm (Fin 4)
  | true => 1
  | false => Equiv.swap 2 3

/-- `(charS w)²` is the charge conjugation. -/
theorem charS_sq {w : ℂ} {b : Bool} (hw : w ^ 2 = if b then 1 else -1) (i j : Fin 4) :
    (charS w * charS w) i j = if pointedConj b i = j then 1 else 0 := by
  cases b <;> [replace hw : w ^ 2 = -1 := hw; replace hw : w ^ 2 = 1 := hw] <;>
    fin_cases i <;> fin_cases j <;>
    simp [charS, Matrix.mul_apply, Fin.sum_univ_four, pointedConj, Equiv.swap_apply_def] <;>
    first
    | ring1
    | linear_combination (1 / 2 : ℂ) * hw
    | linear_combination (-1 / 2 : ℂ) * hw

/-- The modular relation of the pointed data. -/
theorem pointed_modular_rel {x w : ℂ} (hw : w * x ^ 2 = 1) :
    (charS w * diagonal (pointedTheta x)) ^ 3 = x • charS w ^ 2 := by
  refine SelfDualModularData.rel_of_entries _ _ _ fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [charS, pointedTheta, Fin.sum_univ_four] <;>
    first
    | ring1
    | exact Or.inl (by ring1)
    | linear_combination (x * w / 2) * hw
    | linear_combination (-x * w / 2) * hw

private theorem norm_eq_one_of_pow {x : ℂ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) : ‖x‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one hx hn

private theorem pointed_w_sq {x : ℂ} {b : Bool} (hb : x ^ 4 = if b then 1 else -1) :
    (x ^ 6) ^ 2 = if b then 1 else -1 := by
  cases b <;> [replace hb : x ^ 4 = -1 := hb; replace hb : x ^ 4 = 1 := hb] <;>
    [change (x ^ 6) ^ 2 = -1; change (x ^ 6) ^ 2 = 1]
  · linear_combination (x ^ 8 - x ^ 4 + 1) * hb
  · linear_combination (x ^ 8 + x ^ 4 + 1) * hb

private theorem pow_eight_of_pow_four {x : ℂ} {b : Bool} (hb : x ^ 4 = if b then 1 else -1) :
    x ^ 8 = 1 := by
  cases b <;> [replace hb : x ^ 4 = -1 := hb; replace hb : x ^ 4 = 1 := hb]
  · linear_combination (x ^ 4 - 1) * hb
  · linear_combination (x ^ 4 + 1) * hb

private theorem pointed_w_norm {x : ℂ} (hx : x ^ 8 = 1) : x ^ 6 * star (x ^ 6) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,
    norm_eq_one_of_pow (by norm_num) hx]
  norm_num

/-- **The pointed data with vortex twist `x`** form an extension with phase `x`: for `x⁴ = 1` with
the fusion rules of `ℤ₂ × ℤ₂`, for `x⁴ = -1` with those of `ℤ₄`. The toric code is `x = 1`. -/
theorem pointed_isFermionExtension {x : ℂ} {b : Bool} (hb : x ^ 4 = if b then 1 else -1) :
    IsFermionExtension (pointedS x) (pointedTheta x) 0 (pointedConj b) x 1 where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  unitary := charS_unitary (pointed_w_norm (pow_eight_of_pow_four hb))
  sq := charS_sq (pointed_w_sq hb)
  conj_vacuum := by cases b <;> decide
  vacuum_ne l := by fin_cases l <;> simp [pointedS, charS]
  twist_norm i := by
    have h := norm_eq_one_of_pow (by norm_num) (pow_eight_of_pow_four hb)
    fin_cases i <;> simp [pointedTheta, h]
  modular_rel := pointed_modular_rel (by linear_combination pow_eight_of_pow_four hb)
  twist_vacuum := rfl
  twist_fermion := rfl
  dim_fermion := rfl
  total_dim := rfl
  dim_pos l := by fin_cases l <;> simp [pointedS, charS]
  fusion_nat i j k := ⟨if pointedMul b i j = k then 1 else 0, by
    rw [pointedS, charS_verlinde (pointed_w_sq hb) (pointed_w_norm (pow_eight_of_pow_four hb))]
    split <;> simp⟩

/-- The pointed data satisfy the Frobenius-Schur condition. -/
theorem pointed_indicatorCondition {x : ℂ} {b : Bool} (hb : x ^ 4 = if b then 1 else -1) :
    IndicatorCondition (pointedS x) (pointedTheta x) 0 (pointedConj b) := by
  have h0 : x ≠ 0 := by
    rintro rfl
    cases b <;> norm_num at hb
  have hr : ∀ l, pointedS x 0 l = 1 / 2 := fun l => by fin_cases l <;> rfl
  intro k hk
  have hsum : fsSum (pointedS x) (pointedTheta x) 0 k =
      ∑ i, ∑ j, if pointedMul b i j = k then
        1 / 4 * (pointedTheta x i / pointedTheta x j) ^ 2 else 0 := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hr, hr, pointedS,
      charS_verlinde (pointed_w_sq hb) (pointed_w_norm (pow_eight_of_pow_four hb))]
    split <;> ring
  rw [hsum]
  cases b
  · fin_cases k
    · left
      simp [Fin.sum_univ_four, pointedMul, pointedTheta, h0]
      norm_num
    · left
      simp [Fin.sum_univ_four, pointedMul, pointedTheta, h0]
      norm_num
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
  · replace hb : x ^ 4 = 1 := hb
    have hx2 : x ^ 2 = 1 ∨ x ^ 2 = -1 := mul_self_eq_one_iff.mp (by linear_combination hb)
    fin_cases k
    · left
      simp [Fin.sum_univ_four, pointedMul, pointedTheta, h0]
      norm_num
    · left
      simp [Fin.sum_univ_four, pointedMul, pointedTheta, h0]
      norm_num
    · refine hx2.imp (fun h => ?_) fun h => ?_ <;>
        simp [Fin.sum_univ_four, pointedMul, pointedTheta, div_pow, h] <;> norm_num
    · refine hx2.imp (fun h => ?_) fun h => ?_ <;>
        simp [Fin.sum_univ_four, pointedMul, pointedTheta, div_pow, h] <;> norm_num

/-- **The phase is not a complete invariant without the Frobenius-Schur condition.** The Ising
`S`-matrix with the twists `(1, 1, -1)` and the toric code are both extensions of the fermion with
the phase `1`. They have three and four labels, so no relabelling relates them. The first one does
not satisfy the Frobenius-Schur condition. -/
theorem phase_one_not_complete :
    IsFermionExtension isingS ![1, 1, -1] 0 1 1 2 ∧
      IsFermionExtension (pointedS 1) (pointedTheta 1) 0 (pointedConj true) 1 1 ∧
      IsEmpty (Fin 3 ≃ Fin 4) ∧ ¬ IndicatorCondition isingS ![1, 1, -1] 0 1 := by
  refine ⟨ising_isFermionExtension norm_one, pointed_isFermionExtension (by simp),
    ⟨fun e => by simpa using Fintype.card_congr e⟩, fun h => ?_⟩
  have h1 := h 1 rfl
  rw [isingS_fsSum one_ne_zero] at h1
  have h2 := (indicator_sq_iff 1 one_ne_zero).mp h1
  norm_num at h2

/-! ## Sixteen classes -/

/-- **An extension of the fermion with its labels numbered**, satisfying the Frobenius-Schur
condition. -/
structure FermionExtension where
  /-- The number of labels. -/
  n : ℕ
  /-- The `S`-matrix. -/
  S : Matrix (Fin n) (Fin n) ℂ
  /-- The twists. -/
  θ : Fin n → ℂ
  /-- The vacuum. -/
  v : Fin n
  /-- The charge conjugation. -/
  C : Equiv.Perm (Fin n)
  /-- The phase of the modular relation. -/
  z : ℂ
  /-- The fermion. -/
  f : Fin n
  /-- The relations. -/
  isExtension : IsFermionExtension S θ v C z f
  /-- The Frobenius-Schur condition. -/
  indicator : IndicatorCondition S θ v C

/-- **Equality up to relabelling**: a bijection of the labels that respects the vacuum, the fermion,
the `S`-matrix and the twists. -/
def Related (A B : FermionExtension) : Prop :=
  ∃ e : Fin A.n ≃ Fin B.n, e A.v = B.v ∧ e A.f = B.f ∧ B.S.submatrix e e = A.S ∧ B.θ ∘ e = A.θ

private theorem related_of_model {k : ℕ} {A B : FermionExtension} {M : Matrix (Fin k) (Fin k) ℂ}
    {t : Fin k → ℂ} {i j : Fin k} {a : Fin k ≃ Fin A.n} {b : Fin k ≃ Fin B.n}
    (ha : a i = A.v ∧ a j = A.f ∧ A.S.submatrix a a = M ∧ A.θ ∘ a = t)
    (hb : b i = B.v ∧ b j = B.f ∧ B.S.submatrix b b = M ∧ B.θ ∘ b = t) : Related A B := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  refine ⟨a.symm.trans b, ?_, ?_, ?_, ?_⟩
  · rw [← a1, Equiv.trans_apply, a.symm_apply_apply, b1]
  · rw [← a2, Equiv.trans_apply, a.symm_apply_apply, b2]
  · ext p q
    have h1 := congrFun (congrFun (a3.trans b3.symm) (a.symm p)) (a.symm q)
    simpa using h1.symm
  · ext p
    have h1 := congrFun (a4.trans b4.symm) (a.symm p)
    simpa using h1.symm

/-- **The phase is a complete invariant.** Two extensions are equal up to relabelling if and only if
their phases are equal. -/
theorem related_iff_phase_eq (A B : FermionExtension) : Related A B ↔ A.z = B.z := by
  constructor
  · rintro ⟨e, e1, -, e3, e4⟩
    rw [← A.isExtension.gauss_sum, ← B.isExtension.gauss_sum, ← e1, ← e3, ← e4, ← e.sum_comp]
    rfl
  · intro hz
    rcases classification A.isExtension with ⟨a, a1, a2, a3, a4⟩ | ⟨a8, a, ha⟩ <;>
      rcases classification B.isExtension with ⟨b, b1, b2, b3, b4⟩ | ⟨b8, b, hb⟩
    · exact related_of_model ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, by rw [b4, hz]⟩
    · have h1 := pow_eight_eq_neg_one A.isExtension A.indicator a1 a3 a4
      rw [hz, b8] at h1
      norm_num at h1
    · have h1 := pow_eight_eq_neg_one B.isExtension B.indicator b1 b3 b4
      rw [← hz, a8] at h1
      norm_num at h1
    · rw [← hz] at hb
      exact related_of_model ha hb

/-- Equality up to relabelling is an equivalence relation. -/
def relatedSetoid : Setoid FermionExtension where
  r := Related
  iseqv := ⟨fun A => (related_iff_phase_eq A A).mpr rfl,
    fun {A B} h => (related_iff_phase_eq B A).mpr ((related_iff_phase_eq A B).mp h).symm,
    fun {A B D} h k => (related_iff_phase_eq A D).mpr
      (((related_iff_phase_eq A B).mp h).trans ((related_iff_phase_eq B D).mp k))⟩

/-- **Every sixteenth root of unity is the phase of an extension**, with the Ising `S`-matrix for
`x⁸ = -1` and pointed for `x⁸ = 1`. -/
theorem exists_phase {x : ℂ} (hx : x ^ 16 = 1) : ∃ A : FermionExtension, A.z = x := by
  have h1 : (x ^ 8 - 1) * (x ^ 8 + 1) = 0 := by linear_combination hx
  rcases mul_eq_zero.mp h1 with h | h
  · have h2 : (x ^ 4 - 1) * (x ^ 4 + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have hb : x ^ 4 = if true then 1 else -1 := by simp; linear_combination h3
      exact ⟨⟨4, _, _, _, _, _, _, pointed_isFermionExtension hb, pointed_indicatorCondition hb⟩,
        rfl⟩
    · have hb : x ^ 4 = if false then 1 else -1 := by simp; linear_combination h3
      exact ⟨⟨4, _, _, _, _, _, _, pointed_isFermionExtension hb, pointed_indicatorCondition hb⟩,
        rfl⟩
  · exact ⟨⟨3, _, _, _, _, _, _,
      ising_isFermionExtension (norm_eq_one_of_pow (by norm_num) hx),
      ising_indicatorCondition (by linear_combination h)⟩, rfl⟩

/-- **The classes of extensions are the sixteenth roots of unity**, by the phase. -/
noncomputable def classesEquiv : Quotient relatedSetoid ≃ {x : ℂ // x ^ 16 = 1} :=
  Equiv.ofBijective
    (Quotient.lift (s := relatedSetoid)
      (fun A => ⟨A.z, phase_pow_sixteen A.isExtension A.indicator⟩)
      fun A B h => Subtype.ext ((related_iff_phase_eq A B).mp h))
    ⟨by
      rintro ⟨A⟩ ⟨B⟩ h
      exact Quotient.sound (s := relatedSetoid)
        ((related_iff_phase_eq A B).mpr (congrArg Subtype.val h)),
    by
      rintro ⟨x, hx⟩
      obtain ⟨A, hA⟩ := exists_phase hx
      exact ⟨Quotient.mk relatedSetoid A, Subtype.ext hA⟩⟩

private theorem card_roots (n : ℕ) [NeZero n] : Nat.card {x : ℂ // x ^ n = 1} = n := by
  have h1 : ∀ x : ℂ, x ∈ Polynomial.nthRootsFinset n (1 : ℂ) ↔ x ^ n = 1 := fun x =>
    Polynomial.mem_nthRootsFinset (NeZero.pos n) 1
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => (h1 x).symm), Nat.card_eq_fintype_card,
    Fintype.card_coe, (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).card_nthRootsFinset]

/-- **The sixteenfold way.** Up to relabelling there are exactly sixteen sets of modular data with a
fermion, total dimension squared `4` and the Frobenius-Schur condition. -/
theorem card_classes : Nat.card (Quotient relatedSetoid) = 16 := by
  rw [Nat.card_congr classesEquiv]
  exact card_roots 16

/-- Eight of the sixteen phases are pointed, `x⁸ = 1`. -/
theorem card_pointed_phases : Nat.card {x : ℂ // x ^ 8 = 1} = 8 := card_roots 8

/-- Eight of the sixteen phases are of Ising type, `x⁸ = -1`. -/
theorem card_ising_phases : Nat.card {x : ℂ // x ^ 8 = -1} = 8 := by
  have hw := SelfDualModularData.isingW_pow8
  have h0 : SelfDualModularData.isingW ≠ 0 := Complex.exp_ne_zero _
  refine (Nat.card_congr ((Equiv.mulLeft₀ _ h0).subtypeEquiv fun x => ?_)).symm.trans
    card_pointed_phases
  change x ^ 8 = 1 ↔ (SelfDualModularData.isingW * x) ^ 8 = -1
  rw [mul_pow, hw]
  constructor <;> intro h <;> linear_combination -h

/-- **The label `ν` of Kitaev.** The phase of an extension is `exp(2πi c/8)` with the central charge
`c = ν/2` of `Kitaev16.kitaevCentralCharge`, for exactly one `ν` in `0, …, 15`. -/
theorem existsUnique_kitaev_label (A : FermionExtension) :
    ∃! ν : ℕ, ν < 16 ∧
      A.z = Complex.exp (2 * Real.pi * Complex.I * (Kitaev16.kitaevCentralCharge ν : ℂ) / 8) := by
  have hp := Complex.isPrimitiveRoot_exp 16 (by norm_num)
  have he : ∀ ν : ℕ, Complex.exp
      (2 * Real.pi * Complex.I * (Kitaev16.kitaevCentralCharge ν : ℂ) / 8)
        = Complex.exp (2 * Real.pi * Complex.I / (16 : ℕ)) ^ ν := fun ν => by
    rw [← Complex.exp_natCast_mul, Kitaev16.kitaevCentralCharge]
    congr 1
    push_cast
    ring
  simp only [he]
  obtain ⟨ν, hν, h⟩ := hp.eq_pow_of_pow_eq_one (phase_pow_sixteen A.isExtension A.indicator)
  exact ⟨ν, ⟨hν, h.symm⟩, fun μ hμ => hp.pow_inj hμ.1 hν (hμ.2.symm.trans h.symm)⟩

end SKEFTHawking.SixteenfoldWay
