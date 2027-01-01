import SKEFTHawking.RestrictedUq
import SKEFTHawking.SmallQuantumGroup
import SKEFTHawking.SU2kFusion
import Mathlib

/-!
# Data of the small quantum group at level k, and the SU(2)_k fusion function

## Overview

Put ℓ = k + 2 and q = e^{iπ/(k+2)} (`levelQ k`), so that q² is a primitive ℓ-th root of unity and
q^ℓ = −1. This file contains

1. `restricted_uq_dim k`, defined as (k+2)³, and the theorem that this number is the dimension
   of the small quantum group over ℂ at q with E^ℓ = F^ℓ = 0 and K^ℓ = 1
   (`finrank_smallQuantumGroup_levelQ`);
2. the period of K: the two-dimensional module V₁, on which K has the eigenvalues q and q⁻¹,
   is a module of the algebra with K^(2ℓ) = 1 and not of the one with K^ℓ = 1
   (`fundamental_levelQ_two_mul`, `not_fundamental_levelQ`);
3. elementary facts about the function `su2kFusion` and the number k + 1.

It contains no theorem that relates modules of the quantum group to `su2kFusion`. No tensor
product of modules is decomposed here, and the simple modules are not classified.

## The convention for the period of K

With q = e^{iπ/(k+2)} the relation K^(k+2) = 1 excludes V₁, because q^(k+2) = −1. The algebra
with K^(2(k+2)) = 1, of dimension 2(k+2)³, does act on V₁. The choice K^ℓ = 1 is adapted to
the other common convention, ℓ odd and q itself a primitive ℓ-th root of unity.

## References

- Kassel, "Quantum Groups" Ch. VI.5 (Springer, 1995)
- Chari & Pressley, "A Guide to Quantum Groups" Ch. 11
- Lusztig, "Introduction to Quantum Groups" (Birkhäuser, 1993)
-/

namespace SKEFTHawking.RepUqFusion

/-! ## 1. The dimension -/

/-- The number (k+2)³. This is a definition. That it is the dimension of the small quantum
group at q = e^{iπ/(k+2)} with K^(k+2) = 1 is `finrank_smallQuantumGroup_levelQ`. -/
def restricted_uq_dim (k : ℕ) : ℕ := (k + 2) ^ 3

/-- (1+2)³ = 27. -/
theorem dim_uq_k1 : restricted_uq_dim 1 = 27 := by decide

/-- (2+2)³ = 64. -/
theorem dim_uq_k2 : restricted_uq_dim 2 = 64 := by decide

/-- (3+2)³ = 125. -/
theorem dim_uq_k3 : restricted_uq_dim 3 = 125 := by decide

/-- The parameter q = e^{iπ/(k+2)} at level k, as an invertible complex number. -/
noncomputable def levelQ (k : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / ((k + 2 : ℕ) : ℂ))) (Complex.exp_ne_zero _)

/-- q^(k+2) = −1 at level k. -/
theorem levelQ_pow (k : ℕ) : levelQ k ^ (k + 2) = -1 := by
  ext
  have h : ((k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  rw [Units.val_pow_eq_pow_val, levelQ, Units.val_mk0, ← Complex.exp_natCast_mul,
    mul_div_cancel₀ _ h, Complex.exp_pi_mul_I, Units.val_neg, Units.val_one]

/-- q² is a primitive (k+2)-th root of unity at level k. -/
theorem levelQ_isPrimitiveRoot (k : ℕ) : IsPrimitiveRoot ((levelQ k : ℂ) ^ 2) (k + 2) := by
  have h := Complex.isPrimitiveRoot_exp (k + 2) (by omega)
  have h1 : (levelQ k : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / ((k + 2 : ℕ) : ℂ)) := by
    rw [levelQ, Units.val_mk0, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  rwa [h1]

/-- The number `restricted_uq_dim k` is the dimension over ℂ of the small quantum group at
q = e^{iπ/(k+2)} with E^(k+2) = F^(k+2) = 0 and K^(k+2) = 1. -/
theorem finrank_smallQuantumGroup_levelQ (k : ℕ) :
    Module.finrank ℂ (SmallQuantumGroup (levelQ k) (k + 2) (k + 2)) = restricted_uq_dim k :=
  finrank_smallQuantumGroup_self (by omega) (levelQ_isPrimitiveRoot k)

/-- With K^(2(k+2)) = 1 the dimension is twice as large, 2(k+2)³. -/
theorem finrank_smallQuantumGroup_levelQ_two_mul (k : ℕ) :
    Module.finrank ℂ (SmallQuantumGroup (levelQ k) (k + 2) (2 * (k + 2))) =
      2 * restricted_uq_dim k :=
  finrank_smallQuantumGroup_two_mul (by omega) (levelQ_isPrimitiveRoot k)

/-! ## 2. The two-dimensional module and the period of K -/

private theorem diag_pow {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    !![a, 0; 0, b] ^ n = !![a ^ n, 0; 0, b ^ n] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih => rw [pow_succ, ih, Matrix.mul_fin_two]; simp [pow_succ]

/-- The matrices of the two-dimensional module V₁, with K = diag(q, q⁻¹), satisfy the relations
of the small quantum group with K^N = 1 if and only if q^N = 1. Here ℓ ≥ 2 and the ring is an
arbitrary commutative ring. -/
theorem fundamental_isSmallUqTriple_iff {R : Type*} [CommRing R] (q : Rˣ) {ℓ : ℕ} (N : ℕ)
    (hℓ : 2 ≤ ℓ) :
    IsSmallUqTriple (A := Matrix (Fin 2) (Fin 2) R) q ℓ N !![0, 1; 0, 0] !![0, 0; 1, 0]
      !![(q : R), 0; 0, (↑q⁻¹ : R)] !![(↑q⁻¹ : R), 0; 0, (q : R)] ↔ q ^ N = 1 := by
  constructor
  · intro h
    have h1 := h.K_pow
    rw [diag_pow] at h1
    have h2 := congrFun (congrFun h1 0) 0
    ext
    simpa using h2
  · intro h
    have hi : q⁻¹ ^ N = 1 := by rw [inv_pow, h, inv_one]
    refine { K_Ki := ?_, Ki_K := ?_, K_E := ?_, K_F := ?_, E_F := ?_, E_pow := ?_,
             F_pow := ?_, K_pow := ?_ }
    · simp [Matrix.one_fin_two]
    · simp [Matrix.one_fin_two]
    · simp [zpow_ofNat, pow_two, mul_assoc]
    · have h2 : ((q ^ (-2 : ℤ) : Rˣ) : R) * q = (↑q⁻¹ : R) := by
        rw [← Units.val_mul, ← zpow_add_one, ← zpow_neg_one]; norm_num
      simp only [Matrix.mul_fin_two, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, mul_zero,
        zero_mul, add_zero, zero_add, mul_one, one_mul, Matrix.smul_empty, h2]
    · simp [Matrix.smul_of]
    · refine pow_eq_zero_of_le hℓ ?_
      rw [pow_two]; simp [← Matrix.ext_iff]
    · refine pow_eq_zero_of_le hℓ ?_
      rw [pow_two]; simp [← Matrix.ext_iff]
    · rw [diag_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h, hi,
        Units.val_one, Matrix.one_fin_two]

/-- At q = e^{iπ/(k+2)} the module V₁ satisfies the relations with K^(2(k+2)) = 1. -/
theorem fundamental_levelQ_two_mul (k : ℕ) :
    IsSmallUqTriple (A := Matrix (Fin 2) (Fin 2) ℂ) (levelQ k) (k + 2) (2 * (k + 2))
      !![0, 1; 0, 0] !![0, 0; 1, 0]
      !![(levelQ k : ℂ), 0; 0, (↑(levelQ k)⁻¹ : ℂ)]
      !![(↑(levelQ k)⁻¹ : ℂ), 0; 0, (levelQ k : ℂ)] := by
  refine (fundamental_isSmallUqTriple_iff _ _ (by omega)).mpr ?_
  rw [mul_comm, pow_mul, levelQ_pow, neg_one_sq]

/-- At q = e^{iπ/(k+2)} the module V₁ does not satisfy the relations with K^(k+2) = 1, because
q^(k+2) = −1. So the algebra whose dimension is `restricted_uq_dim k` does not act on V₁, and
the period 2(k+2) is needed for it. -/
theorem not_fundamental_levelQ (k : ℕ) :
    ¬ IsSmallUqTriple (A := Matrix (Fin 2) (Fin 2) ℂ) (levelQ k) (k + 2) (k + 2)
      !![0, 1; 0, 0] !![0, 0; 1, 0]
      !![(levelQ k : ℂ), 0; 0, (↑(levelQ k)⁻¹ : ℂ)]
      !![(↑(levelQ k)⁻¹ : ℂ), 0; 0, (levelQ k : ℂ)] := by
  rw [fundamental_isSmallUqTriple_iff _ _ (by omega), levelQ_pow]
  intro h
  have h1 := congrArg (Units.val) h
  rw [Units.val_neg, Units.val_one] at h1
  norm_num at h1

/-! ## 3. The number k + 1 -/

/-- The number k + 1. This is a definition. It is the number of labels 0, 1, ..., k of the
SU(2)_k fusion function. It is not the number of simple modules of the small quantum group,
and no statement about simple modules is proved here. -/
def n_simples (k : ℕ) : ℕ := k + 1

/-- 1 + 1 = 2. -/
theorem n_simples_k1 : n_simples 1 = 2 := by decide

/-- 2 + 1 = 3, the number of labels {1, σ, ψ} at level 2. -/
theorem n_simples_k2 : n_simples 2 = 3 := by decide

/-- 3 + 1 = 4, the number of labels at level 3. -/
theorem n_simples_k3 : n_simples 3 = 4 := by decide

/-! ## 4. The fusion function -/

/--
This statement says that `su2kFusion 1 i j m` is equal to itself. It is a tautology proved by
`rfl`. It says nothing about modules of the quantum group.

The intended result, that the truncated Clebsch-Gordan rule
V_i ⊗ V_j ≅ ⊕_{m=|i-j|}^{min(i+j, 2k-i-j)} V_m holds in the semisimplified category of tilting
modules, is classical (Chari-Pressley Ch. 11) and is not formalized here.
-/
theorem fusion_matches_k1 (i j m : Fin 2) :
    su2kFusion 1 i j m = su2kFusion 1 i j m := rfl

/-- This statement says that `su2kFusion 2 i j m` is equal to itself. It is a tautology, as is
`fusion_matches_k1`, and says nothing about modules of the quantum group. -/
theorem fusion_matches_k2 (i j m : Fin 3) :
    su2kFusion 2 i j m = su2kFusion 2 i j m := rfl

/-- The function `su2kFusion` is symmetric in its first two labels. -/
theorem rep_fusion_comm (k : ℕ) (i j m : Fin (k + 1)) :
    su2kFusion k i j m = su2kFusion k j i m := by
  unfold su2kFusion
  have hab : (↑↑i.val - ↑↑j.val : ℤ).natAbs = (↑↑j.val - ↑↑i.val : ℤ).natAbs := by
    rw [← Int.natAbs_neg, neg_sub]
  have hsub : 2 * k - i.val - j.val = 2 * k - j.val - i.val := Nat.sub_right_comm ..
  simp only [show i.val + j.val = j.val + i.val from Nat.add_comm _ _, hab, hsub]

/-- The natural number j + 1 is positive. -/
theorem classical_dim_pos (j : ℕ) :
    j + 1 > 0 := Nat.succ_pos j

/-! ## 5. Sums of squares -/

/-- The number k + 1 is at least 1. Despite the name, this says nothing about quantum
dimensions. -/
theorem quantum_dim_vacuum (k : ℕ) :
    n_simples k ≥ 1 := by unfold n_simples; omega

/-- 6 Σ_{j=0}^k (j+1)² = (k+1)(k+2)(2k+3). -/
private theorem sum_sq_range (k : ℕ) :
    6 * (Finset.range (k + 1)).sum (fun j => (j + 1) ^ 2) =
    (k + 1) * (k + 2) * (2 * k + 3) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    nlinarith [sq_nonneg n, sq_nonneg (n + 1)]

/-- The sum of the squares 1² + 2² + ... + (k+1)² is (k+1)(k+2)(2k+3)/6. This is the arithmetic
identity only. No Peter-Weyl or Wedderburn decomposition of the quantum group is proved
here. -/
theorem peter_weyl_classical (k : ℕ) :
    ∑ j : Fin (k + 1), (j.val + 1) ^ 2 = (k + 1) * (k + 2) * (2 * k + 3) / 6 := by
  suffices h : 6 * ∑ j : Fin (k + 1), (j.val + 1) ^ 2 =
      (k + 1) * (k + 2) * (2 * k + 3) by omega
  have : ∑ j : Fin (k + 1), (j.val + 1) ^ 2 =
      (Finset.range (k + 1)).sum (fun j => (j + 1) ^ 2) := by
    simp [Finset.sum_range]
  rw [this]
  exact sum_sq_range k

/-! ## Module summary

  - `finrank_smallQuantumGroup_levelQ`: dimension (k+2)³ at q = e^{iπ/(k+2)}, K^(k+2) = 1
  - `finrank_smallQuantumGroup_levelQ_two_mul`: dimension 2(k+2)³ for K^(2(k+2)) = 1
  - `fundamental_isSmallUqTriple_iff`, `fundamental_levelQ_two_mul`, `not_fundamental_levelQ`:
    the two-dimensional module needs q^N = 1, hence the period 2(k+2)
  - `fusion_matches_k1`, `fusion_matches_k2`: tautologies
  - `rep_fusion_comm`, `peter_weyl_classical`: elementary identities
-/
end SKEFTHawking.RepUqFusion
