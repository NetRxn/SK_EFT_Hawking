/-
Phase 5c Wave 5 (stretch): the relations E^ell = F^ell = 0, K^ell = 1 over a generic parameter

`SmallUq k ell` is the algebra over the Laurent polynomials k[q, q^{-1}] with the Chevalley
relations of U_q(sl_2) and E^ell = 0, F^ell = 0, K^ell = 1.

It is not the small quantum group u_q(sl_2). The parameter is an indeterminate here, and
K^ell = 1 with K E = q^2 E K forces (q^(2 ell) - 1) E = 0, and the same for F and
K - K^{-1}. So in every module over a field where q acts by a number with q^(2 ell) ≠ 1 the
generators E and F act as zero (`suq_collapse`). The small quantum group, at a
number q with q^2 a primitive ell-th root of unity, is defined in SmallQuantumGroup.lean, and its
dimension ell^3 is proved there. `SmallUq k ell` maps to it, generators to generators and the
parameter to q (`smallUqSpecialise`). That it is the quotient by the parameter minus q is not
proved.

Nothing is proved here about a Hopf structure or about simple modules.

References:
  Lusztig, J. Amer. Math. Soc. 3, 257 (1990)
  Chari-Pressley, "A Guide to Quantum Groups" (Cambridge, 1994), Ch. 9
  Etingof-Semenyakin, "Brief Introduction to Quantum Groups"
  Lit-Search/Phase-5c/The restricted quantum group...
-/

import Mathlib
import SKEFTHawking.Uqsl2

open LaurentPolynomial

universe u

noncomputable section

namespace SKEFTHawking

variable (k : Type u) [CommRing k]

/-! ## 1. Restricted relations

For a fixed ell, with q still an indeterminate, we add:
  E^ell = 0,  F^ell = 0,  K^ell = 1
to the Chevalley relations of U_q(sl_2).
-/

variable (ell : Nat) (hell : ell ≥ 3)

-- Reuse the helpers from Uqsl2
private abbrev rscal (r : LaurentPolynomial k) :
    FreeAlgebra (LaurentPolynomial k) Uqsl2Gen :=
  algebraMap (LaurentPolynomial k) (FreeAlgebra (LaurentPolynomial k) Uqsl2Gen) r

private abbrev rg (x : Uqsl2Gen) : FreeAlgebra (LaurentPolynomial k) Uqsl2Gen :=
  FreeAlgebra.ι (LaurentPolynomial k) x

/--
The Chevalley relations of U_q(sl_2) plus the nilpotency/torsion relations, over the Laurent
polynomials in q.
-/
inductive RestrictedRel :
    FreeAlgebra (LaurentPolynomial k) Uqsl2Gen →
    FreeAlgebra (LaurentPolynomial k) Uqsl2Gen → Prop
  -- Chevalley relations (inherited from U_q(sl_2))
  | KKinv : RestrictedRel (rg k .K * rg k .Kinv) 1
  | KinvK : RestrictedRel (rg k .Kinv * rg k .K) 1
  | KE : RestrictedRel (rg k .K * rg k .E) (rscal k (T 2) * rg k .E * rg k .K)
  | KF : RestrictedRel (rg k .K * rg k .F) (rscal k (T (-2)) * rg k .F * rg k .K)
  | Serre : RestrictedRel
      (rscal k (T 1 - T (-1)) * (rg k .E * rg k .F - rg k .F * rg k .E))
      (rg k .K - rg k .Kinv)
  -- Nilpotency: E^ell = 0
  | Enil : RestrictedRel (rg k .E ^ ell) 0
  -- Nilpotency: F^ell = 0
  | Fnil : RestrictedRel (rg k .F ^ ell) 0
  -- Torsion: K^ell = 1
  | Ktors : RestrictedRel (rg k .K ^ ell) 1
  -- K^{-1} torsion: (K^{-1})^ell = 1 (follows from K^ell = 1, but stated for completeness)
  | Kinvtors : RestrictedRel (rg k .Kinv ^ ell) 1

/-! ## 2. The quotient algebra over the Laurent polynomials -/

/--
The quotient of the free algebra over k[q, q^{-1}] by the Chevalley relations together with
E^ell = F^ell = 0 and K^ell = 1.

This algebra is not the small quantum group: E, F and K - K^{-1} are torsion in it, see
`suq_torsion_E`, `suq_torsion_F`, `suq_torsion_K` and `suq_collapse`. The
small quantum group is defined at a number q with q^2 a primitive ell-th root of unity, see
SmallQuantumGroup.lean.
-/
abbrev SmallUq := RingQuot (RestrictedRel k ell)

/-- The quotient map. -/
noncomputable def smallUqMk :
    FreeAlgebra (LaurentPolynomial k) Uqsl2Gen →ₐ[LaurentPolynomial k] SmallUq k ell :=
  RingQuot.mkAlgHom _ (RestrictedRel k ell)

-- Generators of `SmallUq k ell`
noncomputable def suqE : SmallUq k ell := smallUqMk k ell (rg k .E)
noncomputable def suqF : SmallUq k ell := smallUqMk k ell (rg k .F)
noncomputable def suqK : SmallUq k ell := smallUqMk k ell (rg k .K)
noncomputable def suqKinv : SmallUq k ell := smallUqMk k ell (rg k .Kinv)

/-! ## 3. Relations in `SmallUq k ell` -/

/-- E^ell = 0 in `SmallUq k ell`. -/
theorem suq_E_nilpotent : suqE k ell ^ ell = 0 := by
  show smallUqMk k ell (rg k .E) ^ ell = 0
  rw [← map_pow, ← map_zero (smallUqMk k ell)]
  exact RingQuot.mkAlgHom_rel _ RestrictedRel.Enil

/-- F^ell = 0 in `SmallUq k ell`. -/
theorem suq_F_nilpotent : suqF k ell ^ ell = 0 := by
  show smallUqMk k ell (rg k .F) ^ ell = 0
  rw [← map_pow, ← map_zero (smallUqMk k ell)]
  exact RingQuot.mkAlgHom_rel _ RestrictedRel.Fnil

/-- K^ell = 1 in `SmallUq k ell`. -/
theorem suq_K_torsion : suqK k ell ^ ell = 1 := by
  show smallUqMk k ell (rg k .K) ^ ell = 1
  rw [← map_pow, ← map_one (smallUqMk k ell)]
  exact RingQuot.mkAlgHom_rel _ RestrictedRel.Ktors

/-- (K^{-1})^ell = 1 in `SmallUq k ell`. -/
theorem suq_Kinv_torsion : suqKinv k ell ^ ell = 1 := by
  show smallUqMk k ell (rg k .Kinv) ^ ell = 1
  rw [← map_pow, ← map_one (smallUqMk k ell)]
  exact RingQuot.mkAlgHom_rel _ RestrictedRel.Kinvtors

/-- KK^{-1} = 1 in `SmallUq k ell`. -/
theorem suq_K_mul_Kinv : suqK k ell * suqKinv k ell = 1 := by
  show smallUqMk k ell (rg k .K) * smallUqMk k ell (rg k .Kinv) = 1
  rw [← map_mul, ← map_one (smallUqMk k ell)]
  exact RingQuot.mkAlgHom_rel _ RestrictedRel.KKinv

/-! ## 4. Quotient map from U_q(sl_2) -/

/--
The Chevalley relations of U_q(sl_2) are a subset of the RestrictedRel.
So there is a homomorphism from U_q(sl_2) to `SmallUq k ell`.

PROVIDED SOLUTION
Define the map on FreeAlgebra by composition: freeAlg -> SmallUq.
Show it respects ChevalleyRel (each ChevalleyRel case maps to a RestrictedRel case).
Descend via RingQuot.liftAlgHom.
-/
theorem chevalley_implies_restricted :
    ∀ ⦃x y : FreeAlgebra (LaurentPolynomial k) Uqsl2Gen⦄,
    ChevalleyRel k x y → RestrictedRel k ell x y := by
  intro x y h
  cases h with
  | KKinv => exact RestrictedRel.KKinv
  | KinvK => exact RestrictedRel.KinvK
  | KE => exact RestrictedRel.KE
  | KF => exact RestrictedRel.KF
  | Serre => exact RestrictedRel.Serre

/-- The homomorphism from U_q(sl_2) to `SmallUq k ell` that sends generators to generators. -/
noncomputable def uqToSmallUq :
    Uqsl2 k →ₐ[LaurentPolynomial k] SmallUq k ell :=
  RingQuot.liftAlgHom (LaurentPolynomial k)
    ⟨smallUqMk k ell, fun {_ _} h => RingQuot.mkAlgHom_rel _ (chevalley_implies_restricted k ell h)⟩

/-
The homomorphism sends E to E.
-/
theorem uqToSmallUq_E :
    uqToSmallUq k ell (uqE k) = suqE k ell := by
  unfold uqE suqE;
  unfold uqToSmallUq;
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]

/-! ## 5. What the torsion relation does over a generic parameter

K^ell = 1 and K E = q^2 E K give E = q^(2 ell) E. Over the Laurent polynomials q^(2 ell) is
not 1, so E, F and K - K^{-1} are torsion elements of `SmallUq k ell`.
-/

section QCommute

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- If K X = r X K then K^n X = r^n X K^n. -/
theorem qcomm_pow_left {r : R} {K X : A} (h : K * X = r • (X * K)) (n : ℕ) :
    K ^ n * X = r ^ n • (X * K ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, mul_one, one_smul]
  | succ n ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ']

/-- If K X = r X K then K X^n = r^n X^n K. -/
theorem qcomm_pow_right {r : R} {K X : A} (h : K * X = r • (X * K)) (n : ℕ) :
    K * X ^ n = r ^ n • (X ^ n * K) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, mul_one, one_smul]
  | succ n ih =>
    rw [pow_succ X, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ]

/-- K X = r X K and K^n = 1 give (r^n - 1) X = 0. -/
private theorem qcomm_torsion {r : R} {K X : A} (h : K * X = r • (X * K)) {n : ℕ}
    (hK : K ^ n = 1) : (r ^ n - 1) • X = 0 := by
  have h1 := qcomm_pow_left h n
  rw [hK, one_mul, mul_one] at h1
  rw [sub_smul, one_smul, ← h1, sub_self]

/-- A scalar that kills E kills K - K^{-1} when s (E F - F E) = K - K^{-1}. -/
private theorem comm_torsion {s t : R} {E F K Ki : A} (h : s • (E * F - F * E) = K - Ki)
    (hE : t • E = 0) : t • (K - Ki) = 0 := by
  rw [← h, smul_comm, smul_sub t, ← smul_mul_assoc, ← mul_smul_comm, hE, zero_mul, mul_zero,
    sub_zero, smul_zero]

/-- A ring homomorphism that sends K - K^{-1} to 0 sends K to an involution. -/
private theorem map_sq_eq_one {B : Type*} [Ring B] (ρ : A →+* B) {K Ki : A} (h : K * Ki = 1)
    (h0 : ρ (K - Ki) = 0) : ρ K ^ 2 = 1 := by
  rw [map_sub, sub_eq_zero] at h0
  rw [pow_two]
  nth_rewrite 2 [h0]
  rw [← map_mul, h, map_one]

end QCommute

/-- K^{-1} K = 1. -/
theorem suq_Kinv_mul_K : suqKinv k ell * suqK k ell = 1 := by
  show smallUqMk k ell (rg k .Kinv) * smallUqMk k ell (rg k .K) = 1
  rw [← map_mul, ← map_one (smallUqMk k ell)]
  exact RingQuot.mkAlgHom_rel _ RestrictedRel.KinvK

/-- K E = q^2 E K. -/
theorem suq_KE : suqK k ell * suqE k ell =
    (T 2 : LaurentPolynomial k) • (suqE k ell * suqK k ell) := by
  have h := RingQuot.mkAlgHom_rel (LaurentPolynomial k) (RestrictedRel.KE (k := k) (ell := ell))
  simp only [map_mul, AlgHom.commutes] at h
  rw [Algebra.smul_def, ← mul_assoc]
  exact h

/-- K F = q^(-2) F K. -/
theorem suq_KF : suqK k ell * suqF k ell =
    (T (-2) : LaurentPolynomial k) • (suqF k ell * suqK k ell) := by
  have h := RingQuot.mkAlgHom_rel (LaurentPolynomial k) (RestrictedRel.KF (k := k) (ell := ell))
  simp only [map_mul, AlgHom.commutes] at h
  rw [Algebra.smul_def, ← mul_assoc]
  exact h

/-- (q - q^{-1}) (E F - F E) = K - K^{-1}. -/
theorem suq_EF : (T 1 - T (-1) : LaurentPolynomial k) •
    (suqE k ell * suqF k ell - suqF k ell * suqE k ell) = suqK k ell - suqKinv k ell := by
  have h := RingQuot.mkAlgHom_rel (LaurentPolynomial k)
    (RestrictedRel.Serre (k := k) (ell := ell))
  simp only [map_mul, map_sub, AlgHom.commutes] at h
  rw [Algebra.smul_def, map_sub]
  exact h

/-- **E is torsion:** (q^(2 ell) - 1) E = 0 in `SmallUq k ell`. -/
theorem suq_torsion_E :
    (T (2 * (ell : ℤ)) - 1 : LaurentPolynomial k) • suqE k ell = 0 := by
  have h := qcomm_torsion (A := SmallUq k ell) (suq_KE k ell) (suq_K_torsion k ell)
  rwa [T_pow, mul_comm (ell : ℤ)] at h

/-- **F is torsion:** (q^(2 ell) - 1) F = 0 in `SmallUq k ell`. -/
theorem suq_torsion_F :
    (T (2 * (ell : ℤ)) - 1 : LaurentPolynomial k) • suqF k ell = 0 := by
  have h := qcomm_torsion (A := SmallUq k ell) (suq_KF k ell) (suq_K_torsion k ell)
  have h1 : (T (2 * (ell : ℤ)) - 1 : LaurentPolynomial k) =
      -T (2 * (ell : ℤ)) * (T (-2) ^ ell - 1) := by
    rw [T_pow, mul_sub, neg_mul, ← T_add, show 2 * (ell : ℤ) + (ell : ℤ) * -2 = 0 by ring,
      T_zero]
    ring
  rw [h1, mul_smul, h, smul_zero]

/-- **K - K^{-1} is torsion:** (q^(2 ell) - 1) (K - K^{-1}) = 0 in `SmallUq k ell`. -/
theorem suq_torsion_K :
    (T (2 * (ell : ℤ)) - 1 : LaurentPolynomial k) • (suqK k ell - suqKinv k ell) = 0 :=
  comm_torsion (A := SmallUq k ell) (suq_EF k ell) (suq_torsion_E k ell)

/-- **Collapse at a generic parameter.** Let L be a field and ρ a ring homomorphism from
`SmallUq k ell` to an L-algebra A (for example A = End_L(V) for a module V) in which the
parameter acts by a number q with q^(2 ell) ≠ 1. Then E and F act as zero and K^2 = 1. So
`SmallUq k ell` is not the small quantum group. For the small quantum group see
SmallQuantumGroup.lean. -/
theorem suq_collapse {L A : Type*} [Field L] [Ring A] [Algebra L A] (ρ : SmallUq k ell →+* A)
    (q : L) (hρ : ρ (algebraMap (LaurentPolynomial k) (SmallUq k ell) (T 1)) = algebraMap L A q)
    (hq : q ^ (2 * ell) ≠ 1) :
    ρ (suqE k ell) = 0 ∧ ρ (suqF k ell) = 0 ∧ ρ (suqK k ell) ^ 2 = 1 := by
  have hT : ρ (algebraMap (LaurentPolynomial k) (SmallUq k ell) (T (2 * (ell : ℤ)) - 1)) =
      algebraMap L A (q ^ (2 * ell) - 1) := by
    have h1 : (T (2 * (ell : ℤ)) : LaurentPolynomial k) = T 1 ^ (2 * ell) := by
      rw [T_pow]; congr 1; push_cast; ring
    rw [map_sub, map_sub, map_one, map_one, h1, map_pow, map_pow, hρ, map_sub, map_pow, map_one]
  have key : ∀ x : SmallUq k ell,
      (T (2 * (ell : ℤ)) - 1 : LaurentPolynomial k) • x = 0 → ρ x = 0 := by
    intro x hx
    have h := congrArg ρ hx
    rw [Algebra.smul_def, map_mul, hT, map_zero, ← Algebra.smul_def] at h
    exact (smul_eq_zero_iff_right (sub_ne_zero.mpr hq)).mp h
  refine ⟨key _ (suq_torsion_E k ell), key _ (suq_torsion_F k ell), ?_⟩
  exact map_sq_eq_one (A := SmallUq k ell) ρ (suq_K_mul_Kinv k ell)
    (key _ (suq_torsion_K k ell))

/-! ## 6. Dimension and simple modules

The dimension theorem is proved for the algebra over a field with q^2 a primitive ell-th root
of unity, in `SKEFTHawking/SmallQuantumGroup.lean`: see `smallQuantumGroup_basis`
(PBW basis F^a K^b E^c) and `finrank_smallQuantumGroup_primitive`.
The three declarations below are placeholders whose statement is `True`. They prove nothing
about the dimension, simple modules or fusion.
-/

/--
Placeholder, statement `True`, superseded by `finrank_smallQuantumGroup_self`, which proves that
the small quantum group has dimension ell^3. The name is kept while the placeholder registry
lists it.
-/
theorem small_uq_dim_statement : True := trivial

/--
Placeholder, statement `True`. Intended claim, not proved here: for ell odd and q of order
ell, the small quantum group has ell simple modules, of dimensions 1, 2, ..., ell.
-/
theorem small_uq_simple_count (h_odd : ell % 2 = 1) :
    True := trivial  -- ell simple modules, statement-level

/--
Placeholder, statement `True`. Intended claim, not proved here: the semisimplified
category of tilting modules at ell = k + 2 has the SU(2)_k fusion rules.
-/
theorem small_uq_to_su2k_connection :
    True := trivial  -- statement-level bridge

/-! ## Module summary

RestrictedUq module: Chevalley relations together with E^ell = F^ell = 0, K^ell = 1 over the
Laurent polynomials k[q, q^{-1}].
  - Defined via FreeAlgebra + RingQuot
  - The relations, and the canonical homomorphism from U_q(sl_2)
  - `suq_torsion_E`, `suq_torsion_F`, `suq_torsion_K`: E, F, K - K^{-1} are killed by
    q^(2 ell) - 1
  - `suq_collapse`: at q^(2 ell) ≠ 1, E and F act as zero and K^2 = 1
  - The small quantum group over a field, and its dimension: SmallQuantumGroup.lean
-/
end SKEFTHawking
