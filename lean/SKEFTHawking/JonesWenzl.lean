/-
Phase 5k Wave 1: Jones-Wenzl Idempotents

The Jones-Wenzl element f^(m) of TL_n(δ) (generators e_0, ..., e_{n-1}) is defined by the
Wenzl recurrence
  f^(0) = 1
  f^(m+1) = f^(m) − c(m) · f^(m) · e_m · f^(m)
for a coefficient function c : ℕ → k over any commutative ring k.

The coefficients must satisfy (`IsWenzlCoeff`)
  c(0) · δ = 1   and   c(m) · (δ − c(m−1)) = 1  for m ≥ 1.
For the quantum parameter δ = q + q⁻¹ the solution is the ratio of q-integers
  c(m) = [m+1]_q / [m+2]_q,
so c(0) = 1/[2]_q = 1/δ. (The ratio [m]_q / [m+1]_q belongs to the convention in which the
generators are numbered from 1. With generators numbered from 0 it would give c(0) = 0.)

Under this hypothesis the file proves
  (JW1) f^(m) · f^(m) = f^(m)
  (JW2) e_i · f^(m) = f^(m) · e_i = 0  for all i < m
  (JW3) e_{m+1} · f^(m+1) · e_{m+1} = (δ − c(m)) · f^(m) · e_{m+1}
together with uniqueness, f^(m) ≠ 0 and f^(m) ≠ 1 for m ≥ 1, and the exact place where the
recurrence stops for δ² = 2 (level 2) and for δ² = δ + 1 (level 3).

These are classical results.

References:
  Jones, Invent. Math. 72 (1983), 1-25
  Wenzl, C. R. Math. Rep. Acad. Sci. Canada 9 (1987), 5-9
  Kauffman-Lins, "Temperley-Lieb Recoupling Theory" (Princeton, 1994)
  BHMV, Topology 34 (1995), 883-927
-/

import Mathlib
import SKEFTHawking.TemperleyLieb
import SKEFTHawking.QNumber

universe u

noncomputable section

namespace SKEFTHawking

variable (k : Type u) [CommRing k]
variable (n : ℕ) (δ : k)

/-! ## 1. Jones-Wenzl Recurrence -/

/--
**Jones-Wenzl element f^(m)** in TL_n(δ), parametrized by a coefficient function c.

The Wenzl recurrence:
  f^(0) = 1
  f^(m+1) = f^(m) − c(m) · f^(m) · e_m · f^(m)

For δ = q + q⁻¹ the coefficient is c(m) = [m+1]_q / [m+2]_q, see
`isWenzlCoeff_qInt_div`. The definition makes sense for every c. It is an idempotent that
annihilates e_0, ..., e_{m-1} when `IsWenzlCoeff δ c m` holds, see `jonesWenzl_idempotent`,
`tlE_mul_jonesWenzl` and `jonesWenzl_mul_tlE`.

Requires m ≤ n (enough TL generators available).
-/
def jonesWenzl (c : ℕ → k) : (m : ℕ) → m ≤ n → TLAlgebra k n δ
  | 0, _ => 1
  | m + 1, hm =>
    let f := jonesWenzl c m (by omega)
    f - algebraMap k (TLAlgebra k n δ) (c m) * f * tlE k n δ ⟨m, by omega⟩ * f

/-! ## 2. Recurrence Identities -/

/-- f^(0) = 1 (the identity). -/
theorem jonesWenzl_zero (c : ℕ → k) (h : 0 ≤ n) :
    jonesWenzl k n δ c 0 h = 1 := rfl

/-- The explicit recurrence step. -/
theorem jonesWenzl_succ (c : ℕ → k) (m : ℕ) (hm : m + 1 ≤ n) :
    jonesWenzl k n δ c (m + 1) hm =
      jonesWenzl k n δ c m (by omega) -
        algebraMap k (TLAlgebra k n δ) (c m) *
          jonesWenzl k n δ c m (by omega) *
          tlE k n δ ⟨m, by omega⟩ *
          jonesWenzl k n δ c m (by omega) := rfl

/-- f^(1) = 1 − c(0) · e_0. -/
theorem jonesWenzl_one (c : ℕ → k) (h1 : 1 ≤ n) :
    jonesWenzl k n δ c 1 h1 =
      1 - algebraMap k (TLAlgebra k n δ) (c 0) * tlE k n δ ⟨0, by omega⟩ := by
  simp only [jonesWenzl, mul_one]

/-- The recurrence step written with scalar multiplication. -/
theorem jonesWenzl_succ_smul (c : ℕ → k) (m : ℕ) (hm : m + 1 ≤ n) :
    jonesWenzl k n δ c (m + 1) hm =
      jonesWenzl k n δ c m (by omega) -
        c m • (jonesWenzl k n δ c m (by omega) * tlE k n δ ⟨m, by omega⟩ *
          jonesWenzl k n δ c m (by omega)) := by
  rw [jonesWenzl_succ, Algebra.smul_def]
  simp only [mul_assoc]

variable {k} {n} {δ}

/-! ## 3. The condition on the coefficients -/

/--
The condition on the coefficients c(0), ..., c(M−1) under which f^(0), ..., f^(M) are the
Jones-Wenzl idempotents: c(0) δ = 1, and c(i+1) (δ − c(i)) = 1 whenever i + 1 < M.

Each coefficient is determined by the preceding one, and the recurrence cannot be continued
past c(i) when δ − c(i) is not invertible.
-/
def IsWenzlCoeff (δ : k) (c : ℕ → k) (M : ℕ) : Prop :=
  (0 < M → c 0 * δ = 1) ∧ ∀ i, i + 1 < M → c (i + 1) * (δ - c i) = 1

/-- The condition up to M implies the condition up to any smaller bound. -/
theorem IsWenzlCoeff.mono {c : ℕ → k} {M M' : ℕ} (h : IsWenzlCoeff δ c M) (hM : M' ≤ M) :
    IsWenzlCoeff δ c M' :=
  ⟨fun h0 => h.1 (by omega), fun i hi => h.2 i (by omega)⟩

/-! ## 4. Idempotency and absorption -/

section Abstract

variable {A : Type*} [Ring A] [Algebra k A]

/-- One step of the recurrence in an arbitrary algebra. -/
private theorem jw_step (c : k) (f f' e : A) (hf : f * f = f) (h1 : f * f' = f)
    (h2 : f' * f = f) (hcom : f' * e = e * f') (h : c • (e * f * e) = f' * e) :
    (f - c • (f * e * f)) * (f - c • (f * e * f)) = f - c • (f * e * f) ∧
      e * (f - c • (f * e * f)) = 0 ∧ (f - c • (f * e * f)) * e = 0 := by
  have e1 : f * (f * e * f) = f * e * f := by rw [← mul_assoc, ← mul_assoc, hf]
  have e2 : f * e * f * f = f * e * f := by rw [mul_assoc, hf]
  have e3 : c • (f * e * f * (f * e * f)) = f * e * f := by
    have : f * e * f * (f * e * f) = f * (e * f * e) * f := by
      rw [← mul_assoc, ← mul_assoc, e2]; simp only [mul_assoc]
    rw [this, ← smul_mul_assoc, ← mul_smul_comm, h, ← mul_assoc, h1]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_mul, mul_sub, mul_sub, hf, mul_smul_comm, e1, smul_mul_assoc, e2, smul_mul_assoc,
      mul_smul_comm, e3, sub_self, sub_zero]
  · have : c • (e * (f * e * f)) = e * f := by
      have h3 : e * (f * e * f) = e * f * e * f := by simp only [mul_assoc]
      rw [h3, ← smul_mul_assoc, h, hcom, mul_assoc, h2]
    rw [mul_sub, mul_smul_comm, this, sub_self]
  · have : c • (f * e * f * e) = f * e := by
      have h3 : f * e * f * e = f * (e * f * e) := by simp only [mul_assoc]
      rw [h3, ← mul_smul_comm, h, ← mul_assoc, h1]
    rw [sub_mul, smul_mul_assoc, this, sub_self]

/-- The pinching identity in an arbitrary algebra. -/
private theorem jw_pinch (c d : k) (f e e' : A) (hf : f * f = f) (hcom : f * e = e * f)
    (he : e * e = d • e) (hj : e * e' * e = e) :
    e * (f - c • (f * e' * f)) * e = (d - c) • (f * e) := by
  have e1 : e * f * e = d • (f * e) := by rw [← hcom, mul_assoc, he, mul_smul_comm]
  have e2 : e * (f * e' * f) * e = f * e := by
    calc e * (f * e' * f) * e = (e * f) * e' * (f * e) := by simp only [mul_assoc]
      _ = (f * e) * e' * (e * f) := by rw [hcom]
      _ = f * (e * e' * e) * f := by simp only [mul_assoc]
      _ = f * e := by rw [hj, mul_assoc, ← hcom, ← mul_assoc, hf]
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, e1, e2, sub_smul]

end Abstract

/-- TL1 with scalar multiplication. -/
private theorem tlE_sq (i : Fin n) : tlE k n δ i * tlE k n δ i = δ • tlE k n δ i := by
  rw [tl_idempotent, Algebra.smul_def]

/-- f^(m) involves only e_0, ..., e_{m-1}, so it commutes with e_j for every j > m. -/
theorem jonesWenzl_mul_tlE_comm (c : ℕ → k) (m : ℕ) (hm : m ≤ n) (j : Fin n)
    (hj : m < (j : ℕ)) :
    jonesWenzl k n δ c m hm * tlE k n δ j = tlE k n δ j * jonesWenzl k n δ c m hm := by
  induction m with
  | zero => rw [jonesWenzl_zero, one_mul, mul_one]
  | succ m ih =>
    have h := ih (by omega) (by omega)
    have hfar : tlE k n δ ⟨m, by omega⟩ * tlE k n δ j =
        tlE k n δ j * tlE k n δ ⟨m, by omega⟩ :=
      tl_far_commute k n δ _ _ (by simp only; omega)
    have hc : Commute (jonesWenzl k n δ c m (by omega)) (tlE k n δ j) := h
    have hc' : Commute (tlE k n δ ⟨m, by omega⟩) (tlE k n δ j) := hfar
    rw [jonesWenzl_succ_smul]
    exact hc.sub_left (((hc.mul_left hc').mul_left hc).smul_left (c m))

/-- The three statements that are proved together by induction. -/
private theorem jonesWenzl_aux (c : ℕ → k) (m : ℕ) (hm : m ≤ n) (hc : IsWenzlCoeff δ c m) :
    jonesWenzl k n δ c m hm * jonesWenzl k n δ c m hm = jonesWenzl k n δ c m hm ∧
    (∀ i (hi : i < m), tlE k n δ ⟨i, by omega⟩ * jonesWenzl k n δ c m hm = 0 ∧
      jonesWenzl k n δ c m hm * tlE k n δ ⟨i, by omega⟩ = 0) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  cases m with
  | zero => exact ⟨by rw [jonesWenzl_zero, one_mul], fun i hi => absurd hi (by omega)⟩
  | succ m =>
    obtain ⟨hf, habs⟩ := ih m (by omega) (by omega) (hc.mono (by omega))
    have key : (jonesWenzl k n δ c (m + 1) hm * jonesWenzl k n δ c (m + 1) hm =
        jonesWenzl k n δ c (m + 1) hm) ∧
        tlE k n δ ⟨m, by omega⟩ * jonesWenzl k n δ c (m + 1) hm = 0 ∧
        jonesWenzl k n δ c (m + 1) hm * tlE k n δ ⟨m, by omega⟩ = 0 := by
      rw [jonesWenzl_succ_smul]
      cases m with
      | zero =>
        refine jw_step (c 0) _ 1 _ hf (mul_one _) (one_mul _) (by rw [one_mul, mul_one]) ?_
        rw [jonesWenzl_zero, mul_one, one_mul, tlE_sq, smul_smul, hc.1 (by omega), one_smul]
      | succ p =>
        obtain ⟨hp, -⟩ := ih p (by omega) (by omega) (hc.mono (by omega))
        have hcom := jonesWenzl_mul_tlE_comm (δ := δ) c p (by omega)
          (⟨p + 1, by omega⟩ : Fin n) (by simp)
        have h1 : jonesWenzl k n δ c (p + 1) (by omega) * jonesWenzl k n δ c p (by omega) =
            jonesWenzl k n δ c (p + 1) (by omega) := by
          rw [jonesWenzl_succ_smul, sub_mul, smul_mul_assoc, mul_assoc _ _
            (jonesWenzl k n δ c p (by omega)), hp]
        have h2 : jonesWenzl k n δ c p (by omega) * jonesWenzl k n δ c (p + 1) (by omega) =
            jonesWenzl k n δ c (p + 1) (by omega) := by
          rw [jonesWenzl_succ_smul, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, hp]
        refine jw_step (c (p + 1)) _ _ _ hf h1 h2 hcom ?_
        have hpinch := jw_pinch (c p) δ _ _ (tlE k n δ ⟨p, by omega⟩) hp hcom (tlE_sq _)
          (tl_jones k n δ _ _ (by left; push_cast; ring))
        rw [← jonesWenzl_succ_smul k n δ c p (by omega)] at hpinch
        rw [hpinch, smul_smul, hc.2 p (by omega), one_smul]
    refine ⟨key.1, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · obtain ⟨hl, hr⟩ := habs i h
      rw [jonesWenzl_succ_smul]
      constructor
      · rw [mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, hl, zero_mul, zero_mul,
          smul_zero, sub_zero]
      · rw [sub_mul, smul_mul_assoc, mul_assoc, hr, mul_zero, smul_zero, sub_zero]
    · exact key.2

/-- **(JW1)** The Jones-Wenzl element f^(m) is an idempotent of TL_n(δ), over any
commutative ring, when the coefficients satisfy c(0) δ = 1 and c(i+1)(δ − c(i)) = 1 in the
range that is used (Jones 1983, Wenzl 1987). -/
theorem jonesWenzl_idempotent (c : ℕ → k) (m : ℕ) (hm : m ≤ n) (hc : IsWenzlCoeff δ c m) :
    jonesWenzl k n δ c m hm * jonesWenzl k n δ c m hm = jonesWenzl k n δ c m hm :=
  (jonesWenzl_aux c m hm hc).1

/-- **(JW2), left.** e_i · f^(m) = 0 for i < m. -/
theorem tlE_mul_jonesWenzl (c : ℕ → k) (m : ℕ) (hm : m ≤ n) (hc : IsWenzlCoeff δ c m)
    (i : Fin n) (hi : (i : ℕ) < m) :
    tlE k n δ i * jonesWenzl k n δ c m hm = 0 :=
  ((jonesWenzl_aux c m hm hc).2 i hi).1

/-- **(JW2), right.** f^(m) · e_i = 0 for i < m. -/
theorem jonesWenzl_mul_tlE (c : ℕ → k) (m : ℕ) (hm : m ≤ n) (hc : IsWenzlCoeff δ c m)
    (i : Fin n) (hi : (i : ℕ) < m) :
    jonesWenzl k n δ c m hm * tlE k n δ i = 0 :=
  ((jonesWenzl_aux c m hm hc).2 i hi).2

/-- **(JW3)** e_{m+1} f^(m+1) e_{m+1} = (δ − c(m)) f^(m) e_{m+1}. Only the coefficients up to
c(m−1) are constrained, so the identity also applies where the recurrence stops: there
δ − c(m) = 0 and the left side vanishes. -/
theorem tlE_mul_jonesWenzl_mul_tlE (c : ℕ → k) (m : ℕ) (hm : m + 1 < n)
    (hc : IsWenzlCoeff δ c m) :
    tlE k n δ ⟨m + 1, hm⟩ * jonesWenzl k n δ c (m + 1) hm.le * tlE k n δ ⟨m + 1, hm⟩ =
      (δ - c m) • (jonesWenzl k n δ c m (by omega) * tlE k n δ ⟨m + 1, hm⟩) := by
  rw [jonesWenzl_succ_smul]
  exact jw_pinch (c m) δ _ _ _ (jonesWenzl_idempotent c m (by omega) hc)
    (jonesWenzl_mul_tlE_comm c m (by omega) _ (by simp)) (tlE_sq _)
    (tl_jones k n δ _ _ (by left; push_cast; ring))

/-- (JW3) in the normalised form used in the recurrence:
c(m+1) e_{m+1} f^(m+1) e_{m+1} = f^(m) e_{m+1}. -/
theorem smul_tlE_mul_jonesWenzl_mul_tlE (c : ℕ → k) (m : ℕ) (hm : m + 1 < n)
    (hc : IsWenzlCoeff δ c (m + 2)) :
    c (m + 1) • (tlE k n δ ⟨m + 1, hm⟩ * jonesWenzl k n δ c (m + 1) hm.le *
      tlE k n δ ⟨m + 1, hm⟩) =
      jonesWenzl k n δ c m (by omega) * tlE k n δ ⟨m + 1, hm⟩ := by
  rw [tlE_mul_jonesWenzl_mul_tlE c m hm (hc.mono (by omega)), smul_smul, hc.2 m (by omega),
    one_smul]

/-! ## 5. Uniqueness -/

/-- The non-unital subalgebra of TL_n(δ) generated by e_0, ..., e_{m-1}, that is, the span of
the nonempty words in these generators. -/
def tlAugmentation (k : Type u) [CommRing k] (n : ℕ) (δ : k) (m : ℕ) :
    NonUnitalSubalgebra k (TLAlgebra k n δ) :=
  NonUnitalAlgebra.adjoin k {x | ∃ i : Fin n, (i : ℕ) < m ∧ x = tlE k n δ i}

/-- f^(m) − 1 is a combination of nonempty words in e_0, ..., e_{m-1}, for every c. -/
theorem jonesWenzl_sub_one_mem (c : ℕ → k) (m : ℕ) (hm : m ≤ n) :
    jonesWenzl k n δ c m hm - 1 ∈ tlAugmentation k n δ m := by
  induction m with
  | zero => rw [jonesWenzl_zero, sub_self]; exact zero_mem _
  | succ m ih =>
    have hle : tlAugmentation k n δ m ≤ tlAugmentation k n δ (m + 1) :=
      NonUnitalAlgebra.adjoin_mono fun x ⟨i, hi, hx⟩ => ⟨i, by omega, hx⟩
    have h := hle (ih (by omega))
    have he : tlE k n δ ⟨m, by omega⟩ ∈ tlAugmentation k n δ (m + 1) :=
      NonUnitalAlgebra.subset_adjoin k ⟨⟨m, by omega⟩, by simp, rfl⟩
    rw [jonesWenzl_succ_smul]
    generalize jonesWenzl k n δ c m (by omega) = f at h ⊢
    generalize tlE k n δ ⟨m, by omega⟩ = e at he ⊢
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, (sub_add_cancel f 1).symm⟩
    rw [add_sub_cancel_right] at h
    have hfe : (g + 1) * e * (g + 1) = g * e * g + g * e + e * g + e := by
      simp only [add_mul, mul_add, one_mul, mul_one]; abel
    rw [sub_right_comm, add_sub_cancel_right, hfe]
    refine sub_mem h (SMulMemClass.smul_mem _ ?_)
    exact add_mem (add_mem (add_mem (mul_mem (mul_mem h he) h) (mul_mem h he))
      (mul_mem he h)) he

/-- **Uniqueness.** An element g of 1 + (span of the nonempty words in e_0, ..., e_{m-1}) with
e_i g = 0 for all i < m is equal to f^(m). -/
theorem eq_jonesWenzl (c : ℕ → k) (m : ℕ) (hm : m ≤ n) (hc : IsWenzlCoeff δ c m)
    (g : TLAlgebra k n δ) (hg : g - 1 ∈ tlAugmentation k n δ m)
    (hann : ∀ i : Fin n, (i : ℕ) < m → tlE k n δ i * g = 0) :
    g = jonesWenzl k n δ c m hm := by
  have hleft : ∀ x ∈ tlAugmentation k n δ m, x * g = 0 := by
    intro x hx
    induction hx using NonUnitalAlgebra.adjoin_induction with
    | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact hann i hi
    | add x y _ _ hx hy => rw [add_mul, hx, hy, add_zero]
    | zero => exact zero_mul _
    | mul x y _ _ _ hy => rw [mul_assoc, hy, mul_zero]
    | smul r x _ hx => rw [smul_mul_assoc, hx, smul_zero]
  have hright : ∀ x ∈ tlAugmentation k n δ m, jonesWenzl k n δ c m hm * x = 0 := by
    intro x hx
    induction hx using NonUnitalAlgebra.adjoin_induction with
    | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact jonesWenzl_mul_tlE c m hm hc i hi
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | zero => exact mul_zero _
    | mul x y _ _ hx _ => rw [← mul_assoc, hx, zero_mul]
    | smul r x _ hx => rw [mul_smul_comm, hx, smul_zero]
  have h1 := hleft _ (jonesWenzl_sub_one_mem c m hm)
  have h2 := hright _ hg
  rw [sub_mul, one_mul, sub_eq_zero] at h1
  rw [mul_sub, mul_one, sub_eq_zero] at h2
  rw [← h1, h2]

/-! ## 6. Non-triviality: f^(m) ≠ 0 and f^(m) ≠ 1 -/

/-- The Gram row of the one-cup module: δ on the diagonal, 1 next to it, 0 elsewhere. -/
private def tlGram (δ : k) (i j : Fin n) : k :=
  if i = j then δ else if (i : ℤ) - (j : ℤ) = 1 ∨ (i : ℤ) - (j : ℤ) = -1 then 1 else 0

/-- The action of e_i on the one-cup module k^n, as a matrix. -/
private def tlCupMatrix (δ : k) (i : Fin n) : Matrix (Fin n) (Fin n) k :=
  Matrix.vecMulVec (Pi.single i 1) (tlGram δ i)

private theorem tlCupMatrix_mul (i j : Fin n) :
    tlCupMatrix δ i * tlCupMatrix δ j =
      tlGram δ i j • Matrix.vecMulVec (Pi.single i 1) (tlGram δ j) := by
  rw [tlCupMatrix, tlCupMatrix, Matrix.vecMulVec_mul_vecMulVec, dotProduct_single, mul_one,
    Matrix.vecMulVec_smul]

/-- The one-cup representation of TL_n(δ) on k^n: e_i v_j = G_{ij} v_i, where G_{ij} is δ for
i = j, 1 for |i − j| = 1, and 0 otherwise. -/
def tlCupRep (k : Type u) [CommRing k] (n : ℕ) (δ : k) :
    TLAlgebra k n δ →ₐ[k] Matrix (Fin n) (Fin n) k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (tlCupMatrix δ), by
    intro x y h
    cases h with
    | idempotent i =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, AlgHom.commutes]
      rw [tlCupMatrix_mul, ← Algebra.smul_def, tlGram, ite_eq_left rfl]; rfl
    | jones i j h =>
      have hij : i ≠ j := by rintro rfl; omega
      have h1 : tlGram δ i j = 1 := by rw [tlGram, ite_eq_right hij, ite_eq_left h]
      have h2 : tlGram δ j i = 1 := by
        rw [tlGram, ite_eq_right hij.symm, ite_eq_left (by omega)]
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [tlCupMatrix_mul, h1, one_smul]
      rw [tlCupMatrix, Matrix.vecMulVec_mul_vecMulVec, dotProduct_single, mul_one, h2, one_smul]
    | far_commute i j h =>
      have h1 : tlGram δ i j = 0 := by
        rw [tlGram, ite_eq_right (by rintro rfl; simp at h), ite_eq_right (by omega)]
      have h2 : tlGram δ j i = 0 := by
        rw [tlGram, ite_eq_right (by rintro rfl; simp at h), ite_eq_right (by omega)]
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [tlCupMatrix_mul, tlCupMatrix_mul, h1, h2, zero_smul, zero_smul]⟩

/-- The value of the one-cup representation on a generator. -/
theorem tlCupRep_tlE (i : Fin n) : tlCupRep k n δ (tlE k n δ i) = tlCupMatrix δ i := by
  unfold tlCupRep tlE tlMk
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply _ _

/-- The generators e_i of TL_n(δ) are nonzero when δ ≠ 0. -/
theorem tlE_ne_zero (hδ : δ ≠ 0) (i : Fin n) : tlE k n δ i ≠ 0 := by
  intro h
  have h1 := tlCupRep_tlE (δ := δ) i
  rw [h, map_zero] at h1
  have h2 := congrFun (congrFun h1 i) i
  rw [tlCupMatrix, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul, tlGram, ite_eq_left rfl,
    Matrix.zero_apply] at h2
  exact hδ h2.symm

/-- The character of TL_n(δ) that sends every e_i to 0. -/
def tlCounit (k : Type u) [CommRing k] (n : ℕ) (δ : k) : TLAlgebra k n δ →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (fun _ => 0), by
    intro x y h
    cases h <;> simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_zero]⟩

/-- The character `tlCounit` sends every generator to 0. -/
theorem tlCounit_tlE (i : Fin n) : tlCounit k n δ (tlE k n δ i) = 0 := by
  unfold tlCounit tlE tlMk
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply _ _

/-- The character that kills every e_i sends f^(m) to 1, for every c. -/
theorem tlCounit_jonesWenzl (c : ℕ → k) (m : ℕ) (hm : m ≤ n) :
    tlCounit k n δ (jonesWenzl k n δ c m hm) = 1 := by
  induction m with
  | zero => rw [jonesWenzl_zero, map_one]
  | succ m ih =>
    rw [jonesWenzl_succ_smul, map_sub, map_smul, map_mul, map_mul, tlCounit_tlE, ih, mul_zero,
      zero_mul, smul_zero, sub_zero]

/-- f^(m) ≠ 0 over a nontrivial ring. -/
theorem jonesWenzl_ne_zero [Nontrivial k] (c : ℕ → k) (m : ℕ) (hm : m ≤ n) :
    jonesWenzl k n δ c m hm ≠ 0 := by
  intro h
  have h1 := tlCounit_jonesWenzl (δ := δ) c m hm
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- f^(m) ≠ 1 for m ≥ 1 over a nontrivial ring, so (JW1) is a statement about a projector
that is neither 0 nor 1. -/
theorem jonesWenzl_ne_one [Nontrivial k] (c : ℕ → k) (m : ℕ) (h0 : 0 < m) (hm : m ≤ n)
    (hc : IsWenzlCoeff δ c m) : jonesWenzl k n δ c m hm ≠ 1 := by
  intro h
  have hδ : δ ≠ 0 := by
    rintro rfl
    have := hc.1 h0
    rw [mul_zero] at this
    exact zero_ne_one this
  have h1 := tlE_mul_jonesWenzl c m hm hc ⟨0, by omega⟩ h0
  rw [h, mul_one] at h1
  exact tlE_ne_zero hδ _ h1

/-! ## 7. The coefficients from q-integers -/

/-- The recurrence [m+2] + [m] = [2] [m+1] for the q-integers, as Laurent polynomials. -/
theorem qInt_add_two (k : Type u) [CommRing k] (m : ℕ) :
    qInt k (m + 2) + qInt k m = qInt k 2 * qInt k (m + 1) := by
  have h1 : LaurentPolynomial.T 1 * qInt k (m + 1) + LaurentPolynomial.T (-(m : ℤ) - 1) =
      qInt k (m + 2) := by
    rw [qInt, qInt, Finset.sum_range_succ _ (m + 1), Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← LaurentPolynomial.T_add]; congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have h2 : LaurentPolynomial.T (-1) * qInt k (m + 1) =
      qInt k m + LaurentPolynomial.T (-(m : ℤ) - 1) := by
    rw [qInt, qInt, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← LaurentPolynomial.T_add]; congr 1; push_cast; ring
    · rw [← LaurentPolynomial.T_add]; congr 1; push_cast; ring
  rw [qInt_two, add_mul, h2, ← h1]; ring

/-- The value [m]_q in k of the q-integer at an invertible element q of k. -/
def qIntAt (q : kˣ) (m : ℕ) : k := LaurentPolynomial.eval₂ (RingHom.id k) q (qInt k m)

theorem qIntAt_one (q : kˣ) : qIntAt q 1 = 1 := by rw [qIntAt, qInt_one, map_one]

theorem qIntAt_two (q : kˣ) : qIntAt q 2 = (q : k) + (↑q⁻¹ : k) := by
  rw [qIntAt, qInt_two, map_add, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, zpow_one,
    zpow_neg_one]

/-- [m+2]_q + [m]_q = (q + q⁻¹) [m+1]_q. -/
theorem qIntAt_add_two (q : kˣ) (m : ℕ) :
    qIntAt q (m + 2) + qIntAt q m = ((q : k) + (↑q⁻¹ : k)) * qIntAt q (m + 1) := by
  rw [← qIntAt_two, qIntAt, qIntAt, qIntAt, qIntAt, ← map_add, qInt_add_two, map_mul]

/-- The ratios c(m) = [m+1]_q / [m+2]_q satisfy the condition on the coefficients with
δ = q + q⁻¹, over any commutative ring in which [2]_q, ..., [M]_q are invertible. The
quotient is expressed by c(i) [i+2]_q = [i+1]_q. -/
theorem isWenzlCoeff_qInt (q : kˣ) (c : ℕ → k) (M : ℕ)
    (hc : ∀ i < M, c i * qIntAt q (i + 2) = qIntAt q (i + 1))
    (hu : ∀ i, i + 1 < M → IsUnit (qIntAt q (i + 2))) :
    IsWenzlCoeff ((q : k) + (↑q⁻¹ : k)) c M := by
  refine ⟨fun h0 => ?_, fun i hi => ?_⟩
  · have := hc 0 h0
    rwa [zero_add, zero_add, qIntAt_two, qIntAt_one] at this
  · refine (hu i hi).mul_right_cancel ?_
    have h1 := hc i (by omega)
    have h2 := hc (i + 1) hi
    have h3 := qIntAt_add_two q (i + 1)
    linear_combination h2 - c (i + 1) * h1 - c (i + 1) * h3

/-- Over a field, c(m) = [m+1]_q / [m+2]_q satisfies the condition up to M when
[2]_q, ..., [M+1]_q are nonzero. -/
theorem isWenzlCoeff_qInt_div {K : Type u} [Field K] (q : Kˣ) (M : ℕ)
    (hq : ∀ i < M, qIntAt q (i + 2) ≠ 0) :
    IsWenzlCoeff ((q : K) + (↑q⁻¹ : K))
      (fun m => qIntAt q (m + 1) / qIntAt q (m + 2)) M :=
  isWenzlCoeff_qInt q _ M (fun i hi => div_mul_cancel₀ _ (hq i hi))
    fun i hi => (hq i (by omega)).isUnit

/-- The classical point δ = 2 in characteristic zero: c(m) = (m+1)/(m+2) satisfies the
condition for every M, so all f^(m) exist. -/
theorem isWenzlCoeff_two {K : Type u} [Field K] [CharZero K] (M : ℕ) :
    IsWenzlCoeff (2 : K) (fun m => ((m : K) + 1) / ((m : K) + 2)) M := by
  refine ⟨fun _ => by norm_num, fun i _ => ?_⟩
  have h1 : (i : K) + 1 + 2 ≠ 0 := by exact_mod_cast (by omega : i + 1 + 2 ≠ 0)
  have h2 : (i : K) + 2 ≠ 0 := by exact_mod_cast (by omega : i + 2 ≠ 0)
  push_cast
  field_simp
  ring

/-! ## 8. Level 2 and level 3: where the recurrence stops -/

/-- Level 2, δ² = 2. The condition up to M = 2 holds exactly for c(0) = δ⁻¹ and c(1) = δ. In
particular δ − c(1) = 0. -/
theorem isWenzlCoeff_levelTwo_iff (hδ : δ * δ = 2) (c : ℕ → k) :
    IsWenzlCoeff δ c 2 ↔ c 0 * δ = 1 ∧ c 1 = δ := by
  constructor
  · rintro ⟨h0, h1⟩
    have h0 := h0 (by omega)
    have h1 := h1 0 (by omega)
    rw [zero_add] at h1
    exact ⟨h0, by linear_combination δ * h1 - c 1 * hδ + c 1 * h0⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun _ => h0, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [zero_add, h1]
    linear_combination hδ - h0

/-- Level 2, δ² = 2: the coefficients c(0) = δ/2, c(1) = δ exist when 2 is invertible. -/
theorem isWenzlCoeff_levelTwo {K : Type u} [Field K] [NeZero (2 : K)] {δ : K}
    (hδ : δ * δ = 2) : IsWenzlCoeff δ (fun m => if m = 0 then δ / 2 else δ) 2 := by
  rw [isWenzlCoeff_levelTwo_iff hδ]
  refine ⟨?_, rfl⟩
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  simp only [ite_true]
  rw [div_mul_eq_mul_div, hδ, div_self h2]

/-- Level 2, δ² = 2: no choice of coefficients satisfies the condition up to M = 3, because
δ − c(1) = 0. So the recurrence produces f^(0), f^(1), f^(2) and cannot be continued. This does
not say that no Jones-Wenzl element exists for larger m. -/
theorem not_isWenzlCoeff_levelTwo [Nontrivial k] (hδ : δ * δ = 2) (c : ℕ → k) :
    ¬ IsWenzlCoeff δ c 3 := by
  intro h
  have h1 := ((isWenzlCoeff_levelTwo_iff hδ c).1 (h.mono (by omega))).2
  have h2 := h.2 1 (by omega)
  rw [h1, sub_self, mul_zero] at h2
  exact zero_ne_one h2

/-- Level 3, δ² = δ + 1 (golden ratio). The condition up to M = 3 holds exactly for
c(0) = δ − 1, c(1) = 1 and c(2) = δ, over any commutative ring. In particular
δ − c(2) = 0. -/
theorem isWenzlCoeff_levelThree_iff (hδ : δ * δ = δ + 1) (c : ℕ → k) :
    IsWenzlCoeff δ c 3 ↔ c 0 = δ - 1 ∧ c 1 = 1 ∧ c 2 = δ := by
  constructor
  · rintro ⟨h0, h1⟩
    have h0 := h0 (by omega)
    have h2 := h1 1 (by omega)
    have h1 := h1 0 (by omega)
    norm_num at h1 h2
    have e0 : c 0 = δ - 1 := by linear_combination (δ - 1) * h0 - c 0 * hδ
    have e1 : c 1 = 1 := by rw [e0] at h1; linear_combination h1
    rw [e1] at h2
    exact ⟨e0, e1, by linear_combination δ * h2 - c 2 * hδ⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun _ => by rw [h0]; linear_combination hδ, fun i hi => ?_⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · norm_num [h0, h1]
    · norm_num [h1, h2]; linear_combination hδ

/-- Level 3, δ² = δ + 1: no choice of coefficients satisfies the condition up to M = 4,
because δ − c(2) = 0. So the recurrence produces f^(0), ..., f^(3) and cannot be continued. This
does not say that no Jones-Wenzl element exists for larger m. -/
theorem not_isWenzlCoeff_levelThree [Nontrivial k] (hδ : δ * δ = δ + 1) (c : ℕ → k) :
    ¬ IsWenzlCoeff δ c 4 := by
  intro h
  have h1 := ((isWenzlCoeff_levelThree_iff hδ c).1 (h.mono (by omega))).2.2
  have h2 := h.2 2 (by omega)
  rw [h1, sub_self, mul_zero] at h2
  exact zero_ne_one h2

/-- A concrete case: over ℚ with δ = 2 and c(m) = (m+1)/(m+2), the element f^(2) of the
algebra on two generators is an idempotent different from 0 and 1, and e_0, e_1 annihilate
it. -/
theorem jonesWenzl_two_rat :
    let f := jonesWenzl ℚ 2 2 (fun m => ((m : ℚ) + 1) / ((m : ℚ) + 2)) 2 le_rfl
    f * f = f ∧ f ≠ 0 ∧ f ≠ 1 ∧ ∀ i, tlE ℚ 2 2 i * f = 0 :=
  ⟨jonesWenzl_idempotent _ _ _ (isWenzlCoeff_two 2), jonesWenzl_ne_zero _ _ _,
    jonesWenzl_ne_one _ _ (by omega) _ (isWenzlCoeff_two 2),
    fun i => tlE_mul_jonesWenzl _ _ _ (isWenzlCoeff_two 2) i i.2⟩

/-! ## Module summary

JonesWenzl module: Jones-Wenzl idempotents f^(m) in TL_n(δ).
  - Wenzl recurrence with a coefficient function c : ℕ → k
  - `IsWenzlCoeff`: c(0) δ = 1 and c(i+1)(δ − c(i)) = 1, solved by c(m) = [m+1]/[m+2]
  - `jonesWenzl_idempotent`, `tlE_mul_jonesWenzl`, `jonesWenzl_mul_tlE`: the two properties
  - `eq_jonesWenzl`: uniqueness
  - `jonesWenzl_ne_zero`, `jonesWenzl_ne_one`: non-triviality
  - levels 2 and 3: the recurrence stops at f^(2) and f^(3)
-/
end SKEFTHawking
