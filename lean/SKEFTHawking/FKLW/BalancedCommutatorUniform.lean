/-
Copyright (c) 2026 John Roehm. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Roehm

# Balanced commutator decomposition with a constant independent of the dimension

`exists_balanced_commutator`: every traceless skew-Hermitian `Z` is a commutator `X * Y - Y * X`
of traceless skew-Hermitian matrices with `‖X‖, ‖Y‖ ≤ 2 √‖Z‖` in the spectral norm. The constant
`2` does not depend on the size of the matrix. For `2 × 2` matrices the constant is `1/√2`
(`exists_balanced_commutator_two`).

The construction diagonalizes `Z` and uses a weighted shift `S` on the eigenvectors, whose squared
weights are half the partial sums of the eigenvalues. Then `2 [S, S⋆]` is the diagonal part. The
partial sums are kept in `[0, 2‖Z‖]` by choosing the order of the eigenvalues: take a nonpositive
one whenever the running sum can absorb it, and a positive one otherwise. With the eigenvalues in
decreasing order the partial sums can grow like the dimension.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib

set_option autoImplicit false

namespace SKEFTHawking.FKLW.BalancedCommutatorUniform

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

/-! ## Ordering with bounded partial sums -/

/-- Real numbers of absolute value at most `θ` with sum `-b`, where `0 ≤ b ≤ 2θ`, can be listed so
that every partial sum started from `b` stays in `[0, 2θ]`. -/
theorem exists_list_partial_sums {ι : Type*} [DecidableEq ι] (v : ι → ℝ) {θ : ℝ}
    (hv : ∀ i, |v i| ≤ θ) (m : ℕ) :
    ∀ (s : Finset ι) (b : ℝ), s.card = m → 0 ≤ b → b ≤ 2 * θ → ∑ i ∈ s, v i = -b →
      ∃ l : List ι, l.Nodup ∧ l.toFinset = s ∧
        ∀ k, 0 ≤ b + ((l.take k).map v).sum ∧ b + ((l.take k).map v).sum ≤ 2 * θ := by
  induction m with
  | zero =>
    intro s b hs h0 h1 _
    rw [card_eq_zero] at hs
    exact ⟨[], List.nodup_nil, by simp [hs], fun k => by simp [h0, h1]⟩
  | succ m ih =>
    intro s b hs h0 h1 hsum
    have key : ∃ i ∈ s, 0 ≤ b + v i ∧ b + v i ≤ 2 * θ := by
      by_cases h : ∃ i ∈ s, v i ≤ 0 ∧ 0 ≤ b + v i
      · obtain ⟨i, hi, h2, h3⟩ := h
        exact ⟨i, hi, h3, by linarith⟩
      · push Not at h
        have hne : s.Nonempty := card_pos.mp (by omega)
        have hneg : ∃ j ∈ s, v j ≤ 0 := by
          by_contra hc
          push Not at hc
          have := sum_pos hc hne
          linarith
        obtain ⟨j, hj, hj0⟩ := hneg
        have hbj := h j hj hj0
        have hbθ : b ≤ θ := by have := (abs_le.mp (hv j)).1; linarith
        have hpos : ∃ i ∈ s, 0 < v i := by
          by_contra hc
          push Not at hc
          have : ∑ i ∈ s, v i ≤ v j := by
            rw [← add_sum_erase s v hj]
            have := sum_nonpos (s := s.erase j) (f := v)
              (fun i hi => hc i (mem_of_mem_erase hi))
            linarith
          linarith
        obtain ⟨i, hi, hi0⟩ := hpos
        exact ⟨i, hi, by linarith, by have := (abs_le.mp (hv i)).2; linarith⟩
    obtain ⟨i, hi, h2, h3⟩ := key
    obtain ⟨l, hl, hls, hlk⟩ := ih (s.erase i) (b + v i)
      (by rw [card_erase_of_mem hi]; omega) h2 h3
      (by have := add_sum_erase s v hi; linarith)
    refine ⟨i :: l, List.nodup_cons.mpr ⟨fun hc => ?_, hl⟩, ?_, fun k => ?_⟩
    · have : i ∈ s.erase i := hls ▸ List.mem_toFinset.mpr hc
      exact (notMem_erase i s) this
    · rw [List.toFinset_cons, hls, insert_erase hi]
    · cases k with
      | zero => simp [h0, h1]
      | succ k => simpa [add_assoc] using hlk k

/-- A real vector with zero sum and entries of absolute value at most `θ` has an ordering whose
partial sums `b` start and end at `0` and stay in `[0, 2θ]`. -/
theorem exists_order_partial_sums {n : ℕ} (v : Fin n → ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hv : ∀ i, |v i| ≤ θ) (hsum : ∑ i, v i = 0) :
    ∃ (e : Fin n ≃ Fin n) (b : ℕ → ℝ), b 0 = 0 ∧ b n = 0 ∧ (∀ k, 0 ≤ b k ∧ b k ≤ 2 * θ) ∧
      ∀ i, b (e i + 1) = b (e i) + v i := by
  obtain ⟨l, hl, hls, hlk⟩ := exists_list_partial_sums v hv n univ 0 (by simp) le_rfl
    (by linarith) (by simpa using hsum)
  have hmem : ∀ i, i ∈ l := fun i => by
    rw [← List.mem_toFinset, hls]; exact mem_univ i
  have hlen : l.length = n := by
    rw [← List.toFinset_card_of_nodup hl, hls]; simp
  let e := (hl.getEquivOfForallMemList l hmem).symm.trans (finCongr hlen)
  have hget : ∀ i, l[(e i : ℕ)]'(by rw [hlen]; exact (e i).2) = i := fun i => by
    simp [e]
  refine ⟨e, fun k => ((l.take k).map v).sum, by simp, ?_, fun k => by simpa using hlk k,
    fun i => ?_⟩
  · have h1 : (l.map v).sum = ∑ i ∈ l.toFinset, v i := (List.sum_toFinset v hl).symm
    show ((l.take n).map v).sum = 0
    rw [List.take_of_length_le hlen.le, h1, hls, hsum]
  · have hi : (e i : ℕ) < l.length := by rw [hlen]; exact (e i).2
    show ((l.take (e i + 1)).map v).sum = ((l.take (e i)).map v).sum + v i
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, hget i]
    simp

/-! ## The weighted shift -/

/-- The weighted shift along the order `e`, with squared weights `b (k + 1) / 2`. -/
noncomputable def shift {n : ℕ} (e : Fin n ≃ Fin n) (b : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (e i : ℕ) + 1 = e j then ((√(b (e i + 1) / 2) : ℝ) : ℂ) else 0

theorem shift_mul_conjTranspose {n : ℕ} (e : Fin n ≃ Fin n) {b : ℕ → ℝ} (hn : b n = 0)
    (hb : ∀ k, 0 ≤ b k) :
    shift e b * (shift e b)ᴴ = diagonal fun i => ((b (e i + 1) / 2 : ℝ) : ℂ) := by
  ext i k
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [shift, conjTranspose_apply, of_apply]
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl]
    by_cases hlt : (e i : ℕ) + 1 < n
    · rw [sum_eq_single (e.symm ⟨e i + 1, hlt⟩)]
      · simp only [Equiv.apply_symm_apply, ite_true]
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by have := hb (e i + 1); positivity)]
      · intro j _ hj
        rw [ite_eq_right, zero_mul]
        intro h
        exact hj (by rw [Equiv.eq_symm_apply]; exact Fin.ext h.symm)
      · simp
    · have : (e i : ℕ) + 1 = n := by have := (e i).2; omega
      rw [this, hn]
      simp only [zero_div, Complex.ofReal_zero]
      refine sum_eq_zero fun j _ => ?_
      rw [ite_eq_right (by have := (e j).2; omega), zero_mul]
  · rw [ite_eq_right hik]
    refine sum_eq_zero fun j _ => ?_
    by_cases h1 : (e i : ℕ) + 1 = e j
    · rw [ite_eq_right (c := (e k : ℕ) + 1 = e j), star_zero, mul_zero]
      intro h2
      exact hik (e.injective (Fin.ext (by omega)))
    · rw [ite_eq_right h1, zero_mul]

theorem conjTranspose_mul_shift {n : ℕ} (e : Fin n ≃ Fin n) {b : ℕ → ℝ} (h0 : b 0 = 0)
    (hb : ∀ k, 0 ≤ b k) :
    (shift e b)ᴴ * shift e b = diagonal fun i => ((b (e i) / 2 : ℝ) : ℂ) := by
  ext i k
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [shift, conjTranspose_apply, of_apply]
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl]
    rcases Nat.eq_zero_or_pos (e i : ℕ) with h | h
    · rw [h, h0]
      simp only [zero_div, Complex.ofReal_zero]
      refine sum_eq_zero fun j _ => ?_
      rw [ite_eq_right (by omega), star_zero, zero_mul]
    · have hlt : (e i : ℕ) - 1 < n := by have := (e i).2; omega
      rw [sum_eq_single (e.symm ⟨e i - 1, hlt⟩)]
      · simp only [Equiv.apply_symm_apply]
        rw [Nat.sub_add_cancel h, ite_eq_left rfl]
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by have := hb (e i); positivity)]
      · intro j _ hj
        rw [ite_eq_right, star_zero, zero_mul]
        intro h2
        exact hj (by rw [Equiv.eq_symm_apply]; exact Fin.ext (by simp; omega))
      · simp
  · rw [ite_eq_right hik]
    refine sum_eq_zero fun j _ => ?_
    by_cases h1 : (e j : ℕ) + 1 = e i
    · rw [ite_eq_right (c := (e j : ℕ) + 1 = e k), mul_zero]
      intro h2
      exact hik (e.injective (Fin.ext (by omega)))
    · rw [ite_eq_right h1, star_zero, zero_mul]

theorem trace_shift {n : ℕ} (e : Fin n ≃ Fin n) (b : ℕ → ℝ) : (shift e b).trace = 0 := by
  refine sum_eq_zero fun i _ => ?_
  simp [shift]

theorem norm_shift_le {n : ℕ} (e : Fin n ≃ Fin n) {b : ℕ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hn : b n = 0) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 2 * θ) : ‖shift e b‖ ≤ √θ := by
  have h1 : ‖shift e b‖ * ‖shift e b‖ ≤ θ := by
    rw [← CStarRing.norm_self_mul_star (x := shift e b), star_eq_conjTranspose,
      shift_mul_conjTranspose e hn (fun k => (hb k).1), l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg hθ]
    intro i
    have := hb (e i + 1)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  exact Real.le_sqrt_of_sq_le (by rw [sq]; exact h1)

/-! ## The decomposition -/

/-- The skew-Hermitian pair built from a matrix `S`. -/
theorem pair_commutator {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℂ) :
    (Complex.I • (S + Sᴴ)) * (Sᴴ - S) - (Sᴴ - S) * (Complex.I • (S + Sᴴ)) =
      (2 * Complex.I) • (S * Sᴴ - Sᴴ * S) := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_smul, two_smul, ← smul_sub, ← smul_add]
  congr 1
  noncomm_ring

theorem star_pair_left {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℂ) :
    star (Complex.I • (S + Sᴴ)) = -(Complex.I • (S + Sᴴ)) := by
  rw [star_smul, star_eq_conjTranspose, conjTranspose_add, conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_I, neg_smul, add_comm]

theorem star_pair_right {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℂ) :
    star (Sᴴ - S) = -(Sᴴ - S) := by
  rw [star_eq_conjTranspose, conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]

/-- Conjugating the pair built from `S` by the unitary that diagonalizes `Z`. The norm bound `C` is
on `S + Sᴴ` and `S - Sᴴ`. -/
theorem balanced_of_diagonal {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (U : unitary (Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℝ)
    (hZ : Z = Complex.I • ((U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i => (v i : ℂ)) *
      star (U : Matrix (Fin n) (Fin n) ℂ)))
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S * Sᴴ - Sᴴ * S = diagonal fun i => ((v i / 2 : ℝ) : ℂ))
    (htr : S.trace = 0) {C : ℝ} (h1 : ‖S + Sᴴ‖ ≤ C) (h2 : ‖Sᴴ - S‖ ≤ C) :
    ∃ X Y : Matrix (Fin n) (Fin n) ℂ, star X = -X ∧ star Y = -Y ∧ X.trace = 0 ∧ Y.trace = 0 ∧
      X * Y - Y * X = Z ∧ ‖X‖ ≤ C ∧ ‖Y‖ ≤ C := by
  set u : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ) with hu
  have hUU : star u * u = 1 := Unitary.coe_star_mul_self U
  have hskew : ∀ T : Matrix (Fin n) (Fin n) ℂ, star T = -T →
      star (u * T * star u) = -(u * T * star u) := fun T hT => by
    rw [star_mul, star_mul, star_star, hT]; noncomm_ring
  have htrace : ∀ T : Matrix (Fin n) (Fin n) ℂ, (u * T * star u).trace = T.trace := fun T => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hnorm : ∀ T : Matrix (Fin n) (Fin n) ℂ, ‖u * T * star u‖ = ‖T‖ := fun T => by
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem U.2),
      CStarRing.norm_mem_unitary_mul _ U.2]
  have hmul : ∀ T R : Matrix (Fin n) (Fin n) ℂ,
      (u * T * star u) * (u * R * star u) = u * (T * R) * star u := fun T R => by
    calc _ = u * T * (star u * u) * R * star u := by noncomm_ring
      _ = _ := by rw [hUU]; noncomm_ring
  have htrH : (Sᴴ).trace = 0 := by rw [trace_conjTranspose, htr, star_zero]
  refine ⟨u * (Complex.I • (S + Sᴴ)) * star u, u * (Sᴴ - S) * star u,
    hskew _ (star_pair_left S), hskew _ (star_pair_right S), ?_, ?_, ?_, ?_, ?_⟩
  · rw [htrace, trace_smul, trace_add, htr, htrH, add_zero, smul_zero]
  · rw [htrace, trace_sub, htr, htrH, sub_zero]
  · rw [hmul, hmul, ← sub_mul, ← mul_sub, pair_commutator, hS, hZ]
    have : (2 * Complex.I) • (diagonal fun i => ((v i / 2 : ℝ) : ℂ)) =
        Complex.I • (diagonal fun i => (v i : ℂ)) := by
      rw [← diagonal_smul, ← diagonal_smul]
      congr 1; ext i; simp; ring
    rw [this, mul_smul_comm, smul_mul_assoc]
  · rw [hnorm, norm_smul, Complex.norm_I, one_mul]; exact h1
  · rw [hnorm]; exact h2

/-- A skew-Hermitian matrix is `i` times a real diagonal matrix in some orthonormal basis, with
entries bounded by its spectral norm and summing to `-i` times its trace. -/
theorem exists_diagonal_form {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : star Z = -Z) :
    ∃ (U : unitary (Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℝ),
      Z = Complex.I • ((U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i => (v i : ℂ)) *
        star (U : Matrix (Fin n) (Fin n) ℂ)) ∧ (∀ i, |v i| ≤ ‖Z‖) ∧
      Z.trace = Complex.I * ((∑ i, v i : ℝ) : ℂ) := by
  have hH : (-Complex.I • Z).IsHermitian := by
    show (-Complex.I • Z)ᴴ = _
    rw [conjTranspose_smul, ← star_eq_conjTranspose, hZ]
    simp
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hZH : Z = Complex.I • (-Complex.I • Z) := by rw [smul_smul]; simp
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, fun i => ?_, ?_⟩
  · conv_lhs => rw [hZH, hs]
    rfl
  · have h1 : ‖(diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin n) (Fin n) ℂ)‖ = ‖Z‖ := by
      have h2 := congrArg norm hs
      rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hH.eigenvectorUnitary.2),
        CStarRing.norm_mem_unitary_mul _ hH.eigenvectorUnitary.2, norm_smul, norm_neg,
        Complex.norm_I, one_mul] at h2
      exact h2.symm
    rw [← h1, l2_opNorm_diagonal]
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ i)
    simp
  · have h1 := hH.trace_eq_sum_eigenvalues
    rw [trace_smul, smul_eq_mul] at h1
    have h2 : ((∑ i, hH.eigenvalues i : ℝ) : ℂ) = -Complex.I * Z.trace := by
      rw [h1]; push_cast; rfl
    rw [h2, ← mul_assoc]; simp

theorem sum_eq_zero_of_trace {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (htr : Z.trace = 0)
    {v : Fin n → ℝ} (hv : Z.trace = Complex.I * ((∑ i, v i : ℝ) : ℂ)) : ∑ i, v i = 0 := by
  rw [htr, eq_comm, mul_eq_zero] at hv
  exact_mod_cast hv.resolve_left Complex.I_ne_zero

/-- **Balanced commutator decomposition, constant independent of the dimension.** Every traceless
skew-Hermitian `Z` is `X * Y - Y * X` with `X`, `Y` traceless skew-Hermitian of spectral norm at
most `2 √‖Z‖`. -/
theorem exists_balanced_commutator {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : star Z = -Z)
    (htr : Z.trace = 0) :
    ∃ X Y : Matrix (Fin n) (Fin n) ℂ, star X = -X ∧ star Y = -Y ∧ X.trace = 0 ∧ Y.trace = 0 ∧
      X * Y - Y * X = Z ∧ ‖X‖ ≤ 2 * √‖Z‖ ∧ ‖Y‖ ≤ 2 * √‖Z‖ := by
  obtain ⟨U, v, hZv, hv, hvtr⟩ := exists_diagonal_form hZ
  have hsum := sum_eq_zero_of_trace htr hvtr
  obtain ⟨e, b, h0, hn, hb, hstep⟩ := exists_order_partial_sums v (norm_nonneg Z) hv hsum
  have hS := norm_shift_le e (norm_nonneg Z) hn hb
  have hS' : ‖(shift e b)ᴴ‖ ≤ √‖Z‖ := by rwa [l2_opNorm_conjTranspose]
  refine balanced_of_diagonal U v hZv (shift e b) ?_ (trace_shift e b)
    ((norm_add_le _ _).trans (by linarith)) ((norm_sub_le _ _).trans (by linarith))
  rw [shift_mul_conjTranspose e hn (fun k => (hb k).1),
    conjTranspose_mul_shift e h0 (fun k => (hb k).1), diagonal_sub]
  congr 1; ext i
  rw [hstep i, ← Complex.ofReal_sub]
  congr 1; ring

/-- **Balanced commutator decomposition for `2 × 2` matrices**, with constant `1/√2`. -/
theorem exists_balanced_commutator_two {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : star Z = -Z)
    (htr : Z.trace = 0) :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, star X = -X ∧ star Y = -Y ∧ X.trace = 0 ∧ Y.trace = 0 ∧
      X * Y - Y * X = Z ∧ ‖X‖ ≤ √(‖Z‖ / 2) ∧ ‖Y‖ ≤ √(‖Z‖ / 2) := by
  obtain ⟨U, v, hZv, hv, hvtr⟩ := exists_diagonal_form hZ
  have hsum := sum_eq_zero_of_trace htr hvtr
  obtain ⟨e, b, h0, hn, hb, hstep⟩ := exists_order_partial_sums v (norm_nonneg Z) hv hsum
  have hb1 : b 1 ≤ ‖Z‖ := by
    have h := hstep (e.symm 0)
    rw [e.apply_symm_apply] at h
    simp only [Fin.val_zero, zero_add, h0] at h
    rw [h]; exact (abs_le.mp (hv _)).2
  set S := shift e b with hSdef
  have hSS := shift_mul_conjTranspose e hn (fun k => (hb k).1)
  have hSS' := conjTranspose_mul_shift e h0 (fun k => (hb k).1)
  have hsq : S * S = 0 := by
    ext i k
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun j _ => ?_
    simp only [hSdef, shift, of_apply]
    by_cases h1 : (e i : ℕ) + 1 = e j
    · rw [ite_eq_right (c := (e j : ℕ) + 1 = e k) (by have := (e k).2; omega), mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  have hsq' : Sᴴ * Sᴴ = 0 := by rw [← conjTranspose_mul, hsq, conjTranspose_zero]
  have hdiag : ‖S * Sᴴ + Sᴴ * S‖ ≤ ‖Z‖ / 2 := by
    rw [hSS, hSS', diagonal_add, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by have := (hb (e i + 1)).1; have := (hb (e i)).1; positivity)]
    have hi : (e i : ℕ) = 0 ∨ (e i : ℕ) = 1 := by have := (e i).2; omega
    rcases hi with hi | hi <;> rw [hi]
    · rw [h0]; norm_num; linarith
    · rw [show (1 + 1 : ℕ) = 2 from rfl, hn]; linarith
  have hbound : ∀ T : Matrix (Fin 2) (Fin 2) ℂ, star T * T = S * Sᴴ + Sᴴ * S →
      ‖T‖ ≤ √(‖Z‖ / 2) := fun T hT => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq, ← CStarRing.norm_star_mul_self, hT]; exact hdiag
  refine balanced_of_diagonal U v hZv S ?_ (trace_shift e b) (hbound _ ?_) (hbound _ ?_)
  · rw [hSS, hSS', diagonal_sub]
    congr 1; ext i
    rw [hstep i, ← Complex.ofReal_sub]
    congr 1; ring
  · rw [star_eq_conjTranspose, conjTranspose_add, conjTranspose_conjTranspose]
    calc (Sᴴ + S) * (S + Sᴴ) = S * Sᴴ + Sᴴ * S + S * S + Sᴴ * Sᴴ := by noncomm_ring
      _ = _ := by rw [hsq, hsq', add_zero, add_zero]
  · rw [star_eq_conjTranspose, conjTranspose_sub, conjTranspose_conjTranspose]
    calc (S - Sᴴ) * (Sᴴ - S) = S * Sᴴ + Sᴴ * S - S * S - Sᴴ * Sᴴ := by noncomm_ring
      _ = _ := by rw [hsq, hsq', sub_zero, sub_zero]

end SKEFTHawking.FKLW.BalancedCommutatorUniform
