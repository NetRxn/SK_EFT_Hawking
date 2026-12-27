import SKEFTHawking.FiniteKMSGeometry
import Mathlib.RingTheory.Idempotents

/-! Sector decompositions for the symmetric form of a faithful state. A complete family of
mutually annihilating Heisenberg maps, each symmetric for the form, splits every observable
into form-orthogonal sectors. A map acting by a scalar on each sector composes by
multiplying the scalars, is symmetric for real scalars, positive for nonnegative scalars
and bounded by the largest scalar. The kernel of any finite family of observables with a
nonnegative sector-scalar map inserted is positive semidefinite. When the sector maps send
a family of observables into its span, the sector-scalar maps act on the reconstructed
space of the family's form kernel with the same composition, symmetry, positivity and
bound, and the adjoint of the action has the conjugate scalars. A nested pair of symmetric
idempotents gives three sectors, and with a family of mutually annihilating symmetric maps
that sum to the complement of the larger idempotent it gives the two inner sectors and the
family. -/

noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteKMSSectors
open FinitePositiveKernel FiniteGramReconstruction FiniteKMSGeometry

variable {n : Type*} [Fintype n]

section Form
variable (S : Root n)

theorem _root_.SKEFTHawking.FiniteKMSGeometry.Root.form_zero_right (A : Matrix n n ℂ) :
    S.form A 0 = 0 := by
  simp [Root.form]

theorem _root_.SKEFTHawking.FiniteKMSGeometry.Root.form_sub_right (A B C : Matrix n n ℂ) :
    S.form A (B - C) = S.form A B - S.form A C := by
  simp only [Root.form, Matrix.sub_mul, trace_sub]

theorem _root_.SKEFTHawking.FiniteKMSGeometry.Root.form_sub_left (A B C : Matrix n n ℂ) :
    S.form (A - B) C = S.form A C - S.form B C := by
  simp only [Root.form, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, trace_sub]

theorem _root_.SKEFTHawking.FiniteKMSGeometry.Root.form_sum_right {κ : Type*} (s : Finset κ)
    (A : Matrix n n ℂ) (f : κ → Matrix n n ℂ) :
    S.form A (∑ k ∈ s, f k) = ∑ k ∈ s, S.form A (f k) := by
  simp only [Root.form, Finset.sum_mul, trace_sum]

/-- The form with a Heisenberg map inserted is a trace against the dual state map. -/
theorem _root_.SKEFTHawking.FiniteKMSGeometry.Root.form_map_eq_trace
    {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hd : ∀ A X, (A * Φ X).trace = (Ψ A * X).trace) (A B : Matrix n n ℂ) :
    S.form A (Ψ B) = (B * Φ (S.Gamma Aᴴ)).trace := by
  rw [Root.form_eq_trace_Gamma, hd]

/-- For a unital Heisenberg map and observables summing to the identity the entries of the
inserted kernel sum to one. -/
theorem _root_.SKEFTHawking.FiniteKMSGeometry.Root.sum_insertedKernel [DecidableEq n]
    {ι : Type*} [Fintype ι] (M : ι → Matrix n n ℂ) {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h1 : Ψ 1 = 1) (hM : ∑ u, M u = 1) : ∑ u, ∑ v, S.insertedKernel M Ψ u v = 1 := by
  have h : ∀ u, ∑ v, S.insertedKernel M Ψ u v = S.form (M u) 1 := fun u => by
    change ∑ v, S.form (M u) (Ψ (M v)) = _
    rw [← S.form_sum_right, ← map_sum, hM, h1]
  simp only [h, Root.form_one_right]
  rw [← trace_sum, ← Finset.mul_sum, ← conjTranspose_sum, hM, conjTranspose_one, mul_one,
    Root.rho_trace]

end Form

section Pair
variable {S : Root n} {Φ Ψ Φ₁ Ψ₁ Φ₂ Ψ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

/-- Reversible pairs add. -/
theorem _root_.SKEFTHawking.FiniteKMSGeometry.Root.ReversiblePair.add
    (h₁ : S.ReversiblePair Φ₁ Ψ₁) (h₂ : S.ReversiblePair Φ₂ Ψ₂) :
    S.ReversiblePair (Φ₁ + Φ₂) (Ψ₁ + Ψ₂) :=
  ⟨fun A X => by
      simp only [LinearMap.add_apply, Matrix.mul_add, Matrix.add_mul, trace_add, h₁.dual,
        h₂.dual],
    fun A => by simp only [LinearMap.add_apply, map_add, h₁.reverse, h₂.reverse],
    fun A => by simp only [LinearMap.add_apply, conjTranspose_add, h₁.adjoint, h₂.adjoint]⟩

/-- Reversible pairs subtract. -/
theorem _root_.SKEFTHawking.FiniteKMSGeometry.Root.ReversiblePair.sub
    (h₁ : S.ReversiblePair Φ₁ Ψ₁) (h₂ : S.ReversiblePair Φ₂ Ψ₂) :
    S.ReversiblePair (Φ₁ - Φ₂) (Ψ₁ - Ψ₂) :=
  ⟨fun A X => by
      simp only [LinearMap.sub_apply, Matrix.mul_sub, Matrix.sub_mul, trace_sub, h₁.dual,
        h₂.dual],
    fun A => by simp only [LinearMap.sub_apply, map_sub, h₁.reverse, h₂.reverse],
    fun A => by simp only [LinearMap.sub_apply, conjTranspose_sub, h₁.adjoint, h₂.adjoint]⟩

/-- A real multiple of a reversible pair is reversible. A complex multiple breaks the
compatibility with the adjoint. -/
theorem _root_.SKEFTHawking.FiniteKMSGeometry.Root.ReversiblePair.real_smul
    (r : ℝ) (h : S.ReversiblePair Φ Ψ) :
    S.ReversiblePair ((r : ℂ) • Φ) ((r : ℂ) • Ψ) :=
  ⟨fun A X => by
      simp only [LinearMap.smul_apply, Matrix.mul_smul, Matrix.smul_mul, trace_smul, h.dual],
    fun A => by simp only [LinearMap.smul_apply, map_smul, h.reverse],
    fun A => by
      simp only [LinearMap.smul_apply, conjTranspose_smul, h.adjoint, Complex.star_def,
        Complex.conj_ofReal]⟩

end Pair

/-- A complete family of mutually annihilating idempotent Heisenberg maps, each symmetric
for the form of the state. -/
/- The algebraic content is `CompleteOrthogonalIdempotents` on the endomorphism ring; the
structure adds the symmetry for the form and states the relations on observables. -/
structure Sectors (S : Root n) (κ : Type*) [Fintype κ] where
  /-- The sector maps. -/
  P : κ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  /-- Each sector map is symmetric for the form. -/
  symm : ∀ k A B, S.form (P k A) B = S.form A (P k B)
  /-- Distinct sector maps annihilate each other. -/
  orth : ∀ j k, j ≠ k → ∀ A, P j (P k A) = 0
  /-- The sector maps sum to the identity. -/
  complete : ∀ A, ∑ k, P k A = A

namespace Sectors
variable {S : Root n} {κ : Type*} [Fintype κ] (T : Sectors S κ)

/-- Each sector map is idempotent. -/
theorem idem (k : κ) (A : Matrix n n ℂ) : T.P k (T.P k A) = T.P k A := by
  classical
  conv_rhs => rw [← T.complete A]
  rw [map_sum, Finset.sum_eq_single k]
  · intro j _ hj
    exact T.orth k j (Ne.symm hj) A
  · exact fun h => absurd (Finset.mem_univ k) h

/-- The sector maps are a complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents : CompleteOrthogonalIdempotents T.P := by
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  refine ⟨fun j k hjk => LinearMap.ext fun A => T.orth j k hjk A, LinearMap.ext fun A => ?_⟩
  simpa [LinearMap.sum_apply] using T.complete A

/-- The map acting by the scalar `c k` on sector `k`. -/
def spectral (c : κ → ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := ∑ k, c k • T.P k

theorem spectral_apply (c : κ → ℂ) (A : Matrix n n ℂ) :
    T.spectral c A = ∑ k, c k • T.P k A := by
  simp [spectral, LinearMap.sum_apply]

theorem sector_spectral (c : κ → ℂ) (k : κ) (A : Matrix n n ℂ) :
    T.P k (T.spectral c A) = c k • T.P k A := by
  classical
  rw [spectral_apply, map_sum, Finset.sum_eq_single k]
  · rw [map_smul, T.idem]
  · intro j _ hj
    rw [map_smul, T.orth k j (Ne.symm hj), smul_zero]
  · exact fun h => absurd (Finset.mem_univ k) h

theorem spectral_sector (c : κ → ℂ) (k : κ) (A : Matrix n n ℂ) :
    T.spectral c (T.P k A) = c k • T.P k A := by
  classical
  rw [spectral_apply, Finset.sum_eq_single k]
  · rw [T.idem]
  · intro j _ hj
    rw [T.orth j k hj, smul_zero]
  · exact fun h => absurd (Finset.mem_univ k) h

/-- An observable in one sector is an eigenvector. -/
theorem spectral_of_sector (c : κ → ℂ) {k : κ} {A : Matrix n n ℂ} (hA : T.P k A = A) :
    T.spectral c A = c k • A := by
  have h := T.spectral_sector c k A
  rwa [hA] at h

/-- Sector scalars multiply under composition. -/
theorem spectral_comp (c d : κ → ℂ) (A : Matrix n n ℂ) :
    T.spectral c (T.spectral d A) = T.spectral (c * d) A := by
  rw [T.spectral_apply c, T.spectral_apply (c * d)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sector_spectral, smul_smul, Pi.mul_apply]

theorem spectral_one (A : Matrix n n ℂ) : T.spectral 1 A = A := by
  rw [spectral_apply]
  simp only [Pi.one_apply, one_smul]
  exact T.complete A

theorem spectral_add (c d : κ → ℂ) : T.spectral (c + d) = T.spectral c + T.spectral d := by
  simp only [spectral, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem spectral_sub (c d : κ → ℂ) : T.spectral (c - d) = T.spectral c - T.spectral d := by
  refine LinearMap.ext fun A => ?_
  simp only [spectral_apply, LinearMap.sub_apply, Pi.sub_apply, sub_smul,
    Finset.sum_sub_distrib]

theorem spectral_smul (a : ℂ) (c : κ → ℂ) : T.spectral (a • c) = a • T.spectral c := by
  simp [spectral, Finset.smul_sum, smul_smul]

/-- Distinct sectors are orthogonal for the form. -/
theorem form_sector_sector {j k : κ} (hjk : j ≠ k) (A B : Matrix n n ℂ) :
    S.form (T.P j A) (T.P k B) = 0 := by
  rw [T.symm, T.orth j k hjk, Root.form_zero_right]

/-- The form is the sum of its sector contributions. -/
theorem form_eq_sum (A B : Matrix n n ℂ) :
    S.form A B = ∑ k, S.form (T.P k A) (T.P k B) := by
  conv_lhs => rw [← T.complete B]
  rw [Root.form_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← T.idem k B, ← T.symm, T.idem]

theorem form_spectral_right (c : κ → ℂ) (A B : Matrix n n ℂ) :
    S.form A (T.spectral c B) = ∑ k, c k * S.form (T.P k A) (T.P k B) := by
  rw [T.form_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sector_spectral, Root.form_smul_right]

theorem form_spectral_left (c : κ → ℂ) (A B : Matrix n n ℂ) :
    S.form (T.spectral c A) B = ∑ k, conj (c k) * S.form (T.P k A) (T.P k B) := by
  rw [T.form_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sector_spectral, Root.form_smul_left]

/-- Real sector scalars give a map symmetric for the form. -/
theorem form_spectral_symm {c : κ → ℂ} (hc : ∀ k, conj (c k) = c k) (A B : Matrix n n ℂ) :
    S.form (T.spectral c A) B = S.form A (T.spectral c B) := by
  rw [form_spectral_left, form_spectral_right]
  exact Finset.sum_congr rfl fun k _ => by rw [hc]

theorem form_spectral_spectral (c d : κ → ℂ) (A B : Matrix n n ℂ) :
    S.form (T.spectral c A) (T.spectral d B) =
      ∑ k, conj (c k) * d k * S.form (T.P k A) (T.P k B) := by
  rw [form_spectral_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sector_spectral, Root.form_smul_right]
  ring

/-- Nonnegative sector scalars give a map positive for the form. -/
theorem form_spectral_nonneg {c : κ → ℂ} (hc : ∀ k, 0 ≤ c k) (A : Matrix n n ℂ) :
    0 ≤ S.form A (T.spectral c A) := by
  rw [form_spectral_right]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (S.form_self_nonneg _)

/-- A bound on the sector scalars bounds the form of the image. -/
theorem re_form_spectral_le {c : κ → ℂ} {r : ℝ} (hc : ∀ k, ‖c k‖ ≤ r) (A : Matrix n n ℂ) :
    (S.form (T.spectral c A) (T.spectral c A)).re ≤ r ^ 2 * (S.form A A).re := by
  rw [form_spectral_spectral, T.form_eq_sum A A, Complex.re_sum, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk : 0 ≤ (S.form (T.P k A) (T.P k A)).re :=
    (Complex.nonneg_iff.mp (S.form_self_nonneg _)).1
  have hn : conj (c k) * c k = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hn, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hc k) 2) hk

/-- The real part of the form with a sector action inserted is nonnegative when the real
parts of the scalars are. -/
theorem re_form_spectral_nonneg {c : κ → ℂ} (hc : ∀ k, 0 ≤ (c k).re) (A : Matrix n n ℂ) :
    0 ≤ (S.form A (T.spectral c A)).re := by
  rw [T.form_spectral_right, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  have h := S.form_self_nonneg (T.P k A)
  rw [Complex.mul_re, (Complex.nonneg_iff.mp h).2.symm, mul_zero, sub_zero]
  exact mul_nonneg (hc k) (Complex.nonneg_iff.mp h).1

end Sectors

section Nested
variable {S : Root n}

/-- For symmetric maps the absorption `E ∘ D = E` gives the absorption `D ∘ E = E`. -/
theorem absorb_of_symm {E D : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hE : ∀ A B, S.form (E A) B = S.form A (E B))
    (hD : ∀ A B, S.form (D A) B = S.form A (D B))
    (hED : ∀ A, E (D A) = E A) (A : Matrix n n ℂ) : D (E A) = E A := by
  rw [← sub_eq_zero, ← S.form_self_eq_zero_iff, Root.form_sub_left, hD, hE, hED, ← hE,
    sub_self]

/-- A nested pair of symmetric idempotents `E ≤ D` gives the three sectors `E`, `D - E`
and `1 - D`. -/
def Sectors.ofNested (E D : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hE : ∀ A B, S.form (E A) B = S.form A (E B))
    (hD : ∀ A B, S.form (D A) B = S.form A (D B))
    (hEE : ∀ A, E (E A) = E A) (hDD : ∀ A, D (D A) = D A)
    (hED : ∀ A, E (D A) = E A) : Sectors S (Fin 3) where
  P := ![E, D - E, LinearMap.id - D]
  symm k A B := by
    fin_cases k
    · exact hE A B
    · simp [Root.form_sub_left, Root.form_sub_right, hE, hD]
    · simp [Root.form_sub_left, Root.form_sub_right, hD]
  orth j k hjk A := by
    have hDE := absorb_of_symm hE hD hED
    fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | simp [hEE, hDD, hED, hDE]
  complete A := by
    simp [Fin.sum_univ_three]

theorem Sectors.ofNested_zero (E D : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hE hD hEE hDD hED) :
    (Sectors.ofNested (S := S) E D hE hD hEE hDD hED).P 0 = E := rfl

theorem Sectors.ofNested_one (E D : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hE hD hEE hDD hED) :
    (Sectors.ofNested (S := S) E D hE hD hEE hDD hED).P 1 = D - E := rfl

theorem Sectors.ofNested_two (E D : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hE hD hEE hDD hED) :
    (Sectors.ofNested (S := S) E D hE hD hEE hDD hED).P 2 = LinearMap.id - D := rfl

/-- A nested pair of symmetric idempotents `E ≤ D` and a family of mutually annihilating
symmetric maps that sum to `1 - D` give the sectors `E`, `D - E` and the family. -/
def Sectors.ofNestedFamily {μ : Type*} [Fintype μ] (E D : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Q : μ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hE : ∀ A B, S.form (E A) B = S.form A (E B))
    (hD : ∀ A B, S.form (D A) B = S.form A (D B))
    (hEE : ∀ A, E (E A) = E A) (hDD : ∀ A, D (D A) = D A) (hED : ∀ A, E (D A) = E A)
    (hQ : ∀ m A B, S.form (Q m A) B = S.form A (Q m B))
    (hQQ : ∀ l m, l ≠ m → ∀ A, Q l (Q m A) = 0)
    (hsum : ∀ A, ∑ m, Q m A = A - D A) : Sectors S (Fin 2 ⊕ μ) where
  P := Sum.elim ![E, D - E] Q
  symm k A B := by
    rcases k with k | m
    · fin_cases k
      · exact hE A B
      · simp [Root.form_sub_left, Root.form_sub_right, hE, hD]
    · exact hQ m A B
  orth j k hjk A := by
    classical
    have hDE := absorb_of_symm hE hD hED
    have hQD : ∀ l A, Q l (D A) = 0 := fun l A => by
      have h1 : ∑ m, Q m (D A) = 0 := by rw [hsum, hDD, sub_self]
      have h2 : Q l (Q l (D A)) = 0 := by
        have h3 := congrArg (Q l) h1
        rw [map_sum, map_zero, Finset.sum_eq_single l] at h3
        · exact h3
        · exact fun m _ hm => hQQ l m (Ne.symm hm) _
        · exact fun h => absurd (Finset.mem_univ l) h
      refine (S.form_self_eq_zero_iff _).mp ?_
      rw [hQ, h2, S.form_zero_right]
    have hDQ : ∀ l A, D (Q l A) = 0 := fun l A => by
      refine (S.form_self_eq_zero_iff _).mp ?_
      rw [hD, hQ, hDD, hQD, S.form_zero_right]
    have hEQ : ∀ l A, E (Q l A) = 0 := fun l A => by rw [← hED, hDQ, map_zero]
    have hQE : ∀ l A, Q l (E A) = 0 := fun l A => by rw [← hDE, hQD]
    rcases j with j | l <;> rcases k with k | m
    · fin_cases j <;> fin_cases k <;>
        first | exact absurd rfl hjk | simp [hEE, hED, hDE]
    · fin_cases j <;> simp [hEQ, hDQ]
    · fin_cases k <;> simp [hQE, hQD]
    · exact hQQ l m (fun h => hjk (congrArg Sum.inr h)) A
  complete A := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, hsum]

/-- The first sector of a nested pair with a family is the smaller idempotent. -/
theorem Sectors.ofNestedFamily_inl_zero {μ : Type*} [Fintype μ]
    (E D : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (Q : μ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hE hD hEE hDD hED hQ hQQ hsum) :
    (Sectors.ofNestedFamily (S := S) E D Q hE hD hEE hDD hED hQ hQQ hsum).P (Sum.inl 0) = E :=
  rfl

/-- The second sector of a nested pair with a family is the difference of the
idempotents. -/
theorem Sectors.ofNestedFamily_inl_one {μ : Type*} [Fintype μ]
    (E D : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (Q : μ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hE hD hEE hDD hED hQ hQQ hsum) :
    (Sectors.ofNestedFamily (S := S) E D Q hE hD hEE hDD hED hQ hQQ hsum).P (Sum.inl 1) =
      D - E :=
  rfl

/-- The remaining sectors of a nested pair with a family are the maps of the family. -/
theorem Sectors.ofNestedFamily_inr {μ : Type*} [Fintype μ]
    (E D : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (Q : μ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hE hD hEE hDD hED hQ hQQ hsum) (m : μ) :
    (Sectors.ofNestedFamily (S := S) E D Q hE hD hEE hDD hED hQ hQQ hsum).P (Sum.inr m) =
      Q m :=
  rfl

end Nested

section Kernel
variable {S : Root n} {κ : Type*} [Fintype κ] (T : Sectors S κ)

open scoped HilbertSchmidt in
/-- The kernel of any finite family of observables with a nonnegative sector-scalar map
inserted is positive semidefinite. -/
theorem Sectors.insertedKernel_posSemidef {ι : Type*} [Finite ι] {c : κ → ℂ}
    (hc : ∀ k, 0 ≤ c k) (M : ι → Matrix n n ℂ) :
    (S.insertedKernel M (T.spectral c)).PosSemidef := by
  classical
  cases nonempty_fintype ι
  have hr : ∀ k, conj (c k) = c k := fun k => Complex.conj_eq_iff_im.mpr
    (Complex.nonneg_iff.mp (hc k)).2.symm
  rw [S.insertedKernel_eq_twisted, twisted_posSemidef_iff_span]
  constructor
  · rw [twisted_isHermitian_iff_generators]
    intro u v
    rw [S.lift_feature, S.lift_feature, S.inner_feature, S.inner_feature]
    exact T.form_spectral_symm hr _ _
  · intro x _
    rw [← S.feature_unfeature x, S.lift_feature, S.inner_feature]
    exact T.form_spectral_nonneg hc _

end Kernel

section Transfer
variable [DecidableEq n] {S : Root n} {κ : Type*} [Fintype κ] (T : Sectors S κ)
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)

omit [DecidableEq n] [Fintype ι] in
/-- Sector maps preserving the span of the observables make every sector-scalar map
preserve it. -/
theorem Sectors.spectral_mem_span (hP : ∀ k u, T.P k (M u) ∈ Submodule.span ℂ (Set.range M))
    (c : κ → ℂ) (u : ι) : T.spectral c (M u) ∈ Submodule.span ℂ (Set.range M) := by
  rw [T.spectral_apply]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hP k u)

variable (hP : ∀ k u, T.P k (M u) ∈ Submodule.span ℂ (Set.range M))

/-- The action of a sector-scalar map on the reconstructed space. -/
def Sectors.transfer (c : κ → ℂ) : Space K hK →ₗ[ℂ] Space K hK :=
  S.transfer hK hKM (T.spectral c) (T.spectral_mem_span hP c)

theorem Sectors.coordinates_transfer (c : κ → ℂ) (z : Space K hK) :
    S.coordinates hK hKM (T.transfer hK hKM hP c z) = T.spectral c (S.coordinates hK hKM z) :=
  S.coordinates_transfer hK hKM _ z

/-- Sector scalars multiply under composition of the actions. -/
theorem Sectors.transfer_comp (c d : κ → ℂ) :
    (T.transfer hK hKM hP c).comp (T.transfer hK hKM hP d) = T.transfer hK hKM hP (c * d) := by
  refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
  rw [LinearMap.comp_apply, T.coordinates_transfer, T.coordinates_transfer,
    T.coordinates_transfer, T.spectral_comp]

theorem Sectors.transfer_one : T.transfer hK hKM hP 1 = LinearMap.id := by
  refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
  rw [T.coordinates_transfer, T.spectral_one]
  rfl

theorem Sectors.transfer_add (c d : κ → ℂ) :
    T.transfer hK hKM hP (c + d) = T.transfer hK hKM hP c + T.transfer hK hKM hP d := by
  refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
  rw [LinearMap.add_apply, map_add, T.coordinates_transfer, T.coordinates_transfer,
    T.coordinates_transfer, T.spectral_add, LinearMap.add_apply]

theorem Sectors.transfer_smul (a : ℂ) (c : κ → ℂ) :
    T.transfer hK hKM hP (a • c) = a • T.transfer hK hKM hP c := by
  refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
  rw [LinearMap.smul_apply, map_smul, T.coordinates_transfer, T.coordinates_transfer,
    T.spectral_smul, LinearMap.smul_apply]

theorem Sectors.transfer_sub (c d : κ → ℂ) :
    T.transfer hK hKM hP (c - d) = T.transfer hK hKM hP c - T.transfer hK hKM hP d := by
  refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
  rw [LinearMap.sub_apply, map_sub, T.coordinates_transfer, T.coordinates_transfer,
    T.coordinates_transfer, T.spectral_sub, LinearMap.sub_apply]

/-- A class whose observable lies in one sector is an eigenvector of the action. -/
theorem Sectors.transfer_of_sector (c : κ → ℂ) {k : κ} {z : Space K hK}
    (hz : T.P k (S.coordinates hK hKM z) = S.coordinates hK hKM z) :
    T.transfer hK hKM hP c z = c k • z := by
  apply S.coordinates_injective hK hKM
  rw [T.coordinates_transfer, T.spectral_of_sector c hz, map_smul]

/-- Real sector scalars act symmetrically. -/
theorem Sectors.transfer_isSymmetric {c : κ → ℂ} (hc : ∀ k, conj (c k) = c k) :
    (T.transfer hK hKM hP c).IsSymmetric :=
  (S.transfer_isSymmetric_iff hK hKM _).mpr fun A _ B _ => T.form_spectral_symm hc A B

/-- The adjoint of a sector action is the action of the conjugate scalars. -/
theorem Sectors.inner_transfer_left (c : κ → ℂ) (z w : Space K hK) :
    ⟪T.transfer hK hKM hP c z, w⟫_ℂ =
      ⟪z, T.transfer hK hKM hP (fun k => conj (c k)) w⟫_ℂ := by
  rw [← S.form_coordinates hK hKM, ← S.form_coordinates hK hKM, T.coordinates_transfer,
    T.coordinates_transfer, T.form_spectral_left, T.form_spectral_right]

/-- Nonnegative sector scalars act positively. -/
theorem Sectors.transfer_isPositive {c : κ → ℂ} (hc : ∀ k, 0 ≤ c k) :
    (T.transfer hK hKM hP c).IsPositive := by
  have hr : ∀ k, conj (c k) = c k := fun k => Complex.conj_eq_iff_im.mpr
    (Complex.nonneg_iff.mp (hc k)).2.symm
  refine ⟨T.transfer_isSymmetric hK hKM hP hr, fun z => ?_⟩
  rw [T.transfer_isSymmetric hK hKM hP hr z z]
  have h := S.inner_transfer hK hKM (T.spectral_mem_span hP c) z z
  change RCLike.re ⟪z, T.transfer hK hKM hP c z⟫_ℂ ≥ 0
  rw [Sectors.transfer, h]
  exact (Complex.nonneg_iff.mp (T.form_spectral_nonneg hc _)).1

/-- A bound on the sector scalars bounds the action. -/
theorem Sectors.norm_transfer_le {c : κ → ℂ} {r : ℝ} (hc : ∀ k, ‖c k‖ ≤ r)
    (z : Space K hK) : ‖T.transfer hK hKM hP c z‖ ≤ r * ‖z‖ := by
  rcases isEmpty_or_nonempty κ with h | ⟨⟨k⟩⟩
  · have hz : z = 0 := by
      apply S.coordinates_injective hK hKM
      rw [map_zero, ← T.complete (S.coordinates hK hKM z)]
      simp
    simp [hz]
  have hr : 0 ≤ r := (norm_nonneg _).trans (hc k)
  have h1 := norm_sq_eq_re_inner (𝕜 := ℂ) (T.transfer hK hKM hP c z)
  have h2 := norm_sq_eq_re_inner (𝕜 := ℂ) z
  rw [← S.form_coordinates hK hKM, T.coordinates_transfer] at h1
  rw [← S.form_coordinates hK hKM] at h2
  have h3 := T.re_form_spectral_le hc (S.coordinates hK hKM z)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp ?_
  rw [h1, mul_pow, h2]
  exact h3

/-- On a class whose observable lies in one sector the action scales the norm. -/
theorem Sectors.norm_transfer_of_sector (c : κ → ℂ) {k : κ} {z : Space K hK}
    (hz : T.P k (S.coordinates hK hKM z) = S.coordinates hK hKM z) :
    ‖T.transfer hK hKM hP c z‖ = ‖c k‖ * ‖z‖ := by
  rw [T.transfer_of_sector hK hKM hP c hz, norm_smul]

end Transfer

section Pairing
open scoped HilbertSchmidt
variable [DecidableEq n] (S : Root n)
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)

/-- The kernel with a Heisenberg map inserted is the matrix element of its action on the
reconstructed space. -/
theorem _root_.SKEFTHawking.FiniteKMSGeometry.Root.pairing_insertedKernel
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M)) (x y : Coefficients hK) :
    pairing (S.insertedKernel M Ψ) x y =
      ⟪FinitePositiveKernel.mk K hK x,
        S.transfer hK hKM Ψ hΨ (FinitePositiveKernel.mk K hK y)⟫_ℂ := by
  rw [S.insertedKernel_eq_twisted]
  exact pairing_twisted_restrict hK _ (S.preserves_lift Ψ hΨ) x y

end Pairing

end SKEFTHawking.FiniteKMSSectors
