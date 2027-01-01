import SKEFTHawking.ADW.FiniteGrassmannLinkSymmetry

/-!
# The fermion determinant of the tetrad lattice action is an absolute square

The regulated tetrad action of Diakonov, arXiv:1109.0091v1, couples a real auxiliary field
`h (x, μ, A)` linearly to the fermion bilinears `T (x, μ, A)` (`coframe`). The fermion matrix
is `globalMatrix L U h` of `FiniteGrassmannDiracBerezin`: with `Ω = dirac (U x μ)` each triple
`(x, μ, A)` adds `h/4` times

* `γ_A Ω(x, μ)ᴴ` to the block `(x, x+μ)` and `-Ω(x, μ) γ_A` to the block `(x+μ, x)`,
* `-γ_A Ω(x-μ, μ)` to the block `(x, x-μ)` and `Ω(x-μ, μ)ᴴ γ_A` to the block `(x-μ, x)`.

What is proved here.

* General linear algebra. An anti-Hermitian matrix that anticommutes with a Hermitian
  involution is `[[0, B], [-Bᴴ, 0]]` in an eigenbasis of the involution
  (`exists_chiral_frame`), its determinant is real and not negative (`det_nonneg_of_chiral`),
  and for an involution of trace zero `B` is square and the determinant is `|det B|²`
  (`exists_chiral_square`).
* The lattice matrix. For real `h` it is anti-Hermitian and odd under `γ₅`, and
  `det = |det B|²` with the explicit block `B = chiralBlock L U h`, for every torus, every
  link field and every `h` (`globalMatrix_det`). The same sign holds on any finite directed
  graph with links that commute with `γ₅` (`tetrad_graph_det_nonneg`). Boundary signs are a
  special case of the links (`signed_hoppingMatrix_eq`).
* The determinant is not the zero function. On one site it is `(ℓ² + b·b)²`
  (`oneSite_det`), with value one at an explicit point (`oneSite_det_eq_one`), and in every
  volume there are links and a real field with nonzero determinant
  (`globalMatrix_det_ne_zero`).

What is not proved here. In the exact auxiliary representation of the original action
(`original_fixed_link_determinant`) the determinant is multiplied by the polynomial weight
`fullWeight`. For real couplings it is real but not shown to be nonnegative, and for complex
couplings it can be complex. Its sign is not determined here, so these theorems do not give a
positive measure for the original action. There is no statement on a thermodynamic phase, on the
cosmological term, on a continuum limit or on fermion doubling. The methods are standard linear
algebra.
-/

open scoped BigOperators ComplexOrder
open Matrix

namespace SKEFTHawking.ADWDeterminantSquare

section General

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The determinant of the symplectic unit is one. -/
private theorem det_symplectic_unit :
    (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℂ).det = 1 := by
  have h : (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℂ) =
      fromBlocks 1 (-1) 0 1 * (fromBlocks 1 0 1 1 * fromBlocks 1 (-1) 0 1) := by
    simp [fromBlocks_multiply]
  rw [h, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp

/-- A block matrix with zero diagonal blocks and square off-diagonal blocks. -/
theorem det_offDiagonal (B C : Matrix m m ℂ) :
    (fromBlocks 0 B C 0).det = B.det * (-C).det := by
  have h : fromBlocks 0 B C 0 * (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℂ) =
      fromBlocks B 0 0 (-C) := by
    simp [fromBlocks_multiply]
  have h' := congrArg Matrix.det h
  rwa [det_mul, det_symplectic_unit, mul_one, det_fromBlocks_zero₂₁] at h'

/-- **Block form.** The determinant of `[[0, B], [-Bᴴ, 0]]` with `B` square is `|det B|²`. -/
theorem det_antiHermitian_blocks (B : Matrix m m ℂ) :
    (fromBlocks 0 B (-Bᴴ) 0).det = ((Complex.normSq B.det : ℝ) : ℂ) := by
  rw [det_offDiagonal, neg_neg, det_conjTranspose, Complex.normSq_eq_conj_mul_self, mul_comm]
  rfl

/-- If the off-diagonal blocks are not square, the determinant is zero. -/
theorem det_offDiagonal_of_card_ne (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (h : Fintype.card m ≠ Fintype.card n) : (fromBlocks 0 B C 0).det = 0 := by
  rw [det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices hz : ∃ i, fromBlocks 0 B C 0 (σ i) i = 0 by
    obtain ⟨i, hi⟩ := hz
    exact (congrArg (Equiv.Perm.sign σ • ·)
      (Finset.prod_eq_zero (f := fun k ↦ (fromBlocks 0 B C 0 : Matrix (m ⊕ n) (m ⊕ n) ℂ) (σ k) k)
        (Finset.mem_univ i) hi)).trans (smul_zero _)
  by_contra hne
  push Not at hne
  have hl : ∀ i : m, ∃ j : n, σ (Sum.inl i) = Sum.inr j := fun i ↦ by
    rcases hj : σ (Sum.inl i) with j | j
    · exact absurd (by rw [hj]; rfl) (hne (Sum.inl i))
    · exact ⟨j, rfl⟩
  have hr : ∀ i : n, ∃ j : m, σ (Sum.inr i) = Sum.inl j := fun i ↦ by
    rcases hj : σ (Sum.inr i) with j | j
    · exact ⟨j, rfl⟩
    · exact absurd (by rw [hj]; rfl) (hne (Sum.inr i))
  choose f hf using hl
  choose g hg using hr
  refine h (le_antisymm (Fintype.card_le_of_injective f fun a b hab ↦ ?_)
    (Fintype.card_le_of_injective g fun a b hab ↦ ?_))
  · exact Sum.inl_injective (σ.injective (by rw [hf, hf, hab]))
  · exact Sum.inr_injective (σ.injective (by rw [hg, hg, hab]))

/-- **Chiral frame.** An anti-Hermitian `M` that anticommutes with a Hermitian involution `Γ`
is `[[0, B], [-Bᴴ, 0]]` in a unitary frame `V` in which `Γ = diag(1, -1)`. The block `B` need
not be square: its sizes are the multiplicities of `1` and `-1`. -/
theorem exists_chiral_frame {Γ M : Matrix n n ℂ} (hΓ : Γ.IsHermitian) (hΓ2 : Γ * Γ = 1)
    (hM : Mᴴ = -M) (hodd : Γ * M = -(M * Γ)) :
    ∃ (a b : ℕ) (e : n ≃ Fin a ⊕ Fin b) (V : Matrix n n ℂ) (B : Matrix (Fin a) (Fin b) ℂ),
      V * Vᴴ = 1 ∧ Γ = V * (fromBlocks 1 0 0 (-1)).submatrix e e * Vᴴ ∧
        M = V * (fromBlocks 0 B (-Bᴴ) 0).submatrix e e * Vᴴ := by
  classical
  set V : Matrix n n ℂ := (hΓ.eigenvectorUnitary : Matrix n n ℂ) with hV
  have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hΓ.eigenvectorUnitary
  have hVV' : Vᴴ * V = 1 := Unitary.coe_star_mul_self hΓ.eigenvectorUnitary
  set lam := hΓ.eigenvalues
  set D : Matrix n n ℂ := diagonal fun i ↦ (lam i : ℂ) with hD
  have hs : Γ = V * D * Vᴴ := hΓ.spectral_theorem
  have cancel : ∀ X : Matrix n n ℂ, Vᴴ * (V * X) = X := fun X ↦ by
    rw [← mul_assoc, hVV', one_mul]
  have hD' : D = Vᴴ * Γ * V := by
    rw [hs]; simp only [mul_assoc, cancel, hVV', mul_one]
  have cancel' : ∀ X : Matrix n n ℂ, V * (Vᴴ * X) = X := fun X ↦ by
    rw [← mul_assoc, hVV, one_mul]
  have hDD : D * D = 1 := by
    rw [hD']
    calc Vᴴ * Γ * V * (Vᴴ * Γ * V) = Vᴴ * (Γ * Γ) * V := by simp only [mul_assoc, cancel']
      _ = 1 := by rw [hΓ2, mul_one, hVV']
  have hlam : ∀ i, lam i = 1 ∨ lam i = -1 := fun i ↦ by
    have h := congrFun (congrFun hDD i) i
    rw [hD, diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq] at h
    exact mul_self_eq_one_iff.mp (by exact_mod_cast h)
  set N : Matrix n n ℂ := Vᴴ * M * V with hN
  have hMN : M = V * N * Vᴴ := by
    rw [hN]; simp only [mul_assoc, cancel', hVV, mul_one]
  have hNN : Nᴴ = -N := by
    rw [hN]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, hM, mul_neg, neg_mul,
      mul_assoc]
  have hDN : D * N = -(N * D) := by
    rw [hD', hN]
    calc Vᴴ * Γ * V * (Vᴴ * M * V) = Vᴴ * (Γ * M) * V := by simp only [mul_assoc, cancel']
      _ = -(Vᴴ * M * V * (Vᴴ * Γ * V)) := by
        rw [hodd]; simp only [mul_assoc, cancel', mul_neg, neg_mul]
  have hent : ∀ i j, (lam i : ℂ) * N i j = -(N i j * (lam j : ℂ)) := fun i j ↦ by
    have h := congrFun (congrFun hDN i) j
    rwa [hD, diagonal_mul, Matrix.neg_apply, mul_diagonal] at h
  have hz : ∀ i j, lam i = lam j → N i j = 0 := fun i j hij ↦ by
    have h := hent i j
    rw [hij] at h
    have h0 : (lam j : ℂ) ≠ 0 := by
      rcases hlam j with h | h <;> rw [h] <;> norm_num
    have h2 : (2 * (lam j : ℂ)) * N i j = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero h0)
  let e : n ≃ Fin (Fintype.card {i // lam i = 1}) ⊕ Fin (Fintype.card {i // ¬ lam i = 1}) :=
    (Equiv.sumCompl (fun i ↦ lam i = 1)).symm.trans
      (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
  have hel : ∀ i, lam (e.symm (Sum.inl i)) = 1 := fun i ↦
    ((Fintype.equivFin {i // lam i = 1}).symm i).2
  have her : ∀ i, lam (e.symm (Sum.inr i)) = -1 := fun i ↦
    (hlam _).resolve_left ((Fintype.equivFin {i // ¬ lam i = 1}).symm i).2
  refine ⟨_, _, e, V, fun i j ↦ N (e.symm (Sum.inl i)) (e.symm (Sum.inr j)), hVV, ?_, ?_⟩
  · rw [hs]
    congr 2
    ext i j
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    obtain ⟨j, rfl⟩ := e.symm.surjective j
    rw [hD, diagonal_apply]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [hel, her, Matrix.one_apply, neg_ite]
  · clear_value N
    refine hMN.trans (congrArg (V * · * Vᴴ) ?_)
    ext i j
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    obtain ⟨j, rfl⟩ := e.symm.surjective j
    rw [submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]
    rcases i with i | i <;> rcases j with j | j
    · exact hz _ _ ((hel i).trans (hel j).symm)
    · rfl
    · have h := congrFun (congrFun hNN (e.symm (Sum.inr i))) (e.symm (Sum.inl j))
      rw [conjTranspose_apply, Matrix.neg_apply] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    · exact hz _ _ ((her i).trans (her j).symm)

/-- **Basis-free form.** The determinant of an anti-Hermitian matrix that anticommutes with a
Hermitian involution is real and not negative (the order on `ℂ` contains both). The trace of
the involution is not needed: for unequal multiplicities the determinant is zero. -/
theorem det_nonneg_of_chiral {Γ M : Matrix n n ℂ} (hΓ : Γ.IsHermitian) (hΓ2 : Γ * Γ = 1)
    (hM : Mᴴ = -M) (hodd : Γ * M = -(M * Γ)) : 0 ≤ M.det := by
  obtain ⟨a, b, e, V, B, hV, -, hMB⟩ := exists_chiral_frame hΓ hΓ2 hM hodd
  have hd : M.det = (fromBlocks 0 B (-Bᴴ) 0).det := by
    rw [hMB, det_mul_right_comm, hV, one_mul, det_submatrix_equiv_self]
  by_cases h : a = b
  · subst h
    rw [hd, det_antiHermitian_blocks]
    exact_mod_cast Complex.normSq_nonneg _
  · rw [hd, det_offDiagonal_of_card_ne _ _ (by simpa using h)]

/-- **Chiral square.** If the involution also has trace zero, the block `B` is square and the
determinant is `|det B|²`. -/
theorem exists_chiral_square {Γ M : Matrix n n ℂ} (hΓ : Γ.IsHermitian) (hΓ2 : Γ * Γ = 1)
    (htr : Γ.trace = 0) (hM : Mᴴ = -M) (hodd : Γ * M = -(M * Γ)) :
    ∃ (k : ℕ) (e : n ≃ Fin k ⊕ Fin k) (V : Matrix n n ℂ) (B : Matrix (Fin k) (Fin k) ℂ),
      V * Vᴴ = 1 ∧ Γ = V * (fromBlocks 1 0 0 (-1)).submatrix e e * Vᴴ ∧
        M = V * (fromBlocks 0 B (-Bᴴ) 0).submatrix e e * Vᴴ ∧
          M.det = ((Complex.normSq B.det : ℝ) : ℂ) := by
  obtain ⟨a, b, e, V, B, hV, hG, hMB⟩ := exists_chiral_frame hΓ hΓ2 hM hodd
  have hab : a = b := by
    have h : Γ.trace = (a : ℂ) - b := by
      rw [hG, trace_mul_cycle, mul_eq_one_comm.mp hV, one_mul]
      rw [show ((fromBlocks 1 0 0 (-1) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ).submatrix
        e e).trace = (fromBlocks 1 0 0 (-1) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ).trace
          from e.sum_comp fun i ↦ (fromBlocks 1 0 0 (-1) :
            Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ) i i]
      simp [trace_fromBlocks, sub_eq_add_neg]
    rw [htr] at h
    exact_mod_cast (sub_eq_zero.mp h.symm)
  subst hab
  refine ⟨a, e, V, B, hV, hG, hMB, ?_⟩
  rw [← det_antiHermitian_blocks, hMB, det_mul_right_comm, hV, one_mul, det_submatrix_equiv_self]

end General

open SKEFTHawking.ADW SKEFTHawking.ADW.FiniteGrassmannCoframe
open SKEFTHawking.ADW.FiniteGrassmannDiracBerezin SKEFTHawking.ADW.FiniteGrassmannLinkSymmetry

/-! ## Chirality of the library matrices -/

/-- The chirality matrix is Hermitian. -/
theorem gamma5_conjTranspose : gamma5ᴴ = gamma5 := by
  simp [gamma5, fromBlocks_conjTranspose]

/-- The chirality matrix squares to one. -/
theorem gamma5_mul_self : gamma5 * gamma5 = 1 := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ diracIndex
  change E (fromBlocks 1 0 0 (-1)) * E (fromBlocks 1 0 0 (-1)) = 1
  rw [← map_mul]
  simp [fromBlocks_multiply, fromBlocks_one]

/-- The chirality matrix has trace zero. -/
theorem gamma5_trace : gamma5.trace = 0 := by
  have h : gamma5.trace = (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (-1)).trace :=
    diracIndex.symm.sum_comp fun i ↦ (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (-1)) i i
  rw [h]
  simp [trace_fromBlocks]

/-- The gamma matrices are odd. -/
theorem gamma5_gamma (C : Fin 4) : gamma5 * gamma C = -(gamma C * gamma5) := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ diracIndex
  change E (fromBlocks 1 0 0 (-1)) * E (fromBlocks 0 (q C) (q C)ᴴ 0) =
    -(E (fromBlocks 0 (q C) (q C)ᴴ 0) * E (fromBlocks 1 0 0 (-1)))
  rw [← map_mul, ← map_mul, ← map_neg]
  simp [fromBlocks_multiply, fromBlocks_neg]

/-- The `Spin(4)` links are even. -/
theorem gamma5_dirac (U : Spin4) : gamma5 * dirac U = dirac U * gamma5 := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ diracIndex
  change E (fromBlocks 1 0 0 (-1)) * E (fromBlocks U.1.val 0 0 U.2.val) =
    E (fromBlocks U.1.val 0 0 U.2.val) * E (fromBlocks 1 0 0 (-1))
  rw [← map_mul, ← map_mul]
  simp [fromBlocks_multiply]

section Graph

variable {V E S : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype S] [DecidableEq S]

open scoped Kronecker

/-- Hopping on a finite vertex set: each directed edge `e` from `s e` to `t e` puts the block
`N e` at `(s e, t e)` and `-(N e)ᴴ` at `(t e, s e)`. Coincident blocks are added. -/
def hoppingMatrix (s t : E → V) (N : E → Matrix S S ℂ) : Matrix (V × S) (V × S) ℂ :=
  ∑ e, (single (s e) (t e) 1 ⊗ₖ N e - single (t e) (s e) 1 ⊗ₖ (N e)ᴴ)

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- The hopping matrix is anti-Hermitian, by its definition. -/
theorem hoppingMatrix_conjTranspose (s t : E → V) (N : E → Matrix S S ℂ) :
    (hoppingMatrix s t N)ᴴ = -hoppingMatrix s t N := by
  unfold hoppingMatrix
  rw [conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp [conjTranspose_kronecker]

omit [DecidableEq S] in
/-- The hopping matrix is odd under the chirality `1 ⊗ g` if every block is odd under `g`. -/
theorem hoppingMatrix_odd (s t : E → V) (N : E → Matrix S S ℂ) {g : Matrix S S ℂ}
    (hg : gᴴ = g) (hN : ∀ e, g * N e = -(N e * g)) :
    ((1 : Matrix V V ℂ) ⊗ₖ g) * hoppingMatrix s t N =
      -(hoppingMatrix s t N * ((1 : Matrix V V ℂ) ⊗ₖ g)) := by
  have hN' : ∀ e, g * (N e)ᴴ = -((N e)ᴴ * g) := fun e ↦ by
    have h := congrArg conjTranspose (hN e)
    rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul, hg] at h
    rw [h, neg_neg]
  unfold hoppingMatrix
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [mul_sub, sub_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, hN, hN']
  ext i j
  simp [kroneckerMap_apply]
  ring

/-- **Any finite graph.** If every block is odd under one Hermitian involution `g`, the
determinant of the hopping matrix is real and not negative. -/
theorem hoppingMatrix_det_nonneg (s t : E → V) (N : E → Matrix S S ℂ) {g : Matrix S S ℂ}
    (hg : gᴴ = g) (hg2 : g * g = 1) (hN : ∀ e, g * N e = -(N e * g)) :
    0 ≤ (hoppingMatrix s t N).det := by
  refine det_nonneg_of_chiral (Γ := (1 : Matrix V V ℂ) ⊗ₖ g) ?_ ?_
    (hoppingMatrix_conjTranspose s t N) (hoppingMatrix_odd s t N hg hN)
  · rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hg]
  · rw [← mul_kronecker_mul, mul_one, hg2, one_kronecker_one]

/-- The block of the tetrad action on one directed edge with link `Ω` and real factor `η` (a
boundary sign, for example): `h` is the auxiliary field at the tail and `h'` the one at the
head, for the direction of the edge. -/
noncomputable def tetradBlock (η : ℝ) (Ω : Matrix (Fin 4) (Fin 4) ℂ) (h h' : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ A, ((η * h A / 4 : ℝ) • (gamma A * Ωᴴ) + (η * h' A / 4 : ℝ) • (Ωᴴ * gamma A))

/-- The tetrad block is odd under `γ₅` if the link commutes with `γ₅`. -/
theorem tetradBlock_odd (η : ℝ) {Ω : Matrix (Fin 4) (Fin 4) ℂ}
    (hΩ : gamma5 * Ω = Ω * gamma5) (h h' : Fin 4 → ℝ) :
    gamma5 * tetradBlock η Ω h h' = -(tetradBlock η Ω h h' * gamma5) := by
  have hΩ' : gamma5 * Ωᴴ = Ωᴴ * gamma5 := by
    have := congrArg conjTranspose hΩ
    rw [conjTranspose_mul, conjTranspose_mul, gamma5_conjTranspose] at this
    exact this.symm
  unfold tetradBlock
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have h1 : gamma5 * (gamma A * Ωᴴ) = -(gamma A * Ωᴴ * gamma5) := by
    rw [← mul_assoc, gamma5_gamma, neg_mul, mul_assoc, hΩ', ← mul_assoc]
  have h2 : gamma5 * (Ωᴴ * gamma A) = -(Ωᴴ * gamma A * gamma5) := by
    rw [← mul_assoc, hΩ', mul_assoc, gamma5_gamma, mul_neg, ← mul_assoc]
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, h1, h2,
    smul_neg, smul_neg, neg_add]

/-- **The tetrad matrix on a finite graph.** For real fields, real edge factors and links that
commute with `γ₅` (unitarity is not needed) the determinant is real and not negative. -/
theorem tetrad_graph_det_nonneg (s t : E → V) (η : E → ℝ)
    (Ω : E → Matrix (Fin 4) (Fin 4) ℂ) (hΩ : ∀ e, gamma5 * Ω e = Ω e * gamma5)
    (h h' : E → Fin 4 → ℝ) :
    0 ≤ (hoppingMatrix s t fun e ↦ tetradBlock (η e) (Ω e) (h e) (h' e)).det :=
  hoppingMatrix_det_nonneg s t _ gamma5_conjTranspose gamma5_mul_self
    fun e ↦ tetradBlock_odd (η e) (hΩ e) (h e) (h' e)

end Graph

/-! ## The matrix of the periodic lattice -/

/-- One coframe is anti-Hermitian as a matrix on sites and spinor indices. -/
theorem hopping_conjTranspose (L : Torus) (U : Links L) (x : Site L) (μ C : Fin 4)
    (y z : Site L) : (hopping L U x μ C z y)ᴴ = -hopping L U x μ C y z := by
  have hi : ∀ (p : Prop) [Decidable p] (A : Matrix (Fin 4) (Fin 4) ℂ),
      (if p then A else 0)ᴴ = if p then Aᴴ else 0 := fun p _ A ↦ by split_ifs <;> simp
  unfold hopping
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_sub, conjTranspose_sub, hi, hi, hi, hi,
    ← smul_neg]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, gamma_hermitian]
  rw [show star (1/4 : ℂ) = 1/4 by simp]
  congr 1
  simp only [and_comm (a := z = x), and_comm (b := y = x)]
  abel

/-- **The matrix is anti-Hermitian** for a real auxiliary field. -/
theorem globalMatrix_conjTranspose (L : Torus) (U : Links L) (h : Auxiliary L → ℝ) :
    (globalMatrix L U fun a ↦ (h a : ℂ))ᴴ = -globalMatrix L U fun a ↦ (h a : ℂ) := by
  ext p q
  rw [conjTranspose_apply, Matrix.neg_apply]
  unfold globalMatrix
  rw [star_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 := congrFun (congrFun (hopping_conjTranspose L U a.1 a.2.1 a.2.2 p.1 q.1) p.2) q.2
  rw [conjTranspose_apply, Matrix.neg_apply] at h1
  rw [star_mul', h1, mul_neg]
  simp

/-- Each hopping block is odd under chirality. -/
theorem hopping_odd (L : Torus) (U : Links L) (x : Site L) (μ C : Fin 4) (y z : Site L) :
    gamma5 * hopping L U x μ C y z = -(hopping L U x μ C y z * gamma5) := by
  have hd : ∀ W : Spin4, gamma5 * (dirac W)ᴴ = (dirac W)ᴴ * gamma5 := fun W ↦ by
    rw [← dirac_inv, gamma5_dirac]
  have h1 : ∀ (X : Matrix (Fin 4) (Fin 4) ℂ), gamma5 * X = X * gamma5 →
      gamma5 * (gamma C * X) = -(gamma C * X * gamma5) := fun X hX ↦ by
    rw [← mul_assoc, gamma5_gamma, neg_mul, mul_assoc, hX, ← mul_assoc]
  have h2 : ∀ (X : Matrix (Fin 4) (Fin 4) ℂ), gamma5 * X = X * gamma5 →
      gamma5 * (X * gamma C) = -(X * gamma C * gamma5) := fun X hX ↦ by
    rw [← mul_assoc, hX, mul_assoc, gamma5_gamma, mul_neg, ← mul_assoc]
  have hi : ∀ (p : Prop) [Decidable p] (A : Matrix (Fin 4) (Fin 4) ℂ),
      gamma5 * A = -(A * gamma5) →
        gamma5 * (if p then A else 0) = -((if p then A else 0) * gamma5) := fun p _ A hA ↦ by
    split_ifs <;> simp [hA]
  unfold hopping
  rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]
  congr 1
  rw [mul_add, mul_sub, mul_sub, hi _ _ (h1 _ (hd _)), hi _ _ (h2 _ (gamma5_dirac _)),
    hi _ _ (h1 _ (gamma5_dirac _)), hi _ _ (h2 _ (hd _)), add_mul, sub_mul, sub_mul]
  abel

/-- The chirality split of the fermion index. -/
def chiralIndex (L : Torus) : Fermion L ≃ (Site L × Fin 2) ⊕ (Site L × Fin 2) :=
  (Equiv.prodCongr (Equiv.refl _) diracIndex.symm).trans (Equiv.prodSumDistrib _ _ _)

/-- The block `B` of the fermion matrix, from the right-handed to the left-handed components,
with two spinor indices per site. -/
noncomputable def chiralBlock (L : Torus) (U : Links L) (h : Auxiliary L → ℝ) :
    Matrix (Site L × Fin 2) (Site L × Fin 2) ℂ :=
  fun p q ↦ globalMatrix L U (fun a ↦ (h a : ℂ))
    (p.1, diracIndex (Sum.inl p.2)) (q.1, diracIndex (Sum.inr q.2))

/-- An odd matrix has no entry between equal chiralities. -/
theorem odd_entry {N : Matrix (Fin 4) (Fin 4) ℂ} (hN : gamma5 * N = -(N * gamma5)) (i j : Fin 2) :
    N (diracIndex (Sum.inl i)) (diracIndex (Sum.inl j)) = 0 ∧
      N (diracIndex (Sum.inr i)) (diracIndex (Sum.inr j)) = 0 := by
  have hg : gamma5 = diagonal fun k ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) (diracIndex.symm k) := by
    ext k l
    obtain ⟨k, rfl⟩ := diracIndex.surjective k
    obtain ⟨l, rfl⟩ := diracIndex.surjective l
    rcases k with k | k <;> rcases l with l | l <;>
      simp [gamma5, diagonal_apply, Matrix.one_apply, neg_ite]
  have h1 := congrFun (congrFun hN (diracIndex (Sum.inl i))) (diracIndex (Sum.inl j))
  have h2 := congrFun (congrFun hN (diracIndex (Sum.inr i))) (diracIndex (Sum.inr j))
  rw [hg, diagonal_mul, Matrix.neg_apply, mul_diagonal] at h1 h2
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at h1 h2
  exact ⟨by linear_combination h1 / 2, by linear_combination -h2 / 2⟩

/-- **Chiral block form of the lattice matrix.** -/
theorem globalMatrix_blocks (L : Torus) (U : Links L) (h : Auxiliary L → ℝ) :
    globalMatrix L U (fun a ↦ (h a : ℂ)) =
      (fromBlocks 0 (chiralBlock L U h) (-(chiralBlock L U h)ᴴ) 0).submatrix
        (chiralIndex L) (chiralIndex L) := by
  have h0 : ∀ (y z : Site L) (i j : Fin 2),
      globalMatrix L U (fun a ↦ (h a : ℂ))
        (y, diracIndex (Sum.inl i)) (z, diracIndex (Sum.inl j)) = 0 ∧
      globalMatrix L U (fun a ↦ (h a : ℂ))
        (y, diracIndex (Sum.inr i)) (z, diracIndex (Sum.inr j)) = 0 := fun y z i j ↦ by
    constructor <;> refine Finset.sum_eq_zero fun a _ ↦ ?_
    · simp only [(odd_entry (hopping_odd L U a.1 a.2.1 a.2.2 y z) i j).1, mul_zero]
    · simp only [(odd_entry (hopping_odd L U a.1 a.2.1 a.2.2 y z) i j).2, mul_zero]
  ext ⟨y, i⟩ ⟨z, j⟩
  obtain ⟨i, rfl⟩ := diracIndex.surjective i
  obtain ⟨j, rfl⟩ := diracIndex.surjective j
  have he : ∀ (y : Site L) (i : Fin 2 ⊕ Fin 2), chiralIndex L (y, diracIndex i) =
      Equiv.prodSumDistrib _ _ _ (y, i) := fun y i ↦ by simp [chiralIndex]
  rw [submatrix_apply, he, he]
  rcases i with i | i <;> rcases j with j | j
  · exact (h0 y z i j).1
  · rfl
  · have h1 := congrFun (congrFun (globalMatrix_conjTranspose L U h)
      (y, diracIndex (Sum.inr i))) (z, diracIndex (Sum.inl j))
    rw [conjTranspose_apply, Matrix.neg_apply] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  · exact (h0 y z i j).2

/-- **The fermion determinant is a perfect square.** On every periodic lattice, for every
`Spin(4)` link field and every real auxiliary field, the determinant of the fermion matrix is
`|det B|²`. The value can be zero: it is zero on one site with trivial links
(`one_site_original_matrix`). -/
theorem globalMatrix_det (L : Torus) (U : Links L) (h : Auxiliary L → ℝ) :
    (globalMatrix L U fun a ↦ (h a : ℂ)).det =
      ((Complex.normSq (chiralBlock L U h).det : ℝ) : ℂ) := by
  rw [globalMatrix_blocks, det_submatrix_equiv_self, det_antiHermitian_blocks]

/-- The fermion integral of `exp (∑ h T)`, with the coframes `T` of the lattice action, is
`|det B|²`. -/
theorem berezin_linear_coframe (L : Torus) (U : Links L) (h : Auxiliary L → ℝ) :
    berezin L (FiniteGrassmannEvaluation.nilExp (4 * volume L)
      (∑ a, (h a : ℂ) • coframe L U a.1 a.2.1 a.2.2)) =
        ((Complex.normSq (chiralBlock L U h).det : ℝ) : ℂ) := by
  rw [← globalMatrix_eq9, berezin_nilExp_det, globalMatrix_det]

/-! ## The lattice matrix as a graph matrix, and boundary signs -/

section Bridge

open scoped Kronecker

/-- The lattice matrix as a sum of elementary blocks. -/
private theorem globalMatrix_expand (L : Torus) (U : Links L) (h : Auxiliary L → ℝ) :
    globalMatrix L U (fun a ↦ (h a : ℂ)) = ∑ x, ∑ μ, ∑ A, (h (x, μ, A) / 4 : ℝ) •
      (single x (forward L x μ) (1 : ℂ) ⊗ₖ (gamma A * (dirac (U x μ))ᴴ)
        - single (forward L x μ) x (1 : ℂ) ⊗ₖ (dirac (U x μ) * gamma A)
        - single x (backward L x μ) (1 : ℂ) ⊗ₖ (gamma A * dirac (U (backward L x μ) μ))
        + single (backward L x μ) x (1 : ℂ) ⊗ₖ ((dirac (U (backward L x μ) μ))ᴴ * gamma A)) := by
  ext ⟨y, i⟩ ⟨z, j⟩
  have hi : ∀ (p : Prop) [Decidable p] (A : Matrix (Fin 4) (Fin 4) ℂ),
      (if p then A else 0) i j = (if p then 1 else 0) * A i j := fun p _ A ↦ by
    split_ifs <;> simp
  simp only [globalMatrix, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun A _ ↦ ?_
  simp only [hopping, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, hi,
    kroneckerMap_apply, single_apply, eq_comm (a := y), eq_comm (a := z), smul_eq_mul,
    Complex.real_smul]
  push_cast
  ring

private theorem kronecker_sum_right {V S ι : Type*} (X : Matrix V V ℂ) (f : ι → Matrix S S ℂ)
    (s : Finset ι) : X ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, X ⊗ₖ f i := by
  ext i j
  simp [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]

/-- **The lattice matrix is the graph matrix** of the directed links of the torus. -/
theorem globalMatrix_eq_hoppingMatrix (L : Torus) (U : Links L) (h : Auxiliary L → ℝ) :
    globalMatrix L U (fun a ↦ (h a : ℂ)) =
      hoppingMatrix (fun e : Site L × Fin 4 ↦ e.1) (fun e ↦ forward L e.1 e.2)
        fun e ↦ tetradBlock 1 (dirac (U e.1 e.2)) (fun A ↦ h (e.1, e.2, A))
          fun A ↦ h (forward L e.1 e.2, e.2, A) := by
  have hshift : ∀ (μ : Fin 4) (F : Site L → Matrix (Site L × Fin 4) (Site L × Fin 4) ℂ),
      ∑ x, F x = ∑ x, F (forward L x μ) := fun μ F ↦
    (Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : Site L)) F).symm
  have hr : ∀ (r : ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ) (X : Matrix (Site L) (Site L) ℂ),
      X ⊗ₖ (r • A) = r • (X ⊗ₖ A) := fun r A X ↦ kronecker_smul r X A
  have hs : ∀ (r : ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ), (r • A)ᴴ = r • Aᴴ := fun r A ↦ by
    rw [conjTranspose_smul]; rfl
  rw [globalMatrix_expand, hoppingMatrix, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_comm (s := (Finset.univ : Finset (Site L)))]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hsplit : ∀ x : Site L, (∑ A, (h (x, μ, A) / 4 : ℝ) •
      (single x (forward L x μ) (1 : ℂ) ⊗ₖ (gamma A * (dirac (U x μ))ᴴ)
        - single (forward L x μ) x (1 : ℂ) ⊗ₖ (dirac (U x μ) * gamma A)
        - single x (backward L x μ) (1 : ℂ) ⊗ₖ (gamma A * dirac (U (backward L x μ) μ))
        + single (backward L x μ) x (1 : ℂ) ⊗ₖ
            ((dirac (U (backward L x μ) μ))ᴴ * gamma A))) =
      (∑ A, (h (x, μ, A) / 4 : ℝ) •
        (single x (forward L x μ) (1 : ℂ) ⊗ₖ (gamma A * (dirac (U x μ))ᴴ)
          - single (forward L x μ) x (1 : ℂ) ⊗ₖ (dirac (U x μ) * gamma A))) +
      ∑ A, (h (x, μ, A) / 4 : ℝ) •
        (single (backward L x μ) x (1 : ℂ) ⊗ₖ ((dirac (U (backward L x μ) μ))ᴴ * gamma A)
          - single x (backward L x μ) (1 : ℂ) ⊗ₖ (gamma A * dirac (U (backward L x μ) μ))) :=
    fun x ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← smul_add]
      congr 1
      abel
  rw [Finset.sum_congr rfl fun x _ ↦ hsplit x, Finset.sum_add_distrib,
    hshift μ (fun x ↦ ∑ A, (h (x, μ, A) / 4 : ℝ) •
        (single (backward L x μ) x (1 : ℂ) ⊗ₖ ((dirac (U (backward L x μ) μ))ᴴ * gamma A)
          - single x (backward L x μ) (1 : ℂ) ⊗ₖ (gamma A * dirac (U (backward L x μ) μ)))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [backward_forward, tetradBlock, one_mul, conjTranspose_sum, conjTranspose_add, hs,
    conjTranspose_mul, conjTranspose_conjTranspose, gamma_hermitian, kronecker_sum_right,
    kronecker_add, hr, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

open Classical in
/-- **Boundary signs are links.** A sign `-1` on the links of a set `s` is the multiplication
of these links by the central element `(-1, -1)` of `Spin(4)`. So antiperiodic boundary
conditions in any direction are covered by `globalMatrix_det`. -/
theorem signed_hoppingMatrix_eq (L : Torus) (s : Site L → Fin 4 → Prop) (U : Links L)
    (h : Auxiliary L → ℝ) :
    hoppingMatrix (fun e : Site L × Fin 4 ↦ e.1) (fun e ↦ forward L e.1 e.2)
        (fun e ↦ tetradBlock (if s e.1 e.2 then -1 else 1) (dirac (U e.1 e.2))
          (fun A ↦ h (e.1, e.2, A)) fun A ↦ h (forward L e.1 e.2, e.2, A)) =
      globalMatrix L (flip L s * U) (fun a ↦ (h a : ℂ)) := by
  rw [globalMatrix_eq_hoppingMatrix]
  refine congrArg (hoppingMatrix _ _) (funext fun e ↦ ?_)
  rw [dirac_flip_mul]
  by_cases hs : s e.1 e.2
  · rw [ite_eq_left hs, ite_eq_left hs]
    simp [tetradBlock, neg_div]
  · rw [ite_eq_right hs, ite_eq_right hs]

end Bridge

/-! ## One site -/

section OneSite

open QuaternionSU2Sphere FiniteDiracQuaternionSpecialization

/-- Upper right block of `γ Ω`. -/
theorem gamma_mul_dirac_upper (C : Fin 4) (W : Spin4) (i j : Fin 2) :
    (gamma C * dirac W) (diracIndex (Sum.inl i)) (diracIndex (Sum.inr j)) =
      (q C * W.2.val) i j := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ diracIndex
  change (E (fromBlocks 0 (q C) (q C)ᴴ 0) * E (fromBlocks W.1.val 0 0 W.2.val)) _ _ = _
  rw [← map_mul, fromBlocks_multiply]
  simp [E]

/-- Upper right block of `Ω γ`. -/
theorem dirac_mul_gamma_upper (C : Fin 4) (W : Spin4) (i j : Fin 2) :
    (dirac W * gamma C) (diracIndex (Sum.inl i)) (diracIndex (Sum.inr j)) =
      (W.1.val * q C) i j := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ diracIndex
  change (E (fromBlocks W.1.val 0 0 W.2.val) * E (fromBlocks 0 (q C) (q C)ᴴ 0)) _ _ = _
  rw [← map_mul, fromBlocks_multiply]
  simp [E]

/-- The source vector of one axis. -/
def sourceVec (h : Auxiliary oneSite → ℝ) (μ : Fin 4) : Fin 3 → ℝ :=
  fun k ↦ h (0, μ, k.castSucc)

/-- `s_μ = (u_μ + v_μ) / 2`. -/
noncomputable def linkS (U : Links oneSite) (μ : Fin 4) : Fin 3 → ℝ :=
  fun k ↦ (coordinates (U 0 μ).1 k.succ + coordinates (U 0 μ).2 k.succ) / 2

/-- `d_μ = (u_μ - v_μ) / 2`. -/
noncomputable def linkD (U : Links oneSite) (μ : Fin 4) : Fin 3 → ℝ :=
  fun k ↦ (coordinates (U 0 μ).1 k.succ - coordinates (U 0 μ).2 k.succ) / 2

/-- `ℓ = -∑_μ x_μ · s_μ`. -/
noncomputable def oneSiteEll (U : Links oneSite) (h : Auxiliary oneSite → ℝ) : ℝ :=
  -∑ μ, sourceVec h μ ⬝ᵥ linkS U μ

/-- `b = ∑_μ (x_μ × d_μ - t_μ s_μ)`. -/
noncomputable def oneSiteB (U : Links oneSite) (h : Auxiliary oneSite → ℝ) : Fin 3 → ℝ :=
  ∑ μ, (crossProduct (sourceVec h μ) (linkD U μ) - h (0, μ, 3) • linkS U μ)

private theorem oneSite_axis (x u v : Fin 4 → ℝ) :
    (∑ C, ((x C / 4 : ℝ) : ℂ) • (q C * (realBlock v)ᴴ - realBlock u * q C
      - q C * realBlock v + (realBlock u)ᴴ * q C)) =
      realBlock ![-(x 0 * ((u 1 + v 1) / 2) + x 1 * ((u 2 + v 2) / 2) + x 2 * ((u 3 + v 3) / 2)),
        x 1 * ((u 3 - v 3) / 2) - x 2 * ((u 2 - v 2) / 2) - x 3 * ((u 1 + v 1) / 2),
        x 2 * ((u 1 - v 1) / 2) - x 0 * ((u 3 - v 3) / 2) - x 3 * ((u 2 + v 2) / 2),
        x 0 * ((u 2 - v 2) / 2) - x 1 * ((u 1 - v 1) / 2) - x 3 * ((u 3 + v 3) / 2)] := by
  have h0 : q 0 = (-Complex.I) • σ_x := rfl
  have h1 : q 1 = (-Complex.I) • σ_y := rfl
  have h2 : q 2 = (-Complex.I) • σ_z := rfl
  have h3 : q 3 = 1 := rfl
  have hc : ∀ v : Fin 4 → ℝ, (realBlock v)ᴴ = realBlock ![v 0, -v 1, -v 2, -v 3] := fun v ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quaternionBlock, conjTranspose_apply, sub_eq_add_neg]
  simp only [Fin.sum_univ_four, h0, h1, h2, h3, hc]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quaternionBlock, σ_x, σ_y, σ_z] <;> ring

private theorem oneSite_entry (U : Links oneSite) (h : Auxiliary oneSite → ℝ) (i j : Fin 2) :
    chiralBlock oneSite U h (0, i) (0, j) =
      ∑ μ, (∑ C, ((h (0, μ, C) / 4 : ℝ) : ℂ) • (q C * ((U 0 μ).2.val)ᴴ - (U 0 μ).1.val * q C
        - q C * (U 0 μ).2.val + ((U 0 μ).1.val)ᴴ * q C)) i j := by
  have hx : ∀ x : Site oneSite, x = 0 := fun x ↦ Subsingleton.elim _ _
  have h1 : ∀ (μ C : Fin 4), hopping oneSite U 0 μ C 0 0 = (1/4 : ℂ) •
      (gamma C * dirac (U 0 μ)⁻¹ - dirac (U 0 μ) * gamma C - gamma C * dirac (U 0 μ)
        + dirac (U 0 μ)⁻¹ * gamma C) := fun μ C ↦ by
    simp [hopping, hx (forward oneSite 0 μ), hx (backward oneSite 0 μ), dirac_inv]
  unfold chiralBlock globalMatrix
  simp only [Fintype.sum_prod_type]
  rw [Fintype.sum_subsingleton _ (0 : Site oneSite)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [h1]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, gamma_mul_dirac_upper,
    dirac_mul_gamma_upper, smul_eq_mul]
  have hi : ∀ g : SU2, (g⁻¹).val = (g.val)ᴴ := fun _ ↦ rfl
  rw [Prod.fst_inv, Prod.snd_inv, hi, hi]
  push_cast
  ring

/-- **One site.** With periodic boundary conditions in all directions the determinant is
`(ℓ² + b·b)²`. Here `u_μ`, `v_μ` are the vector parts of the two `SU(2)` factors of the link,
`s_μ` and `d_μ` half their sum and difference, `x_μ` and `t_μ` the space and fourth components
of the source row, `ℓ = -∑ x_μ·s_μ` and `b = ∑ (x_μ × d_μ - t_μ s_μ)`. -/
theorem oneSite_det (U : Links oneSite) (h : Auxiliary oneSite → ℝ) :
    (globalMatrix oneSite U fun a ↦ (h a : ℂ)).det =
      (((oneSiteEll U h ^ 2 + oneSiteB U h ⬝ᵥ oneSiteB U h) ^ 2 : ℝ) : ℂ) := by
  let _ : Unique (Site oneSite) := ⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let w : Fin 4 → ℝ := Matrix.vecCons (oneSiteEll U h) (oneSiteB U h)
  have hB : (chiralBlock oneSite U h).submatrix (fun i ↦ ((0 : Site oneSite), i))
      (fun i ↦ ((0 : Site oneSite), i)) = realBlock w := by
    ext i j
    rw [submatrix_apply, oneSite_entry]
    have hw : w = ∑ μ, ![-(h (0, μ, 0) * linkS U μ 0 + h (0, μ, 1) * linkS U μ 1
          + h (0, μ, 2) * linkS U μ 2),
        h (0, μ, 1) * linkD U μ 2 - h (0, μ, 2) * linkD U μ 1 - h (0, μ, 3) * linkS U μ 0,
        h (0, μ, 2) * linkD U μ 0 - h (0, μ, 0) * linkD U μ 2 - h (0, μ, 3) * linkS U μ 1,
        h (0, μ, 0) * linkD U μ 1 - h (0, μ, 1) * linkD U μ 0 - h (0, μ, 3) * linkS U μ 2] := by
      funext k
      rw [Finset.sum_apply]
      fin_cases k
      · change -∑ μ, sourceVec h μ ⬝ᵥ linkS U μ = _
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        simp [sourceVec, dotProduct, Fin.sum_univ_three]
      · change oneSiteB U h 0 = _
        rw [oneSiteB, Finset.sum_apply]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Pi.sub_apply, cross_apply]
        rfl
      · change oneSiteB U h 1 = _
        rw [oneSiteB, Finset.sum_apply]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Pi.sub_apply, cross_apply]
        rfl
      · change oneSiteB U h 2 = _
        rw [oneSiteB, Finset.sum_apply]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Pi.sub_apply, cross_apply]
        rfl
    change _ = Spin4VectorCarrier.quaternionBlockLinear w i j
    rw [hw, map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun μ _ ↦ congrFun (congrFun ?_ i) j
    have h1 := oneSite_axis (fun C ↦ h (0, μ, C)) (coordinates (U 0 μ).1) (coordinates (U 0 μ).2)
    rw [block_coordinates, block_coordinates] at h1
    exact h1
  have hd : (chiralBlock oneSite U h).det =
      ((oneSiteEll U h ^ 2 + oneSiteB U h ⬝ᵥ oneSiteB U h : ℝ) : ℂ) := by
    rw [← det_submatrix_equiv_self (Equiv.uniqueProd (Fin 2) (Site oneSite)).symm]
    have he : (⇑(Equiv.uniqueProd (Fin 2) (Site oneSite)).symm) =
        fun i ↦ ((0 : Site oneSite), i) := rfl
    rw [he, hB, block_det]
    congr 1
    rw [Fin.sum_univ_succ]
    simp [w, dotProduct, pow_two]
  rw [globalMatrix_det, hd, Complex.normSq_ofReal]
  congr 1
  ring

/-- **A nonzero value.** On one site with links `(iσ_z, iσ_z)` and the unit field on axis `0`
and internal index `3` the determinant is one. -/
theorem oneSite_det_eq_one :
    (globalMatrix oneSite (fun _ _ ↦ (FiniteGrassmannSourceAuxiliary.phaseSU2,
      FiniteGrassmannSourceAuxiliary.phaseSU2))
        fun a ↦ ((if a.2 = (0, 3) then (1 : ℝ) else 0 : ℝ) : ℂ)).det = 1 := by
  rw [oneSite_det _ fun a ↦ if a.2 = (0, 3) then (1 : ℝ) else 0]
  have h1 : coordinates FiniteGrassmannSourceAuxiliary.phaseSU2.val = ![0, 0, 0, 1] := by
    funext k
    fin_cases k <;> simp [coordinates, FiniteGrassmannSourceAuxiliary.phaseSU2]
  have h2 : ∀ μ, sourceVec (fun a ↦ if a.2 = (0, 3) then (1 : ℝ) else 0) μ = 0 := fun μ ↦ by
    funext k
    have hk : k.castSucc ≠ 3 := Fin.castSucc_ne_last k
    simp [sourceVec, hk]
  have h3 : linkS (fun _ _ ↦ (FiniteGrassmannSourceAuxiliary.phaseSU2,
      FiniteGrassmannSourceAuxiliary.phaseSU2)) 0 = ![0, 0, 1] := by
    funext k
    rw [linkS, h1]
    fin_cases k <;> simp
  simp only [oneSiteEll, oneSiteB, h2, zero_dotProduct, Finset.sum_const_zero, neg_zero,
    map_zero, LinearMap.zero_apply, zero_sub, Prod.mk.injEq, and_true, ite_smul, one_smul,
    zero_smul, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h3]
  norm_num [dotProduct, Fin.sum_univ_three]

end OneSite

/-! ## A nonzero determinant in every volume -/

section Witness

open scoped Kronecker

/-- The diagonal `SU(2)` element `diag(e^{iθ}, e^{-iθ})`. -/
noncomputable def phaseLink (θ : ℝ) : SU2 :=
  ⟨diagonal ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))], by
    have hs : ∀ z : ℂ, star z = (starRingEnd ℂ) z := fun _ ↦ rfl
    have h1 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal, det_diagonal]
    refine ⟨?_, by simpa [Fin.prod_univ_two] using h1⟩
    rw [← diagonal_one]
    congr 1
    funext i
    fin_cases i
    · simpa [hs, ← Complex.exp_conj] using h1
    · simpa [hs, ← Complex.exp_conj, mul_comm] using h1⟩

/-- The uniform field that selects the coframe of axis `0` and internal index `3`. -/
noncomputable def axisField (L : Torus) : Auxiliary L → ℝ :=
  fun a ↦ if a.2 = (0, 3) then 1 else 0

/-- Uniform links with phase `π / (2 L₀)`, so that the product along a closed line of axis `0`
squares to `-1`. -/
noncomputable def phaseLinks (L : Torus) : Links L :=
  fun _ _ ↦ (phaseLink (Real.pi / (2 * L.extent 0)), phaseLink (Real.pi / (2 * L.extent 0)))

private theorem dirac_pow (W : Spin4) (k : ℕ) : dirac W ^ k = dirac (W ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, dirac_identity]
  | succ k ih => rw [pow_succ, pow_succ, ih, dirac_mul]

private theorem phaseLink_pow (n : ℕ) (hn : 0 < n) :
    phaseLink (Real.pi / (2 * n)) ^ (2 * n) = minusIdentitySU2 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : Complex.exp (((Real.pi / (2 * n) : ℝ) : ℂ) * Complex.I) ^ (2 * n) = -1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
  have h2 : Complex.exp (-(((Real.pi / (2 * n) : ℝ) : ℂ) * Complex.I)) ^ (2 * n) = -1 := by
    rw [Complex.exp_neg, inv_pow, h1]
    norm_num
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  change diagonal _ ^ (2 * n) = (-1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [diagonal_pow, ← diagonal_one, diagonal_neg]
  congr 1
  funext i
  fin_cases i
  · simpa using h1
  · simpa using h2

private theorem gamma3_eq :
    gamma 3 = Matrix.reindexAlgEquiv ℂ ℂ diracIndex (fromBlocks 0 1 1 0) := by
  have h3 : q 3 = 1 := rfl
  rw [gamma, h3, conjTranspose_one]
  rfl

private theorem gamma3_sq : gamma 3 * gamma 3 = 1 := by
  rw [gamma3_eq, ← map_mul]
  simp [fromBlocks_multiply, fromBlocks_one]

private theorem gamma3_comm (g : SU2) : gamma 3 * dirac (g, g) = dirac (g, g) * gamma 3 := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ diracIndex
  rw [gamma3_eq]
  change E (fromBlocks 0 1 1 0) * E (fromBlocks g.val 0 0 g.val) =
    E (fromBlocks g.val 0 0 g.val) * E (fromBlocks 0 1 1 0)
  rw [← map_mul, ← map_mul]
  simp [fromBlocks_multiply]

private theorem single_kronecker_mulVec {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (a b y : V) (A : Matrix S S ℂ) (w : V × S → ℂ) (i : S) :
    ((single a b (1 : ℂ) ⊗ₖ A) *ᵥ w) (y, i) =
      if a = y then (A *ᵥ fun j ↦ w (b, j)) i else 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, single_apply]
  rw [Finset.sum_eq_single b]
  · by_cases h : a = y <;> simp [h]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

/-- **The determinant is not identically zero in any volume.** For the uniform links
`phaseLinks L` and the uniform field `axisField L` the matrix is invertible on every torus:
a zero mode would return to minus itself after two turns along axis `0`. -/
theorem globalMatrix_det_ne_zero (L : Torus) :
    (globalMatrix L (phaseLinks L) fun a ↦ (axisField L a : ℂ)).det ≠ 0 := by
  intro h0
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.mpr h0
  refine hw0 ?_
  set g := phaseLink (Real.pi / (2 * L.extent 0)) with hg
  set G := dirac (g, g) with hG
  have hGG : G * Gᴴ = 1 := dirac_unitary _
  have hγG : gamma 3 * G = G * gamma 3 := gamma3_comm g
  have hγG' : gamma 3 * Gᴴ = Gᴴ * gamma 3 := by
    have h := congrArg conjTranspose hγG
    rw [conjTranspose_mul, conjTranspose_mul, gamma_hermitian] at h
    exact h.symm
  have hN : ∀ μ : Fin 4, tetradBlock 1 G (fun A ↦ if (μ, A) = ((0 : Fin 4), (3 : Fin 4)) then 1
      else 0) (fun A ↦ if (μ, A) = ((0 : Fin 4), (3 : Fin 4)) then 1 else 0) =
      if μ = 0 then (1 / 2 : ℝ) • (gamma 3 * Gᴴ) else 0 := fun μ ↦ by
    unfold tetradBlock
    by_cases hμ : μ = 0
    · rw [ite_eq_left hμ, Finset.sum_eq_single 3]
      · simp only [hμ, ite_true, ← hγG']
        rw [← add_smul]
        norm_num
      · intro A _ hA
        simp [hA]
      · simp
    · simp [hμ]
  have hrec : ∀ y : Site L, (gamma 3 * Gᴴ) *ᵥ (fun j ↦ w (forward L y 0, j)) =
      (G * gamma 3) *ᵥ fun j ↦ w (backward L y 0, j) := fun y ↦ by
    funext i
    have h1 := congrFun hw (y, i)
    rw [globalMatrix_eq_hoppingMatrix, hoppingMatrix, Matrix.sum_mulVec, Finset.sum_apply,
      Fintype.sum_prod_type, Finset.sum_comm] at h1
    change ∑ μ : Fin 4, ∑ x : Site L, ((single x (forward L x μ) (1 : ℂ) ⊗ₖ
      tetradBlock 1 G (fun A ↦ if (μ, A) = ((0 : Fin 4), (3 : Fin 4)) then 1 else 0)
        (fun A ↦ if (μ, A) = ((0 : Fin 4), (3 : Fin 4)) then 1 else 0) -
      single (forward L x μ) x (1 : ℂ) ⊗ₖ
      (tetradBlock 1 G (fun A ↦ if (μ, A) = ((0 : Fin 4), (3 : Fin 4)) then 1 else 0)
        (fun A ↦ if (μ, A) = ((0 : Fin 4), (3 : Fin 4)) then 1 else 0))ᴴ) *ᵥ w) (y, i) = 0 at h1
    simp only [hN, sub_mulVec, Pi.sub_apply, single_kronecker_mulVec] at h1
    rw [Finset.sum_eq_single 0 (fun μ _ hμ ↦ by simp [hμ]) (by simp), Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ y, ite_eq_left (Finset.mem_univ y),
      Finset.sum_eq_single (backward L y 0) (fun x _ hx ↦ ite_eq_right fun hxy ↦ hx (by
        rw [← hxy, backward_forward])) (by simp), ite_eq_left (forward_backward L y 0)] at h1
    simp only [ite_true, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
      gamma_hermitian, star_trivial, smul_mulVec, Pi.smul_apply, ← smul_sub] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (by norm_num))
  let F : Site L → Fin 4 → ℂ := fun y ↦ gamma 3 *ᵥ fun j ↦ w (y, j)
  have hstep : ∀ z : Site L, F (forward L (forward L z 0) 0) = (G * G) *ᵥ F z := fun z ↦ by
    have h1 := congrArg (G *ᵥ ·) (hrec (forward L z 0))
    simp only [mulVec_mulVec] at h1
    rw [backward_forward, hγG', ← mul_assoc, hGG, one_mul] at h1
    change gamma 3 *ᵥ _ = (G * G) *ᵥ (gamma 3 *ᵥ _)
    rw [h1, mulVec_mulVec, mul_assoc]
  let e : Site L := Pi.single 0 1 + Pi.single 0 1
  have hiter : ∀ (k : ℕ) (z : Site L), F (z + k • e) = (G * G) ^ k *ᵥ F z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      have h1 : z + (k + 1) • e = forward L (forward L (z + k • e) 0) 0 := by
        simp only [forward, e, succ_nsmul, add_assoc]
      rw [h1, hstep, ih, mulVec_mulVec, pow_succ']
  have hper : L.extent 0 • e = 0 := by
    funext ν
    by_cases hν : ν = 0
    · subst hν
      simp [e]
    · simp [e, hν]
  have hpow : (G * G) ^ L.extent 0 = -1 := by
    rw [← pow_two, ← pow_mul, hG, dirac_pow]
    have h1 : (g, g) ^ (2 * L.extent 0) = (minusIdentitySU2, minusIdentitySU2) := by
      rw [Prod.pow_mk, hg, phaseLink_pow _ (L.positive 0)]
    rw [h1]
    have h2 := dirac_centre_mul 1
    rwa [mul_one, dirac_identity] at h2
  funext ⟨z, i⟩
  have hF : F z = 0 := by
    have h1 := hiter (L.extent 0) z
    rw [hper, add_zero, hpow, neg_mulVec, one_mulVec] at h1
    exact self_eq_neg.mp h1
  have h1 := congrArg (gamma 3 *ᵥ ·) hF
  simp only [F, mulVec_mulVec, gamma3_sq, one_mulVec, mulVec_zero] at h1
  exact congrFun h1 i

end Witness

end SKEFTHawking.ADWDeterminantSquare
