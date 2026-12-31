import SKEFTHawking.FiniteLeadPartitionNoise

/-!
# Kramers pairs of transmission channels and the paired noise floor

Time reversal with square minus one makes the reflection block of a two-lead scattering matrix
antisymmetric, up to a unitary change of outgoing basis. The Gram matrix of a complex
antisymmetric matrix has nonzero eigenvalues of even multiplicity, so the transmission
eigenvalues come in equal pairs. Pairing raises the least partition sum at total transmission
`g` from `partitionFloor g` to `2 * partitionFloor (g / 2)`.

The physical reading assumes independent electrons, elastic scattering, zero temperature,
transmission independent of energy, and exactly two terminals. Floors of this type can fail
for averages over energies. A measured violation does not say which assumption fails.

The Kramers degeneracy of transmission eigenvalues is known: J. H. Bardarson, J. Phys. A 41,
405203 (2008). No novelty is claimed for it here.
-/

noncomputable section

namespace SKEFTHawking.NEGF

open Finset Matrix Module
open scoped ComplexOrder

/-! ### Even multiplicity for antisymmetric matrices -/

section LinearAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex matrix whose product with its entrywise conjugate is a negative multiple of the
identity has even size. The determinant of the product is a squared modulus. -/
theorem even_card_of_mul_conj_eq_neg (B : Matrix n n ℂ) {c : ℝ} (hc : 0 < c)
    (hB : B * B.map star = -(c : ℂ) • (1 : Matrix n n ℂ)) : Even (Fintype.card n) := by
  have hd := congrArg det hB
  rw [det_mul, det_smul, det_one, mul_one,
    show (B.map star).det = star B.det from (RingHom.map_det (starRingEnd ℂ) B).symm,
    Complex.star_def, Complex.mul_conj] at hd
  have hd' : Complex.normSq B.det = (-c) ^ Fintype.card n := by exact_mod_cast hd
  by_contra ho
  rw [Nat.not_even_iff_odd] at ho
  have h := Complex.normSq_nonneg B.det
  rw [hd', ho.neg_pow] at h
  linarith [pow_pos hc (Fintype.card n)]

/-- A complex space with a conjugate-linear map whose square is a negative real scalar has even
dimension. No inner product is needed. In infinite dimension `finrank` is zero and the statement
is empty. -/
theorem even_finrank_of_antilinear_sq_neg {E : Type*} [AddCommGroup E] [Module ℂ E]
    (J : E →ₛₗ[starRingEnd ℂ] E) {c : ℝ} (hc : 0 < c)
    (hJ : ∀ v, J (J v) = -(c : ℂ) • v) : Even (finrank ℂ E) := by
  classical
  by_cases hE : Module.Finite ℂ E
  swap
  · rw [finrank_of_not_finite hE]
    exact ⟨0, rfl⟩
  let b := finBasis ℂ E
  let B : Matrix (Fin (finrank ℂ E)) (Fin (finrank ℂ E)) ℂ :=
    Matrix.of fun i j ↦ b.coord i (J (b j))
  have hB : B * B.map star = -(c : ℂ) • (1 : Matrix _ _ ℂ) := by
    ext i j
    have h : b.coord i (J (J (b j))) = b.coord i (-(c : ℂ) • b j) := by rw [hJ]
    have hs : J (b j) = ∑ k, B k j • b k := (b.sum_repr (J (b j))).symm
    have hc' (k : Fin (finrank ℂ E)) : b.coord i (J (b k)) = B i k := rfl
    rw [hs, map_sum, map_sum] at h
    simp only [LinearMap.map_smulₛₗ, map_smul, hc', smul_eq_mul, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply] at h
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [← h]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  simpa using even_card_of_mul_conj_eq_neg B hc hB

omit [DecidableEq n] in
private theorem conj_sq {A : Matrix n n ℂ} (hA : Aᵀ = -A) (v : n → ℂ) :
    star (A *ᵥ star (A *ᵥ v)) = -((Aᴴ * A) *ᵥ v) := by
  have h : Aᴴᵀ = -Aᴴ := by
    rw [show Aᴴᵀ = Aᵀᴴ from rfl, hA, conjTranspose_neg]
  rw [star_mulVec, star_star, ← mulVec_transpose, h, neg_mulVec, mulVec_mulVec]

omit [DecidableEq n] in
private theorem even_finrank_of_pos {A : Matrix n n ℂ} (hA : Aᵀ = -A) {c : ℝ} (hc : 0 < c) :
    Even (finrank ℂ (End.eigenspace (mulVecLin (Aᴴ * A)) (c : ℂ))) := by
  have hmem (v : End.eigenspace (mulVecLin (Aᴴ * A)) (c : ℂ)) :
      (Aᴴ * A) *ᵥ (v : n → ℂ) = (c : ℂ) • (v : n → ℂ) := by
    simpa only [mulVecLin_apply] using End.mem_eigenspace_iff.mp v.2
  let J : End.eigenspace (mulVecLin (Aᴴ * A)) (c : ℂ) →ₛₗ[starRingEnd ℂ]
      End.eigenspace (mulVecLin (Aᴴ * A)) (c : ℂ) :=
    { toFun := fun v ↦ ⟨star (A *ᵥ (v : n → ℂ)), by
        have h' : star (A *ᵥ star (A *ᵥ (v : n → ℂ))) = -((c : ℂ) • (v : n → ℂ)) := by
          rw [conj_sq hA, hmem]
        have h := conj_sq hA (star (A *ᵥ (v : n → ℂ)))
        rw [h', mulVec_neg, mulVec_smul, star_neg, star_smul, neg_inj] at h
        rw [End.mem_eigenspace_iff, mulVecLin_apply, ← h, Complex.star_def, Complex.conj_ofReal]⟩
      map_add' := fun v w ↦ Subtype.ext (by
        change star (A *ᵥ ((v : n → ℂ) + w)) = star (A *ᵥ (v : n → ℂ)) + star (A *ᵥ (w : n → ℂ))
        rw [mulVec_add, star_add])
      map_smul' := fun a v ↦ Subtype.ext (by
        change star (A *ᵥ (a • (v : n → ℂ))) = star a • star (A *ᵥ (v : n → ℂ))
        rw [mulVec_smul, star_smul]) }
  refine even_finrank_of_antilinear_sq_neg J hc fun v ↦ ?_
  ext1
  change star (A *ᵥ star (A *ᵥ (v : n → ℂ))) = -(c : ℂ) • (v : n → ℂ)
  rw [conj_sq hA, hmem, neg_smul]

omit [DecidableEq n] in
/-- Every nonzero eigenvalue of the Gram matrix of a complex antisymmetric matrix has even
multiplicity. A number that is not an eigenvalue has multiplicity zero. -/
theorem even_finrank_eigenspace_antisymm {A : Matrix n n ℂ} (hA : Aᵀ = -A) {z : ℂ} (hz : z ≠ 0) :
    Even (finrank ℂ (End.eigenspace (mulVecLin (Aᴴ * A)) z)) := by
  by_cases hbot : End.eigenspace (mulVecLin (Aᴴ * A)) z = ⊥
  · rw [hbot, finrank_bot]
    exact ⟨0, rfl⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  rw [End.mem_eigenspace_iff, mulVecLin_apply] at hv
  have hp : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.mpr hv0
  have hq : 0 ≤ z * (star v ⬝ᵥ v) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← hv]
    exact (posSemidef_conjTranspose_mul_self A).dotProduct_mulVec_nonneg v
  have hz0 : 0 ≤ z := by
    obtain ⟨hp1, hp2⟩ := Complex.pos_iff.mp hp
    obtain ⟨hq1, hq2⟩ := Complex.nonneg_iff.mp hq
    rw [Complex.mul_re, ← hp2, mul_zero, sub_zero] at hq1
    rw [Complex.mul_im, ← hp2, mul_zero, zero_add] at hq2
    exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_left hq1 hp1,
      ((mul_eq_zero.mp hq2.symm).resolve_right hp1.ne').symm⟩
  have hre := Complex.pos_iff.mp (lt_of_le_of_ne hz0 hz.symm)
  have hzr : z = (z.re : ℂ) := Complex.ext rfl hre.2.symm
  rw [hzr]
  exact even_finrank_of_pos hA hre.1

/-- The number of times a real number occurs in the eigenvalue list of a hermitian matrix is the
dimension of its eigenspace. -/
theorem card_eigenvalues_eq_finrank {M : Matrix n n ℂ} (hM : M.IsHermitian) (x : ℝ) :
    #{i | hM.eigenvalues i = x} = finrank ℂ (End.eigenspace (mulVecLin M) (x : ℂ)) := by
  have h := (isSymmetric_toEuclideanLin_iff.mpr hM).card_filter_eigenvalues_eq
    finrank_euclideanSpace (x : ℂ)
  have h1 : finrank ℂ (End.eigenspace (toEuclideanLin M) (x : ℂ)) =
      finrank ℂ (End.eigenspace (mulVecLin M) (x : ℂ)) := by
    refine LinearEquiv.finrank_eq (((WithLp.linearEquiv 2 ℂ (n → ℂ)).submoduleMap _).trans
      (LinearEquiv.ofEq _ _ ?_))
    ext v
    simp only [Submodule.mem_map, End.mem_eigenspace_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact congrArg (WithLp.linearEquiv 2 ℂ (n → ℂ)) hw
    · intro hv
      exact ⟨WithLp.toLp 2 v, congrArg (WithLp.toLp 2) hv, rfl⟩
  rw [← h1, ← h]
  refine Finset.card_bij (fun i _ ↦ (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact congrArg Complex.ofReal hi
  · intro i _ j _ h
    exact (Equiv.injective _) h
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    refine ⟨Fintype.equivOfCardEq (Fintype.card_fin _) j, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
    rw [IsHermitian.eigenvalues, Equiv.symm_apply_apply]
    exact Complex.ofReal_injective hj

/-- In a family of even size, if all values except one occur an even number of times, the
remaining value does too. -/
theorem even_card_fiber_of_others {ι : Type*} [Fintype ι] (T : ι → ℝ) (a : ℝ)
    (hι : Even (Fintype.card ι)) (h : ∀ x ≠ a, Even #{i | T i = x}) : Even #{i | T i = a} := by
  classical
  have hne : Even #{i | ¬ T i = a} := by
    rw [card_eq_sum_card_image T]
    refine Finset.even_sum _ fun x hx ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hia : T i ≠ a := (mem_filter.mp hi).2
    convert h (T i) hia using 2
    ext j
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hj ↦ hj ▸ hia
  have hs := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i ↦ T i = a)
  rw [card_univ] at hs
  rw [← hs] at hι
  exact (Nat.even_add.mp hι).mpr hne

/-- For an antisymmetric matrix of even size the kernel of the Gram matrix is even dimensional
too. -/
theorem even_finrank_eigenspace_antisymm_zero {A : Matrix n n ℂ} (hA : Aᵀ = -A)
    (hn : Even (Fintype.card n)) :
    Even (finrank ℂ (End.eigenspace (mulVecLin (Aᴴ * A)) 0)) := by
  have hM := isHermitian_conjTranspose_mul_self A
  rw [← Complex.ofReal_zero, ← card_eigenvalues_eq_finrank hM]
  refine even_card_fiber_of_others _ 0 hn fun x hx ↦ ?_
  rw [card_eigenvalues_eq_finrank hM]
  exact even_finrank_eigenspace_antisymm hA (Complex.ofReal_ne_zero.mpr hx)

/-- The even-size hypothesis is needed for the eigenvalue zero: the one-by-one zero matrix is
antisymmetric and its Gram matrix has a one-dimensional kernel. -/
theorem antisymm_odd_size_zero_eigenspace :
    ((0 : Matrix (Fin 1) (Fin 1) ℂ)ᵀ = -0) ∧
      finrank ℂ (End.eigenspace
        (mulVecLin ((0 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * (0 : Matrix (Fin 1) (Fin 1) ℂ))) 0) = 1 := by
  refine ⟨by simp, ?_⟩
  rw [Matrix.mul_zero, mulVecLin_zero, End.eigenspace_zero, LinearMap.ker_zero, finrank_top]
  simp

end LinearAlgebra

/-! ### Paired transmission lists -/

section Paired

variable {ι : Type*} [Fintype ι]

/-- A finite list is paired when its index set splits into two copies of one finite set on which
the list takes the same values. -/
def TransmissionPaired (T : ι → ℝ) : Prop :=
  ∃ (k : ℕ) (t : Fin k → ℝ) (e : ι ≃ Fin k ⊕ Fin k), ∀ i, T i = Sum.elim t t (e i)

/-- A list is paired exactly when every value occurs an even number of times. -/
theorem transmissionPaired_iff_even_card (T : ι → ℝ) :
    TransmissionPaired T ↔ ∀ x, Even #{i | T i = x} := by
  classical
  constructor
  · rintro ⟨k, t, e, h⟩ x
    refine ⟨#{j | t j = x}, ?_⟩
    simp only [card_filter, h]
    rw [e.sum_comp (fun s ↦ if Sum.elim t t s = x then 1 else 0), Fintype.sum_sum_type]
    rfl
  · intro h
    let f : ι → Set.range T := Set.rangeFactorization T
    have hf (y : Set.range T) : Fintype.card {i // f i = y} =
        Fintype.card (Fin (#{i | T i = y.1} / 2) ⊕ Fin (#{i | T i = y.1} / 2)) := by
      rw [Fintype.card_sum, Fintype.card_fin, ← two_mul, Nat.two_mul_div_two_of_even (h y.1),
        Fintype.card_subtype]
      congr 1
      ext i
      simp [f, Subtype.ext_iff, Set.rangeFactorization]
    let g (y : Set.range T) := Fintype.equivOfCardEq (hf y)
    let K := Σ y : Set.range T, Fin (#{i | T i = y.1} / 2)
    let r : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
    let e₁ : ι ≃ K ⊕ K := (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaSumDistrib _ _))
    have he (i : ι) : T i = Sum.elim (fun a : K ↦ a.1.1) (fun a : K ↦ a.1.1) (e₁ i) := by
      change T i = Sum.elim (fun a : K ↦ a.1.1) (fun a : K ↦ a.1.1)
        (Equiv.sigmaSumDistrib _ _ ⟨f i, g (f i) ⟨i, rfl⟩⟩)
      rcases g (f i) ⟨i, rfl⟩ with a | a <;> rfl
    refine ⟨Fintype.card K, fun j ↦ (r.symm j).1.1, e₁.trans (Equiv.sumCongr r r), fun i ↦ ?_⟩
    rw [he i]
    change _ = Sum.elim _ _ (Sum.map r r (e₁ i))
    generalize e₁ i = s
    rcases s with a | a <;> simp

/-- A hermitian matrix whose real eigenvalues all have even multiplicity has a paired
eigenvalue list. -/
theorem transmissionPaired_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (h : ∀ x : ℝ, Even (finrank ℂ (End.eigenspace (mulVecLin M) (x : ℂ)))) :
    TransmissionPaired hM.eigenvalues :=
  (transmissionPaired_iff_even_card _).mpr fun x ↦ by
    rw [card_eigenvalues_eq_finrank hM]
    exact h x

private theorem paired_sums {T : ι → ℝ} {k : ℕ} {t : Fin k → ℝ} {e : ι ≃ Fin k ⊕ Fin k}
    (h : ∀ i, T i = Sum.elim t t (e i)) :
    (∑ i, T i) / 2 = ∑ j, t j ∧ partitionNoise T = 2 * partitionNoise t := by
  constructor
  · simp only [h]
    rw [e.sum_comp (Sum.elim t t), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring
  · simp only [partitionNoise, h]
    rw [e.sum_comp (fun s ↦ Sum.elim t t s * (1 - Sum.elim t t s)), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring

omit [Fintype ι] in
private theorem paired_mem {T : ι → ℝ} {k : ℕ} {t : Fin k → ℝ} {e : ι ≃ Fin k ⊕ Fin k}
    (h : ∀ i, T i = Sum.elim t t (e i)) (hT : ∀ i, T i ∈ Set.Icc (0 : ℝ) 1) (j : Fin k) :
    t j ∈ Set.Icc (0 : ℝ) 1 := by
  simpa [h] using hT (e.symm (Sum.inl j))

/-- Pairing raises the partition floor at total transmission `g` to twice the single-channel
floor at `g / 2`. -/
theorem partitionNoise_paired_lower {T : ι → ℝ} (hp : TransmissionPaired T)
    (hT : ∀ i, T i ∈ Set.Icc (0 : ℝ) 1) :
    2 * partitionFloor ((∑ i, T i) / 2) ≤ partitionNoise T := by
  obtain ⟨k, t, e, h⟩ := hp
  obtain ⟨hs, hn⟩ := paired_sums h
  rw [hs, hn]
  exact mul_le_mul_of_nonneg_left (partitionNoise_lower t (paired_mem h hT)) zero_le_two

/-- The paired floor is attained exactly when at most one pair, that is at most two channels,
lies strictly between zero and one. -/
theorem partitionNoise_paired_lower_eq_iff {T : ι → ℝ} (hp : TransmissionPaired T)
    (hT : ∀ i, T i ∈ Set.Icc (0 : ℝ) 1) :
    partitionNoise T = 2 * partitionFloor ((∑ i, T i) / 2) ↔
      {i | T i ∈ Set.Ioo (0 : ℝ) 1}.ncard ≤ 2 := by
  classical
  obtain ⟨k, t, e, h⟩ := hp
  obtain ⟨hs, hn⟩ := paired_sums h
  have hc : {i | T i ∈ Set.Ioo (0 : ℝ) 1}.ncard = 2 * #{j | t j ∈ Set.Ioo (0 : ℝ) 1} := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    simp only [card_filter, h]
    rw [e.sum_comp (fun s ↦ if Sum.elim t t s ∈ Set.Ioo (0 : ℝ) 1 then 1 else 0),
      Fintype.sum_sum_type, two_mul]
    rfl
  rw [hs, hn, mul_right_inj' two_ne_zero, partitionNoise_lower_eq_iff t (paired_mem h hT), hc,
    show (2 * #{j | t j ∈ Set.Ioo (0 : ℝ) 1} ≤ 2 ↔ #{j | t j ∈ Set.Ioo (0 : ℝ) 1} ≤ 1) by omega,
    card_le_one]
  simp [Set.Subsingleton]

/-- At total transmission one the paired floor is one half, and two half-open channels attain
it. -/
theorem paired_floor_total_one :
    let T : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    TransmissionPaired T ∧ ∑ i, T i = 1 ∧ partitionNoise T = 1 / 2 ∧
      2 * partitionFloor ((1 : ℝ) / 2) = 1 / 2 := by
  intro T
  refine ⟨⟨1, fun _ ↦ 1 / 2, (finSumFinEquiv (m := 1) (n := 1)).symm, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · rcases (finSumFinEquiv (m := 1) (n := 1)).symm i with a | a <;> fin_cases i <;> simp [T]
  · norm_num [T, Fin.sum_univ_two]
  · norm_num [T, partitionNoise, Fin.sum_univ_two]
  · rw [partitionFloor, Int.fract_eq_self.mpr (by norm_num)]
    norm_num

/-- At total transmission two the paired floor is zero. -/
theorem paired_floor_total_two : 2 * partitionFloor ((2 : ℝ) / 2) = 0 := by
  norm_num [partitionFloor]

/-- Pairing is needed: one open and one closed channel have total transmission one and no
partition noise, below the paired floor. -/
theorem unpaired_violates_paired_floor :
    let T : Fin 2 → ℝ := ![1, 0]
    (∀ i, T i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, T i = 1 ∧
      partitionNoise T < 2 * partitionFloor ((∑ i, T i) / 2) := by
  intro T
  have hs : ∑ i, T i = 1 := by norm_num [T, Fin.sum_univ_two]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [T], hs, ?_⟩
  rw [hs, paired_floor_total_one.2.2.2]
  norm_num [T, partitionNoise, Fin.sum_univ_two]

end Paired

/-! ### Time reversal in the finite two-lead model -/

section TimeReversal

variable {D L R c : Type*} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
  [Fintype R] [DecidableEq R] [Fintype c] [DecidableEq c]

private theorem conj_mul {a b d : Type*} [Fintype b] (M : Matrix a b ℂ) (N : Matrix b d ℂ) :
    (M * N).map star = M.map star * N.map star := by
  ext i j
  simp [Matrix.mul_apply]

/-- A unitary `U` with `U * conj U = -1` is antisymmetric. -/
theorem transpose_eq_neg_of_mul_conj {U : Matrix c c ℂ} (hU : U ∈ unitaryGroup c ℂ)
    (h : U * U.map star = -1) : Uᵀ = -U := by
  have h1 : U.map star = -Uᴴ := by
    rw [← Matrix.one_mul (U.map star), ← mem_unitaryGroup_iff'.mp hU, star_eq_conjTranspose,
      Matrix.mul_assoc, h, Matrix.mul_neg, Matrix.mul_one]
  ext i j
  have := congrArg star (congrFun₂ h1 i j)
  simp only [map_apply, star_star, Matrix.neg_apply, conjTranspose_apply, star_neg] at this
  simp [this]

private theorem coupling_transpose {V : Matrix D D ℂ} (hV : V ∈ unitaryGroup D ℂ)
    {U : Matrix c c ℂ} (hU : U ∈ unitaryGroup c ℂ) {W : Matrix D c ℂ}
    (hW : V * W.map star = W * U) : U * Wᵀ = Wᴴ * V := by
  have h := congrArg conjTranspose hW
  rw [conjTranspose_mul, conjTranspose_mul, show (W.map star)ᴴ = Wᵀ by ext; simp] at h
  calc U * Wᵀ = U * (Wᵀ * Vᴴ) * V := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← star_eq_conjTranspose V,
          mem_unitaryGroup_iff'.mp hV, Matrix.mul_one]
    _ = Wᴴ * V := by
        rw [h, ← Matrix.mul_assoc, ← star_eq_conjTranspose U, mem_unitaryGroup_iff.mp hU,
          Matrix.one_mul]

/-- Time reversal of the device and the leads sends the retarded argument to its transpose. -/
theorem leadRetardedArg_timeReversal {H : Matrix D D ℂ} (hH : H.IsHermitian)
    {W : Matrix D c ℂ} {V : Matrix D D ℂ} (hV : V ∈ unitaryGroup D ℂ) {U : Matrix c c ℂ}
    (hU : U ∈ unitaryGroup c ℂ) (hVH : V * H.map star = H * V)
    (hW : V * W.map star = W * U) (E η : ℝ) :
    V * (leadRetardedArg H W E η)ᵀ = leadRetardedArg H W E η * V := by
  have hHt : Hᵀ = H.map star := by
    conv_lhs => rw [← hH.eq]
    rfl
  have hWW : V * (W * Wᴴ)ᵀ = W * Wᴴ * V := by
    rw [transpose_mul, show Wᴴᵀ = W.map star from rfl, ← Matrix.mul_assoc, hW, Matrix.mul_assoc,
      coupling_transpose hV hU hW, Matrix.mul_assoc]
  simp only [leadRetardedArg, retardedArg, transpose_add, transpose_sub, transpose_smul,
    transpose_one, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hWW, hHt, hVH]

/-- Time reversal exchanges incoming and outgoing channels, so it sends the scattering matrix to
its transpose. The identity is algebraic and holds also at a singular argument, where Lean's
inverse is zero. -/
theorem leadScattering_timeReversal {H : Matrix D D ℂ} (hH : H.IsHermitian)
    {W : Matrix D c ℂ} {V : Matrix D D ℂ} (hV : V ∈ unitaryGroup D ℂ) {U : Matrix c c ℂ}
    (hU : U ∈ unitaryGroup c ℂ) (hVH : V * H.map star = H * V)
    (hW : V * W.map star = W * U) (E η : ℝ) :
    U * (leadScattering H W E η)ᵀ = leadScattering H W E η * U := by
  have hVV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hV
  have hVV' : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hV
  have hinv : V⁻¹ = Vᴴ := inv_eq_left_inv hVV
  have hinv' : Vᴴ⁻¹ = V := inv_eq_left_inv hVV'
  have hA : (leadRetardedArg H W E η)ᵀ = Vᴴ * (leadRetardedArg H W E η * V) := by
    rw [← leadRetardedArg_timeReversal hH hV hU hVH hW, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have hG : V * (leadRetardedGreen H W E η)ᵀ = leadRetardedGreen H W E η * V := by
    rw [leadRetardedGreen, transpose_nonsing_inv, hA, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      hinv, hinv', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVV', Matrix.one_mul]
  have key : U * (Wᴴ * (leadRetardedGreen H W E η * W))ᵀ =
      Wᴴ * (leadRetardedGreen H W E η * W) * U := by
    rw [transpose_mul, transpose_mul, show Wᴴᵀ = W.map star from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, coupling_transpose hV hU hW, Matrix.mul_assoc Wᴴ, hG,
      Matrix.mul_assoc, Matrix.mul_assoc, hW]
    simp only [Matrix.mul_assoc]
  simp only [leadScattering, transpose_sub, transpose_one, transpose_smul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, key]

/-- If time reversal squares to minus one on the channels, the scattering matrix is
antisymmetric after the conjugate channel unitary is applied to the outgoing side. -/
theorem leadScattering_antisymm {H : Matrix D D ℂ} (hH : H.IsHermitian)
    {W : Matrix D c ℂ} {V : Matrix D D ℂ} (hV : V ∈ unitaryGroup D ℂ) {U : Matrix c c ℂ}
    (hU : U ∈ unitaryGroup c ℂ) (hUU : U * U.map star = -1) (hVH : V * H.map star = H * V)
    (hW : V * W.map star = W * U) (E η : ℝ) :
    (U.map star * leadScattering H W E η)ᵀ = -(U.map star * leadScattering H W E η) := by
  set S := leadScattering H W E η
  have hS : U * Sᵀ = S * U := leadScattering_timeReversal hH hV hU hVH hW E η
  have hUt := transpose_eq_neg_of_mul_conj hU hUU
  have h1 : U.map star = -Uᴴ := by
    rw [show U.map star = Uᵀᴴ from rfl, hUt, conjTranspose_neg]
  have hUU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hUU'' : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have h2 : (U.map star)ᵀ = Uᴴ := rfl
  have h3 : Sᵀ * Uᴴ = Uᴴ * S := by
    calc Sᵀ * Uᴴ = Uᴴ * (U * Sᵀ) * Uᴴ := by rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = Uᴴ * S := by
        rw [hS, Matrix.mul_assoc, Matrix.mul_assoc, hUU'', Matrix.mul_one]
  rw [transpose_mul, h2, h3, h1, Matrix.neg_mul, neg_neg]

/-- Time reversal data for a device with two leads. Each antiunitary is a unitary matrix followed
by entrywise conjugation. It is block diagonal: `VD` acts on the device, `VL` and `VR` on the
channels of each lead. It commutes with the Hamiltonian and with the couplings, and squares to
minus one on each lead, so each lead has an even number of channels. A lead with a single helical
channel is not covered. The square on the device is not used and is not assumed. -/
structure LeadTimeReversal (H : Matrix D D ℂ) (WL : Matrix D L ℂ) (WR : Matrix D R ℂ)
    (VD : Matrix D D ℂ) (VL : Matrix L L ℂ) (VR : Matrix R R ℂ) : Prop where
  device_unitary : VD ∈ unitaryGroup D ℂ
  left_unitary : VL ∈ unitaryGroup L ℂ
  right_unitary : VR ∈ unitaryGroup R ℂ
  left_sq : VL * VL.map star = -1
  right_sq : VR * VR.map star = -1
  comm_hamiltonian : VD * H.map star = H * VD
  comm_left : VD * WL.map star = WL * VL
  comm_right : VD * WR.map star = WR * VR

variable {H : Matrix D D ℂ} {WL : Matrix D L ℂ} {WR : Matrix D R ℂ} {VD : Matrix D D ℂ}
  {VL : Matrix L L ℂ} {VR : Matrix R R ℂ}

/-- The full two-lead scattering matrix is antisymmetric after the block-diagonal conjugate
channel unitary is applied. -/
theorem LeadTimeReversal.scattering_antisymm (h : LeadTimeReversal H WL WR VD VL VR)
    (hH : H.IsHermitian) (E η : ℝ) :
    let S := leadScattering H (fromCols WL WR) E η
    ((fromBlocks VL 0 0 VR).map star * S)ᵀ = -((fromBlocks VL 0 0 VR).map star * S) := by
  have hstar : (fromBlocks VL 0 0 VR).map star =
      fromBlocks (VL.map star) 0 0 (VR.map star) := by
    simp [fromBlocks_map]
  refine leadScattering_antisymm hH h.device_unitary ?_ ?_ h.comm_hamiltonian ?_ E η
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_multiply, ← star_eq_conjTranspose VL, ← star_eq_conjTranspose VR,
      mem_unitaryGroup_iff.mp h.left_unitary, mem_unitaryGroup_iff.mp h.right_unitary]
    simp
  · rw [hstar, fromBlocks_multiply, h.left_sq, h.right_sq, ← fromBlocks_one, fromBlocks_neg]
    simp
  · rw [fromCols_mul_fromBlocks, show (fromCols WL WR).map star =
      fromCols (WL.map star) (WR.map star) by ext i (j | j) <;> rfl, mul_fromCols,
      h.comm_left, h.comm_right]
    simp

/-- Both reflection blocks are antisymmetric after the conjugate unitary of their own lead is
applied. -/
theorem LeadTimeReversal.reflection_antisymm (h : LeadTimeReversal H WL WR VD VL VR)
    (hH : H.IsHermitian) (E η : ℝ) :
    let S := leadScattering H (fromCols WL WR) E η
    (VL.map star * S.toBlocks₁₁)ᵀ = -(VL.map star * S.toBlocks₁₁) ∧
      (VR.map star * S.toBlocks₂₂)ᵀ = -(VR.map star * S.toBlocks₂₂) := by
  intro S
  have hS := h.scattering_antisymm hH E η
  have hmul : (fromBlocks VL 0 0 VR).map star * S =
      fromBlocks (VL.map star * S.toBlocks₁₁) (VL.map star * S.toBlocks₁₂)
        (VR.map star * S.toBlocks₂₁) (VR.map star * S.toBlocks₂₂) := by
    conv_lhs => rw [← fromBlocks_toBlocks S]
    simp [fromBlocks_map, fromBlocks_multiply]
  change ((fromBlocks VL 0 0 VR).map star * S)ᵀ = -((fromBlocks VL 0 0 VR).map star * S) at hS
  rw [hmul, fromBlocks_transpose, fromBlocks_neg, fromBlocks_inj] at hS
  exact ⟨hS.1, hS.2.2.2⟩

/-- For a unitary two-lead scattering matrix whose right reflection block is antisymmetric up to
a unitary with `VR * conj VR = -1`, the right-to-left transmission eigenvalues are paired. The
eigenvalue one is covered because the right lead then has an even number of channels. -/
theorem transmissionPaired_of_reflection_antisymm (S : Matrix (L ⊕ R) (L ⊕ R) ℂ)
    (hS : Sᴴ * S = 1) (hV : VR ∈ unitaryGroup R ℂ) (hVV : VR * VR.map star = -1)
    (hr : (VR.map star * S.toBlocks₂₂)ᵀ = -(VR.map star * S.toBlocks₂₂)) :
    TransmissionPaired (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues := by
  set A := VR.map star * S.toBlocks₂₂ with hAdef
  have hU : (VR.map star)ᴴ * VR.map star = 1 := by
    rw [show (VR.map star)ᴴ = (VRᴴ).map star from rfl, ← conj_mul,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hV]
    simp
  have hAA : Aᴴ * A = S.toBlocks₂₂ᴴ * S.toBlocks₂₂ := by
    rw [hAdef, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (VR.map star), hU,
      Matrix.one_mul]
  have hflux : S.toBlocks₁₂ᴴ * S.toBlocks₁₂ = 1 - Aᴴ * A := by
    rw [hAA, ← rightLead_flux_identity S hS, add_sub_cancel_right]
  have hcard : Even (Fintype.card R) :=
    even_card_of_mul_conj_eq_neg VR one_pos (by simpa using hVV)
  refine transmissionPaired_eigenvalues _ fun x ↦ ?_
  have heig : End.eigenspace (mulVecLin (S.toBlocks₁₂ᴴ * S.toBlocks₁₂)) (x : ℂ) =
      End.eigenspace (mulVecLin (Aᴴ * A)) (1 - x : ℂ) := by
    ext v
    rw [End.mem_eigenspace_iff, End.mem_eigenspace_iff, mulVecLin_apply, mulVecLin_apply, hflux,
      sub_mulVec, one_mulVec, sub_smul, one_smul, sub_eq_iff_eq_add, eq_sub_iff_add_eq, eq_comm,
      add_comm]
  rw [heig]
  by_cases hx : (1 - x : ℂ) = 0
  · rw [hx]
    exact even_finrank_eigenspace_antisymm_zero hr hcard
  · exact even_finrank_eigenspace_antisymm hr hx

/-- Kramers pairing for the finite two-lead model: at a nonsingular energy without absorption,
time reversal with square minus one pairs the right-to-left transmission eigenvalues. -/
theorem LeadTimeReversal.transmissionPaired (h : LeadTimeReversal H WL WR VD VL VR)
    (hH : H.IsHermitian) (E : ℝ) (hinv : IsUnit (leadRetardedArg H (fromCols WL WR) E 0).det) :
    let S := leadScattering H (fromCols WL WR) E 0
    TransmissionPaired (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues :=
  transmissionPaired_of_reflection_antisymm _
    (mem_unitaryGroup_iff'.mp (leadScattering_unitary H hH _ E hinv))
    h.right_unitary h.right_sq (h.reflection_antisymm hH E 0).2

private theorem sum_transmission_eigenvalues {n : ℕ} (H : Matrix D D ℂ) (WL : Matrix D L ℂ)
    (WR : Matrix D (Fin n) ℂ) (E : ℝ) :
    ∑ i, (isHermitian_conjTranspose_mul_self
        (leadScattering H (fromCols WL WR) E 0).toBlocks₁₂).eigenvalues i =
      transmissionReal (WL * WLᴴ) (WR * WRᴴ) (leadRetardedGreen H (fromCols WL WR) E 0) := by
  simpa only [channelConductance, one_mul] using
    finiteLead_channelConductance_eq_transmission H WL WR E 0 1

/-- With time reversal of square minus one, the partition sum of the right-to-left transmission
eigenchannels at one nonsingular energy is at least twice the single-channel floor at half the
Caroli transmission. Equality holds exactly when at most two channels, that is one Kramers pair,
are partly open.

Read as a noise bound this assumes independent electrons, elastic scattering, zero temperature,
transmission independent of energy, and exactly two terminals. The floor can fail for averages
over energies, and a measured violation does not say which assumption fails. -/
theorem finiteLead_partitionNoise_paired_lower {n : ℕ} {WR : Matrix D (Fin n) ℂ}
    {VR : Matrix (Fin n) (Fin n) ℂ} (h : LeadTimeReversal H WL WR VD VL VR)
    (hH : H.IsHermitian) (E : ℝ) (hinv : IsUnit (leadRetardedArg H (fromCols WL WR) E 0).det) :
    let W := fromCols WL WR
    let S := leadScattering H W E 0
    let T := (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues
    let g := transmissionReal (WL * WLᴴ) (WR * WRᴴ) (leadRetardedGreen H W E 0)
    2 * partitionFloor (g / 2) ≤ partitionNoise T ∧
      (partitionNoise T = 2 * partitionFloor (g / 2) ↔
        {i | T i ∈ Set.Ioo (0 : ℝ) 1}.ncard ≤ 2) := by
  intro W S T g
  have hS := mem_unitaryGroup_iff'.mp (leadScattering_unitary H hH W E hinv)
  have ht : ∀ i, T i ∈ Set.Icc (0 : ℝ) 1 := rightLead_transmission_eigenvalue_mem_Icc S hS
  have hg : ∑ i, T i = g := sum_transmission_eigenvalues H WL WR E
  have hp : TransmissionPaired T := h.transmissionPaired hH E hinv
  rw [← hg]
  exact ⟨partitionNoise_paired_lower hp ht, partitionNoise_paired_lower_eq_iff hp ht⟩

private theorem eigenvalues_of_eq_smul_one {M : Matrix c c ℂ} (hM : M.IsHermitian) {x : ℝ}
    (h : M = (x : ℂ) • (1 : Matrix c c ℂ)) (i : c) : hM.eigenvalues i = x := by
  have hi := hM.eigenvalues_mem_spectrum_real i
  have : Nonempty c := ⟨i⟩
  have hR : M = algebraMap ℝ (Matrix c c ℂ) x := by
    rw [h, Algebra.algebraMap_eq_smul_one]
    ext a b
    simp [Matrix.smul_apply]
  have hs : spectrum ℝ M = {x} := by rw [hR, spectrum.scalar_eq]
  rw [hs] at hi
  exact hi

private theorem witness_timeReversal :
    LeadTimeReversal (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; -1, 0] !![0, 1; -1, 0] !![0, 1; -1, 0] := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have hJ : J ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hJJ : J * J.map star = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1 := by simp
  refine ⟨hJ, hJ, hJ, hJJ, hJJ, ?_, ?_, ?_⟩ <;> rw [hone, Matrix.mul_one, Matrix.one_mul]

private theorem witness_gram :
    let W : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromCols 1 1
    let S := leadScattering 1 W 0 0
    IsUnit (leadRetardedArg 1 W 0 0).det ∧ S.toBlocks₁₂ᴴ * S.toBlocks₁₂ =
      ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro W S
  have harg : leadRetardedArg 1 W 0 0 = (Complex.I - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hW : W * Wᴴ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp [W, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, two_smul]
    rw [leadRetardedArg, retardedArg, hW, smul_smul]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_smul, zero_sub]
    module
  have hz : (Complex.I - 1) ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  have hG : leadRetardedGreen 1 W 0 0 =
      (Complex.I - 1)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [leadRetardedGreen, harg]
    refine inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have ht : S.toBlocks₁₂ = (-(Complex.I * (Complex.I - 1)⁻¹)) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change (1 - Complex.I • (Wᴴ * (leadRetardedGreen 1 W 0 0 * W))).toBlocks₁₂ = _
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, toBlocks₁₂, Matrix.mul_apply, fromCols]
  have hgram : S.toBlocks₁₂ᴴ * S.toBlocks₁₂ =
      ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [ht, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    congr 1
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    norm_num [Complex.normSq_apply]
  refine ⟨?_, hgram⟩
  rw [harg, det_smul, det_one, mul_one]
  exact (pow_ne_zero _ hz).isUnit

/-- The time reversal hypotheses are satisfiable with partly open channels. A spin-degenerate
level at energy one, coupled equally to two spinful leads and probed at energy zero, has Caroli
transmission one and partition sum one half. This attains the paired floor, while the floor
without pairing is zero. -/
theorem finiteLead_kramers_witness :
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let W := fromCols I₂ I₂
    let S := leadScattering I₂ W 0 0
    let T := (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues
    let g := transmissionReal (I₂ * I₂ᴴ) (I₂ * I₂ᴴ) (leadRetardedGreen I₂ W 0 0)
    LeadTimeReversal I₂ I₂ I₂ J J J ∧
      IsUnit (leadRetardedArg I₂ W 0 0).det ∧ (∀ i, T i = 1 / 2) ∧ g = 1 ∧
      partitionNoise T = 1 / 2 ∧ 2 * partitionFloor (g / 2) = 1 / 2 ∧ partitionFloor g = 0 := by
  intro J I₂ W S T g
  have hT (i : Fin 2) : T i = 1 / 2 := eigenvalues_of_eq_smul_one _ witness_gram.2 i
  have hg : g = 1 := by
    have h : ∑ i, T i = g := sum_transmission_eigenvalues I₂ I₂ I₂ 0
    rw [← h, Fin.sum_univ_two, hT, hT]
    norm_num
  refine ⟨witness_timeReversal, witness_gram.1, hT, hg, ?_, ?_, ?_⟩
  · rw [partitionNoise, Fin.sum_univ_two, hT, hT]
    norm_num
  · rw [hg]
    exact paired_floor_total_one.2.2.2
  · rw [hg]
    simp [partitionFloor]

end TimeReversal

end SKEFTHawking.NEGF
