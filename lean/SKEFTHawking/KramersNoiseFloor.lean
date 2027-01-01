import SKEFTHawking.FiniteLeadKramers

/-!
# The paired noise floor: strictness, attainment and weaker symmetry

This module sharpens `SKEFTHawking.FiniteLeadKramers` in three ways.

* Pairing raises the partition floor at total transmission `g` by exactly
  `2 * min (fract (g / 2)) (1 - fract (g / 2)) ^ 2`, so strictly unless `g` is an even integer.
* The paired floor is attained for every admissible total, so it is the least partition sum of a
  paired list.
* Pairing needs the square-minus-one symmetry on one lead only, if the device antiunitary also
  commutes with the width matrix `WR * WRᴴ` of the other lead. With that symmetry on the left
  lead, left-to-right transmission is paired, and right-to-left transmission is paired exactly
  when the right lead has an even number of channels. The paired noise floor holds for any number
  of right channels.

The physical reading has the same limits as in `SKEFTHawking.FiniteLeadKramers`: independent
electrons, elastic scattering, zero temperature, transmission independent of energy, and two
terminals. The degeneracy of the transmission values is known and no novelty is claimed.
-/

noncomputable section

namespace SKEFTHawking.NEGF

open Finset Matrix Module
open scoped ComplexOrder

/-! ### How much pairing raises the floor -/

/-- The gain of the paired floor over the unpaired floor, for every real total `g`. -/
theorem two_mul_partitionFloor_half_sub (g : ℝ) :
    2 * partitionFloor (g / 2) - partitionFloor g =
      2 * min (Int.fract (g / 2)) (1 - Int.fract (g / 2)) ^ 2 := by
  have h := partitionFloor_gap (g / 2) (g / 2)
  rw [add_halves] at h
  split_ifs at h with hf
  · rw [min_eq_left (by linarith)]
    linear_combination h
  · rw [min_eq_right (by linarith)]
    linear_combination h

/-- Pairing never lowers the partition floor. No sign hypothesis on `g` is needed. -/
theorem partitionFloor_le_two_mul_half (g : ℝ) :
    partitionFloor g ≤ 2 * partitionFloor (g / 2) := by
  rw [← sub_nonneg, two_mul_partitionFloor_half_sub]
  positivity

/-- The two floors agree exactly when the total transmission is an even integer. -/
theorem partitionFloor_eq_two_mul_half_iff (g : ℝ) :
    partitionFloor g = 2 * partitionFloor (g / 2) ↔ ∃ n : ℤ, g = 2 * n := by
  have hlt := Int.fract_lt_one (g / 2)
  have h0 := Int.fract_nonneg (g / 2)
  have hmin : min (Int.fract (g / 2)) (1 - Int.fract (g / 2)) = 0 ↔ Int.fract (g / 2) = 0 := by
    constructor
    · intro h
      rcases min_choice (Int.fract (g / 2)) (1 - Int.fract (g / 2)) with h' | h' <;> linarith
    · intro h
      simp [h]
  rw [eq_comm, ← sub_eq_zero, two_mul_partitionFloor_half_sub, mul_eq_zero,
    or_iff_right two_ne_zero, sq_eq_zero_iff, hmin, Int.fract_eq_zero_iff, Set.mem_range]
  refine exists_congr fun n ↦ ?_
  constructor <;> intro h <;> linarith

/-- Pairing raises the floor strictly when the total transmission is not an even integer. -/
theorem partitionFloor_lt_two_mul_half {g : ℝ} (hg : ∀ n : ℤ, g ≠ 2 * n) :
    partitionFloor g < 2 * partitionFloor (g / 2) :=
  lt_of_le_of_ne (partitionFloor_le_two_mul_half g) fun h ↦
    let ⟨n, hn⟩ := (partitionFloor_eq_two_mul_half_iff g).mp h
    hg n hn

/-! ### Attainment of the paired floor -/

/-- Every total `g` between `0` and `2 N` is attained at the paired floor by a paired list of
`2 N` transmissions in the unit interval. -/
theorem partitionNoise_paired_lower_attained (N : ℕ) (g : ℝ)
    (hg : g ∈ Set.Icc (0 : ℝ) (2 * N)) :
    ∃ T : Fin (2 * N) → ℝ, TransmissionPaired T ∧ (∀ i, T i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, T i = g ∧ partitionNoise T = 2 * partitionFloor (g / 2) := by
  obtain ⟨U, hU, hs, hn⟩ := partitionNoise_lower_attained N (g / 2)
    ⟨by linarith [hg.1], by linarith [hg.2]⟩
  let e : Fin (2 * N) ≃ Fin N ⊕ Fin N := (finCongr (two_mul N)).trans finSumFinEquiv.symm
  refine ⟨fun i ↦ Sum.elim U U (e i), ⟨N, U, e, fun _ ↦ rfl⟩, fun i ↦ ?_, ?_, ?_⟩
  · change Sum.elim U U (e i) ∈ _
    rcases e i with a | a <;> exact hU a
  · rw [e.sum_comp (Sum.elim U U), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hs]
    ring
  · rw [partitionNoise, e.sum_comp (fun s ↦ Sum.elim U U s * (1 - Sum.elim U U s)),
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← hn, partitionNoise]
    ring

/-- The paired floor is the least partition sum of a paired list of `2 N` transmissions in the
unit interval with total `g`, for every `g` between `0` and `2 N`. -/
theorem isLeast_partitionNoise_paired (N : ℕ) (g : ℝ) (hg : g ∈ Set.Icc (0 : ℝ) (2 * N)) :
    IsLeast {x | ∃ T : Fin (2 * N) → ℝ, TransmissionPaired T ∧
      (∀ i, T i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, T i = g ∧ partitionNoise T = x}
      (2 * partitionFloor (g / 2)) := by
  refine ⟨partitionNoise_paired_lower_attained N g hg, ?_⟩
  rintro _ ⟨T, hp, hT, rfl, rfl⟩
  exact partitionNoise_paired_lower hp hT

/-! ### Pairing from a reflection block -/

section Blocks

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A paired list has an even number of entries. -/
theorem TransmissionPaired.even_card {T : n → ℝ} (h : TransmissionPaired T) :
    Even (Fintype.card n) := by
  obtain ⟨k, -, e, -⟩ := h
  exact ⟨k, by simp [Fintype.card_congr e]⟩

private theorem finrank_eigenspace_mul_le (A : Matrix m n ℂ) (B : Matrix n m ℂ) {x : ℂ}
    (hx : x ≠ 0) : finrank ℂ (End.eigenspace (mulVecLin (B * A)) x) ≤
      finrank ℂ (End.eigenspace (mulVecLin (A * B)) x) := by
  have hmem (v : n → ℂ) (hv : v ∈ End.eigenspace (mulVecLin (B * A)) x) :
      B *ᵥ (A *ᵥ v) = x • v := by
    rw [mulVec_mulVec]
    exact End.mem_eigenspace_iff.mp hv
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (mulVecLin A).restrict (p := End.eigenspace (mulVecLin (B * A)) x)
      (q := End.eigenspace (mulVecLin (A * B)) x) fun v hv ↦ ?_) ?_
  · rw [End.mem_eigenspace_iff, mulVecLin_apply, mulVecLin_apply, ← mulVec_mulVec, hmem v hv,
      mulVec_smul]
  · intro v w h
    have h' : A *ᵥ (v : n → ℂ) = A *ᵥ (w : n → ℂ) := congrArg Subtype.val h
    have h2 : x • (v : n → ℂ) = x • (w : n → ℂ) := by rw [← hmem v v.2, ← hmem w w.2, h']
    exact Subtype.ext (smul_right_injective _ hx h2)

/-- The two Gram matrices of a rectangular matrix have the same multiplicity at every nonzero
number. -/
theorem finrank_eigenspace_gram_comm (t : Matrix m n ℂ) {x : ℂ} (hx : x ≠ 0) :
    finrank ℂ (End.eigenspace (mulVecLin (tᴴ * t)) x) =
      finrank ℂ (End.eigenspace (mulVecLin (t * tᴴ)) x) :=
  le_antisymm (finrank_eigenspace_mul_le t tᴴ hx) (finrank_eigenspace_mul_le tᴴ t hx)

variable [DecidableEq n]

/-- If the Gram matrix of `t` is the complement of the Gram matrix of an antisymmetric matrix,
its eigenvalues different from one have even multiplicity. The size may be odd. -/
theorem even_finrank_gram_of_antisymm {t : Matrix m n ℂ} {A : Matrix n n ℂ} (hA : Aᵀ = -A)
    (ht : tᴴ * t = 1 - Aᴴ * A) {x : ℂ} (hx : x ≠ 1) :
    Even (finrank ℂ (End.eigenspace (mulVecLin (tᴴ * t)) x)) := by
  have heig : End.eigenspace (mulVecLin (tᴴ * t)) x =
      End.eigenspace (mulVecLin (Aᴴ * A)) (1 - x) := by
    ext v
    rw [End.mem_eigenspace_iff, End.mem_eigenspace_iff, mulVecLin_apply, mulVecLin_apply, ht,
      sub_mulVec, one_mulVec, sub_smul, one_smul, sub_eq_iff_eq_add, eq_sub_iff_add_eq, eq_comm,
      add_comm]
  rw [heig]
  exact even_finrank_eigenspace_antisymm hA (sub_ne_zero.mpr hx.symm)

/-- If the Gram matrix of `t` is the complement of the Gram matrix of an antisymmetric matrix,
its eigenvalue list is paired exactly when its size is even. -/
theorem transmissionPaired_gram_iff {t : Matrix m n ℂ} {A : Matrix n n ℂ} (hA : Aᵀ = -A)
    (ht : tᴴ * t = 1 - Aᴴ * A) :
    TransmissionPaired (isHermitian_conjTranspose_mul_self t).eigenvalues ↔
      Even (Fintype.card n) := by
  refine ⟨TransmissionPaired.even_card, fun hn ↦ ?_⟩
  refine (transmissionPaired_iff_even_card _).mpr fun x ↦ ?_
  have h (y : ℝ) (hy : y ≠ 1) :
      Even #{i | (isHermitian_conjTranspose_mul_self t).eigenvalues i = y} := by
    rw [card_eigenvalues_eq_finrank]
    exact even_finrank_gram_of_antisymm hA ht (by exact_mod_cast hy)
  by_cases hx : x = 1
  · rw [hx]
    exact even_card_fiber_of_others _ 1 hn h
  · exact h x hx

end Blocks

section Reflection

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The transmitted and reflected Gram matrices sum to the identity on the incoming left lead.
This is `rightLead_flux_identity` with the two leads exchanged. -/
theorem leftLead_flux_identity {S : Matrix (L ⊕ R) (L ⊕ R) ℂ} (hS : Sᴴ * S = 1) :
    S.toBlocks₂₁ᴴ * S.toBlocks₂₁ + S.toBlocks₁₁ᴴ * S.toBlocks₁₁ = 1 := by
  let S' : Matrix (R ⊕ L) (R ⊕ L) ℂ := S.submatrix (Equiv.sumComm R L) (Equiv.sumComm R L)
  have hS' : S'ᴴ * S' = 1 := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, hS, submatrix_one_equiv]
  have h1 : S'.toBlocks₁₂ = S.toBlocks₂₁ := by ext i j; rfl
  have h2 : S'.toBlocks₂₂ = S.toBlocks₁₁ := by ext i j; rfl
  have h := rightLead_flux_identity S' hS'
  rwa [h1, h2] at h

private theorem gram_unitary_mul {V r : Matrix R R ℂ} (hV : V ∈ unitaryGroup R ℂ) :
    (V * r)ᴴ * (V * r) = rᴴ * r := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, ← star_eq_conjTranspose V,
    mem_unitaryGroup_iff'.mp hV, Matrix.one_mul]

/-- Pairing of right-to-left transmission from the right reflection block. If that block is
antisymmetric after some unitary is applied on the outgoing side, the transmission eigenvalues
are paired exactly when the right lead has an even number of channels. This contains
`transmissionPaired_of_reflection_antisymm`, where the unitary also has `VR * conj VR = -1`. -/
theorem transmissionPaired_rightToLeft_iff_of_right {S : Matrix (L ⊕ R) (L ⊕ R) ℂ}
    (hS : Sᴴ * S = 1) {V : Matrix R R ℂ} (hV : V ∈ unitaryGroup R ℂ)
    (hr : (V * S.toBlocks₂₂)ᵀ = -(V * S.toBlocks₂₂)) :
    TransmissionPaired (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues ↔
      Even (Fintype.card R) := by
  refine transmissionPaired_gram_iff hr ?_
  rw [gram_unitary_mul hV, ← rightLead_flux_identity S hS, add_sub_cancel_right]

/-- Pairing of left-to-right transmission from the left reflection block. If that block is
antisymmetric after some unitary is applied on the outgoing side, the transmission eigenvalues
are paired exactly when the left lead has an even number of channels. -/
theorem transmissionPaired_leftToRight_iff_of_left {S : Matrix (L ⊕ R) (L ⊕ R) ℂ}
    (hS : Sᴴ * S = 1) {V : Matrix L L ℂ} (hV : V ∈ unitaryGroup L ℂ)
    (hr : (V * S.toBlocks₁₁)ᵀ = -(V * S.toBlocks₁₁)) :
    TransmissionPaired (isHermitian_conjTranspose_mul_self S.toBlocks₂₁).eigenvalues ↔
      Even (Fintype.card L) := by
  refine transmissionPaired_gram_iff hr ?_
  rw [gram_unitary_mul hV, ← leftLead_flux_identity hS, add_sub_cancel_right]

/-- The two Gram matrices of a rectangular matrix have the same number of eigenvalues equal to any
nonzero real number. -/
theorem card_eigenvalues_gram_comm (t : Matrix L R ℂ) {x : ℝ} (hx : x ≠ 0) :
    #{i | (isHermitian_conjTranspose_mul_self t).eigenvalues i = x} =
      #{i | (isHermitian_conjTranspose_mul_self tᴴ).eigenvalues i = x} := by
  rw [card_eigenvalues_eq_finrank, card_eigenvalues_eq_finrank,
    finrank_eigenspace_gram_comm _ (Complex.ofReal_ne_zero.mpr hx), conjTranspose_conjTranspose]

private theorem exists_antisymm_flux {S : Matrix (L ⊕ R) (L ⊕ R) ℂ}
    (hS : Sᴴ * S = 1) {V : Matrix L L ℂ} (hV : V ∈ unitaryGroup L ℂ)
    (hr : (V * S.toBlocks₁₁)ᵀ = -(V * S.toBlocks₁₁)) :
    ∃ A : Matrix L L ℂ, Aᵀ = -A ∧ (S.toBlocks₁₂ᴴ)ᴴ * S.toBlocks₁₂ᴴ = 1 - Aᴴ * A := by
  refine ⟨Vᵀ * S.toBlocks₁₁ᴴ, ?_⟩
  have hVt : (V * S.toBlocks₁₁)ᴴ * V = S.toBlocks₁₁ᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← star_eq_conjTranspose V,
      mem_unitaryGroup_iff'.mp hV, Matrix.mul_one]
  have hA : (Vᵀ * S.toBlocks₁₁ᴴ)ᵀ = -(Vᵀ * S.toBlocks₁₁ᴴ) := by
    have h : (V * S.toBlocks₁₁)ᴴᵀ = -(V * S.toBlocks₁₁)ᴴ := by
      rw [show (V * S.toBlocks₁₁)ᴴᵀ = (V * S.toBlocks₁₁)ᵀᴴ from rfl, hr, conjTranspose_neg]
    rw [← hVt, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
  have hVT : Vᵀ ∈ unitaryGroup L ℂ := transpose_mem_unitaryGroup_iff.mpr hV
  have hflux : (S.toBlocks₁₂ᴴ)ᴴ * S.toBlocks₁₂ᴴ =
      1 - (Vᵀ * S.toBlocks₁₁ᴴ)ᴴ * (Vᵀ * S.toBlocks₁₁ᴴ) := by
    have hS' : Sᴴᴴ * Sᴴ = 1 := by
      rw [conjTranspose_conjTranspose]
      exact mul_eq_one_comm.mp hS
    have h1 : Sᴴ.toBlocks₂₁ = S.toBlocks₁₂ᴴ := by ext i j; rfl
    have h2 : Sᴴ.toBlocks₁₁ = S.toBlocks₁₁ᴴ := by ext i j; rfl
    have h := leftLead_flux_identity hS'
    rw [h1, h2] at h
    rw [gram_unitary_mul hVT]
    exact eq_sub_of_add_eq h
  exact ⟨hA, hflux⟩

/-- Pairing of right-to-left transmission from the left reflection block. If that block is
antisymmetric after some unitary is applied on the outgoing side, the right-to-left transmission
eigenvalues are paired exactly when both leads have an even number of channels. No symmetry of
the right lead is assumed. -/
theorem transmissionPaired_rightToLeft_iff_of_left {S : Matrix (L ⊕ R) (L ⊕ R) ℂ}
    (hS : Sᴴ * S = 1) {V : Matrix L L ℂ} (hV : V ∈ unitaryGroup L ℂ)
    (hr : (V * S.toBlocks₁₁)ᵀ = -(V * S.toBlocks₁₁)) :
    TransmissionPaired (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues ↔
      Even (Fintype.card L) ∧ Even (Fintype.card R) := by
  obtain ⟨A, hA, hflux⟩ := exists_antisymm_flux hS hV hr
  have hL := transmissionPaired_gram_iff hA hflux
  have hcomm (x : ℝ) (hx : x ≠ 0) := card_eigenvalues_gram_comm S.toBlocks₁₂ hx
  constructor
  · intro h
    refine ⟨hL.mp ((transmissionPaired_iff_even_card _).mpr fun x ↦ ?_), h.even_card⟩
    by_cases hx : x = 0
    · rw [hx, card_eigenvalues_eq_finrank]
      exact even_finrank_gram_of_antisymm hA hflux (by simp)
    · rw [← hcomm x hx]
      exact (transmissionPaired_iff_even_card _).mp h x
  · rintro ⟨hcL, hcR⟩
    have h (x : ℝ) (hx : x ≠ 0) :
        Even #{i | (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues i = x} := by
      rw [hcomm x hx]
      exact (transmissionPaired_iff_even_card _).mp (hL.mpr hcL) x
    refine (transmissionPaired_iff_even_card _).mpr fun x ↦ ?_
    by_cases hx : x = 0
    · rw [hx]
      exact even_card_fiber_of_others _ 0 hcR h
    · exact h x hx

private theorem sum_eq_of_fibers {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ι → ℝ} {U : κ → ℝ}
    (h : ∀ x ≠ 0, #{i | T i = x} = #{j | U j = x}) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (T i) = ∑ j, f (U j) := by
  classical
  let s := univ.image T ∪ univ.image U
  have hT : ∑ i, f (T i) = ∑ x ∈ s, #{i | T i = x} • f x := by
    rw [← sum_fiberwise_of_maps_to (t := s) (g := T)
      fun i _ ↦ mem_union_left _ (mem_image_of_mem T (mem_univ i))]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_const]
    exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
  have hU : ∑ j, f (U j) = ∑ x ∈ s, #{j | U j = x} • f x := by
    rw [← sum_fiberwise_of_maps_to (t := s) (g := U)
      fun j _ ↦ mem_union_right _ (mem_image_of_mem U (mem_univ j))]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_const]
    exact sum_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2]
  rw [hT, hU]
  refine sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hf, smul_zero, smul_zero]
  · rw [h x hx]

/-- The paired floor only needs a paired list with the same nonzero values. Zero entries may occur
any number of times, so the list `T` itself need not be paired and its length may be odd. -/
theorem partitionNoise_lower_of_paired_nonzero {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ι → ℝ}
    {U : κ → ℝ} (hU : TransmissionPaired U) (h : ∀ x ≠ 0, #{i | T i = x} = #{j | U j = x})
    (hT : ∀ i, T i ∈ Set.Icc (0 : ℝ) 1) :
    2 * partitionFloor ((∑ i, T i) / 2) ≤ partitionNoise T ∧
      (partitionNoise T = 2 * partitionFloor ((∑ i, T i) / 2) ↔
        {i | T i ∈ Set.Ioo (0 : ℝ) 1}.ncard ≤ 2) := by
  classical
  have hU1 (j : κ) : U j ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hj : U j = 0
    · simp [hj]
    · have hp : 0 < #{i | T i = U j} := by
        rw [h _ hj]
        exact card_pos.mpr ⟨j, by simp⟩
      obtain ⟨i, hi⟩ := card_pos.mp hp
      exact (mem_filter.mp hi).2 ▸ hT i
  have hs : ∑ i, T i = ∑ j, U j := sum_eq_of_fibers h (fun x ↦ x) rfl
  have hn : partitionNoise T = partitionNoise U :=
    sum_eq_of_fibers h (fun x ↦ x * (1 - x)) (by simp)
  have hc : {i | T i ∈ Set.Ioo (0 : ℝ) 1}.ncard = {j | U j ∈ Set.Ioo (0 : ℝ) 1}.ncard := by
    have h1 := sum_eq_of_fibers h (fun x ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then 1 else 0) (by simp)
    rw [sum_boole, sum_boole] at h1
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
      Set.toFinset_ofPred]
    exact_mod_cast h1
  rw [hs, hn, hc]
  exact ⟨partitionNoise_paired_lower hU hU1, partitionNoise_paired_lower_eq_iff hU hU1⟩

end Reflection

/-! ### Time reversal on the left lead only -/

section LeftLead

variable {D L R : Type*} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
  [Fintype R] [DecidableEq R]

/-- Time reversal data that constrain the right lead only through its width matrix. The device
antiunitary `VD` commutes with the Hamiltonian, with the left coupling and with `WR * WRᴴ`. The
channel antiunitary `VL` of the left lead squares to minus one. No antiunitary on the right lead
is given, and the square on the device is not assumed. -/
structure LeftLeadTimeReversal (H : Matrix D D ℂ) (WL : Matrix D L ℂ) (WR : Matrix D R ℂ)
    (VD : Matrix D D ℂ) (VL : Matrix L L ℂ) : Prop where
  device_unitary : VD ∈ unitaryGroup D ℂ
  left_unitary : VL ∈ unitaryGroup L ℂ
  left_sq : VL * VL.map star = -1
  comm_hamiltonian : VD * H.map star = H * VD
  comm_left : VD * WL.map star = WL * VL
  comm_right_width : VD * (WR * WRᴴ).map star = WR * WRᴴ * VD

private theorem coupling_transpose_left {c : Type*} [Fintype c] [DecidableEq c]
    {V : Matrix D D ℂ} (hV : V ∈ unitaryGroup D ℂ)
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

private theorem width_transpose {c : Type*} [Fintype c] [DecidableEq c]
    {V : Matrix D D ℂ} (hV : V ∈ unitaryGroup D ℂ)
    {U : Matrix c c ℂ} (hU : U ∈ unitaryGroup c ℂ) {W : Matrix D c ℂ}
    (hW : V * W.map star = W * U) : V * (W * Wᴴ)ᵀ = W * Wᴴ * V := by
  rw [transpose_mul, show Wᴴᵀ = W.map star from rfl, ← Matrix.mul_assoc, hW, Matrix.mul_assoc,
    coupling_transpose_left hV hU hW, Matrix.mul_assoc]

omit [Fintype D] [DecidableEq D] in
private theorem map_star_eq_transpose {M : Matrix D D ℂ} (hM : M.IsHermitian) :
    M.map star = Mᵀ := by
  conv_rhs => rw [← hM.eq]
  rfl

/-- Time reversal data on both leads give the data that use the left lead only. -/
theorem LeadTimeReversal.toLeft {H : Matrix D D ℂ} {WL : Matrix D L ℂ} {WR : Matrix D R ℂ}
    {VD : Matrix D D ℂ} {VL : Matrix L L ℂ} {VR : Matrix R R ℂ}
    (h : LeadTimeReversal H WL WR VD VL VR) : LeftLeadTimeReversal H WL WR VD VL where
  device_unitary := h.device_unitary
  left_unitary := h.left_unitary
  left_sq := h.left_sq
  comm_hamiltonian := h.comm_hamiltonian
  comm_left := h.comm_left
  comm_right_width := by
    rw [map_star_eq_transpose (isHermitian_mul_conjTranspose_self WR)]
    exact width_transpose h.device_unitary h.right_unitary h.comm_right

private theorem antisymm_of_intertwine {U S : Matrix L L ℂ} (hU : U ∈ unitaryGroup L ℂ)
    (hUU : U * U.map star = -1) (hS : U * Sᵀ = S * U) :
    (U.map star * S)ᵀ = -(U.map star * S) := by
  have h1 : U.map star = -Uᴴ := by
    rw [show U.map star = Uᵀᴴ from rfl, transpose_eq_neg_of_mul_conj hU hUU, conjTranspose_neg]
  have hU1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hU2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have h3 : Sᵀ * Uᴴ = Uᴴ * S := by
    calc Sᵀ * Uᴴ = Uᴴ * (U * Sᵀ) * Uᴴ := by rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
      _ = Uᴴ * S := by rw [hS, Matrix.mul_assoc, Matrix.mul_assoc, hU2, Matrix.mul_one]
  rw [transpose_mul, show (U.map star)ᵀ = Uᴴ from rfl, h3, h1, Matrix.neg_mul, neg_neg]

variable {H : Matrix D D ℂ} {WL : Matrix D L ℂ} {WR : Matrix D R ℂ} {VD : Matrix D D ℂ}
  {VL : Matrix L L ℂ}

/-- The left reflection block is antisymmetric after the conjugate channel unitary of the left
lead is applied. Only the width matrix of the right lead enters the hypotheses. -/
theorem LeftLeadTimeReversal.reflection_antisymm (h : LeftLeadTimeReversal H WL WR VD VL)
    (hH : H.IsHermitian) (E η : ℝ) :
    let S := leadScattering H (fromCols WL WR) E η
    (VL.map star * S.toBlocks₁₁)ᵀ = -(VL.map star * S.toBlocks₁₁) := by
  intro S
  refine antisymm_of_intertwine h.left_unitary h.left_sq ?_
  set A := leadRetardedArg H (fromCols WL WR) E η with hAdef
  set G := leadRetardedGreen H (fromCols WL WR) E η with hGdef
  have hVV : VDᴴ * VD = 1 := mem_unitaryGroup_iff'.mp h.device_unitary
  have hVV' : VD * VDᴴ = 1 := mem_unitaryGroup_iff.mp h.device_unitary
  have hWL := width_transpose h.device_unitary h.left_unitary h.comm_left
  have hWR := h.comm_right_width
  rw [map_star_eq_transpose (isHermitian_mul_conjTranspose_self WR)] at hWR
  have hHt := h.comm_hamiltonian
  rw [map_star_eq_transpose hH] at hHt
  have hA : VD * Aᵀ = A * VD := by
    simp only [hAdef, leadRetardedArg, retardedArg,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, transpose_add,
      transpose_sub, transpose_smul, transpose_one, Matrix.mul_add, Matrix.mul_sub,
      Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, hWL, hWR, hHt]
  have hA' : Aᵀ = VDᴴ * (A * VD) := by rw [← hA, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have hG : VD * Gᵀ = G * VD := by
    rw [hGdef, leadRetardedGreen, ← hAdef, transpose_nonsing_inv, hA', Matrix.mul_inv_rev,
      Matrix.mul_inv_rev, inv_eq_left_inv hVV, inv_eq_left_inv hVV', ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hVV', Matrix.one_mul]
  have hS : S.toBlocks₁₁ = 1 - Complex.I • (WLᴴ * (G * WL)) := by
    ext i j
    simp [S, leadScattering, ← hGdef, toBlocks₁₁, Matrix.mul_apply, Matrix.one_apply]
  have hc := coupling_transpose_left h.device_unitary h.left_unitary h.comm_left
  have key : VL * (WLᴴ * (G * WL))ᵀ = WLᴴ * (G * WL) * VL := by
    rw [transpose_mul, transpose_mul, show WLᴴᵀ = WL.map star from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hc, Matrix.mul_assoc WLᴴ, hG, Matrix.mul_assoc, Matrix.mul_assoc,
      h.comm_left]
    simp only [Matrix.mul_assoc]
  simp only [hS, transpose_sub, transpose_one, transpose_smul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, key]

private theorem map_star_mem_unitaryGroup (hV : VL ∈ unitaryGroup L ℂ) :
    VL.map star ∈ unitaryGroup L ℂ := by
  have h : VL.map star = (star VL)ᵀ := by
    ext i j
    simp [star_eq_conjTranspose]
  rw [h]
  exact transpose_mem_unitaryGroup_iff.mpr (Unitary.star_mem hV)

/-- Left-to-right transmission is paired at a nonsingular energy when time reversal squares to
minus one on the left lead. The right lead may have any number of channels. -/
theorem LeftLeadTimeReversal.transmissionPaired_leftToRight
    (h : LeftLeadTimeReversal H WL WR VD VL) (hH : H.IsHermitian) (E : ℝ)
    (hinv : IsUnit (leadRetardedArg H (fromCols WL WR) E 0).det) :
    let S := leadScattering H (fromCols WL WR) E 0
    TransmissionPaired (isHermitian_conjTranspose_mul_self S.toBlocks₂₁).eigenvalues :=
  (transmissionPaired_leftToRight_iff_of_left
    (mem_unitaryGroup_iff'.mp (leadScattering_unitary H hH _ E hinv))
    (map_star_mem_unitaryGroup h.left_unitary) (h.reflection_antisymm hH E 0)).mpr
      (even_card_of_mul_conj_eq_neg VL one_pos (by simpa using h.left_sq))

/-- Right-to-left transmission is paired at a nonsingular energy, under time reversal of square
minus one on the left lead, exactly when the right lead has an even number of channels. -/
theorem LeftLeadTimeReversal.transmissionPaired_rightToLeft_iff
    (h : LeftLeadTimeReversal H WL WR VD VL) (hH : H.IsHermitian) (E : ℝ)
    (hinv : IsUnit (leadRetardedArg H (fromCols WL WR) E 0).det) :
    let S := leadScattering H (fromCols WL WR) E 0
    TransmissionPaired (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues ↔
      Even (Fintype.card R) :=
  (transmissionPaired_rightToLeft_iff_of_left
    (mem_unitaryGroup_iff'.mp (leadScattering_unitary H hH _ E hinv))
    (map_star_mem_unitaryGroup h.left_unitary) (h.reflection_antisymm hH E 0)).trans
      (and_iff_right (even_card_of_mul_conj_eq_neg VL one_pos (by simpa using h.left_sq)))

/-- The paired noise floor under time reversal on the left lead, for any number `n` of right
channels. This has the conclusion of `finiteLead_partitionNoise_paired_lower` without an
antiunitary on the right lead. For odd `n` the right-to-left transmissions are not paired
(`LeftLeadTimeReversal.transmissionPaired_rightToLeft_iff`), but their nonzero values are, and a
zero transmission does not change the floor. The physical reading has the same assumptions. -/
theorem finiteLead_partitionNoise_paired_lower_of_left {n : ℕ} {WR : Matrix D (Fin n) ℂ}
    (h : LeftLeadTimeReversal H WL WR VD VL) (hH : H.IsHermitian) (E : ℝ)
    (hinv : IsUnit (leadRetardedArg H (fromCols WL WR) E 0).det) :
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
  have hg : ∑ i, T i = g := by
    simpa only [channelConductance, one_mul] using
      finiteLead_channelConductance_eq_transmission H WL WR E 0 1
  obtain ⟨A, hA, hflux⟩ := exists_antisymm_flux hS (map_star_mem_unitaryGroup h.left_unitary)
    (h.reflection_antisymm hH E 0)
  have hp := (transmissionPaired_gram_iff hA hflux).mpr
    (even_card_of_mul_conj_eq_neg VL one_pos (by simpa using h.left_sq))
  rw [← hg]
  exact partitionNoise_lower_of_paired_nonzero hp
    (fun x hx ↦ card_eigenvalues_gram_comm S.toBlocks₁₂ hx) ht

/-- With at most two channels in the left lead the paired floor is attained, for any number `n` of
right channels: at most two transmissions are nonzero, and they are equal. -/
theorem finiteLead_partitionNoise_eq_of_left_card_le_two {n : ℕ} {WR : Matrix D (Fin n) ℂ}
    (h : LeftLeadTimeReversal H WL WR VD VL) (hH : H.IsHermitian) (E : ℝ)
    (hinv : IsUnit (leadRetardedArg H (fromCols WL WR) E 0).det) (hL : Fintype.card L ≤ 2) :
    let W := fromCols WL WR
    let S := leadScattering H W E 0
    let g := transmissionReal (WL * WLᴴ) (WR * WRᴴ) (leadRetardedGreen H W E 0)
    partitionNoise (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues =
      2 * partitionFloor (g / 2) := by
  intro W S g
  refine (finiteLead_partitionNoise_paired_lower_of_left h hH E hinv).2.mpr ?_
  have h1 := sum_eq_of_fibers (fun x hx ↦ card_eigenvalues_gram_comm S.toBlocks₁₂ (x := x) hx)
    (fun x ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then 1 else 0) (by simp)
  rw [sum_boole, sum_boole] at h1
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have h2 : #{i | (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues i ∈
      Set.Ioo (0 : ℝ) 1} =
      #{i | (isHermitian_conjTranspose_mul_self S.toBlocks₁₂ᴴ).eigenvalues i ∈
      Set.Ioo (0 : ℝ) 1} := by exact_mod_cast h1
  exact h2.trans_le ((card_le_univ _).trans hL)

end LeftLead

/-! ### Concrete instances -/

/-- At total transmission one the paired floor is strictly above the unpaired floor. -/
example : partitionFloor 1 < 2 * partitionFloor (1 / 2) :=
  partitionFloor_lt_two_mul_half fun n h ↦ by
    have : (1 : ℤ) = 2 * n := by exact_mod_cast h
    omega

/-- The left-lead hypotheses hold for a spin-degenerate level with two spinful leads, which has
partly open channels by `finiteLead_kramers_witness`. -/
theorem leftLeadTimeReversal_witness :
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let S := leadScattering I₂ (fromCols I₂ I₂) 0 0
    LeftLeadTimeReversal I₂ I₂ I₂ J J ∧ IsUnit (leadRetardedArg I₂ (fromCols I₂ I₂) 0 0).det ∧
      ∀ i, (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues i = 1 / 2 :=
  ⟨finiteLead_kramers_witness.1.toLeft, finiteLead_kramers_witness.2.1,
    finiteLead_kramers_witness.2.2.1⟩

/-- The left-lead hypotheses are strictly weaker, and the parity condition on the right lead is
needed. Add one decoupled channel to the right lead of the spin-degenerate level. The left-lead
data survive, no antiunitary of square minus one exists on the three right channels,
left-to-right transmission is still paired, and right-to-left transmission is not. -/
theorem leftLeadTimeReversal_odd_right :
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let WR : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0]
    let S := leadScattering I₂ (fromCols I₂ WR) 0 0
    LeftLeadTimeReversal I₂ I₂ WR J J ∧ (∀ VR, ¬ LeadTimeReversal I₂ I₂ WR J J VR) ∧
      IsUnit (leadRetardedArg I₂ (fromCols I₂ WR) 0 0).det ∧
      TransmissionPaired (isHermitian_conjTranspose_mul_self S.toBlocks₂₁).eigenvalues ∧
      ¬ TransmissionPaired (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues := by
  intro J I₂ WR S
  obtain ⟨hw, hdet, -⟩ := leftLeadTimeReversal_witness
  have hWR : WR * WRᴴ = I₂ * I₂ᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [WR, I₂, Matrix.mul_apply, Fin.sum_univ_three]
  have h : LeftLeadTimeReversal I₂ I₂ WR J J :=
    { hw with comm_right_width := by rw [hWR]; exact hw.comm_right_width }
  have hinv : IsUnit (leadRetardedArg I₂ (fromCols I₂ WR) 0 0).det := by
    have he : leadRetardedArg I₂ (fromCols I₂ WR) 0 0 =
        leadRetardedArg I₂ (fromCols I₂ I₂) 0 0 := by
      simp only [leadRetardedArg, conjTranspose_fromCols_eq_fromRows_conjTranspose,
        fromCols_mul_fromRows, hWR]
    rw [he]
    exact hdet
  have h3 : ¬ Even (Fintype.card (Fin 3)) := by decide
  refine ⟨h, fun VR hVR ↦ h3 ?_, hinv, h.transmissionPaired_leftToRight isHermitian_one 0 hinv,
    fun hp ↦ h3 ((h.transmissionPaired_rightToLeft_iff isHermitian_one 0 hinv).mp hp)⟩
  exact even_card_of_mul_conj_eq_neg VR one_pos (by simpa using hVR.right_sq)

/-- **The paired floor is attained with three right channels.** In the example of
`leftLeadTimeReversal_odd_right` the right-to-left transmissions are not paired, the total
transmission is one, and the paired floor is exactly `1/2`. The partition sum equals it, while the
floor without pairing is zero. -/
theorem partitionNoise_odd_right_eq_half :
    let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let WR : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0]
    let W := fromCols I₂ WR
    let T := (isHermitian_conjTranspose_mul_self
      (leadScattering I₂ W 0 0).toBlocks₁₂).eigenvalues
    let g := transmissionReal (I₂ * I₂ᴴ) (WR * WRᴴ) (leadRetardedGreen I₂ W 0 0)
    g = 1 ∧ 2 * partitionFloor (g / 2) = 1 / 2 ∧ partitionNoise T = 1 / 2 ∧
      partitionFloor g = 0 := by
  intro I₂ WR W T g
  have hWR : WR * WRᴴ = I₂ * I₂ᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [WR, I₂, Matrix.mul_apply, Fin.sum_univ_three]
  have hG : leadRetardedGreen I₂ W 0 0 = leadRetardedGreen I₂ (fromCols I₂ I₂) 0 0 := by
    simp only [W, leadRetardedGreen, leadRetardedArg,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, hWR]
  have hg : g = 1 := by
    simp only [g, hWR, hG]
    exact finiteLead_kramers_witness.2.2.2.1
  have hf : 2 * partitionFloor (g / 2) = 1 / 2 := by
    rw [hg]
    have h := two_mul_partitionFloor_half_sub 1
    have h0 : partitionFloor 1 = 0 := by simp [partitionFloor]
    rw [h0, sub_zero, Int.fract_eq_self.mpr (by norm_num)] at h
    rw [h]
    norm_num
  refine ⟨hg, hf, ?_, by simp [hg, partitionFloor]⟩
  rw [← hf]
  exact finiteLead_partitionNoise_eq_of_left_card_le_two leftLeadTimeReversal_odd_right.1
    isHermitian_one 0 leftLeadTimeReversal_odd_right.2.2.1 (by simp)

end SKEFTHawking.NEGF
