/-
# Even unimodular lattice theories, their ranks, and the framing phase

What positive-definite even unimodular lattices do and do not say about the divisibility of the
chiral central charge, and the same question for free Majorana–Weyl fermions.

## What is proved

1. **Ranks.** A positive-definite even unimodular form of rank `d` exists iff `8 ∣ d`
   (`evenUnimodular_posDef_rank_iff`). Necessity is the project's `eight_dvd_rank`; existence is the
   block sum of `N` copies of `E₈` (`e8Sum`, `e8Sum_evenUnimodular_posDef`). This classification is
   classical (Serre, *A Course in Arithmetic*, Ch. V) and is not new in Lean either: the Tau Ceti
   library (`TauCeti/LinearAlgebra/IntegralLattice/PosDef/EvenUnimodular.lean`, October 2026) proves
   that positive-definite even unimodular integral lattices exist exactly at ranks `8k`, with `k`
   copies of `E₈` as witnesses, and `8 ∣ σ` via Milgram's theorem. Tau Ceti is not a dependency of
   this repository. The result is restated here on this project's matrix carrier, with an
   independent proof of the block-sum step, and is not claimed as a contribution. The items below
   are what this module adds.
2. **Theta behaviour.** The theta function of `E₈^N` is invariant under `τ ↦ τ + 1` and transforms
   under `τ ↦ -1/τ` with weight `4N` (`e8Sum_theta_modular`).
3. **The phase, derived from Mathlib's Dedekind eta.** `η(τ + 1) = e^{2πi/24} η(τ)`
   (`eta_add_one`), so the character `Θ_A / η^d` of a rank-`d` even lattice picks up the phase
   `e^{-2πi d/24}` under `τ ↦ τ + 1` (`latticeCharacter_add_one`). For a positive-definite even form
   it is `T`-invariant iff `24 ∣ d` (`latticeCharacter_T_invariant_iff`); on admissible ranks `d = 8N` that is `3 ∣ N`, and the phase
   is always a cube root of unity there. Using Mathlib's `S` transformation of `η`, the character
   of every positive-definite even unimodular form is exactly `S`-invariant (`latticeCharacter_S`).
   The phase is derived from the eta function, not only entered through
   `framing_anomaly_constraint`.
4. **The no-go for the lattice class.** `E₈` (rank 8, one generation) has a `T`-invariant,
   `S`-covariant theta function and an `S`-invariant character that is *not* `T`-invariant
   (`lattice_modularity_does_not_force_24`). So within this class, invariance of the theta function
   and the `S` transform do not imply `24 ∣ c`: the trivial-phase condition is an additional
   hypothesis, and it selects the multiples of three.
5. **The fermionic form.** For `c` complex (= `2c` Majorana–Weyl) fermions the antiperiodic-sector
   character `(θ₃/η)^c` is `S`-invariant (`fermionCharacter_S`), picks up `e^{-2πi c/12}` under
   `τ ↦ τ + 2` (`fermionCharacter_add_two`), and is invariant under both `S` and `T²` iff `12 ∣ c`
   (`fermionCharacter_S_T_sq_invariant_iff`). `S`-invariance holds for every `c`, so the condition
   comes from `T²` alone. With `c = 8N` both forms of the condition select
   `3 ∣ N` (`both_forms_select_multiples_of_three`, `framing_freedom_iff_three_dvd`).
6. **Without right-handed neutrinos** the two forms differ: the bosonic form, which presupposes
   that the theory bosonizes, is `24 ∣ 15m` with `N = 2m`, that is `16 ∣ N`; the fermionic form
   `24 ∣ 15N` is `8 ∣ N` (`without_nuR_bosonic_form`, `without_nuR_fermionic_form`).
7. **Any number of Majorana–Weyl fermions, odd included.** `mwCharacter` is the antiperiodic-sector
   character `q^{-1/48} ∏ (1 + q^{m+1/2})` of one fermion. For `n` fermions the `T²` phase is
   `e^{-2πi n/24}` (`mwCharacter_pow_add_two`), trivial iff `24 ∣ n`
   (`mwCharacter_pow_T_sq_invariant_iff`). For `n = 15N` (no `ν_R`) that is `8 ∣ N`; for `n = 16N`
   it is `3 ∣ N`. Which divisibility condition applies depends on the definition used, and the
   module states each separately (`without_nuR_conditions`): `24 ∣ n` (the `T²` condition on the
   fermionic theory) gives `8 ∣ N`; `16 ∣ n` (bosonizable, and also the `ℤ₁₆` condition) gives
   `16 ∣ N`; `48 ∣ n` (a `T`-invariant bosonic character) gives `16 ∣ N`. No theorem here calls
   `16 ∣ N` a framing condition.

## Scope

The lattice theorems concern even unimodular positive-definite lattice theories only; they show the
implication "modular behaviour of the theta function forces `24 ∣ c`" fails for that class, and say
nothing about other two-dimensional theories. The statements about `fermionCharacter` take an integer `c` (an even
number of Majorana–Weyl fermions); `mwCharacter` covers any number. That the square of
`mwCharacter` is `θ₃/η` is assumed in reading it as the fermion character and is not proved here:
it is Jacobi's product formula, absent from Mathlib at this pin and proved in Tau Ceti
(`TauCeti.jacobiTheta_eq_tprod`, `TauCeti/NumberTheory/ModularForms/JacobiTheta/Product.lean`); the two agree in their
`T²` phase. Which physical requirement corresponds to which divisibility condition is an input
from the literature, not a theorem. Invariance statements are on the upper half-plane. The
identification of `c` with a generation count is an input, not a theorem.
-/

import Mathlib
import SKEFTHawking.WangBridge
import SKEFTHawking.ThetaModularWeight
import SKEFTHawking.E8Signature
import SKEFTHawking.ModularInvarianceConstraint

namespace SKEFTHawking.EvenUnimodularRanks

open Matrix Complex
open scoped Real ModularForm

/-! ## 1. Block sums of positive-definite forms -/

/-- A block-diagonal real matrix with positive-definite blocks is positive definite. -/
theorem posDef_blockDiagonal {n o : Type*} [Fintype n] [Fintype o] [DecidableEq o]
    (M : o → Matrix n n ℝ) (h : ∀ k, (M k).PosDef) : (blockDiagonal M).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · unfold Matrix.IsHermitian
    rw [blockDiagonal_conjTranspose]
    exact congrArg blockDiagonal (funext fun k => (h k).1)
  · intro x hx
    have key : star x ⬝ᵥ (blockDiagonal M *ᵥ x)
        = ∑ k, star (fun i => x (i, k)) ⬝ᵥ (M k *ᵥ fun i => x (i, k)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, blockDiagonal_apply, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Finset.sum_comm]
      simp [ite_mul]
    have hnn : ∀ k, 0 ≤ star (fun i => x (i, k)) ⬝ᵥ (M k *ᵥ fun i => x (i, k)) := by
      intro k
      by_cases hk : (fun i => x (i, k)) = 0
      · simp [hk]
      · exact ((h k).dotProduct_mulVec_pos hk).le
    obtain ⟨⟨i, k⟩, hik⟩ := Function.ne_iff.mp hx
    have hk : (fun i => x (i, k)) ≠ 0 := fun h0 => hik (congrFun h0 i)
    rw [key]
    exact Finset.sum_pos' (fun k _ => hnn k) ⟨k, Finset.mem_univ _, (h k).dotProduct_mulVec_pos hk⟩

/-- The block sum of `N` copies of the `E₈` form, as an integer matrix of size `8N`. -/
def e8Sum (N : ℕ) : Matrix (Fin (8 * N)) (Fin (8 * N)) ℤ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (blockDiagonal fun _ : Fin N => E8lit)

/-- `E₈^N` is symmetric. -/
theorem e8Sum_symm (N : ℕ) : (e8Sum N)ᵀ = e8Sum N := by
  unfold e8Sum
  rw [reindex_apply, transpose_submatrix, blockDiagonal_transpose]
  simp only [e8lit_symm]

/-- `E₈^N` is even: every diagonal entry is divisible by two. -/
theorem e8Sum_even (N : ℕ) : ∀ i, 2 ∣ e8Sum N i i := by
  intro i
  unfold e8Sum
  rw [reindex_apply, submatrix_apply]
  obtain ⟨a, k⟩ := finProdFinEquiv.symm i
  rw [blockDiagonal_apply_eq]
  exact e8lit_even a

/-- `E₈^N` is unimodular. -/
theorem e8Sum_unimodular (N : ℕ) : IsUnimodular (e8Sum N) := by
  unfold IsUnimodular e8Sum
  rw [det_reindex_self, det_blockDiagonal, Finset.prod_const]
  rcases e8lit_unimodular with h | h <;> rw [h]
  · left; simp
  · rcases neg_one_pow_eq_or ℤ (Finset.univ : Finset (Fin N)).card with h' | h'
    · left; exact h'
    · right; exact h'

/-- `E₈^N` is positive definite. -/
theorem e8Sum_posDef (N : ℕ) : ((e8Sum N).map (Int.cast : ℤ → ℝ)).PosDef := by
  have h : (e8Sum N).map (Int.cast : ℤ → ℝ)
      = (blockDiagonal fun _ : Fin N => E8r).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    unfold e8Sum E8r
    rw [reindex_apply, ← submatrix_map, blockDiagonal_map _ _ Int.cast_zero]
  rw [h]
  exact (posDef_blockDiagonal _ fun _ => e8r_posDef).submatrix finProdFinEquiv.symm.injective

/-- **`E₈^N` is a positive-definite even unimodular form of rank `8N`.** -/
theorem e8Sum_evenUnimodular_posDef (N : ℕ) :
    (e8Sum N)ᵀ = e8Sum N ∧ IsUnimodular (e8Sum N) ∧
      ((e8Sum N).map (Int.cast : ℤ → ℝ)).PosDef ∧ ∀ i, 2 ∣ e8Sum N i i :=
  ⟨e8Sum_symm N, e8Sum_unimodular N, e8Sum_posDef N, e8Sum_even N⟩

/-! ## 2. Admissible ranks -/

/-- **Necessity** (re-export of `eight_dvd_rank`): the rank of a positive-definite even unimodular
form is divisible by eight. -/
theorem rank_dvd_of_evenUnimodular {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hsymm : Aᵀ = A)
    (hunim : IsUnimodular A) (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (heven : ∀ i, 2 ∣ A i i) :
    8 ∣ d :=
  eight_dvd_rank A hsymm hunim hpd heven

/-- **Existence at rank 8**: the `E₈` form is symmetric, even, unimodular and positive definite. -/
theorem exists_evenUnimodular_rank_eight :
    ∃ A : Matrix (Fin 8) (Fin 8) ℤ, Aᵀ = A ∧ IsUnimodular A ∧
      (A.map (Int.cast : ℤ → ℝ)).PosDef ∧ ∀ i, 2 ∣ A i i :=
  ⟨E8lit, e8lit_symm, e8lit_unimodular, e8r_posDef, e8lit_even⟩

/-- **The admissible ranks are exactly the multiples of eight.** A positive-definite even unimodular
integral form of rank `d` exists iff `8 ∣ d`. (Rank zero is the empty form; the positive ranks are
the positive multiples of eight.) -/
theorem evenUnimodular_posDef_rank_iff (d : ℕ) :
    (∃ A : Matrix (Fin d) (Fin d) ℤ, Aᵀ = A ∧ IsUnimodular A ∧
      (A.map (Int.cast : ℤ → ℝ)).PosDef ∧ ∀ i, 2 ∣ A i i) ↔ 8 ∣ d := by
  constructor
  · rintro ⟨A, hsymm, hunim, hpd, heven⟩
    exact eight_dvd_rank A hsymm hunim hpd heven
  · rintro ⟨N, rfl⟩
    exact ⟨e8Sum N, e8Sum_symm N, e8Sum_unimodular N, e8Sum_posDef N, e8Sum_even N⟩

/-! ## 3. Theta functions of `E₈^N` -/

/-- **Modular behaviour of the theta function of `E₈^N`**: invariance under `τ ↦ τ + 1`, and the
`S` transformation with weight `8N/2`. This is a statement about the theta function alone, not
about the character `Θ/η^{8N}`. -/
theorem e8Sum_theta_modular (N : ℕ) :
    (∀ τ : ℂ, latticeTheta ((e8Sum N).map (Int.cast : ℤ → ℝ)) (τ + 1)
        = latticeTheta ((e8Sum N).map (Int.cast : ℤ → ℝ)) τ) ∧
    (∀ τ : ℂ, 0 < τ.im → latticeTheta ((e8Sum N).map (Int.cast : ℤ → ℝ)) (-1 / τ)
        = (τ / I) ^ (((8 * N : ℕ) : ℂ) / 2)
          * latticeTheta ((e8Sum N).map (Int.cast : ℤ → ℝ)) τ) :=
  ⟨fun τ => latticeTheta_T_int (e8Sum N) (e8Sum_symm N) (e8Sum_even N) τ,
   fun _ hτ => latticeTheta_S_self (e8Sum N) (e8Sum_symm N) (e8Sum_unimodular N) (e8Sum_posDef N) hτ⟩

/-! ## 4. The framing phase, from the Dedekind eta function -/

/-- The phase `e^{2πi c/24}` attached to chiral central charge `c`. -/
noncomputable def framingPhase (c : ℤ) : ℂ := cexp (2 * π * I * c / 24)

/-- The phase is trivial iff `24 ∣ c` (restatement of `framing_anomaly_constraint`). -/
theorem framingPhase_eq_one_iff (c : ℤ) : framingPhase c = 1 ↔ (24 : ℤ) ∣ c :=
  framing_anomaly_constraint c

theorem framingPhase_add (a b : ℤ) : framingPhase (a + b) = framingPhase a * framingPhase b := by
  unfold framingPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem framingPhase_neg (c : ℤ) : framingPhase (-c) = (framingPhase c)⁻¹ := by
  unfold framingPhase
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem framingPhase_nsmul (c : ℤ) (k : ℕ) : framingPhase (k * c) = framingPhase c ^ k := by
  unfold framingPhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- On admissible ranks the phase is a cube root of unity. -/
theorem framingPhase_cube_eq_one {c : ℤ} (h : (8 : ℤ) ∣ c) : framingPhase c ^ 3 = 1 := by
  rw [← framingPhase_nsmul, framingPhase_eq_one_iff]
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, by push_cast; ring⟩

/-- At rank `8N` the phase is trivial iff `3 ∣ N`. -/
theorem framingPhase_eight_mul_eq_one_iff (N : ℕ) :
    framingPhase ((8 * N : ℕ) : ℤ) = 1 ↔ 3 ∣ N := by
  rw [framingPhase_eq_one_iff]
  omega

/-- One generation (rank 8) has a non-trivial phase. -/
theorem framingPhase_eight_ne_one : framingPhase 8 ≠ 1 := by
  rw [Ne, framingPhase_eq_one_iff]; omega

/-- Two generations (rank 16) have a non-trivial phase. -/
theorem framingPhase_sixteen_ne_one : framingPhase 16 ≠ 1 := by
  rw [Ne, framingPhase_eq_one_iff]; omega

/-- **`η(τ + 1) = e^{2πi/24} η(τ)`** for Mathlib's Dedekind eta function. -/
theorem eta_add_one (z : ℂ) : η (z + 1) = framingPhase 1 * η z := by
  have hq : ∀ n : ℕ, ModularForm.eta_q n (z + 1) = ModularForm.eta_q n z := by
    intro n
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
    have : 2 * π * I * (n + 1) * (z + 1) = 2 * π * I * (n + 1) * z + ((n + 1 : ℕ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have h24 : Function.Periodic.qParam 24 (z + 1) = framingPhase 1 * Function.Periodic.qParam 24 z := by
    unfold Function.Periodic.qParam framingPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold ModularForm.eta
  simp only [hq, h24, mul_assoc]

/-- `η(τ + 1)^d = e^{2πi d/24} η(τ)^d`. -/
theorem eta_pow_add_one (d : ℕ) (z : ℂ) : η (z + 1) ^ d = framingPhase d * η z ^ d := by
  rw [eta_add_one, mul_pow, ← framingPhase_nsmul, mul_one]

/-- `η(τ + 2) = e^{2πi/12} η(τ)`. -/
theorem eta_add_two (z : ℂ) : η (z + 2) = framingPhase 2 * η z := by
  have : z + 2 = (z + 1) + 1 := by ring
  rw [this, eta_add_one, eta_add_one, ← mul_assoc, ← framingPhase_add]
  norm_num

/-- **`η(-1/τ) = (√i)⁻¹ √τ η(τ)`** on the upper half-plane (Mathlib's
`ModularForm.eta_comp_eq_csqrt_I_inv`, pointwise). -/
theorem eta_S (τ : ℂ) (hτ : 0 < τ.im) :
    η (-1 / τ) = (Complex.sqrt I)⁻¹ * (Complex.sqrt τ * η τ) := by
  simpa using ModularForm.eta_comp_eq_csqrt_I_inv
    (show τ ∈ UpperHalfPlane.upperHalfPlaneSet from hτ)

/-- `(√z)² = z`. -/
theorem sqrt_sq_of_ne_zero (z : ℂ) (hz : z ≠ 0) : Complex.sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Complex.log z / 2) = Complex.log z by push_cast; ring, Complex.exp_log hz]

/-- On the upper half-plane the two square-root factors agree: `(-iτ)^{1/2} = (√i)⁻¹ √τ`. -/
theorem neg_I_mul_cpow_half (τ : ℂ) (hτ : 0 < τ.im) :
    (-I * τ) ^ (1 / 2 : ℂ) = (Complex.sqrt I)⁻¹ * Complex.sqrt τ := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  have harg : (-I).arg + τ.arg ∈ Set.Ioc (-π) π := by
    rw [Complex.arg_neg_I]
    have h0 : 0 ≤ τ.arg := Complex.arg_nonneg_iff.mpr hτ.le
    have h1 : τ.arg ≤ π := Complex.arg_le_pi τ
    constructor <;> linarith [Real.pi_pos]
  have hlog : Complex.log (-I * τ) = Complex.log (-I) + Complex.log τ :=
    (Complex.log_mul_eq_add_log_iff hI hτ0).mpr harg
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hI hτ0), hlog, Complex.log_neg_I,
    sqrt_eq_exp I_ne_zero, sqrt_eq_exp hτ0, Complex.log_I, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  ring

/-- `η(i) ≠ 0`. -/
theorem eta_I_ne_zero : η I ≠ 0 :=
  ModularForm.eta_ne_zero (by simp [UpperHalfPlane.upperHalfPlaneSet])

/-- The phase never vanishes. -/
theorem framingPhase_ne_zero (c : ℤ) : framingPhase c ≠ 0 := Complex.exp_ne_zero _

/-! ## 5. The lattice character and its `T` phase -/

/-- The character `Θ_A(τ) / η(τ)^d` of the lattice theory with Gram matrix `A` of rank `d`. -/
noncomputable def latticeCharacter {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (τ : ℂ) : ℂ :=
  latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ / η τ ^ d

/-- **The `T` phase of a lattice character**, derived from the eta function: for a symmetric even
form of rank `d`, `χ(τ + 1) = e^{-2πi d/24} χ(τ)`. -/
theorem latticeCharacter_add_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hsymm : Aᵀ = A)
    (heven : ∀ i, 2 ∣ A i i) (τ : ℂ) :
    latticeCharacter A (τ + 1) = framingPhase (-(d : ℤ)) * latticeCharacter A τ := by
  unfold latticeCharacter
  rw [latticeTheta_T_int A hsymm heven τ, eta_pow_add_one, framingPhase_neg]
  field_simp

/-- **The character of a positive-definite even lattice theory is `T`-invariant iff `24 ∣ d`.** -/
theorem latticeCharacter_T_invariant_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hsymm : Aᵀ = A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (heven : ∀ i, 2 ∣ A i i) :
    (∀ τ : ℂ, 0 < τ.im → latticeCharacter A (τ + 1) = latticeCharacter A τ) ↔ 24 ∣ d := by
  have hne : latticeCharacter A I ≠ 0 :=
    div_ne_zero (latticeTheta_I_ne_zero _ hpd) (pow_ne_zero _ eta_I_ne_zero)
  have hiff : framingPhase (-(d : ℤ)) = 1 ↔ 24 ∣ d := by
    rw [framingPhase_eq_one_iff]; omega
  constructor
  · intro h
    have h1 := h I (by simp)
    rw [latticeCharacter_add_one A hsymm heven] at h1
    exact hiff.mp (mul_right_cancel₀ hne (by rw [h1, one_mul]))
  · intro h τ _
    rw [latticeCharacter_add_one A hsymm heven, hiff.mpr h, one_mul]

/-- **The character of a positive-definite even unimodular lattice theory is `S`-invariant** on the
upper half-plane: the weight `d/2` of the theta function is cancelled by `η^d`. -/
theorem latticeCharacter_S {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hsymm : Aᵀ = A)
    (hunim : IsUnimodular A) (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (heven : ∀ i, 2 ∣ A i i)
    (τ : ℂ) (hτ : 0 < τ.im) : latticeCharacter A (-1 / τ) = latticeCharacter A τ := by
  obtain ⟨k, rfl⟩ := eight_dvd_rank A hsymm hunim hpd heven
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hη : η τ ≠ 0 := ModularForm.eta_ne_zero hτ
  unfold latticeCharacter
  rw [latticeTheta_S_self A hsymm hunim hpd hτ, eta_S τ hτ]
  have h1 : (τ / I) ^ (((8 * k : ℕ) : ℂ) / 2) = (τ / I) ^ (4 * k) := by
    rw [show (((8 * k : ℕ) : ℂ) / 2) = ((4 * k : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
  have h2 : ((Complex.sqrt I)⁻¹ * (Complex.sqrt τ * η τ)) ^ (8 * k)
      = (τ / I) ^ (4 * k) * η τ ^ (8 * k) := by
    rw [mul_pow, mul_pow, inv_pow, show 8 * k = 2 * (4 * k) by ring, pow_mul (Complex.sqrt I),
      pow_mul (Complex.sqrt τ), sqrt_sq_of_ne_zero I I_ne_zero, sqrt_sq_of_ne_zero τ hτ0, div_pow]
    ring
  rw [h1, h2]
  have : (τ / I) ^ (4 * k) ≠ 0 := pow_ne_zero _ (div_ne_zero hτ0 I_ne_zero)
  field_simp

/-- For `E₈^N` the character is `T`-invariant iff `3 ∣ N`. -/
theorem e8Sum_character_T_invariant_iff (N : ℕ) :
    (∀ τ : ℂ, 0 < τ.im → latticeCharacter (e8Sum N) (τ + 1) = latticeCharacter (e8Sum N) τ)
      ↔ 3 ∣ N := by
  rw [latticeCharacter_T_invariant_iff _ (e8Sum_symm N) (e8Sum_posDef N) (e8Sum_even N)]
  omega

/-! ## 6. The no-go for the lattice class -/

/-- **Theta modularity does not force `24 ∣ c` for lattice theories.** There is a positive-definite
even unimodular form of rank 8 whose theta function is invariant under `τ ↦ τ + 1` and has the `S`
transformation of weight 4, whose character `Θ/η⁸` is `S`-invariant, and whose character is not
invariant under `τ ↦ τ + 1`: its phase there, `framingPhase (-8)`, is a cube root of unity
different from 1. The claim is about this class only. -/
theorem lattice_modularity_does_not_force_24 :
    ∃ A : Matrix (Fin 8) (Fin 8) ℤ,
      Aᵀ = A ∧ IsUnimodular A ∧ (A.map (Int.cast : ℤ → ℝ)).PosDef ∧ (∀ i, 2 ∣ A i i) ∧
      (∀ τ : ℂ, latticeTheta (A.map (Int.cast : ℤ → ℝ)) (τ + 1)
          = latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ) ∧
      (∀ τ : ℂ, 0 < τ.im → latticeTheta (A.map (Int.cast : ℤ → ℝ)) (-1 / τ)
          = (τ / I) ^ (((8 : ℕ) : ℂ) / 2) * latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ) ∧
      (∀ τ : ℂ, 0 < τ.im → latticeCharacter A (-1 / τ) = latticeCharacter A τ) ∧
      (∀ τ : ℂ, latticeCharacter A (τ + 1) = framingPhase (-8) * latticeCharacter A τ) ∧
      framingPhase (-8) ^ 3 = 1 ∧ framingPhase (-8) ≠ 1 ∧
      ¬ (∀ τ : ℂ, 0 < τ.im → latticeCharacter A (τ + 1) = latticeCharacter A τ) := by
  refine ⟨E8lit, e8lit_symm, e8lit_unimodular, e8r_posDef, e8lit_even,
    fun τ => latticeTheta_T_int E8lit e8lit_symm e8lit_even τ,
    fun _ hτ => latticeTheta_S_self E8lit e8lit_symm e8lit_unimodular e8r_posDef hτ,
    fun τ hτ => latticeCharacter_S E8lit e8lit_symm e8lit_unimodular e8r_posDef e8lit_even τ hτ,
    fun τ => latticeCharacter_add_one E8lit e8lit_symm e8lit_even τ,
    framingPhase_cube_eq_one ⟨-1, by norm_num⟩, ?_, ?_⟩
  · rw [Ne, framingPhase_eq_one_iff]; omega
  · rw [latticeCharacter_T_invariant_iff E8lit e8lit_symm e8r_posDef e8lit_even]
    omega

/-- A corollary of existence at rank 8 (no theta function or phase involved): it is false that
every positive-definite even unimodular form has rank divisible by 24. -/
theorem not_forall_evenUnimodular_rank_dvd_24 :
    ¬ ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ), Aᵀ = A → IsUnimodular A →
        (A.map (Int.cast : ℤ → ℝ)).PosDef → (∀ i, 2 ∣ A i i) → 24 ∣ d := by
  intro h
  have := h 8 E8lit e8lit_symm e8lit_unimodular e8r_posDef e8lit_even
  omega

/-! ## 7. The fermionic form -/

/-- The antiperiodic-sector character `(θ₃(τ)/η(τ))^c` of `c` complex fermions (`2c`
Majorana–Weyl fermions, chiral central charge `c`). `θ₃` is Mathlib's `jacobiTheta`. -/
noncomputable def fermionCharacter (c : ℕ) (τ : ℂ) : ℂ := (jacobiTheta τ / η τ) ^ c

/-- **The `T²` phase of the fermionic character**: `χ(τ + 2) = e^{-2πi c/12} χ(τ)`. -/
theorem fermionCharacter_add_two (c : ℕ) (τ : ℂ) :
    fermionCharacter c (τ + 2) = framingPhase (-(2 * c : ℤ)) * fermionCharacter c τ := by
  unfold fermionCharacter
  have hθ : jacobiTheta (τ + 2) = jacobiTheta τ := by rw [add_comm]; exact jacobiTheta_two_add τ
  have hph : framingPhase (-(2 * c : ℤ)) = ((framingPhase 2)⁻¹) ^ c := by
    rw [← framingPhase_neg, ← framingPhase_nsmul]; congr 1; ring
  rw [hθ, eta_add_two, hph, ← mul_pow]
  congr 1
  field_simp

/-- The `S` transformation of `θ₃^c` (from Mathlib's `jacobiTheta_S_smul`). -/
theorem jacobiTheta_pow_S (c : ℕ) (τ : UpperHalfPlane) :
    jacobiTheta ↑(ModularGroup.S • τ) ^ c
      = ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ c * jacobiTheta τ ^ c := by
  rw [jacobiTheta_S_smul, mul_pow]

/-- `θ₃/η` is `S`-invariant: the weight-`1/2` factors of `θ₃` and `η` cancel. -/
theorem jacobiTheta_div_eta_S (τ : UpperHalfPlane) :
    jacobiTheta ↑(ModularGroup.S • τ) / η ↑(ModularGroup.S • τ) = jacobiTheta τ / η τ := by
  have hτ : 0 < (τ : ℂ).im := τ.2
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hη : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero hτ
  have hc : ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]; simp [neg_div]
  rw [jacobiTheta_S_smul, hc, eta_S _ hτ, neg_I_mul_cpow_half _ hτ]
  have h1 : Complex.sqrt I ≠ 0 := by rw [sqrt_eq_exp I_ne_zero]; exact Complex.exp_ne_zero _
  have h2 : Complex.sqrt (τ : ℂ) ≠ 0 := by rw [sqrt_eq_exp hτ0]; exact Complex.exp_ne_zero _
  field_simp

/-- **The fermionic character is `S`-invariant.** -/
theorem fermionCharacter_S (c : ℕ) (τ : UpperHalfPlane) :
    fermionCharacter c ↑(ModularGroup.S • τ) = fermionCharacter c τ := by
  unfold fermionCharacter
  rw [jacobiTheta_div_eta_S]

/-- `θ₃(i) ≠ 0`. -/
theorem jacobiTheta_I_ne_zero : jacobiTheta I ≠ 0 := by
  have h := latticeTheta_I_ne_zero (1 : Matrix (Fin 1) (Fin 1) ℝ) PosDef.one
  rw [latticeTheta_one_eq_jacobiTheta_pow I (by simp), pow_one] at h
  exact h

/-- **The fermionic character is `T²`-invariant iff `12 ∣ c`.** -/
theorem fermionCharacter_T_sq_invariant_iff (c : ℕ) :
    (∀ τ : ℂ, 0 < τ.im → fermionCharacter c (τ + 2) = fermionCharacter c τ) ↔ 12 ∣ c := by
  have hne : fermionCharacter c I ≠ 0 :=
    pow_ne_zero _ (div_ne_zero jacobiTheta_I_ne_zero eta_I_ne_zero)
  have hiff : framingPhase (-(2 * c : ℤ)) = 1 ↔ 12 ∣ c := by
    rw [framingPhase_eq_one_iff]; omega
  constructor
  · intro h
    have h1 := h I (by simp)
    rw [fermionCharacter_add_two] at h1
    exact hiff.mp (mul_right_cancel₀ hne (by rw [h1, one_mul]))
  · intro h τ _
    rw [fermionCharacter_add_two, hiff.mpr h, one_mul]

/-- **The fermionic character is invariant under `S` and `T²` iff `12 ∣ c`.** `S`-invariance holds
for every `c`; the condition comes from `T²` alone. -/
theorem fermionCharacter_S_T_sq_invariant_iff (c : ℕ) :
    ((∀ τ : UpperHalfPlane, fermionCharacter c ↑(ModularGroup.S • τ) = fermionCharacter c τ) ∧
      (∀ τ : ℂ, 0 < τ.im → fermionCharacter c (τ + 2) = fermionCharacter c τ)) ↔ 12 ∣ c := by
  rw [← fermionCharacter_T_sq_invariant_iff]
  exact ⟨fun h => h.2, fun h => ⟨fermionCharacter_S c, h⟩⟩

/-! ## 8. Generation arithmetic in both forms -/

/-- **Both forms of the condition select the same generation counts.** With `c = 8N`, the bosonic
condition `24 ∣ c` and the fermionic condition `12 ∣ c` are each equivalent to `3 ∣ N`. -/
theorem both_forms_select_multiples_of_three (N : ℕ) :
    (24 ∣ 8 * N ↔ 3 ∣ N) ∧ (12 ∣ 8 * N ↔ 3 ∣ N) := by
  constructor <;> omega

/-- With `c = 8N`: the lattice character of `E₈^N` is `T`-invariant iff the fermionic character of
`8N` complex fermions is `T²`-invariant iff `3 ∣ N`. One and two generations fail both. -/
theorem framing_freedom_iff_three_dvd (N : ℕ) :
    ((∀ τ : ℂ, 0 < τ.im → latticeCharacter (e8Sum N) (τ + 1) = latticeCharacter (e8Sum N) τ)
        ↔ 3 ∣ N) ∧
    ((∀ τ : ℂ, 0 < τ.im → fermionCharacter (8 * N) (τ + 2) = fermionCharacter (8 * N) τ)
        ↔ 3 ∣ N) := by
  refine ⟨e8Sum_character_T_invariant_iff N, ?_⟩
  rw [fermionCharacter_T_sq_invariant_iff]
  omega

/-- Without right-handed neutrinos, bosonic form: with `N = 2m` generations (`c = 15m`), `24 ∣ c`
iff `16 ∣ N`. -/
theorem without_nuR_bosonic_form (m : ℕ) : 24 ∣ 15 * m ↔ 16 ∣ 2 * m := by omega

/-- Without right-handed neutrinos, fermionic form: `15N` Majorana–Weyl fermions (`c = 15N/2`),
and `12 ∣ c` reads `24 ∣ 15N`, which holds iff `8 ∣ N`. This is the divisibility statement only;
`fermionCharacter` takes an integer `c` and is not attached to it. -/
theorem without_nuR_fermionic_form (N : ℕ) : 24 ∣ 15 * N ↔ 8 ∣ N := by omega

/-- The two forms disagree without right-handed neutrinos: some generation count satisfies the
fermionic form `24 ∣ 15N` and not the bosonic form `16 ∣ N` (namely `N = 8`), while every count
satisfying the bosonic form satisfies the fermionic one. -/
theorem without_nuR_forms_differ :
    (∃ N : ℕ, 24 ∣ 15 * N ∧ ¬ 16 ∣ N) ∧ (∀ N : ℕ, 16 ∣ N → 24 ∣ 15 * N) := by
  refine ⟨⟨8, by decide, by decide⟩, fun N h => ?_⟩
  omega

/-! ### Integer central charge without right-handed neutrinos

`weyl_central_charge n = n / 2` is the repository's count: `15` Weyl fermions per
generation without `ν_R`, `16` with. Below `c` is an integer and the hypothesis `2 * c = 15 * N`
says the total central charge of `N` generations is that integer, so nothing is rounded. The
hypothesis can hold only for even `N`; odd `N` is covered by
`without_nuR_fermionic_T_sq_invariant_iff`. The physical reading of each divisibility condition
(bosonizable, `T`-invariant bosonic character, `ℤ₁₆`) is an input from the literature. -/

/-- The repository's central charge of `15N` Weyl fermions equals the integer `c` exactly when
`2c = 15N`. -/
theorem without_nuR_central_charge_eq_iff (N c : ℕ) :
    weyl_central_charge (15 * N) = (c : ℚ) ↔ 2 * c = 15 * N := by
  unfold weyl_central_charge
  constructor
  · intro h
    have h2 : ((15 * N : ℕ) : ℚ) = ((2 * c : ℕ) : ℚ) := by push_cast at h ⊢; linarith
    exact (Nat.cast_injective h2).symm
  · intro h
    have h2 : ((15 * N : ℕ) : ℚ) = ((2 * c : ℕ) : ℚ) := by rw [h]
    push_cast at h2 ⊢; linarith

/-- Without `ν_R`, `8 ∣ c` already forces `16 ∣ N`, and then `c` is a multiple of `120`; in
particular `24 ∣ c`. -/
theorem without_nuR_eight_dvd_forces (N c : ℕ) (h : 2 * c = 15 * N) (h8 : 8 ∣ c) :
    16 ∣ N ∧ 120 ∣ c ∧ 24 ∣ c := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Without `ν_R` the two conditions on a bosonic one-character theory agree: `8 ∣ c` (the theory
bosonizes) and `24 ∣ c` (its character is `T`-invariant) are equivalent, and both say `16 ∣ N`.
This is not the framing condition of the fermionic theory, which is `12 ∣ c`, that is `8 ∣ N`
(`without_nuR_fermionic_integer`, `without_nuR_fermionic_T_sq_invariant_iff`). -/
theorem without_nuR_bosonic_conditions_agree (N c : ℕ) (h : 2 * c = 15 * N) :
    (8 ∣ c ↔ 24 ∣ c) ∧ (8 ∣ c ↔ 16 ∣ N) := by
  constructor <;> constructor <;> intro _ <;> omega

/-- Without `ν_R` the fermionic condition `12 ∣ c` is `8 ∣ N` only. -/
theorem without_nuR_fermionic_integer (N c : ℕ) (h : 2 * c = 15 * N) : 12 ∣ c ↔ 8 ∣ N := by
  constructor <;> intro _ <;> omega

/-- Without `ν_R` the fermionic condition is strictly weaker than the bosonic one: eight
generations give the integer `c = 60`, with `12 ∣ 60` and `¬ 8 ∣ 60`; and the bosonic condition
always implies the fermionic one. So the two conditions do not coincide in this case. -/
theorem without_nuR_conditions_do_not_coincide :
    (∃ N c : ℕ, 2 * c = 15 * N ∧ 12 ∣ c ∧ ¬ 8 ∣ c) ∧
      (∀ N c : ℕ, 2 * c = 15 * N → 8 ∣ c → 12 ∣ c) := by
  refine ⟨⟨8, 60, by decide, by decide, by decide⟩, fun N c h h8 => ?_⟩
  omega

/-- With `ν_R` (`c = 8N`, `weyl_central_charge 16 = 8` per generation) `8 ∣ c` holds for every
`N`, so `24 ∣ c` is the whole content of the bosonic condition, and it is `3 ∣ N`. One generation
satisfies `8 ∣ c` and fails `24 ∣ c`. The fermionic condition `12 ∣ c` is also `3 ∣ N` here
(`both_forms_select_multiples_of_three`). -/
theorem with_nuR_three_dvd_is_the_whole_condition :
    (∀ N : ℕ, 8 ∣ 8 * N ∧ (24 ∣ 8 * N ↔ 3 ∣ N)) ∧ ¬ 24 ∣ 8 * 1 := by
  refine ⟨fun N => ⟨Dvd.intro _ rfl, by omega⟩, by decide⟩

/-! ## 9. Any number of Majorana–Weyl fermions -/

/-- The antiperiodic-sector character of one Majorana–Weyl fermion,
`q^{-1/48} ∏_{m ≥ 0} (1 + q^{m + 1/2})` with `q^{1/2} = e^{πiτ}`. Both factors are single-valued
functions of `τ`, so no branch of a root is chosen. -/
noncomputable def mwCharacter (τ : ℂ) : ℂ :=
  cexp (-(2 * π * I * τ) / 48) * ∏' m : ℕ, (1 + cexp (π * I * (2 * m + 1) * τ))

/-- **The `T²` phase of one Majorana–Weyl fermion**: `χ(τ + 2) = e^{-2πi/24} χ(τ)`. -/
theorem mwCharacter_add_two (τ : ℂ) : mwCharacter (τ + 2) = framingPhase (-1) * mwCharacter τ := by
  unfold mwCharacter framingPhase
  have hpre : cexp (-(2 * π * I * (τ + 2)) / 48)
      = cexp (2 * π * I * ((-1 : ℤ) : ℂ) / 24) * cexp (-(2 * π * I * τ) / 48) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hterm : ∀ m : ℕ, cexp (π * I * (2 * m + 1) * (τ + 2)) = cexp (π * I * (2 * m + 1) * τ) := by
    intro m
    have h : (π : ℂ) * I * (2 * m + 1) * (τ + 2)
        = π * I * (2 * m + 1) * τ + ((2 * m + 1 : ℕ) : ℂ) * (2 * π * I) := by
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have ht : (∏' m : ℕ, (1 + cexp (π * I * (2 * m + 1) * (τ + 2))))
      = ∏' m : ℕ, (1 + cexp (π * I * (2 * m + 1) * τ)) :=
    tprod_congr fun m => by rw [hterm m]
  rw [hpre, ht, mul_assoc]

/-- The product in `mwCharacter` converges on the upper half-plane, so the definition is the
product and not a default value there. -/
theorem mwCharacter_multipliable {τ : ℂ} (hτ : 0 < τ.im) :
    Multipliable fun m : ℕ => 1 + cexp (π * I * (2 * m + 1) * τ) := by
  apply multipliable_one_add_of_summable
  have hnorm : ∀ m : ℕ, ‖cexp (π * I * (2 * m + 1) * τ)‖
      = Real.exp (-(π * τ.im)) * Real.exp (-(2 * π * τ.im)) ^ m := by
    intro m
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  simp only [hnorm]
  refine (summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left _
  have hpos := mul_pos (mul_pos two_pos Real.pi_pos) hτ
  calc Real.exp (-(2 * π * τ.im)) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    _ = 1 := Real.exp_zero

/-- The character of one Majorana–Weyl fermion does not vanish at `τ = i`. -/
theorem mwCharacter_I_ne_zero : mwCharacter I ≠ 0 := by
  unfold mwCharacter
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  set f : ℕ → ℂ := fun m => 1 + cexp (π * I * (2 * m + 1) * I) with hf
  have hnorm : ∀ m, 1 ≤ ‖f m‖ := by
    intro m
    have harg : (π : ℂ) * I * (2 * m + 1) * I = ((-(π * (2 * m + 1)) : ℝ) : ℂ) := by
      push_cast
      linear_combination (π : ℂ) * (2 * m + 1) * Complex.I_mul_I
    have hreal : f m = ((1 + Real.exp (-(π * (2 * m + 1))) : ℝ) : ℂ) := by
      simp only [hf]
      rw [harg]
      push_cast
      rfl
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [Real.exp_pos (-(π * (2 * (m : ℝ) + 1)))]
  have hm : Multipliable f := mwCharacter_multipliable (τ := I) (by simp)
  have hprod : ∀ s : Finset ℕ, 1 ≤ ‖∏ m ∈ s, f m‖ := by
    intro s
    rw [norm_prod]
    exact Finset.prod_induction (fun m => ‖f m‖) (fun r => (1 : ℝ) ≤ r)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun m _ => hnorm m
  have hlim := (continuous_norm.tendsto _).comp hm.hasProd
  have hle : 1 ≤ ‖∏' m, f m‖ := ge_of_tendsto' hlim hprod
  intro h0
  rw [h0, norm_zero] at hle
  exact absurd hle (by norm_num)

/-- **The `T²` phase of `n` Majorana–Weyl fermions**, for every `n`, odd included:
`χⁿ(τ + 2) = e^{-2πi n/24} χⁿ(τ)`. For `n = 2c` this is the phase of `fermionCharacter c`. -/
theorem mwCharacter_pow_add_two (n : ℕ) (τ : ℂ) :
    mwCharacter (τ + 2) ^ n = framingPhase (-(n : ℤ)) * mwCharacter τ ^ n := by
  rw [mwCharacter_add_two, mul_pow, ← framingPhase_nsmul]
  congr 2
  ring

/-- **`n` Majorana–Weyl fermions have a `T²`-invariant character iff `24 ∣ n`.** -/
theorem mwCharacter_pow_T_sq_invariant_iff (n : ℕ) :
    (∀ τ : ℂ, 0 < τ.im → mwCharacter (τ + 2) ^ n = mwCharacter τ ^ n) ↔ 24 ∣ n := by
  have hne : mwCharacter I ^ n ≠ 0 := pow_ne_zero _ mwCharacter_I_ne_zero
  have hiff : framingPhase (-(n : ℤ)) = 1 ↔ 24 ∣ n := by
    rw [framingPhase_eq_one_iff]; omega
  constructor
  · intro h
    have h1 := h I (by simp)
    rw [mwCharacter_pow_add_two] at h1
    exact hiff.mp (mul_right_cancel₀ hne (by rw [h1, one_mul]))
  · intro h τ _
    rw [mwCharacter_pow_add_two, hiff.mpr h, one_mul]

/-- Without `ν_R` (`15N` Majorana–Weyl fermions): the character is `T²`-invariant iff `8 ∣ N`. -/
theorem without_nuR_fermionic_T_sq_invariant_iff (N : ℕ) :
    (∀ τ : ℂ, 0 < τ.im → mwCharacter (τ + 2) ^ (15 * N) = mwCharacter τ ^ (15 * N)) ↔ 8 ∣ N := by
  rw [mwCharacter_pow_T_sq_invariant_iff]
  omega

/-- With `ν_R` (`16N` Majorana–Weyl fermions): the character is `T²`-invariant iff `3 ∣ N`. -/
theorem with_nuR_fermionic_T_sq_invariant_iff (N : ℕ) :
    (∀ τ : ℂ, 0 < τ.im → mwCharacter (τ + 2) ^ (16 * N) = mwCharacter τ ^ (16 * N)) ↔ 3 ∣ N := by
  rw [mwCharacter_pow_T_sq_invariant_iff]
  omega

/-- **Each condition separately, without `ν_R`** (`n = 15N` Majorana–Weyl fermions).
`24 ∣ n`, the `T²` condition on the fermionic theory, is `8 ∣ N`. `16 ∣ n`, which is both the
condition to bosonize to a one-character theory and the `ℤ₁₆` condition, is `16 ∣ N`. `48 ∣ n`, a
`T`-invariant bosonic character, is `16 ∣ N`. The three readings are inputs from the literature;
the theorem is the arithmetic. -/
theorem without_nuR_conditions (N : ℕ) :
    (24 ∣ 15 * N ↔ 8 ∣ N) ∧ (16 ∣ 15 * N ↔ 16 ∣ N) ∧ (48 ∣ 15 * N ↔ 16 ∣ N) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Without `ν_R` the `ℤ₁₆` condition `16 ∣ 15N` implies the `T²` condition `24 ∣ 15N` and is
strictly stronger: eight generations satisfy the second and not the first. Together they are
`16 ∣ N`, so the smallest positive count satisfying both is sixteen. -/
theorem without_nuR_z16_implies_T_sq :
    (∀ N : ℕ, 16 ∣ 15 * N → 24 ∣ 15 * N) ∧ (24 ∣ 15 * 8 ∧ ¬ 16 ∣ 15 * 8) ∧
      (∀ N : ℕ, (16 ∣ 15 * N ∧ 24 ∣ 15 * N) ↔ 16 ∣ N) := by
  refine ⟨fun N h => by omega, ⟨by decide, by decide⟩, fun N => ?_⟩
  constructor
  · rintro ⟨h, _⟩; omega
  · intro h; constructor <;> omega

/-- **Each condition separately, with `ν_R`** (`n = 16N`): `24 ∣ n` is `3 ∣ N`, `16 ∣ n` always
holds, and `48 ∣ n` is `3 ∣ N`. Every definition gives `3 ∣ N`. -/
theorem with_nuR_conditions (N : ℕ) :
    (24 ∣ 16 * N ↔ 3 ∣ N) ∧ 16 ∣ 16 * N ∧ (48 ∣ 16 * N ↔ 3 ∣ N) := by
  refine ⟨?_, Dvd.intro _ rfl, ?_⟩ <;> omega

/-- Three generations without `ν_R` (`n = 45`) fail every one of the conditions. -/
theorem three_generations_without_nuR_excluded :
    ¬ 24 ∣ 15 * 3 ∧ ¬ 16 ∣ 15 * 3 ∧ ¬ 48 ∣ 15 * 3 := by
  decide

end SKEFTHawking.EvenUnimodularRanks
