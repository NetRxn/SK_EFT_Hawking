import Mathlib

/-!
# Predicates for eigenstate thermalization in an energy window

Finite dimension, a Hamiltonian `H` with an energy eigenbasis, an observable `O` and a window `S` of
energy eigenstates.

* `IsEnergyBasis H V E`: the columns of the unitary `V` are eigenvectors of `H` with energies `E`.
  Every Hermitian matrix has such a basis (`exists_isEnergyBasis`), and a matrix with such a basis
  is Hermitian (`IsEnergyBasis.isHermitian`).
* `DiagonalETH V O S a ε`: the diagonal elements in `S` lie within `ε` of `a`.
* `OffDiagonalETH V O S δ`: the off-diagonal elements between states in `S` are at most `δ`.
* `MicrocanonicalETH V O S ε`: the diagonal elements in `S` lie within `ε` of their mean over `S`.
* `CanonicalETH V E O S β ε`: the diagonal elements in `S` lie within `ε` of the Gibbs value at
  inverse temperature `β`.

What these conditions do for the dynamics is proved in `WindowThermalization.lean`. For a simple
spectrum the diagonal condition holds if and only if the infinite-time average of every state in the
window lies within `ε` of `a` (`window_iff_diagonalETH`). For distinct energy gaps the off-diagonal
condition bounds the variance in time (`offDiagonalVariance_le`). The first statement needs the
simple spectrum: for `E = (0, 0)` and `O = σ_x` the diagonal elements vanish, yet the state
`(1, 1)/√2` has the constant expectation value `1`.

**Limits.** The ansatz of M. Srednicki, Phys. Rev. E 50, 888 (1994) and J. Phys. A 32, 1163 (1999)
also says that the diagonal elements are a smooth function of the energy and that the off-diagonal
elements are of order `exp(-S/2)` with a random sign. Smoothness and randomness are statements about
a sequence of growing systems and are not formalized; here `a`, `ε` and `δ` are given numbers for
one system and one window. The free-cumulant form of the hypothesis (S. Pappalardi, L. Foini and
J. Kurchan, arXiv:2206.13834), the eigenstate typicality principle as a statement about Haar-random
states (arXiv:2512.13348) and a derivation from Dyson Brownian motion (arXiv:2406.01448) are not
formalized, and there are no predicates for them. References are from memory.
-/

noncomputable section

namespace SKEFTHawking.ETH

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Energy eigenbasis -/

/-- The columns of `V` are an orthonormal basis of eigenvectors of `H` with energies `E`. -/
structure IsEnergyBasis (H V : Matrix ι ι ℂ) (E : ι → ℝ) : Prop where
  /-- The basis is orthonormal. -/
  unitary : Vᴴ * V = 1
  /-- Column `i` of `V` is an eigenvector with eigenvalue `E i`. -/
  eigen : H * V = V * Matrix.diagonal fun i => (E i : ℂ)

/-- The spectral decomposition `H = V diag(E) V†`. -/
theorem IsEnergyBasis.eq_conj {H V : Matrix ι ι ℂ} {E : ι → ℝ} (h : IsEnergyBasis H V E) :
    H = V * (Matrix.diagonal fun i => (E i : ℂ)) * Vᴴ := by
  rw [← h.eigen, Matrix.mul_assoc, mul_eq_one_comm.1 h.unitary, Matrix.mul_one]

/-- A matrix with an energy basis is Hermitian. -/
theorem IsEnergyBasis.isHermitian {H V : Matrix ι ι ℂ} {E : ι → ℝ} (h : IsEnergyBasis H V E) :
    H.IsHermitian := by
  have hD : (Matrix.diagonal fun i => (E i : ℂ))ᴴ = Matrix.diagonal fun i => (E i : ℂ) := by
    rw [Matrix.diagonal_conjTranspose]
    exact congrArg _ (funext fun i => Complex.conj_ofReal (E i))
  rw [Matrix.IsHermitian, h.eq_conj]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD, Matrix.mul_assoc]

/-- **Every Hermitian matrix has an energy basis** (spectral theorem). -/
theorem exists_isEnergyBasis {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ V E, IsEnergyBasis H V E := by
  have hU : (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, hU, ?_⟩
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  nth_rewrite 1 [h]
  rw [Matrix.mul_assoc, Matrix.star_eq_conjTranspose, hU, Matrix.mul_one]
  rfl

/-- The matrix element `⟨i|O|j⟩` between the basis vectors in the columns `i` and `j` of `V`. -/
def matrixElement (V O : Matrix ι ι ℂ) (i j : ι) : ℂ := (Vᴴ * O * V) i j

/-! ## The conditions on the matrix elements -/

/-- **Diagonal condition** in the window `S`: `|O_ii - a| ≤ ε` for `i ∈ S`. -/
def DiagonalETH (V O : Matrix ι ι ℂ) (S : Set ι) (a : ℂ) (ε : ℝ) : Prop :=
  ∀ i ∈ S, ‖matrixElement V O i i - a‖ ≤ ε

/-- **Off-diagonal condition** in the window `S`: `|O_ij| ≤ δ` for `i ≠ j` in `S`. -/
def OffDiagonalETH (V O : Matrix ι ι ℂ) (S : Set ι) (δ : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖matrixElement V O i j‖ ≤ δ

/-- The microcanonical value: the mean of the diagonal elements over the window. -/
def microcanonicalValue (V O : Matrix ι ι ℂ) (S : Finset ι) : ℂ :=
  (S.card : ℂ)⁻¹ * ∑ i ∈ S, matrixElement V O i i

/-- The diagonal elements lie within `ε` of the microcanonical value of the window. -/
def MicrocanonicalETH (V O : Matrix ι ι ℂ) (S : Finset ι) (ε : ℝ) : Prop :=
  DiagonalETH V O S (microcanonicalValue V O S) ε

/-- The canonical (Gibbs) value `∑ exp(-β E_i) O_ii / ∑ exp(-β E_i)` at inverse temperature `β`. -/
def canonicalValue (V : Matrix ι ι ℂ) (E : ι → ℝ) (O : Matrix ι ι ℂ) (β : ℝ) : ℂ :=
  (∑ i, (Real.exp (-β * E i) : ℂ) * matrixElement V O i i) / ∑ i, (Real.exp (-β * E i) : ℂ)

/-- The diagonal elements in the window lie within `ε` of the canonical value at inverse
temperature `β`. The condition belongs to a window, since the value depends on the energy.

The number `β` is free: it is not required that the mean energy at `β` lies in the window. The
energies `E` are an argument of their own. Only `IsEnergyBasis H V E` ties them to the basis `V`,
and that is not part of this definition. -/
def CanonicalETH (V : Matrix ι ι ℂ) (E : ι → ℝ) (O : Matrix ι ι ℂ) (S : Set ι) (β ε : ℝ) : Prop :=
  DiagonalETH V O S (canonicalValue V E O β) ε

omit [DecidableEq ι] in
/-- **The diagonal condition and the microcanonical condition are equivalent up to a factor 2:** if
the diagonal elements lie within `ε` of any number `a`, they lie within `2 ε` of their mean. The
converse, with `a` the mean, is the definition. -/
theorem DiagonalETH.microcanonicalETH {V O : Matrix ι ι ℂ} {S : Finset ι} {a : ℂ} {ε : ℝ}
    (h : DiagonalETH V O S a ε) : MicrocanonicalETH V O S (2 * ε) := by
  intro i hi
  have hS : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)
  have h1 : microcanonicalValue V O S - a =
      (S.card : ℂ)⁻¹ * ∑ j ∈ S, (matrixElement V O j j - a) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hS,
      microcanonicalValue]
  have h2 : ‖microcanonicalValue V O S - a‖ ≤ ε := by
    have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, hi⟩)
    rw [h1, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hc, ← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun j hj => h j hj)
  calc ‖matrixElement V O i i - microcanonicalValue V O S‖
      = ‖(matrixElement V O i i - a) - (microcanonicalValue V O S - a)‖ := by
        rw [sub_sub_sub_cancel_right]
    _ ≤ ε + ε := (norm_sub_le _ _).trans (add_le_add (h i hi) h2)
    _ = 2 * ε := by ring

end SKEFTHawking.ETH
