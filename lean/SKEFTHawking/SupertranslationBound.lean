import Mathlib

/-!
# The cone bound of a boost-free supersymmetry algebra

## Overview

The supertranslation algebra without boosts,
`{Q_α, Q̄_β} = 2 (H δ_αβ + c σ^a_αβ P_a)`, restricted to states of energy `E`
and momentum `p` along the third axis, has the diagonal components

* `Q₁ Q₁† + Q₁† Q₁ = 2 (E + c p)`,
* `Q₂ Q₂† + Q₂† Q₂ = 2 (E − c p)`.

This module proves what positivity of the inner product extracts from those
two relations.

1. An anticommutator `Q Q† + Q† Q` acting as a real multiple `a` of a nonzero
   vector has `a ‖ψ‖² = ‖Q† ψ‖² + ‖Q ψ‖²`, so `a ≥ 0`
   (`anticommutator_eigen_norm`, `anticommutator_eigen_nonneg`), and `a = 0`
   exactly when `Q` and `Q†` both annihilate the vector
   (`anticommutator_eigen_eq_zero_iff`).
2. **Cone bound.** `|c p| ≤ E` on every such state (`cone_bound`).
3. **No slower excitation.** A linear dispersion `E = v p` with `p > 0` has
   `|c| ≤ v` (`speed_ge_of_linear_dispersion`).
4. **A state annihilated by one supercharge pair sits on the cone.** If `Q₂`
   and `Q₂†` annihilate the state then `E = c p`, and a linear dispersion
   `E = v p` has `v = c` (`energy_eq_of_annihilated`, `speed_eq_of_annihilated`).
   Two excitations of this kind share the speed `c`
   (`speeds_eq_of_both_annihilated`).

## Source

The argument appears in Marakulin and Sibiryakov, "Linearized supergravity
with a dynamical preferred frame", arXiv:1610.07805, Sec. 6.1, which applies
the standard reduction of the supersymmetry algebra on a one-particle state:
for a linear dispersion `E = s p` their Eq. (6.3) gives
`{Q, Q̄} = 2E diag(1 + s⁻¹, 1 − s⁻¹)`, positivity gives `s ≥ 1`, and `s = 1`
is the case in which one supercharge pair vanishes. This module formalizes
that positivity argument; it adds no physics to it. In the same paper the
gravity multiplet of a linearized supersymmetric Einstein-aether model is
enlarged by states of helicity 3/2 and 1 and has `s² = 1/(1 − C)` (their
Eq. (6.2)), which differs from one when `C ≠ 0` and by the bound above
exceeds it, so the condition "annihilated by one supercharge pair" is
a hypothesis that a supersymmetric theory with broken boosts need not satisfy
for the graviton. The statements below are therefore a speed bound and a
characterisation of the equality case, not a protection theorem.

## Scope

The supercharges enter as a pair of linear maps `Q`, `Qd` on a complex inner
product space with `⟪Q x, y⟫ = ⟪x, Qd y⟫`; no completeness or boundedness is
assumed, so the space may be a common invariant domain. `SuperState` assumes
only the two diagonal anticommutator relations, with `E`, `p` and `c` real
parameters of either sign: `{Q, Q} = 0`, the off-diagonal relations and the
statement that `E` and `p` are eigenvalues of operators `H` and `P` are not
assumed, and none is needed for the bounds. "On the cone" means `E = c p`
for the pair whose relation carries `E − c p`; for `c p ≥ 0` that is
`E = |c p|`. The reduction of the
algebra to the two relations above, the identification of a state annihilated
by one pair with a multiplet of two helicities, and the existence of a theory
realising the algebra on a given excitation are not formalized here.
-/

namespace SKEFTHawking.SupertranslationBound

open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `Qd` is a formal adjoint of `Q`. -/
def IsFormalAdjoint (Q Qd : V →ₗ[ℂ] V) : Prop :=
  ∀ x y : V, ⟪Q x, y⟫_ℂ = ⟪x, Qd y⟫_ℂ

theorem IsFormalAdjoint.symm {Q Qd : V →ₗ[ℂ] V} (h : IsFormalAdjoint Q Qd) :
    IsFormalAdjoint Qd Q := by
  intro x y
  rw [← inner_conj_symm, ← h y x, inner_conj_symm]

/-- If `Q Q† + Q† Q` acts on `ψ` as the real number `a`, then
`a ‖ψ‖² = ‖Q† ψ‖² + ‖Q ψ‖²`. -/
theorem anticommutator_eigen_norm {Q Qd : V →ₗ[ℂ] V} (h : IsFormalAdjoint Q Qd)
    {ψ : V} {a : ℝ} (hEig : Q (Qd ψ) + Qd (Q ψ) = (a : ℂ) • ψ) :
    a * ‖ψ‖ ^ 2 = ‖Qd ψ‖ ^ 2 + ‖Q ψ‖ ^ 2 := by
  have key : ⟪Q (Qd ψ) + Qd (Q ψ), ψ⟫_ℂ = ⟪(a : ℂ) • ψ, ψ⟫_ℂ := by rw [hEig]
  rw [inner_add_left, h (Qd ψ) ψ, h.symm (Q ψ) ψ, inner_smul_left,
    Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at key
  have key' : ((‖Qd ψ‖ ^ 2 + ‖Q ψ‖ ^ 2 : ℝ) : ℂ) = ((a * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; exact key
  exact (Complex.ofReal_injective key').symm

/-- The eigenvalue of an anticommutator `Q Q† + Q† Q` on a nonzero vector is
non-negative. -/
theorem anticommutator_eigen_nonneg {Q Qd : V →ₗ[ℂ] V} (h : IsFormalAdjoint Q Qd)
    {ψ : V} (hψ : ψ ≠ 0) {a : ℝ} (hEig : Q (Qd ψ) + Qd (Q ψ) = (a : ℂ) • ψ) :
    0 ≤ a := by
  have hn := anticommutator_eigen_norm h hEig
  have hpos : 0 < ‖ψ‖ ^ 2 := by positivity
  by_contra hneg
  push Not at hneg
  nlinarith [sq_nonneg ‖Qd ψ‖, sq_nonneg ‖Q ψ‖]

/-- The eigenvalue vanishes exactly when both `Q` and `Q†` annihilate the
vector. -/
theorem anticommutator_eigen_eq_zero_iff {Q Qd : V →ₗ[ℂ] V} (h : IsFormalAdjoint Q Qd)
    {ψ : V} (hψ : ψ ≠ 0) {a : ℝ} (hEig : Q (Qd ψ) + Qd (Q ψ) = (a : ℂ) • ψ) :
    a = 0 ↔ Q ψ = 0 ∧ Qd ψ = 0 := by
  have hn := anticommutator_eigen_norm h hEig
  have hpos : 0 < ‖ψ‖ ^ 2 := by positivity
  constructor
  · intro ha
    rw [ha, zero_mul] at hn
    have h1 : ‖Qd ψ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Qd ψ‖, sq_nonneg ‖Q ψ‖]
    have h2 : ‖Q ψ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Qd ψ‖, sq_nonneg ‖Q ψ‖]
    exact ⟨norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h2),
      norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h1)⟩
  · rintro ⟨hQ, hQd⟩
    rw [hQ, hQd, norm_zero] at hn
    have : a * ‖ψ‖ ^ 2 = 0 := by simpa using hn
    exact (mul_eq_zero.mp this).resolve_right hpos.ne'

/-- The two diagonal anticommutator relations of the boost-free
supertranslation algebra, with real parameters `E` (energy), `p` (momentum
along the third axis) and `c` (algebra speed). Nothing else of the algebra is
assumed. -/
structure SuperState (Q₁ Q₁d Q₂ Q₂d : V →ₗ[ℂ] V) (c E p : ℝ) (ψ : V) : Prop where
  adj₁ : IsFormalAdjoint Q₁ Q₁d
  adj₂ : IsFormalAdjoint Q₂ Q₂d
  ne_zero : ψ ≠ 0
  rel₁ : Q₁ (Q₁d ψ) + Q₁d (Q₁ ψ) = ((2 * (E + c * p) : ℝ) : ℂ) • ψ
  rel₂ : Q₂ (Q₂d ψ) + Q₂d (Q₂ ψ) = ((2 * (E - c * p) : ℝ) : ℂ) • ψ

variable {Q₁ Q₁d Q₂ Q₂d : V →ₗ[ℂ] V} {c E p : ℝ} {ψ : V}

/-- **Cone bound.** Every state has `|c p| ≤ E`. -/
theorem cone_bound (S : SuperState Q₁ Q₁d Q₂ Q₂d c E p ψ) : |c * p| ≤ E := by
  have h1 := anticommutator_eigen_nonneg S.adj₁ S.ne_zero S.rel₁
  have h2 := anticommutator_eigen_nonneg S.adj₂ S.ne_zero S.rel₂
  rw [abs_le]; constructor <;> linarith

/-- **No slower excitation.** A linear dispersion `E = v p` at `p > 0` has
`|c| ≤ v`. -/
theorem speed_ge_of_linear_dispersion (S : SuperState Q₁ Q₁d Q₂ Q₂d c E p ψ)
    {v : ℝ} (hp : 0 < p) (hE : E = v * p) : |c| ≤ v := by
  have h := cone_bound S
  rw [hE, abs_mul, abs_of_pos hp] at h
  exact le_of_mul_le_mul_right h hp

/-- A state annihilated by the second supercharge pair sits on the cone. -/
theorem energy_eq_of_annihilated (S : SuperState Q₁ Q₁d Q₂ Q₂d c E p ψ)
    (hQ : Q₂ ψ = 0) (hQd : Q₂d ψ = 0) : E = c * p := by
  have h0 := (anticommutator_eigen_eq_zero_iff S.adj₂ S.ne_zero S.rel₂).mpr ⟨hQ, hQd⟩
  linarith

/-- Conversely a state on the cone is annihilated by the second pair. -/
theorem annihilated_of_energy_eq (S : SuperState Q₁ Q₁d Q₂ Q₂d c E p ψ)
    (hE : E = c * p) : Q₂ ψ = 0 ∧ Q₂d ψ = 0 :=
  (anticommutator_eigen_eq_zero_iff S.adj₂ S.ne_zero S.rel₂).mp (by rw [hE]; ring)

/-- A linearly dispersing state annihilated by the second pair moves at the
algebra speed. -/
theorem speed_eq_of_annihilated (S : SuperState Q₁ Q₁d Q₂ Q₂d c E p ψ)
    (hQ : Q₂ ψ = 0) (hQd : Q₂d ψ = 0) {v : ℝ} (hp : 0 < p) (hE : E = v * p) :
    v = c := by
  have h := energy_eq_of_annihilated S hQ hQd
  rw [hE] at h
  exact mul_right_cancel₀ hp.ne' h

/-- Two linearly dispersing excitations, each annihilated by the second
supercharge pair, have the same speed. -/
theorem speeds_eq_of_both_annihilated {E' p' : ℝ} {φ : V}
    (S : SuperState Q₁ Q₁d Q₂ Q₂d c E p ψ) (S' : SuperState Q₁ Q₁d Q₂ Q₂d c E' p' φ)
    (hQ : Q₂ ψ = 0) (hQd : Q₂d ψ = 0) (hQ' : Q₂ φ = 0) (hQd' : Q₂d φ = 0)
    {v v' : ℝ} (hp : 0 < p) (hp' : 0 < p') (hE : E = v * p) (hE' : E' = v' * p') :
    v = v' := by
  rw [speed_eq_of_annihilated S hQ hQd hp hE, speed_eq_of_annihilated S' hQ' hQd' hp' hE']

/-- The relations are satisfiable strictly inside the cone: on `ℂ` with
`Q₁ = 2`, `Q₂ = 1`, `c = 1`, `E = 5/2`, `p = 3/2`. -/
example : SuperState (V := ℂ) ((2 : ℂ) • LinearMap.id) ((2 : ℂ) • LinearMap.id)
    LinearMap.id LinearMap.id 1 (5 / 2) (3 / 2) 1 where
  adj₁ := by
    intro x y
    have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
    simp [h2]
    ring
  adj₂ := by intro x y; rfl
  ne_zero := one_ne_zero
  rel₁ := by simp; norm_num
  rel₂ := by simp; norm_num

/-- The relations are satisfiable on the cone: on `ℂ` with `Q₁ = 1`,
`Q₂ = 0`, `c = 1`, `E = p = 1/2`. -/
example : SuperState (V := ℂ) LinearMap.id LinearMap.id 0 0 1 (1 / 2) (1 / 2) 1 where
  adj₁ := by intro x y; rfl
  adj₂ := by intro x y; simp
  ne_zero := one_ne_zero
  rel₁ := by simp; norm_num
  rel₂ := by simp

end SKEFTHawking.SupertranslationBound
