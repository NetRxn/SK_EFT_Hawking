import Mathlib
import SKEFTHawking.SKDoubling

/-!
# Dynamical KMS symmetry of the quadratic Schwinger-Keldysh action

A quadratic action for one real field in 1+1 dimensions is
`S = ∫ ψ_a K(∂_t, ∂_x) ψ_r + i ψ_a N(∂_t, ∂_x) ψ_a`. On plane waves `K` and `N` are functions of `(ω, k)`,
with `∂_t → -iω` and `∂_x → ik`.

The classical dynamical KMS map is `ψ_r(t) → ψ_r(-t)`, `ψ_a(t) → ψ_a(-t) + iβ (∂_t ψ_r)(-t)`. Here the
symmetry is the **invariance of the action** under this map, for all fields made of the modes `(±ω, ±k)`
and for all `ω`, `k`. The relation between noise and damping is a result.

## Results

* `isKMS_iff`: invariance fixes the noise by the part of `K` that is odd in `ω`.
* `isKMS_cubic_iff`: the classification of all terms with at most three derivatives.
* `isKMS_shift_iff`: with shift symmetry two damping coefficients remain, those of `ψ_a ∂_t∂_x² ψ_r` and
  `ψ_a ∂_t³ ψ_r`.
* `firstOrderKMS_not_isKMS`: an action that satisfies `SKDoubling.FirstOrderKMS` is invariant only if it
  vanishes.
* `conservative_root_real`: the real terms of `SKDoubling.firstOrderDissipativeAction` (in units with `c = 1`), added
  to the wave operator, leave the frequency real for `γ₁ < 1` and `γ₁ + γ₂ < 1`.
* `isMovingKMS_cubic_iff`: the same for a bath that moves at any velocity. Velocity zero is a condensate that
  moves through a bath at rest.
* `exists_growing_root`: the cubic dispersion relation has one more root, which grows and lies outside the
  expansion.
* `damped_root`: `ω = ck - i(γ₁+γ₂)k²` solves the dispersion relation of the action with the two damping terms to
  first order in the coefficients.
* `monomial_odd_even`, `monomial_moving`: a term `ψ_a ∂_t^m ∂_x^n ψ_r` of any order that comes with noise has `m` odd
  and `n` even. For a condensate that moves through the bath it has `m + n` odd and `m ≥ 1`. Each such
  term occurs (`monomial_odd_even_conv`, `monomial_moving_conv`). `damping_count` and `damping_count_moving` count
  them.

Source for the map and for the relation of noise and friction: Glorioso and Liu, arXiv:1805.09331,
Eqs. (3.18) and (3.19).
-/

namespace SKEFTHawking.QuadraticDynamicalKMS

open Complex SKEFTHawking.SKDoubling

/-- The sign of a mode label. -/
def sgn (s : Bool) : ℝ := if s then 1 else -1

@[simp] lemma sgn_true : sgn true = 1 := rfl
@[simp] lemma sgn_false : sgn false = -1 := rfl

/-- Amplitudes of the four modes `(±ω, ±k)`. -/
abbrev Modes := Bool → Bool → ℂ

/-- The action of a field made of the four modes, per unit of space-time volume. -/
noncomputable def modeAction (K N : ℝ → ℝ → ℂ) (ω k : ℝ) (A R : Modes) : ℂ :=
  ∑ s, ∑ t, (A (!s) (!t) * K (sgn s * ω) (sgn t * k) * R s t +
    I * (A (!s) (!t) * N (sgn s * ω) (sgn t * k) * A s t))

/-- `ψ_r(t) → ψ_r(-t)`. -/
def reverseR (R : Modes) : Modes := fun s t => R (!s) t

/-- `ψ_a(t) → ψ_a(-t) + iβ (∂_t ψ_r)(-t)`. -/
noncomputable def reverseA (β ω : ℝ) (A R : Modes) : Modes :=
  fun s t => A (!s) t - β * (sgn s * ω) * R (!s) t

/-- Dynamical KMS symmetry: the action is invariant for all fields. -/
def IsKMS (K N : ℝ → ℝ → ℂ) (β : ℝ) : Prop :=
  ∀ (ω k : ℝ) (A R : Modes),
    modeAction K N ω k (reverseA β ω A R) (reverseR R) = modeAction K N ω k A R

/-- The map for a bath that moves at velocity `v`, combined with `x → -x`:
`ψ_a(t, x) → ψ_a(-t, -x) + iβ ((∂_t + v ∂_x) ψ_r)(-t, -x)`. -/
noncomputable def reverseMovingA (β v ω k : ℝ) (A R : Modes) : Modes :=
  fun s t => A (!s) (!t) - β * (sgn s * ω - v * (sgn t * k)) * R (!s) (!t)

/-- Dynamical KMS symmetry with time reversal and reflection, for a bath with velocity `v`. -/
def IsMovingKMS (K N : ℝ → ℝ → ℂ) (β v : ℝ) : Prop :=
  ∀ (ω k : ℝ) (A R : Modes),
    modeAction K N ω k (reverseMovingA β v ω k A R) (fun s t => R (!s) (!t)) = modeAction K N ω k A R

/-- The field with amplitude 1 in one mode. -/
def single (s t : Bool) : Modes := fun s' t' => if s' = s ∧ t' = t then 1 else 0

/-- Four amplitudes in the order `(+,+)`, `(+,-)`, `(-,+)`, `(-,-)`. -/
def modes (a b c d : ℂ) : Modes := fun s t => bif s then (bif t then a else b) else (bif t then c else d)

lemma modeAction_apply (K N : ℝ → ℝ → ℂ) (ω k : ℝ) (A R : Modes) :
    modeAction K N ω k A R =
      (A false false * K ω k * R true true + I * (A false false * N ω k * A true true)) +
      (A false true * K ω (-k) * R true false + I * (A false true * N ω (-k) * A true false)) +
      ((A true false * K (-ω) k * R false true + I * (A true false * N (-ω) k * A false true)) +
      (A true true * K (-ω) (-k) * R false false + I * (A true true * N (-ω) (-k) * A false false))) := by
  simp [modeAction]

/-- **The fluctuation-dissipation relation as a consequence of the symmetry.** `N` enters the action only
through its part even under `(ω, k) → (-ω, -k)`, so it is taken to be even. At `β = 0` the reflection
condition does not follow. -/
theorem isKMS_iff (K N : ℝ → ℝ → ℂ) {β : ℝ} (hβ : β ≠ 0) (hN : ∀ ω k, N (-ω) (-k) = N ω k) :
    IsKMS K N β ↔ ∀ ω k : ℝ, N (-ω) k = N ω k ∧ K ω k - K (-ω) k = 2 * I * β * ω * N ω k ∧
      ω * (K ω (-k) - K ω k) = 0 := by
  have hN' : ∀ ω k, N (-ω) k = N ω (-k) := fun ω k => by simpa using hN ω (-k)
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  constructor
  · intro h
    have noise : ∀ ω k : ℝ, N (-ω) k = N ω k := by
      intro ω k
      have e := h ω k (modes 1 0 0 1) (modes 0 0 0 0)
      simp only [modeAction_apply, reverseA, reverseR, modes, Bool.not_true, Bool.not_false, Bool.cond_true,
        Bool.cond_false, hN, hN'] at e ⊢
      have e' : (2 * I) * (N ω (-k) - N ω k) = 0 := by linear_combination e
      rcases mul_eq_zero.mp e' with h0 | h0
      · exact absurd h0 (mul_ne_zero two_ne_zero I_ne_zero)
      · linear_combination h0
    have odd : ∀ ω k : ℝ, K ω k - K (-ω) k = 2 * I * β * ω * N ω k := by
      intro ω k
      have e := h ω k (modes 0 0 0 1) (modes 1 0 0 0)
      simp only [modeAction_apply, reverseA, reverseR, modes, Bool.not_true, Bool.not_false, Bool.cond_true,
        Bool.cond_false, sgn_true, sgn_false, hN, hN'] at e
      have hn := noise ω k
      rw [hN'] at hn
      rw [hn] at e
      push_cast at e
      linear_combination -e
    intro ω k
    refine ⟨noise ω k, odd ω k, ?_⟩
    have e := h ω k (modes 0 0 0 0) (modes 0 1 1 0)
    simp only [modeAction_apply, reverseA, reverseR, modes, Bool.not_true, Bool.not_false, Bool.cond_true,
      Bool.cond_false, sgn_true, sgn_false, hN, hN'] at e
    have hn := noise ω k
    rw [hN'] at hn
    have h1 := odd ω (-k)
    rw [hn] at e h1
    push_cast at e
    have e' : (β : ℂ) * (ω * (K ω (-k) - K ω k)) = 0 := by linear_combination β * ω * h1 - e
    exact (mul_eq_zero.mp e').resolve_left hβ'
  · intro h ω k A R
    obtain ⟨h3, h1, hz⟩ := h ω k
    obtain ⟨-, h2, -⟩ := h ω (-k)
    rw [hN'] at h3
    simp only [modeAction_apply, reverseA, reverseR, Bool.not_true, Bool.not_false, sgn_true, sgn_false,
      hN, hN']
    push_cast
    generalize A true true = a, A true false = b, A false true = c, A false false = d,
      R true true = p, R true false = q, R false true = r, R false false = s
    linear_combination (-d * p + b * r + β * ω * p * s) * h1 + (-c * q + a * s + β * ω * q * r) * h2 +
      (2 * I * β * ω * (d * p - c * q) + 2 * I * (β * ω) ^ 2 * (q * r - p * s) +
        2 * I * (a * d - b * c)) * h3 + β * (p * s - q * r) * hz

/-- The relation of noise and damping for a moving bath: the noise is tied to the part of `K` that is odd
under `(ω, k) → (-ω, -k)`, and the frequency is the one seen by the bath. -/
theorem isMovingKMS_iff (K N : ℝ → ℝ → ℂ) (β v : ℝ) (hN : ∀ ω k, N (-ω) (-k) = N ω k) :
    IsMovingKMS K N β v ↔ ∀ ω k : ℝ, K ω k - K (-ω) (-k) = 2 * I * β * (ω - v * k) * N ω k := by
  have hN' : ∀ ω k, N (-ω) k = N ω (-k) := fun ω k => by simpa using hN ω (-k)
  constructor
  · intro h ω k
    have e := h ω k (modes 0 0 0 1) (modes 1 0 0 0)
    simp only [modeAction_apply, reverseMovingA, modes, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false,
      sgn_true, sgn_false, hN, hN'] at e
    push_cast at e
    linear_combination -e
  · intro h ω k A R
    have h1 := h ω k
    have h2 := h ω (-k)
    rw [neg_neg] at h2
    simp only [modeAction_apply, reverseMovingA, Bool.not_true, Bool.not_false, sgn_true, sgn_false, hN, hN']
    push_cast at h2 ⊢
    generalize A true true = a, A true false = b, A false true = c, A false false = d,
      R true true = p, R true false = q, R false true = r, R false false = s
    linear_combination (a * s - d * p + β * (ω - v * k) * p * s) * h1 +
      (b * r - c * q + β * (ω + v * k) * q * r) * h2

/-- Real coefficients of the terms with at most three derivatives. `cmn` multiplies `ψ_a ∂_t^m ∂_x^n ψ_r`.
The noise terms are `ψ_a²`, `(∂_t ψ_a)²`, `(∂_x ψ_a)²` and `∂_t ψ_a ∂_x ψ_a`. -/
@[ext] structure CubicAction where
  (c00 c10 c01 c20 c11 c02 c30 c21 c12 c03 n0 ntt nxx ntx : ℝ)

namespace CubicAction

/-- The kernel of `ψ_a K ψ_r`. -/
noncomputable def kernel (a : CubicAction) (ω k : ℝ) : ℂ :=
  a.c00 + a.c10 * (-I * ω) + a.c01 * (I * k) + a.c20 * (-I * ω) ^ 2 + a.c11 * ((-I * ω) * (I * k)) +
    a.c02 * (I * k) ^ 2 + a.c30 * (-I * ω) ^ 3 + a.c21 * ((-I * ω) ^ 2 * (I * k)) +
    a.c12 * ((-I * ω) * (I * k) ^ 2) + a.c03 * (I * k) ^ 3

/-- The kernel of the noise. -/
noncomputable def noise (a : CubicAction) (ω k : ℝ) : ℂ :=
  a.n0 + a.ntt * ω ^ 2 + a.nxx * k ^ 2 - a.ntx * (ω * k)

lemma kernel_eq (a : CubicAction) (ω k : ℝ) :
    a.kernel ω k = ((a.c00 - a.c20 * ω ^ 2 + a.c11 * (ω * k) - a.c02 * k ^ 2 : ℝ) : ℂ) +
      ((-a.c10 * ω + a.c01 * k + a.c30 * ω ^ 3 - a.c21 * (ω ^ 2 * k) + a.c12 * (ω * k ^ 2) -
        a.c03 * k ^ 3 : ℝ) : ℂ) * I := by
  unfold kernel
  push_cast
  linear_combination (a.c20 * ω ^ 2 - a.c11 * (ω * k) + a.c02 * k ^ 2 - a.c30 * ω ^ 3 * I +
    a.c21 * (ω ^ 2 * k) * I - a.c12 * (ω * k ^ 2) * I + a.c03 * k ^ 3 * I : ℂ) * I_sq

lemma noise_eq (a : CubicAction) (ω k : ℝ) :
    a.noise ω k = ((a.n0 + a.ntt * ω ^ 2 + a.nxx * k ^ 2 - a.ntx * (ω * k) : ℝ) : ℂ) := by
  unfold noise
  push_cast
  ring

lemma noise_even (a : CubicAction) (ω k : ℝ) : a.noise (-ω) (-k) = a.noise ω k := by
  rw [noise_eq, noise_eq]
  congr 1
  ring

/-- Two complex numbers given by real and imaginary parts are equal exactly if the parts are. -/
lemma parts_eq_iff (x y x' y' : ℝ) : (x : ℂ) + y * I = x' + y' * I ↔ x = x' ∧ y = y' := by
  simp [Complex.ext_iff]

/-- Invariance under the dynamical KMS map. -/
def Symmetric (a : CubicAction) (β : ℝ) : Prop := IsKMS a.kernel a.noise β

/-- **Classification.** The terms with an even number of time derivatives carry no noise. The noise
`(∂_t^j ∂_x^l ψ_a)²` belongs to the damping term `∂_t^(2j+1) ∂_x^(2l)`, with the sign `(-1)^(j+l+1)`. -/
theorem isKMS_cubic_iff (a : CubicAction) {β : ℝ} (hβ : β ≠ 0) :
    a.Symmetric β ↔ (a.c10 = -(β * a.n0) ∧ a.c30 = β * a.ntt ∧ a.c12 = β * a.nxx) ∧
      a.c01 = 0 ∧ a.c03 = 0 ∧ a.c11 = 0 ∧ a.c21 = 0 ∧ a.ntx = 0 := by
  have hodd : ∀ ω k : ℝ, (a.kernel ω k - a.kernel (-ω) k = 2 * I * β * ω * a.noise ω k) ↔
      2 * a.c11 * (ω * k) = 0 ∧ 2 * (-a.c10 * ω + a.c30 * ω ^ 3 + a.c12 * (ω * k ^ 2)) =
        2 * β * ω * (a.n0 + a.ntt * ω ^ 2 + a.nxx * k ^ 2 - a.ntx * (ω * k)) := by
    intro ω k
    rw [← parts_eq_iff, kernel_eq, kernel_eq, noise_eq]
    push_cast
    constructor <;> intro h <;> linear_combination h
  have hrefl : ∀ ω k : ℝ, ((ω : ℂ) * (a.kernel ω (-k) - a.kernel ω k) = 0) ↔
      2 * a.c11 * (ω ^ 2 * k) = 0 ∧ 2 * ω * (a.c01 * k - a.c21 * (ω ^ 2 * k) - a.c03 * k ^ 3) = 0 := by
    intro ω k
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I by simp, ← parts_eq_iff, kernel_eq, kernel_eq]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  have hnoise : ∀ ω k : ℝ, a.noise (-ω) k = a.noise ω k ↔ 2 * a.ntx * (ω * k) = 0 := by
    intro ω k
    rw [noise_eq, noise_eq, Complex.ofReal_inj]
    constructor <;> intro h <;> linear_combination h
  unfold Symmetric
  rw [isKMS_iff _ _ hβ a.noise_even]
  simp only [hodd, hrefl, hnoise]
  constructor
  · intro h
    obtain ⟨n1, ⟨o1, d1⟩, -, r1⟩ := h 1 1
    obtain ⟨-, ⟨-, d2⟩, -, r2⟩ := h 2 1
    obtain ⟨-, ⟨-, d3⟩, -, r3⟩ := h 1 2
    have hx : a.ntx = 0 := by linarith
    rw [hx] at d1 d2 d3
    ring_nf at d1 d2 d3 r1 r2 r3
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, hx⟩ <;> linarith
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩ ω k
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    refine ⟨by ring, ⟨by ring, by ring⟩, by ring, by ring⟩

/-- **Classification for a moving bath.** With `v = 0` the condensate moves and the bath is at rest. The
terms `ψ_a ∂_x ψ_r` and `ψ_a ∂_x³ ψ_r` appear only when the bath moves. -/
theorem isMovingKMS_cubic_iff (a : CubicAction) (β v : ℝ) :
    IsMovingKMS a.kernel a.noise β v ↔
      a.c10 = -(β * a.n0) ∧ a.c01 = -(β * v * a.n0) ∧ a.c30 = β * a.ntt ∧ a.c03 = β * v * a.nxx ∧
        a.c12 = β * (a.nxx + v * a.ntx) ∧ a.c21 = β * (a.ntx + v * a.ntt) := by
  have hodd : ∀ ω k : ℝ, (a.kernel ω k - a.kernel (-ω) (-k) = 2 * I * β * (ω - v * k) * a.noise ω k) ↔
      2 * (-a.c10 * ω + a.c01 * k + a.c30 * ω ^ 3 - a.c21 * (ω ^ 2 * k) + a.c12 * (ω * k ^ 2) -
        a.c03 * k ^ 3) =
        2 * β * (ω - v * k) * (a.n0 + a.ntt * ω ^ 2 + a.nxx * k ^ 2 - a.ntx * (ω * k)) := by
    intro ω k
    rw [kernel_eq, kernel_eq, noise_eq, ← Complex.ofReal_inj]
    push_cast
    constructor <;> intro h
    · have h' := congrArg (fun z => -I * z) h
      linear_combination h' + (2 * (-a.c10 * ω + a.c01 * k + a.c30 * ω ^ 3 - a.c21 * (ω ^ 2 * k) +
        a.c12 * (ω * k ^ 2) - a.c03 * k ^ 3) - 2 * β * (ω - v * k) * (a.n0 + a.ntt * ω ^ 2 +
        a.nxx * k ^ 2 - a.ntx * (ω * k)) : ℂ) * I_sq
    · linear_combination I * h
  rw [isMovingKMS_iff _ _ _ _ a.noise_even]
  simp only [hodd]
  constructor
  · intro h
    have t1 := h 1 0
    have t2 := h 2 0
    have x1 := h 0 1
    have x2 := h 0 2
    have m1 := h 1 1
    have m2 := h 1 (-1)
    ring_nf at t1 t2 x1 x2 m1 m2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ ω k
    rw [h1, h2, h3, h4, h5, h6]
    ring

/-- A constant shift of either field leaves the action unchanged: every term has a derivative on `ψ_r`, and
no noise term contains `ψ_a` without a derivative. A term `ψ_a ∂_t ψ_r` is excluded by the shift of `ψ_a`
together with the KMS symmetry. -/
def ShiftSymmetric (a : CubicAction) : Prop := a.c00 = 0 ∧ a.n0 = 0

/-- **Two damping coefficients.** The wave part is `c20`, `c02`. The noise has the sign of the damping. -/
theorem isKMS_shift_iff (a : CubicAction) {β : ℝ} (hβ : 0 < β) :
    (a.Symmetric β ∧ a.ShiftSymmetric ∧ ∀ ω k : ℝ, 0 ≤ (a.noise ω k).re) ↔
      ∃ γx γt : ℝ, 0 ≤ γx ∧ 0 ≤ γt ∧
        a = ⟨0, 0, 0, a.c20, 0, a.c02, γt, 0, γx, 0, 0, γt / β, γx / β, 0⟩ := by
  constructor
  · rintro ⟨hs, ⟨h00, h0⟩, hpos⟩
    obtain ⟨⟨h10, h30, h12⟩, h01, h03, h11, h21, hx⟩ := (isKMS_cubic_iff a hβ.ne').mp hs
    have ht : 0 ≤ a.ntt := by simpa [noise_eq, h0] using hpos 1 0
    have hxx : 0 ≤ a.nxx := by simpa [noise_eq, h0] using hpos 0 1
    refine ⟨a.c12, a.c30, h12 ▸ mul_nonneg hβ.le hxx, h30 ▸ mul_nonneg hβ.le ht, ?_⟩
    ext <;> simp only [h00, h0, h10, h01, h03, h11, h21, hx, mul_zero, neg_zero]
    · rw [h30, mul_div_cancel_left₀ _ hβ.ne']
    · rw [h12, mul_div_cancel_left₀ _ hβ.ne']
  · rintro ⟨γx, γt, hx, ht, h⟩
    have e00 : a.c00 = 0 := congrArg CubicAction.c00 h
    have e10 : a.c10 = 0 := congrArg CubicAction.c10 h
    have e01 : a.c01 = 0 := congrArg CubicAction.c01 h
    have e11 : a.c11 = 0 := congrArg CubicAction.c11 h
    have e30 : a.c30 = γt := congrArg CubicAction.c30 h
    have e21 : a.c21 = 0 := congrArg CubicAction.c21 h
    have e12 : a.c12 = γx := congrArg CubicAction.c12 h
    have e03 : a.c03 = 0 := congrArg CubicAction.c03 h
    have en0 : a.n0 = 0 := congrArg CubicAction.n0 h
    have ett : a.ntt = γt / β := congrArg CubicAction.ntt h
    have exx : a.nxx = γx / β := congrArg CubicAction.nxx h
    have etx : a.ntx = 0 := congrArg CubicAction.ntx h
    refine ⟨(isKMS_cubic_iff a hβ.ne').mpr ⟨⟨?_, ?_, ?_⟩, e01, e03, e11, e21, etx⟩, ⟨e00, en0⟩, ?_⟩
    · rw [e10, en0]; ring
    · rw [e30, ett, mul_div_cancel₀ _ hβ.ne']
    · rw [e12, exx, mul_div_cancel₀ _ hβ.ne']
    · intro ω k
      rw [noise_eq, Complex.ofReal_re, en0, ett, exx, etx]
      have h1 := div_nonneg ht hβ.le
      have h2 := div_nonneg hx hβ.le
      nlinarith [mul_nonneg h1 (sq_nonneg ω), mul_nonneg h2 (sq_nonneg k)]

/-- The first-order action of `SKDoubling` in this notation. -/
def ofFirstOrder (c : FirstOrderCoeffs) : CubicAction :=
  ⟨c.r6, c.r4, c.r5, c.r1, c.r3, c.r2, 0, 0, 0, 0, c.i1, c.i2, c.i3, 0⟩

/-- **`SKDoubling.FirstOrderKMS` contradicts the KMS symmetry.** Both hold together only for the action that
is zero. -/
theorem firstOrderKMS_not_isKMS (c : FirstOrderCoeffs) {β : ℝ} (hβ : 0 < β) (h : FirstOrderKMS c β)
    (hs : (ofFirstOrder c).Symmetric β) : c = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  obtain ⟨⟨h1, h3, hx⟩, -⟩ := (isKMS_cubic_iff _ hβ.ne').mp hs
  obtain ⟨r3, r4, r5, r6, f1, f2, i3⟩ := h
  simp only [ofFirstOrder] at h1 h3 hx
  have hi1 : c.i1 = 0 := by
    rcases mul_eq_zero.mp (show β * c.i1 = 0 by linarith) with h | h
    · exact absurd h hβ.ne'
    · exact h
  have hi2 : c.i2 = 0 := by
    rcases mul_eq_zero.mp h3.symm with h | h
    · exact absurd h hβ.ne'
    · exact h
  have hr2 : c.r2 = 0 := by rw [hi1] at f1; linarith
  have hr1 : c.r1 = 0 := by rw [hi2, hr2] at f2; linarith
  cases c
  simp_all

end CubicAction

/-- **No damping from the first-order action.** The wave operator `ω² - c²k²` with the real terms
`γ₁(ω² - c²k²) + γ₂ω²` taken off has only real roots while both factors stay positive. -/
theorem conservative_root_real (γ₁ γ₂ cs k : ℝ) (h₁ : γ₁ < 1) (h₂ : γ₁ + γ₂ < 1) (ω : ℂ)
    (h : ω ^ 2 - cs ^ 2 * k ^ 2 - (γ₁ * (ω ^ 2 - cs ^ 2 * k ^ 2) + γ₂ * ω ^ 2) = 0) : ω.im = 0 := by
  have hp : 0 < 1 - γ₁ - γ₂ := by linarith
  have hq : 0 ≤ (1 - γ₁) * (cs * k) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have key : ((1 - γ₁ - γ₂ : ℝ) : ℂ) * ω ^ 2 = (((1 - γ₁) * (cs * k) ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination h
  have hre := congrArg Complex.re key
  have him := congrArg Complex.im key
  simp only [Complex.ofReal_re, Complex.ofReal_im, pow_two,
    Complex.mul_re, Complex.mul_im] at hre him
  by_contra hne
  have h0 : ω.re = 0 := by
    have : (1 - γ₁ - γ₂) * (2 * ω.re * ω.im) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hp.ne'
    · rcases mul_eq_zero.mp h with h | h
      · linarith
      · exact absurd h hne
  have : 0 < (1 - γ₁ - γ₂) * (ω.im * ω.im) := mul_pos hp (mul_self_pos.mpr hne)
  rw [h0] at hre
  nlinarith

/-- The dispersion function with the two damping terms, `L = 2ψ_a[γ₁ ∂_t∂_x² + (γ₂/c²) ∂_t³]ψ_r`. -/
noncomputable def dampedDispersion (γ₁ γ₂ cs k : ℝ) (ω : ℂ) : ℂ :=
  ω ^ 2 - cs ^ 2 * k ^ 2 + 2 * I * ω * (γ₁ * k ^ 2 + γ₂ * ω ^ 2 / cs ^ 2)

/-- With `γ₂ = 0` the root is known in closed form, and the damping rate is exactly `γ₁ k²`. -/
theorem damped_root_exact (γ₁ cs k s : ℝ) (hs : s ^ 2 = cs ^ 2 * k ^ 2 - (γ₁ * k ^ 2) ^ 2) :
    dampedDispersion γ₁ 0 cs k (s - I * (γ₁ * k ^ 2)) = 0 := by
  have hs' : (s : ℂ) ^ 2 = cs ^ 2 * k ^ 2 - (γ₁ * k ^ 2) ^ 2 := by exact_mod_cast hs
  unfold dampedDispersion
  push_cast
  linear_combination hs' + (γ₁ * k ^ 2 : ℂ) ^ 2 * (1 - 2) * (I_sq) + 0 * I_sq

/-- With `γ₂ > 0` the dispersion function has a root that grows. It has `|ω| ≥ c²/(2γ₂)` and lies outside
the range of the derivative expansion, so no statement about all roots can assert damping. -/
theorem exists_growing_root (γ₁ γ₂ cs k : ℝ) (hc : 0 < cs) (h₁ : 0 ≤ γ₁) (h₂ : 0 < γ₂) :
    ∃ s : ℝ, cs ^ 2 / (2 * γ₂) ≤ s ∧ dampedDispersion γ₁ γ₂ cs k (I * s) = 0 := by
  set q : ℝ := cs ^ 2 / (2 * γ₂) with hq
  set ρ : ℝ := 2 * γ₂ / cs ^ 2 with hρ
  have hq0 : 0 < q := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hρq : ρ * q = 1 := by rw [hρ, hq]; field_simp
  set C : ℝ := cs ^ 2 * k ^ 2 with hC
  set D : ℝ := 2 * (γ₁ * k ^ 2) with hD
  have hC0 : 0 ≤ C := by positivity
  have hD0 : 0 ≤ D := by positivity
  let g : ℝ → ℝ := fun s => -s ^ 2 - C - s * D + ρ * s ^ 3
  have hg : Continuous g := by fun_prop
  set b : ℝ := q + 1 + (C + D) * q with hb
  have hqb : q ≤ b := by nlinarith [mul_nonneg (add_nonneg hC0 hD0) hq0.le]
  have hb1 : 1 ≤ b := by nlinarith [mul_nonneg (add_nonneg hC0 hD0) hq0.le]
  have hga : g q ≤ 0 := by
    have : g q = -C - q * D := by simp only [g]; linear_combination q ^ 2 * hρq
    rw [this]
    nlinarith [mul_nonneg hq0.le hD0]
  have hgb : 0 ≤ g b := by
    have hbρ : ρ * b = 1 + ρ + (C + D) := by rw [hb]; linear_combination (1 + C + D) * hρq
    have : g b = b ^ 2 * ρ + (b ^ 2 - 1) * C + b * (b - 1) * D := by
      simp only [g]; linear_combination b ^ 2 * hbρ
    rw [this]
    have h1 : 0 ≤ b ^ 2 - 1 := by nlinarith
    have h2 : 0 ≤ b * (b - 1) := mul_nonneg (by linarith) (by linarith)
    positivity
  obtain ⟨s, hs, h0⟩ := intermediate_value_Icc hqb hg.continuousOn ⟨hga, hgb⟩
  refine ⟨s, hs.1, ?_⟩
  have key : dampedDispersion γ₁ γ₂ cs k (I * s) = ((g s : ℝ) : ℂ) := by
    simp only [dampedDispersion, g, hC, hD, hρ]
    push_cast
    linear_combination (s ^ 2 + 2 * s * (γ₁ * k ^ 2) + 2 * γ₂ / cs ^ 2 * s ^ 3 * (I ^ 2 - 1) : ℂ) * I_sq
  rw [key, h0, Complex.ofReal_zero]

/-- The derivative in `damped_root`. -/
theorem hasDerivAt_damped_root (γ₁ γ₂ cs k : ℝ) (hc : cs ≠ 0) :
    HasDerivAt (fun ε : ℝ => dampedDispersion (ε * γ₁) (ε * γ₂) cs k
      (cs * k - I * (ε * (γ₁ + γ₂) * k ^ 2))) 0 0 := by
  have hc' : (cs : ℂ) ≠ 0 := by exact_mod_cast hc
  have hu : (cs : ℂ) * (cs : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hc'
  set G : ℂ := (γ₁ + γ₂) * k ^ 2 with hG
  have hF : (fun ε : ℝ => dampedDispersion (ε * γ₁) (ε * γ₂) cs k
      (cs * k - I * (ε * (γ₁ + γ₂) * k ^ 2))) = fun ε : ℝ =>
      (G ^ 2 + 4 * γ₂ * k ^ 2 * G) * (ε : ℂ) ^ 2 + (-6 * I * γ₂ * k * G ^ 2 * (cs : ℂ)⁻¹) * (ε : ℂ) ^ 3 +
        (-2 * γ₂ * G ^ 3 * ((cs : ℂ)⁻¹) ^ 2) * (ε : ℂ) ^ 4 := by
    funext ε
    simp only [dampedDispersion, hG, div_eq_mul_inv, ← inv_pow]
    push_cast
    linear_combination (
      -6*(cs:ℂ)^2*(cs:ℂ)⁻¹^2*ε^2*γ₁*γ₂*k^4 - 6*(cs:ℂ)^2*(cs:ℂ)⁻¹^2*ε^2*γ₂^2*k^4
        + 6*(cs:ℂ)*I*(cs:ℂ)⁻¹^2*ε^3*γ₁^2*γ₂*k^5 + 12*(cs:ℂ)*I*(cs:ℂ)⁻¹^2*ε^3*γ₁*γ₂^2*k^5
        + 6*(cs:ℂ)*I*(cs:ℂ)⁻¹^2*ε^3*γ₂^3*k^5 - 2*I^2*(cs:ℂ)⁻¹^2*ε^4*γ₁^3*γ₂*k^6
        - 6*I^2*(cs:ℂ)⁻¹^2*ε^4*γ₁^2*γ₂^2*k^6 - 6*I^2*(cs:ℂ)⁻¹^2*ε^4*γ₁*γ₂^3*k^6
        - 2*I^2*(cs:ℂ)⁻¹^2*ε^4*γ₂^4*k^6 + 2*(cs:ℂ)⁻¹^2*ε^4*γ₁^3*γ₂*k^6
        + 6*(cs:ℂ)⁻¹^2*ε^4*γ₁^2*γ₂^2*k^6 + 6*(cs:ℂ)⁻¹^2*ε^4*γ₁*γ₂^3*k^6 + 2*(cs:ℂ)⁻¹^2*ε^4*γ₂^4*k^6
        - ε^2*γ₁^2*k^4 + ε^2*γ₂^2*k^4) * I_sq + (
      2*(cs:ℂ)^2*I*(cs:ℂ)⁻¹*ε*γ₂*k^3 + 2*(cs:ℂ)*I*ε*γ₂*k^3 + 6*(cs:ℂ)*(cs:ℂ)⁻¹*ε^2*γ₁*γ₂*k^4
        + 6*(cs:ℂ)*(cs:ℂ)⁻¹*ε^2*γ₂^2*k^4 - 6*I*(cs:ℂ)⁻¹*ε^3*γ₁^2*γ₂*k^5
        - 12*I*(cs:ℂ)⁻¹*ε^3*γ₁*γ₂^2*k^5 - 6*I*(cs:ℂ)⁻¹*ε^3*γ₂^3*k^5 + 6*ε^2*γ₁*γ₂*k^4
        + 6*ε^2*γ₂^2*k^4) * hu
  rw [hF]
  have h : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h' := (((h.pow 2).const_mul (G ^ 2 + 4 * γ₂ * k ^ 2 * G)).add
    ((h.pow 3).const_mul (-6 * I * γ₂ * k * G ^ 2 * (cs : ℂ)⁻¹))).add
    ((h.pow 4).const_mul (-2 * γ₂ * G ^ 3 * ((cs : ℂ)⁻¹) ^ 2))
  convert h' using 1
  simp

/-- **The damping law.** Along `ω = ck - i(γ₁+γ₂)k²` the dispersion function and its first derivative vanish when both
coefficients are scaled by `ε → 0`. Only the sum of the two enters. -/
theorem damped_root (γ₁ γ₂ cs k : ℝ) (hc : cs ≠ 0) :
    let F := fun ε : ℝ => dampedDispersion (ε * γ₁) (ε * γ₂) cs k (cs * k - I * (ε * (γ₁ + γ₂) * k ^ 2))
    F 0 = 0 ∧ HasDerivAt F 0 0 := by
  refine ⟨?_, hasDerivAt_damped_root γ₁ γ₂ cs k hc⟩
  simp [dampedDispersion]
  ring

/-- **Which terms damp, at every order.** If the single term `ψ_a ∂_t^m ∂_x^n ψ_r` is invariant with a noise that does
not vanish, then `m` is odd and `n` is even. -/
theorem monomial_odd_even {c β : ℝ} (hc : c ≠ 0) (hβ : β ≠ 0) {m n : ℕ} {N : ℝ → ℝ → ℂ}
    (hN : ∀ ω k, N (-ω) (-k) = N ω k)
    (h : IsKMS (fun ω k => c * ((-I * ω) ^ m * (I * k) ^ n)) N β)
    {ω k : ℝ} (hω : ω ≠ 0) (hne : N ω k ≠ 0) : Odd m ∧ Even n := by
  obtain ⟨-, h1, h2⟩ := (isKMS_iff _ _ hβ hN).mp h ω k
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have hr : (2 * I * β * ω * N ω k : ℂ) ≠ 0 := by simp [hω', hβ', hne]
  have hm : Odd m := by
    by_contra hm
    rw [Nat.not_odd_iff_even] at hm
    apply hr
    rw [← h1]
    push_cast
    rw [show (-I * -(ω:ℂ)) = -(-I * ω) by ring, hm.neg_pow, sub_self]
  refine ⟨hm, ?_⟩
  by_contra hn
  rw [Nat.not_even_iff_odd] at hn
  have h3 := (mul_eq_zero.mp h2).resolve_left hω'
  push_cast at h1 h3
  rw [show (I * -(k:ℂ)) = -(I * k) by ring, hn.neg_pow] at h3
  have hz : (c : ℂ) * ((-I * ω) ^ m * (I * k) ^ n) = 0 := by linear_combination (-1/2 : ℂ) * h3
  apply hr
  rw [← h1, show (-I * -(ω:ℂ)) = -(-I * ω) by ring, hm.neg_pow]
  linear_combination 2 * hz

/-- Each of these terms is invariant with a noise. Here the number of time derivatives is `m + 1`. -/
theorem monomial_odd_even_conv {c β : ℝ} (hβ : β ≠ 0) {m n : ℕ} (hm : Even m) (hn : Even n) :
    IsKMS (fun ω k => c * ((-I * ω) ^ (m + 1) * (I * k) ^ n))
      (fun ω k => -(c / β) * ((-I * ω) ^ m * (I * k) ^ n)) β := by
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have a : ∀ ω : ℝ, (-I * ((-ω : ℝ) : ℂ)) ^ m = (-I * ω) ^ m := fun ω => by
    push_cast; rw [show (-I * -(ω : ℂ)) = -(-I * ω) by ring, hm.neg_pow]
  have b : ∀ k : ℝ, (I * ((-k : ℝ) : ℂ)) ^ n = (I * k) ^ n := fun k => by
    push_cast; rw [show (I * -(k : ℂ)) = -(I * k) by ring, hn.neg_pow]
  refine (isKMS_iff _ _ hβ fun ω k => ?_).mpr fun ω k => ⟨?_, ?_, ?_⟩
  · simp only [a, b]
  · simp only [a]
  · simp only [pow_succ, a]
    field_simp
    push_cast
    ring
  · simp only [b, sub_self, mul_zero]

/-- The same for a condensate that moves through a bath at rest: `m + n` is odd and `m ≥ 1`. -/
theorem monomial_moving {c β : ℝ} (hβ : β ≠ 0) {m n : ℕ} {N : ℝ → ℝ → ℂ}
    (hN : ∀ ω k, N (-ω) (-k) = N ω k)
    (h : IsMovingKMS (fun ω k => c * ((-I * ω) ^ m * (I * k) ^ n)) N β 0)
    {ω k : ℝ} (hω : ω ≠ 0) (hne : N ω k ≠ 0) : Odd (m + n) ∧ 1 ≤ m := by
  have h' := (isMovingKMS_iff _ _ β 0 hN).mp h
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have hr : (2 * I * β * (ω - (0 : ℝ) * k) * N ω k : ℂ) ≠ 0 := by simp [hω', hβ', hne]
  constructor
  · by_contra hm
    rw [Nat.not_odd_iff_even] at hm
    apply hr
    rw [← h' ω k]
    push_cast
    rw [show (-I * -(ω : ℂ)) = -(-I * ω) by ring, show (I * -(k : ℂ)) = -(I * k) by ring, neg_pow (-I * (ω : ℂ)) m,
      neg_pow (I * (k : ℂ)) n]
    have e : (-1 : ℂ) ^ m * (-1) ^ n = 1 := by rw [← pow_add, hm.neg_one_pow]
    linear_combination (-(c * ((-I * ω) ^ m * (I * k) ^ n)) : ℂ) * e
  · by_contra hm
    obtain rfl : m = 0 := by omega
    apply hr
    rw [← h' ω k]
    have h0 := h' 0 k
    simpa using h0

/-- Each of these terms is invariant with a noise. Here the number of time derivatives is `m + 1`. -/
theorem monomial_moving_conv {c β : ℝ} (hβ : β ≠ 0) {m n : ℕ} (h : Even (m + n)) :
    IsMovingKMS (fun ω k => c * ((-I * ω) ^ (m + 1) * (I * k) ^ n))
      (fun ω k => -(c / β) * ((-I * ω) ^ m * (I * k) ^ n)) β 0 := by
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have e : (-1 : ℂ) ^ m * (-1) ^ n = 1 := by rw [← pow_add, h.neg_one_pow]
  have s : ∀ ω k : ℝ, (-I * ((-ω : ℝ) : ℂ)) ^ m * (I * ((-k : ℝ) : ℂ)) ^ n = (-I * ω) ^ m * (I * k) ^ n := by
    intro ω k
    push_cast
    rw [show (-I * -(ω : ℂ)) = -(-I * ω) by ring, show (I * -(k : ℂ)) = -(I * k) by ring,
      neg_pow (-I * (ω : ℂ)) m, neg_pow (I * (k : ℂ)) n]
    linear_combination ((-I * ω) ^ m * (I * k) ^ n : ℂ) * e
  refine (isMovingKMS_iff _ _ β 0 fun ω k => ?_).mpr fun ω k => ?_
  · simp only [s]
  · have := s ω k
    have hcb : (β : ℂ) * (c / β) = c := mul_div_cancel₀ _ hβ'
    simp only [pow_succ]
    push_cast at this ⊢
    linear_combination (-(c * (I * ω)) : ℂ) * this + (2 * I * ω * ((-I * ω) ^ m * (I * k) ^ n) : ℂ) * hcb

/-- Number of the terms in `monomial_moving` with `2j + 1` derivatives. -/
theorem damping_count_moving (j : ℕ) :
    ((Finset.HasAntidiagonal.antidiagonal (2 * j + 1)).filter fun p => 1 ≤ p.1).card = 2 * j + 1 := by
  rw [show 2 * j + 1 = (Finset.HasAntidiagonal.antidiagonal (2 * j)).card from (Finset.Nat.card_antidiagonal _).symm]
  symm
  refine Finset.card_bij (fun p _ => (p.1 + 1, p.2)) ?_ ?_ ?_
  · rintro ⟨m, n⟩ h
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.Nat.card_antidiagonal] at h ⊢
    omega
  · rintro ⟨m, n⟩ - ⟨m', n'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨m, n⟩ h
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.Nat.card_antidiagonal] at h
    refine ⟨(m - 1, n), ?_, ?_⟩
    · simp only [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    · simp only [Prod.mk.injEq, and_true]
      omega

/-- Number of the terms in `monomial_odd_even` with `2j + 1` derivatives. -/
theorem damping_count (j : ℕ) :
    ((Finset.HasAntidiagonal.antidiagonal (2 * j + 1)).filter fun p => Odd p.1 ∧ Even p.2).card = j + 1 := by
  rw [← Finset.Nat.card_antidiagonal j]
  symm
  refine Finset.card_bij (fun p _ => (2 * p.1 + 1, 2 * p.2)) ?_ ?_ ?_
  · rintro ⟨m, n⟩ h
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact ⟨by omega, ⟨m, rfl⟩, ⟨n, by ring⟩⟩
  · rintro ⟨m, n⟩ - ⟨m', n'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨m, n⟩ h
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨h, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    · simp only [Prod.mk.injEq, true_and]
      omega

/-- There is none with an even number of derivatives. -/
theorem damping_count_even (j : ℕ) :
    ((Finset.HasAntidiagonal.antidiagonal (2 * j)).filter fun p => Odd p.1 ∧ Even p.2) = ∅ := by
  ext ⟨m, n⟩
  simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.notMem_empty, iff_false, not_and]
  rintro h ⟨a, rfl⟩ ⟨b, rfl⟩
  omega

end SKEFTHawking.QuadraticDynamicalKMS
